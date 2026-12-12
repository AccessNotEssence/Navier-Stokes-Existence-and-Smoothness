{-# OPTIONS --cubical --safe #-}

module Cubical.HopfVorticity where

open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
open import Agda.Primitive.Cubical
  using (I; i0; i1; Partial; PartialP; IsOne; itIsOne; primTransp; primHComp)
  renaming (primINeg to ~_; primIMax to _∨_; primIMin to _∧_)
open import Agda.Builtin.Cubical.Path using (PathP; _≡_)
open import Agda.Builtin.Cubical.Glue
  using (isEquiv; equiv-proof; _≃_; primGlue; pathToEquiv)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

private
  variable
    ℓ ℓ' : Level

Type : (ℓ : Level) → Set (lsuc ℓ)
Type ℓ = Set ℓ

-- ============================================================================
-- 1. Core Cubical Path Operations & Transport
-- ============================================================================

refl : {A : Type ℓ} {x : A} → x ≡ x
refl {x = x} _ = x

sym : {A : Type ℓ} {x y : A} → x ≡ y → y ≡ x
sym p i = p (~ i)

cong : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f p i = f (p i)

transport : {A B : Type ℓ} → A ≡ B → A → B
transport p a = primTransp (λ i → p i) i0 a

transportRefl : {A : Type ℓ} (x : A) → transport refl x ≡ x
transportRefl {A = A} x i = primTransp (λ _ → A) i x

_∙_ : {A : Type ℓ} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
_∙_ {x = x} p q i =
  primHComp
    (λ k → λ { (i = i0) → x
             ; (i = i1) → q k })
    (p i)

infixr 30 _∙_

-- Cartesian Product for Multi-Dimensional Periodic Fluid Domains
_×_ : Type ℓ → Type ℓ' → Type (ℓ ⊔ ℓ')
A × B = Σ A (λ _ → B)

infixr 20 _×_

-- ============================================================================
-- 2. Constructive Univalence & Substitutive Usurpation (Substrate Formatting)
-- ============================================================================

isContr : Type ℓ → Type ℓ
isContr A = Σ A (λ c → (x : A) → c ≡ x)

fiber : {A : Type ℓ} {B : Type ℓ'} (f : A → B) (y : B) → Type (ℓ ⊔ ℓ')
fiber {A = A} f y = Σ A (λ x → f x ≡ y)

idIsEquiv : (A : Type ℓ) → isEquiv (λ (x : A) → x)
equiv-proof (idIsEquiv A) y =
  (y , refl) , λ z i → (snd z (~ i)) , (λ j → snd z (~ i ∨ j))

idEquiv : (A : Type ℓ) → A ≃ A
idEquiv A = (λ x → x) , idIsEquiv A

-- Univalence from Cubical Glue primitives: equivalences format identity paths
ua : {A B : Type ℓ} → A ≃ B → A ≡ B
ua {A = A} {B = B} e i =
  primGlue B
    (λ { (i = i0) → A
       ; (i = i1) → B })
    (λ { (i = i0) → e
       ; (i = i1) → idEquiv B })

-- Computation law (ua-beta): transporting along ua evaluates the equivalence
uaβ : {A B : Type ℓ} (e : A ≃ B) (x : A) → transport (ua e) x ≡ fst e x
uaβ {B = B} e x = transportRefl (fst e x)

-- Hydrodynamic-Quantum Univalent Transport ("Substitutive Usurpation")
substitutiveTransport :
  {ClassicalFlow SuperfluidPhase : Type ℓ}
  (Invariant : Type ℓ → Type ℓ')
  (duality : ClassicalFlow ≃ SuperfluidPhase)
  → Invariant ClassicalFlow → Invariant SuperfluidPhase
substitutiveTransport Invariant duality invC =
  primTransp (λ i → Invariant (ua duality i)) i0 invC

-- ============================================================================
-- 3. Periodic Fluid Domains: S^1, 2-Torus HIT, and T^2 == (S^1 x S^1)
-- ============================================================================

data S¹ : Type lzero where
  base : S¹
  loop : base ≡ base

-- 2D Doubly-Periodic Navier-Stokes Domain as a 2-Cell Higher Inductive Torus
data Torus : Type lzero where
  point  : Torus
  line1  : point ≡ point
  line2  : point ≡ point
  square : PathP (λ i → line1 i ≡ line1 i) line2 line2

torusToCircles : Torus → S¹ × S¹
torusToCircles point          = base , base
torusToCircles (line1 i)      = loop i , base
torusToCircles (line2 j)      = base , loop j
torusToCircles (square i j)   = loop i , loop j

circlesToTorus : S¹ × S¹ → Torus
circlesToTorus (base   , base)   = point
circlesToTorus (base   , loop j) = line2 j
circlesToTorus (loop i , base)   = line1 i
circlesToTorus (loop i , loop j) = square i j

circlesToTorusSection : (p : S¹ × S¹) → torusToCircles (circlesToTorus p) ≡ p
circlesToTorusSection (base   , base)   = refl
circlesToTorusSection (base   , loop j) = refl
circlesToTorusSection (loop i , base)   = refl
circlesToTorusSection (loop i , loop j) = refl

torusToCirclesRetract : (t : Torus) → circlesToTorus (torusToCircles t) ≡ t
torusToCirclesRetract point        = refl
torusToCirclesRetract (line1 i)    = refl
torusToCirclesRetract (line2 j)    = refl
torusToCirclesRetract (square i j) = refl

-- ============================================================================
-- 4. 3D Vorticity Suspension & Hopf Helicity Fiber Action on S^1
-- ============================================================================

data Susp (A : Type ℓ) : Type ℓ where
  north : Susp A
  south : Susp A
  merid : A → north ≡ south

-- The 2-Sphere S^2 as Suspension of the Madelung Phase Circle S^1
S² : Type lzero
S² = Susp S¹

-- H-space phase multiplication on S^1 (continuous vortex phase superposition)
rotLoop : (y : S¹) → y ≡ y
rotLoop base = loop
rotLoop (loop j) i =
  primHComp
    (λ k → λ { (i = i0) → loop j
             ; (i = i1) → loop (j ∧ k)
             ; (j = i0) → loop i
             ; (j = i1) → loop (i ∧ k) })
    (loop (i ∨ j))

phaseSuperpose : S¹ → S¹ → S¹
phaseSuperpose base     y = y
phaseSuperpose (loop i) y = rotLoop y i

-- Left & right unit laws for superfluid phase superposition
phaseUnitLeft : (y : S¹) → phaseSuperpose base y ≡ y
phaseUnitLeft _ = refl

phaseUnitRight : (x : S¹) → phaseSuperpose x base ≡ x
phaseUnitRight base       = refl
phaseUnitRight (loop i) _ = loop i

-- Hopf Helicity Clutching Data over S^2:
-- Each meridian m(x) : north == south carries a quantized S^1 phase twist x
hopfMeridianAction : S¹ → S¹ → S¹
hopfMeridianAction = phaseSuperpose
