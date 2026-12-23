import Canon.AlgebraicGeometry.Perverse.Weight
import Canon.AlgebraicGeometry.Perverse.WeilGroup
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Localization.Away.Basic

universe v₁ u₁ u v

open CategoryTheory Limits AlgebraicGeometry

namespace FrobeniusCohomology

variable {k : Type u} [Field k] [Fintype k] {E : Type v} [Field E] [CharZero E] [IsAlgClosed E]

/-- Deligne's shorthand `H^i(X, F)` for a morphism `f : X → Y` and `F ∈ D(Y)`: the cohomology
`H^i(X, f^*F)` of the inverse image, for `X` over the finite field `L`.
See more: Deligne, *La conjecture de Weil. II*, (0.2), p. 144.
Catalogue: rt-not-shorthand-h-h. -/
noncomputable def pullbackCohomology (H : FrobeniusCohomology.{v₁, u₁} k E) (L : Type u) [Field L]
    [Fintype L] [Algebra k L] {X Y : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of L)) (f : X ⟶ Y)
    (F : H.formalism.Fiber Y) (i : ℤ) : FrobeniusModule k E :=
  H.cohomology L s ((H.formalism.inverseImage f).obj F) i

end FrobeniusCohomology

namespace Representation

variable {K : Type*} [Field K] [Fintype K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] {E : Type*} [Field E] [CharZero E] {V : Type*} [AddCommGroup V]
  [Module E V]

/-- A representation `ρ` of `Gal(F̄_q/F_q)` (a sheaf on `Spec F_q`) is pointwise pure of weight
`w`: it is finite-dimensional, and every eigenvalue of the geometric Frobenius `F` is a Weil
number of weight `w` relative to `q` (all its complex conjugates have absolute value `q^{w/2}`).
See more: Deligne, *La conjecture de Weil. II*, Variante (1.2.3), p. 154.
Catalogue: rt-def-pure-mixed-galois-representation. -/
def IsPointwisePure [IsAlgClosed Ω] [IsAlgClosed E] (ρ : Representation E Gal(Ω/K) V) (w : ℤ) :
    Prop :=
  FiniteDimensional E V ∧ ∀ α : E,
    Module.End.HasEigenvalue (ρ (FiniteField.geomFrobenius K Ω)) α →
      IsWeilNumber (Fintype.card K) w α

/-- A representation `ρ` of `Gal(F̄_q/F_q)` is mixed: it is finite-dimensional with a finite flag
`0 = W₀ ⊆ ⋯ ⊆ Wₙ = V` of subrepresentations whose graded pieces `W_{i+1}/W_i` are pointwise pure
(of weight `w i`). The purity condition on the graded pieces is stated here without passing to
the quotient: `F v - α v ∈ W_i` for some `v ∈ W_{i+1} \ W_i`.
See more: Deligne, *La conjecture de Weil. II*, Variante (1.2.3), p. 154.
Catalogue: rt-def-pure-mixed-galois-representation. -/
def IsMixed [IsAlgClosed Ω] [IsAlgClosed E] (ρ : Representation E Gal(Ω/K) V) : Prop :=
  FiniteDimensional E V ∧ ∃ (n : ℕ) (W : Fin (n + 1) → Submodule E V) (w : Fin n → ℤ),
    Monotone W ∧ W 0 = ⊥ ∧ W (Fin.last n) = ⊤ ∧ (∀ i g, ∀ v ∈ W i, ρ g v ∈ W i) ∧
    ∀ (i : Fin n) (α : E) (v : V), v ∈ W i.succ → v ∉ W i.castSucc →
      ρ (FiniteField.geomFrobenius K Ω) v - α • v ∈ W i.castSucc →
        IsWeilNumber (Fintype.card K) (w i) α

end Representation

namespace CategoryTheory.PullbackTensorFormalism

variable (D : PullbackTensorFormalism.{v₁, u₁} Scheme.{u})

/-- `F ∈ D(X)`, for `sX : X → Spec k` with `k` algebraically closed, potentially has the property
`P` of sheaves on schemes over finite fields: `(X, F)` is the base change along some
`x : Spec k → S` of a pair `(S₀, F₀)`, where `g : S₀ → S` is of finite type and `S` is of finite
type over `ℤ`, and the restriction of `F₀` to every fibre `S₀ ×_S Spec κ(s)` over a closed
point `s` of `S` has `P`.
See more: Deligne, *La conjecture de Weil. II*, (3.4.10), p. 210.
Catalogue: rt-def-potentially-having-property-p. -/
def IsPotentially (P : ∀ {Y : Scheme.{u}} {L : CommRingCat.{u}}, (Y ⟶ Spec L) → D.Fiber Y → Prop)
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    (F : D.Fiber X) : Prop :=
  ∃ (S S₀ : Scheme.{u}) (g : S₀ ⟶ S) (x : Spec (.of k) ⟶ S) (F₀ : D.Fiber S₀)
    (e : X ≅ pullback g x),
    LocallyOfFiniteType (terminal.from S) ∧ QuasiCompact (terminal.from S) ∧
    LocallyOfFiniteType g ∧ QuasiCompact g ∧ e.hom ≫ pullback.snd g x = sX ∧
    Nonempty ((D.inverseImage (e.hom ≫ pullback.fst g x)).obj F₀ ≅ F) ∧
    ∀ s : S, IsClosed ({s} : Set S) → P (pullback.snd g (S.fromSpecResidueField s))
      ((D.inverseImage (pullback.fst g (S.fromSpecResidueField s))).obj F₀)

end CategoryTheory.PullbackTensorFormalism

/-- `φ : A → R` is a henselization of `A`. `R` is a henselian local ring, `φ` is local, and every
local homomorphism from `A` to a henselian local ring factors uniquely through `φ` by a local
homomorphism. It is used in §6.2.8 for the henselian trait `S` of a potentially pure complex.
See more: Deligne, *La conjecture de Weil. II*, (0.4), p. 144.
Catalogue: rt-def-henselization-strict-henselization. -/
def RingHom.IsHenselization {A R : Type u} [CommRing A] [CommRing R] (φ : A →+* R) : Prop :=
  HenselianLocalRing R ∧ IsLocalHom φ ∧ ∀ (B : Type u) [CommRing B] [HenselianLocalRing B]
    (ψ : A →+* B), IsLocalHom ψ → ∃! χ : R →+* B, IsLocalHom χ ∧ χ.comp φ = ψ

namespace CategoryTheory.PullbackTensorFormalism

variable (D : PullbackTensorFormalism.{v₁, u₁} Scheme.{u})

/-- `K ∈ D(X)` for `f : X → S` is potentially pure: `(X/S, K)` comes from an arithmetic
situation. (a) `η : Spec k ⟶ B` is a geometric point of a scheme `B` of finite type over
`ℤ[1/p]`. (b) `S ≅ Spec R`, with `R` the henselization of the local ring of `S₀ ×_B Spec k` at
the point given by a section `σ` of a smooth curve `π : S₀ → B`. (c) `f` is the base change of a
proper `f₀ : X₀ → S₀`. (d) `K` is the inverse image of a pure `K₀ ∈ D(X₀)`.
See more: Deligne, *La conjecture de Weil. II*, §6.2.8, p. 248.
Catalogue: rt-def-potentially-pure-complex. -/
def IsPotentiallyPure (IsPure : ∀ {Y : Scheme.{u}}, D.Fiber Y → Prop) (p : ℕ) (k : Type u)
    [Field k] [IsAlgClosed k] {X S : Scheme.{u}} (f : X ⟶ S) (K : D.Fiber X) : Prop :=
  ∃ (B S₀ X₀ : Scheme.{u}) (b : B ⟶ Spec (.of (ULift.{u} (Localization.Away (p : ℤ)))))
    (η : Spec (.of k) ⟶ B) (π : S₀ ⟶ B) (σ : B ⟶ S₀) (hσ : σ ≫ π = 𝟙 B) (f₀ : X₀ ⟶ S₀)
    (K₀ : D.Fiber X₀) (R : CommRingCat.{u})
    (φ : (pullback π η).presheaf.stalk ((pullback.lift (η ≫ σ) (𝟙 _)
      (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])).base
        (IsLocalRing.closedPoint k)) ⟶ R) (eS : S ≅ Spec R)
    (eX : X ≅ pullback f₀ (eS.hom ≫ Spec.map φ ≫ Scheme.fromSpecStalk _ _ ≫ pullback.fst π η)),
    IsIntegral B ∧ LocallyOfFiniteType b ∧ QuasiCompact b ∧
    IsGenericPoint (η.base (IsLocalRing.closedPoint k)) Set.univ ∧
    SmoothOfRelativeDimension 1 π ∧ φ.hom.IsHenselization ∧ IsProper f₀ ∧
    eX.hom ≫ pullback.snd _ _ = f ∧
    Nonempty ((D.inverseImage (eX.hom ≫ pullback.fst _ _)).obj K₀ ≅ K) ∧ IsPure K₀

end CategoryTheory.PullbackTensorFormalism

namespace IsDiscreteValuationRing

variable (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] (H : Type*) [Group H]
  [Fintype H] [DecidableEq H] [MulSemiringAction H A]

/-- The Artin character `a_H : H → ℤ` of the Galois group `H` of a finite Galois cover of
henselian traits `Spec A → Spec A^H` with trivial residue extension `κ(A^H) = κ(A)`: `hres` says
that every `a : A` is congruent mod `𝔪_A` to an `H`-invariant `b` (Laumon's situation, residue
field algebraically closed). It implies that `H` acts trivially on `κ(A)`, but is stronger when
`κ(A)` is imperfect: for the Artin–Schreier cover `x^p - x = s t^{-p}` of `F_p(s)((t))`, `H` acts
trivially on `κ(A)` and `f = p`. With `i(h) = min_a v(h a - a)` (`= v(h π - π)` for a uniformizer
`π`, `v` normalised by `v(π) = 1`), `a_H(h) = -i(h)` for `h ≠ 1` and `a_H(1) = -Σ_{h ≠ 1} a_H(h)`.
Without `hres` this is not the Artin character: for residue degree `f > 1` Serre's `a_H` is `f`
times this (Local Fields VI §2), e.g. for `ℤ₂[ζ₁₂]` over `ℤ₂`.
See more: Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
de Weil*, §2.6.1, unnumbered, p. 170.
Catalogue: rt-def-artin-character. -/
noncomputable def artinCharacter [FaithfulSMul H A]
    (_hres : ∀ a : A, ∃ b : A, (∀ h : H, h • b = b) ∧ a - b ∈ IsLocalRing.maximalIdeal A)
    (h : H) : ℤ :=
  if h = 1 then ∑ h' ∈ Finset.univ.erase (1 : H), ((⨅ a : A, addVal A (h' • a - a)).toNat : ℤ)
  else -((⨅ a : A, addVal A (h • a - a)).toNat : ℤ)

end IsDiscreteValuationRing
