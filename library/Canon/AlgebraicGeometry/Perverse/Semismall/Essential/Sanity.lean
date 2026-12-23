import Canon.AlgebraicGeometry.Perverse.Semismall.Essential
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.PolynomialAlgebra

universe u

open CategoryTheory Limits TopologicalSpace Polynomial AlgebraicGeometry
open scoped TensorProduct

section Dim

variable {T : Type*} [TopologicalSpace T]

private lemma dim_eq_bot [IsEmpty T] : topologicalKrullDim T = ⊥ := by
  have : IsEmpty (IrreducibleCloseds T) := ⟨fun Z => isEmptyElim Z.isIrreducible'.nonempty.some⟩
  exact Order.krullDim_eq_bot

private lemma dim_le_zero [Subsingleton T] : topologicalKrullDim T ≤ 0 :=
  topologicalKrullDim_zero_of_discreteTopology T

private lemma dim_affineLine (K : Type u) [Field K] :
    topologicalKrullDim ↥(Spec (.of K[X])) = 1 := by
  rw [← IsPrincipalIdealRing.ringKrullDim_eq_one K[X] (Polynomial.not_isField K)]
  exact PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim K[X]

end Dim

namespace AlgebraicGeometry.Scheme.Hom

/-- The origin `Spec K ⟶ 𝔸¹_K` (a closed immersion, not surjective) is essentially semismall:
its image is a point, over which its fibre is a point. Catches a definition measuring the base
by `dim Y` instead of the dimension of the image, and one demanding surjectivity.
Catalogue: rt-def-essentially-semi-small-map. -/
theorem isEssentiallySemismall_origin (K : Type u) [Field K] :
    (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))).IsEssentiallySemismall := by
  set f := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))
  have : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective _ fun a => ⟨C a, by simp⟩
  have h1 : topologicalKrullDim ↥(pullback f f : Scheme.{u}) ≤ 0 := by
    rw [IsHomeomorph.topologicalKrullDim_eq _ (pullback.fst f f).homeomorph.isHomeomorph]
    exact dim_le_zero
  have h2 : topologicalKrullDim (Set.range f) ≤ 0 := by
    have : Subsingleton (Set.range f) := (Set.subsingleton_coe _).mpr (Set.subsingleton_range _)
    exact dim_le_zero
  have h3 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim ↥(Spec (.of K)) := by
    obtain ⟨x⟩ : Nonempty ↥(Spec (.of K)) := inferInstance
    have : Nonempty (IrreducibleCloseds ↥(Spec (.of K))) :=
      ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
    exact Order.krullDim_nonneg
  calc _ ≤ (0 : WithBot ℕ∞) + 0 := add_le_add h1 h2
    _ ≤ _ := add_le_add h3 h3

/-- The structure map `𝔸¹_K ⟶ Spec K` is essentially semismall: `dim (𝔸¹ ×_K 𝔸¹) = 2`, the
image is a point and `2 dim 𝔸¹ = 2`. Its generic fibre is the line, so it is not semismall
(`dim (𝔸¹ ×_K 𝔸¹) = 2 > 1 = dim 𝔸¹`). Catches the honest semismall inequality
`dim (X ×_Y X) ≤ dim X` in place of the corrected one.
Catalogue: rt-def-essentially-semi-small-map. -/
theorem isEssentiallySemismall_affineLine (K : Type u) [Field K] :
    (Spec.map (CommRingCat.ofHom (algebraMap K K[X]))).IsEssentiallySemismall := by
  set f := Spec.map (CommRingCat.ofHom (algebraMap K K[X]))
  have h1 : topologicalKrullDim ↥(pullback f f : Scheme.{u}) = 2 := by
    rw [IsHomeomorph.topologicalKrullDim_eq _
      (pullbackSpecIso K K[X] K[X]).hom.homeomorph.isHomeomorph]
    refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (K[X] ⊗[K] K[X])).trans ?_
    rw [← ringKrullDim_eq_of_ringEquiv (polyEquivTensor K K[X]).toRingEquiv,
      Polynomial.ringKrullDim_of_isNoetherianRing,
      IsPrincipalIdealRing.ringKrullDim_eq_one K[X] (Polynomial.not_isField K)]
    rfl
  have h2 : topologicalKrullDim (Set.range f) ≤ 0 := by
    have : Subsingleton (Set.range f) :=
      (Set.subsingleton_coe _).mpr Set.subsingleton_of_subsingleton
    exact dim_le_zero
  unfold IsEssentiallySemismall
  rw [h1, dim_affineLine]
  calc _ ≤ (2 : WithBot ℕ∞) + 0 := add_le_add le_rfl h2
    _ = 1 + 1 := rfl

/-- The empty map `∅ ⟶ Y` is essentially semismall, for every `Y` (every dimension is `⊥`).
Catches a definition demanding surjectivity, and one with a strict inequality.
Catalogue: rt-def-essentially-semi-small-map. -/
theorem isEssentiallySemismall_of_isEmpty {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty X] :
    f.IsEssentiallySemismall := by
  have : IsEmpty ↥(pullback f f : Scheme.{u}) := ⟨fun p => isEmptyElim (pullback.fst f f p)⟩
  have : IsEmpty (Set.range f) := ⟨fun ⟨_, x, _⟩ => isEmptyElim x⟩
  unfold IsEssentiallySemismall
  rw [dim_eq_bot, dim_eq_bot, dim_eq_bot (T := X)]

end AlgebraicGeometry.Scheme.Hom
