/-
The unitary parts of isomorphisms of Hilbert spaces.
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The unitary parts of isomorphisms of Hilbert spaces

By the polar decomposition an isomorphism `T` of Hilbert spaces is the composite of a positive
operator with a unitary map.  If isomorphisms intertwine two operators and their adjoints, then so
do their unitary parts.  So representations of a structure with adjoints are unitarily equivalent
as soon as they are isomorphic.

## Main results

* `ContinuousLinearEquiv.exists_unitary_intertwining`: the unitary parts and what they intertwine.
-/

open ContinuousLinearMap
open scoped InnerProductSpace

namespace ContinuousLinearEquiv

section Polar

variable {H K H' K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']

/-- The **polar decomposition** of an isomorphism of Hilbert spaces. -/
theorem exists_polar (T : H ≃L[ℂ] K) : ∃ (U : H ≃ₗᵢ[ℂ] K) (P : H →L[ℂ] H), 0 ≤ P ∧ IsUnit P ∧
    (∀ v w, ⟪P (P v), w⟫_ℂ = ⟪T v, T w⟫_ℂ) ∧ ∀ v, U (P v) = T v := by
  have key : ∀ A : H →L[ℂ] K, ∃ S : H →L[ℂ] H, 0 ≤ S ∧ ∀ v w, ⟪S v, w⟫_ℂ = ⟪A v, A w⟫_ℂ :=
    fun A => ⟨adjoint A ∘L A, (nonneg_iff_isPositive _).2 (isPositive_adjoint_comp_self A),
      fun v w => adjoint_inner_left A w (A v)⟩
  obtain ⟨S, hS0, hS⟩ : ∃ S : H →L[ℂ] H, 0 ≤ S ∧ ∀ v w, ⟪S v, w⟫_ℂ = ⟪T v, T w⟫_ℂ :=
    key (T : H →L[ℂ] K)
  have hu : IsUnit S := by
    refine isUnit_iff_bijective.2 ⟨(injective_iff_map_eq_zero S).2 fun v hv => ?_, fun w => ?_⟩
    · have h := hS v v
      rw [hv, inner_zero_left, eq_comm, inner_self_eq_zero] at h
      exact T.map_eq_zero_iff.1 h
    · refine ⟨T.symm (adjoint (T.symm : K →L[ℂ] H) w), ext_inner_right ℂ fun u => ?_⟩
      rw [hS, T.apply_symm_apply, adjoint_inner_left]
      exact congrArg _ (T.symm_apply_apply u)
  obtain ⟨P, hP0, hP⟩ : ∃ P : H →L[ℂ] H, 0 ≤ P ∧ P * P = S :=
    ⟨CFC.sqrt S, CFC.sqrt_nonneg S, CFC.sqrt_mul_sqrt_self S⟩
  have hPS : ∀ v, P (P v) = S v := fun v => congrArg (fun A : H →L[ℂ] H => A v) hP
  have hPu : IsUnit P := (isUnit_pow_iff two_ne_zero).1 (by rwa [sq, hP])
  have hPs : ∀ v w, ⟪P v, w⟫_ℂ = ⟪v, P w⟫_ℂ := ((nonneg_iff_isPositive P).1 hP0).isSymmetric
  have hn : ∀ w, ‖T w‖ = ‖P w‖ := fun w => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ← hPs, hPS, hS]
  let e : H ≃L[ℂ] H := unitsEquiv ℂ H hPu.unit
  refine ⟨⟨e.toLinearEquiv.symm.trans T.toLinearEquiv, fun v => ?_⟩, P, hP0, hPu,
    fun v w => by rw [hPS, hS], fun v => congrArg T (e.symm_apply_apply v)⟩
  obtain ⟨w, rfl⟩ := e.surjective v
  exact (congrArg (fun u => ‖T u‖) (e.symm_apply_apply w)).trans (hn w)

/-- The unitary parts of two isomorphisms intertwine the operators that the isomorphisms intertwine
together with their adjoints. -/
theorem apply_eq_of_polar {T : H ≃L[ℂ] K} {T' : H' ≃L[ℂ] K'} {U : H ≃ₗᵢ[ℂ] K} {U' : H' ≃ₗᵢ[ℂ] K'}
    {P : H →L[ℂ] H} {P' : H' →L[ℂ] H'} (hP : 0 ≤ P) (hu : IsUnit P)
    (hPP : ∀ v w, ⟪P (P v), w⟫_ℂ = ⟪T v, T w⟫_ℂ) (hU : ∀ v, U (P v) = T v) (hP' : 0 ≤ P')
    (hPP' : ∀ v w, ⟪P' (P' v), w⟫_ℂ = ⟪T' v, T' w⟫_ℂ) (hU' : ∀ v, U' (P' v) = T' v)
    {a : H →L[ℂ] H'} {b : K →L[ℂ] K'} (hab : ∀ v, T' (a v) = b (T v))
    (hab' : ∀ v, T (adjoint a v) = adjoint b (T' v)) (v : H) : U' (a v) = b (U v) := by
  have h1 : ∀ v, P' (P' (a v)) = a (P (P v)) := fun v => ext_inner_right ℂ fun w => by
    rw [hPP', hab, ← adjoint_inner_right, ← hab', ← hPP, adjoint_inner_right]
  -- `X` turns the positive operator `P` into the negative of `P'`, so it is zero
  let X : H →L[ℂ] H' := a ∘L P - P' ∘L a
  have hX : ∀ v, P' (X v) = -X (P v) := fun v => by
    change P' (a (P v) - P' (a v)) = -(a (P (P v)) - P' (a (P v)))
    rw [_root_.map_sub, h1, neg_sub]
  have hp : 0 ≤ adjoint X ∘L X := (nonneg_iff_isPositive _).2 (isPositive_adjoint_comp_self X)
  have hq : adjoint X ∘L P' ∘L X = -((adjoint X ∘L X) * P) := ContinuousLinearMap.ext fun v => by
    change adjoint X (P' (X v)) = -(adjoint X (X (P v)))
    rw [hX, _root_.map_neg]
  have hq0 : 0 ≤ -((adjoint X ∘L X) * P) :=
    hq ▸ (nonneg_iff_isPositive _).2 (((nonneg_iff_isPositive P').1 hP').adjoint_conj X)
  have hs : IsSelfAdjoint ((adjoint X ∘L X) * P) := neg_neg ((adjoint X ∘L X) * P) ▸
    hq0.isSelfAdjoint.neg
  have h0 : adjoint X ∘L X = 0 := hu.mul_left_eq_zero.1 (le_antisymm (neg_nonneg.1 hq0)
    (((hp.isSelfAdjoint.commute_iff hP.isSelfAdjoint).2 hs).mul_nonneg hp hP))
  have hX0 : ∀ v, a (P v) = P' (a v) := fun v => by
    have h2 : ⟪X v, X v⟫_ℂ = 0 := by
      rw [← adjoint_inner_left]
      exact (congrArg (fun A : H →L[ℂ] H => ⟪A v, v⟫_ℂ) h0).trans (inner_zero_left v)
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h2)
  obtain ⟨w, rfl⟩ := (isUnit_iff_bijective.1 hu).2 v
  rw [hX0, hU', hab, hU]

end Polar

/-- **Unitary parts.** For every family of isomorphisms of Hilbert spaces there are unitary maps
which intertwine all operators that the isomorphisms intertwine together with their adjoints. -/
theorem exists_unitary_intertwining {ι : Type*} {H K : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)] [∀ i, NormedAddCommGroup (K i)]
    [∀ i, InnerProductSpace ℂ (K i)] [∀ i, CompleteSpace (K i)] (T : ∀ i, H i ≃L[ℂ] K i) :
    ∃ U : ∀ i, H i ≃ₗᵢ[ℂ] K i, ∀ (i j : ι) (a : H i →L[ℂ] H j) (b : K i →L[ℂ] K j),
      (∀ v, T j (a v) = b (T i v)) → (∀ v, T i (adjoint a v) = adjoint b (T j v)) →
        ∀ v, U j (a v) = b (U i v) := by
  choose U P hP hu hPP hU using fun i => (T i).exists_polar
  exact ⟨U, fun i j a b => apply_eq_of_polar (hP i) (hu i) (hPP i) (hU i) (hP j) (hPP j) (hU j)⟩

end ContinuousLinearEquiv
