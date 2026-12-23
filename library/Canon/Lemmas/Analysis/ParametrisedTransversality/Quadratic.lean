/-
Singular parameters of a quadratic equation near a solution.
-/
import Canon.Lemmas.Analysis.ParametrisedTransversality.Generic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Singular parameters of a quadratic equation

Let `T` be Fredholm, `B` bilinear and `b` linear, and let no vector be orthogonal to the ranges
of `T` and `b`.  The parameters `p` near zero for which `T x + B (x, x) + b p = 0` has a small
solution `x` at which the derivative is not onto lie in a closed set without interior.

## Main results

* `ParametrisedTransversality.surjective_coprod_of_forall_inner`: surjectivity by orthogonality.
* `ParametrisedTransversality.exists_singular_parameters_quadratic`: the closed set.
-/

open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace

namespace ParametrisedTransversality

variable {X P Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace X] [CompleteSpace P] in
/-- A Fredholm map and a second one have all of a Hilbert space as joint range when no vector is
orthogonal to both ranges. -/
theorem surjective_coprod_of_forall_inner {T : X →L[ℝ] Y} (hT : T.IsFredholm) (b : P →L[ℝ] Y)
    (hdual : ∀ w : Y, (∀ x, ⟪w, T x⟫ = 0) → (∀ p, ⟪w, b p⟫ = 0) → w = 0) :
    Surjective (T.coprod b) := by
  set S : Submodule ℝ Y := (T.coprod b).range
  have hTS : T.range ≤ S := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(x, 0), by simp⟩
  have : FiniteDimensional ℝ (Y ⧸ T.range) := hT.finite_coker
  have : IsClosed (T.range : Set Y) := hT.isClosed_range
  have hS : IsClosed (S : Set Y) := by
    rw [show (S : Set Y) = T.range.mkQ ⁻¹' (S.map T.range.mkQ : Set (Y ⧸ T.range)) by
      rw [← Submodule.comap_coe, Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.2 hTS]]
    exact (Submodule.closed_of_finiteDimensional (S.map T.range.mkQ)).preimage continuous_quot_mk
  have : CompleteSpace S := hS.completeSpace_coe
  have hbot : Sᗮ = ⊥ := (Submodule.eq_bot_iff _).2 fun w hw => hdual w
    (fun x => Submodule.inner_left_of_mem_orthogonal (hTS ⟨x, rfl⟩) hw)
    fun p => Submodule.inner_left_of_mem_orthogonal (show b p ∈ S from ⟨(0, p), by simp⟩) hw
  exact LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1 hbot)

/-- **Singular parameters of a quadratic equation near zero.** -/
theorem exists_singular_parameters_quadratic {T : X →L[ℝ] Y} (hT : T.IsFredholm)
    (B : X →L[ℝ] X →L[ℝ] Y) (b : P →L[ℝ] Y)
    (hdual : ∀ w : Y, (∀ x, ⟪w, T x⟫ = 0) → (∀ p, ⟪w, b p⟫ = 0) → w = 0) :
    ∃ ε > (0 : ℝ), ∃ C : Set P, IsClosed C ∧ interior C = ∅ ∧ ∀ x p, ‖x‖ < ε → ‖p‖ < ε →
      T x + B x x + b p = 0 → ¬ Surjective (T + B x + B.flip x) → p ∈ C := by
  set F : X × P → Y := fun z => T z.1 + B z.1 z.1 + b z.2
  have hd : ∀ z : X × P, fderiv ℝ F z = (T + B z.1 + B.flip z.1).coprod b := fun z => by
    have h1 : HasFDerivAt (fun z : X × P => B z.1 z.1)
        ((B z.1 + B.flip z.1).comp (ContinuousLinearMap.fst ℝ X P)) z := by
      refine (B.hasFDerivAt_of_bilinear hasFDerivAt_fst hasFDerivAt_fst).congr_fderiv ?_
      ext v <;> simp
    refine (((T.hasFDerivAt.comp z hasFDerivAt_fst).add h1).add
      (b.hasFDerivAt.comp z hasFDerivAt_snd)).congr_fderiv ?_ |>.fderiv
    ext v <;> simp [add_assoc]
  have hF : ContDiff ℝ ∞ F :=
    ((T.contDiff.comp contDiff_fst).add
      ((B.contDiff.comp contDiff_fst).clm_apply contDiff_fst)).add (b.contDiff.comp contDiff_snd)
  have hinl : ∀ z : X × P, (fderiv ℝ F z).comp (.inl ℝ X P) = T + B z.1 + B.flip z.1 := fun z => by
    rw [hd]
    ext v
    simp
  have h0 : (fderiv ℝ F 0).comp (.inl ℝ X P) = T := by
    rw [hinl]
    simp
  have hD : ((fderiv ℝ F 0).comp (.inl ℝ X P)).IsFredholm := by rwa [h0]
  have hsurj : Surjective (fderiv ℝ F 0) := by
    rw [hd]
    simpa using surjective_coprod_of_forall_inner hT b hdual
  obtain ⟨N, hN, hcl, hint⟩ := exists_nhds_singular_parameters isOpen_univ hF.contDiffOn
    (mem_univ (0 : X × P)) (by simp [F]) hsurj hD
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨ε, hε, _, hcl, hint, fun x p hx hp hz hns => ⟨(x, p), ⟨hεN ?_, hz, ?_⟩, rfl⟩⟩
  · simpa [Prod.norm_def] using And.intro hx hp
  · rwa [hinl]

end ParametrisedTransversality
