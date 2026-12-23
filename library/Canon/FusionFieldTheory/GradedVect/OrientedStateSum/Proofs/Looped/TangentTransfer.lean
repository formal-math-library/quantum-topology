/-
Left inverses, along the tangent planes of a surface, of families of linear maps.
-/
import Canon.Lemmas.FusionFieldTheory.Closed.EmbeddedFrames
import Canon.Lemmas.Topology.PrincipalBundle
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Transfers along tangent planes

Let the tangent spaces of an oriented manifold be embedded by `D` in an inner product space `A`,
and let a continuous family of linear maps `Λ` out of `A` be injective on their images. A
continuous family of linear maps back to `A` undoes `Λ` on these images: with the orthogonal
projection `P` it is the inverse of `P Λ† Λ P + (1 - P)` after `P Λ†`.

## Main results

* `FusionFieldTheory.exists_transfer`: the family.
-/

open Module Set Topology Bundle
open scoped Manifold ContDiff InnerProduct

noncomputable section

namespace FusionFieldTheory

variable {n : ℕ} [NeZero n] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {T : Type} [TopologicalSpace T]

/-- The orthogonal projections on the embedded tangent spaces depend continuously on the point. -/
theorem continuous_starProjection_range (o : Manifold.Orientation I M)
    {D : ∀ x : M, TangentSpace I x →ₗ[ℝ] A} (hD : ∀ x, Function.Injective (D x))
    (hDc : Continuous fun ξ : TangentBundle I M => D ξ.1 ξ.2) :
    Continuous fun x => (LinearMap.range (D x)).starProjection := by
  have hP := EmbeddedFrames.isPrincipalBundle_proj (o := o) hD hDc
  rw [hP.isOpenQuotientMap.isQuotientMap.continuous_iff]
  have h : ∀ z : EmbeddedFrames o D, (LinearMap.range (D z.proj)).starProjection =
      ∑ i, (innerSL ℝ (z.vec i)).smulRight (z.vec i) := by
    intro z
    obtain ⟨⟨x, v⟩, hv, b, -, hb⟩ := z
    change (LinearMap.range (D x)).starProjection = ∑ i, (innerSL ℝ (v i)).smulRight (v i)
    have happ : ∀ a, (∑ i, (innerSL ℝ (v i)).smulRight (v i)) a = ∑ i, inner ℝ (v i) a • v i :=
      fun a => by simp
    refine ContinuousLinearMap.ext fun a =>
      Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
    · rw [happ]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨b i, hb i⟩
    · rintro _ ⟨u, rfl⟩
      have hu : D x u = ∑ i, b.repr u i • v i := by
        conv_lhs => rw [← b.sum_repr u, map_sum]
        exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (congrArg _ (hb i))
      rw [hu, happ, inner_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [inner_smul_right, inner_sub_left, hv.inner_left_fintype, real_inner_comm]
      simp
  refine Continuous.congr ?_ fun z => (h z).symm
  refine continuous_finsetSum _ fun i _ => ?_
  have hi := (continuous_apply i).comp (EmbeddedFrames.continuous_vec (o := o) (L := D))
  exact (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := A) (F := A)).continuous.comp
    (((innerSL ℝ).continuous.comp hi).prodMk hi)

/-- **A continuous family of linear maps undoes `Λ` on the embedded tangent spaces.** -/
theorem exists_transfer (o : Manifold.Orientation I M)
    {D : ∀ x : M, TangentSpace I x →ₗ[ℝ] A} (hD : ∀ x, Function.Injective (D x))
    (hDc : Continuous fun ξ : TangentBundle I M => D ξ.1 ξ.2)
    {Λ : T → A →L[ℝ] V} (hΛ : Continuous Λ) (hinj : ∀ s x u, Λ s (D x u) = 0 → D x u = 0) :
    ∃ R : T × M → V →L[ℝ] A, Continuous R ∧ ∀ s x u, R (s, x) (Λ s (D x u)) = D x u := by
  let P : M → A →L[ℝ] A := fun x => (LinearMap.range (D x)).starProjection
  have hPc : Continuous P := continuous_starProjection_range o hD hDc
  let N : T × M → A →L[ℝ] A := fun z =>
    (P z.2).comp ((ContinuousLinearMap.adjoint (Λ z.1)).comp ((Λ z.1).comp (P z.2))) + (1 - P z.2)
  have hNi : ∀ z, Function.Injective (N z) := by
    intro z
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have hsym : ∀ v w, inner ℝ (P z.2 v) w = inner ℝ v (P z.2 w) := fun v w =>
      Submodule.inner_starProjection_left_eq_right _ v w
    have h1 : inner ℝ (N z a) a = ‖Λ z.1 (P z.2 a)‖ ^ 2 + ‖a - P z.2 a‖ ^ 2 := by
      have h2 : inner ℝ (a - P z.2 a) (P z.2 a) = (0 : ℝ) :=
        Submodule.starProjection_inner_eq_zero a _ (Submodule.starProjection_apply_mem _ a)
      simp only [N, add_apply, ContinuousLinearMap.comp_apply,
        sub_apply, one_apply_eq_self, inner_add_left, hsym,
        ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
      refine congrArg _ ?_
      rw [← real_inner_self_eq_norm_sq, inner_sub_right (a - P z.2 a), h2, sub_zero]
    rw [ha, inner_zero_left] at h1
    obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h1.symm
    have hPa : a = P z.2 a := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 h4))
    obtain ⟨u, hu⟩ := Submodule.starProjection_apply_mem (LinearMap.range (D z.2)) a
    have h5 : Λ z.1 (P z.2 a) = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 h3)
    rw [show P z.2 a = D z.2 u from hu.symm] at h5 hPa
    rw [hPa]
    exact hinj _ _ _ h5
  have hN : ∀ z, IsUnit (N z) := fun z =>
    ⟨ContinuousLinearEquiv.toUnit (LinearEquiv.ofInjectiveEndo (N z).toLinearMap
      (hNi z)).toContinuousLinearEquiv, ContinuousLinearMap.ext fun a => rfl⟩
  have hNc : Continuous N := by
    have hP2 : Continuous fun z : T × M => P z.2 := hPc.comp continuous_snd
    have hΛ1 : Continuous fun z : T × M => Λ z.1 := hΛ.comp continuous_fst
    exact (hP2.clm_comp ((ContinuousLinearMap.adjoint.continuous.comp hΛ1).clm_comp
      (hΛ1.clm_comp hP2))).add (continuous_const.sub hP2)
  refine ⟨fun z => (Ring.inverse (N z)).comp
    ((P z.2).comp (ContinuousLinearMap.adjoint (Λ z.1))), ?_, fun s x u => ?_⟩
  · refine Continuous.clm_comp (continuous_iff_continuousAt.2 fun z => ?_)
      ((hPc.comp continuous_snd).clm_comp
        (ContinuousLinearMap.adjoint.continuous.comp (hΛ.comp continuous_fst)))
    have h := NormedRing.inverse_continuousAt (hN z).unit
    rw [(hN z).unit_spec] at h
    exact h.comp hNc.continuousAt
  · have hu : P x (D x u) = D x u :=
      Submodule.starProjection_eq_self_iff.2 (LinearMap.mem_range_self _ u)
    have h : N (s, x) (D x u) =
        P x (ContinuousLinearMap.adjoint (Λ s) (Λ s (D x u))) := by
      simp [N, hu]
    change Ring.inverse (N (s, x)) (P x (ContinuousLinearMap.adjoint (Λ s) (Λ s (D x u)))) = _
    rw [← h, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      Ring.inverse_mul_cancel _ (hN _), one_apply_eq_self]

end FusionFieldTheory
