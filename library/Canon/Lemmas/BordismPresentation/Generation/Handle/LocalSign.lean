/-
The local sign of an injective map followed by a local diffeomorphism.
-/
import Canon.Lemmas.Manifold.Orientation.LocalSign
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Local signs and local diffeomorphisms of the target

An injective continuous map of an open set of `ℝⁿ` into an oriented manifold keeps its local sign
when it is followed by a local diffeomorphism which preserves orientation, and changes it when the
latter reverses orientation.

## Main results

* `Manifold.Orientation.HasLocalSign.neg`: the sign for the reversed orientation.
* `Manifold.Orientation.HasLocalSign.comp_preservesAt`: the composite.
-/

open scoped Manifold Topology ContDiff
open Module Filter Set

noncomputable section

namespace Manifold.Orientation

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {o : Orientation I M} {o' : Orientation I' M'}
  {f : EuclideanSpace ℝ (Fin n) → M} {y : EuclideanSpace ℝ (Fin n)} {s : ℤ}
  {U : Set (EuclideanSpace ℝ (Fin n))}

/-- Orientations are carried along a composite. -/
private theorem map_trans_eq' {w u v : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))}
    {A B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : _root_.Orientation.map _ A w = u) (hB : _root_.Orientation.map _ B u = v) :
    _root_.Orientation.map _ (A.trans B) w = v := by
  rw [Orientation.map_trans_apply, hA, hB]

/-- A linear automorphism carries reversed orientations to reversed orientations. -/
private theorem map_neg_eq {u v : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))}
    {B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hB : _root_.Orientation.map _ B u = v) : _root_.Orientation.map _ B (-u) = -v := by
  rw [_root_.Orientation.map_neg, hB]

/-- Reversing the orientation of the target changes the local sign. -/
theorem HasLocalSign.neg (h : o.HasLocalSign f y s) : (-o).HasLocalSign f y (-s) := by
  obtain ⟨A, hA, hop⟩ := h
  refine ⟨A, ?_, hop⟩
  rcases hA with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · refine Or.inr ⟨rfl, e.trans ?_⟩
    exact (_root_.neg_neg (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) from o.toFun (f y))).symm
  · exact Or.inl ⟨by norm_num, e⟩

/-- Following an injective continuous map by a local diffeomorphism which preserves orientation
keeps the local sign. -/
theorem HasLocalSign.comp_preservesAt (hU : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U)
    (hy : y ∈ U) {φ : M → M'} (hφ : IsLocalDiffeomorphAt I I' ∞ φ (f y))
    (hφo : o.PreservesAt o' φ (f y)) (h : o.HasLocalSign f y s) :
    o'.HasLocalSign (φ ∘ f) y s := by
  obtain ⟨A, hA, hop⟩ := h
  obtain ⟨B, hB, hBo⟩ := hφo
  let Bl : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := B
  have hBo' : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) Bl
      (o.toFun (f y)) = o'.toFun (φ (f y)) :=
    (Orientation.reindex_finCongr_self _ _).symm.trans hBo
  refine ⟨A.trans Bl, ?_, ?_⟩
  · rcases hA with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · exact Or.inl ⟨rfl, map_trans_eq' e hBo'⟩
    · exact Or.inr ⟨rfl, map_trans_eq' e (map_neg_eq hBo')⟩
  · obtain ⟨Φ, hΦy, hΦe⟩ := hφ
    set x₀ := f y with hx₀
    let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun w => extChartAt I' (φ x₀) (φ ((extChartAt I x₀).symm w))
    -- the part of the open set which goes into both charts
    set W := U ∩ f ⁻¹' ((extChartAt I x₀).source ∩
      (Φ.source ∩ Φ ⁻¹' (extChartAt I' (φ x₀)).source)) with hWdef
    have hV : IsOpen ((extChartAt I x₀).source ∩
        (Φ.source ∩ Φ ⁻¹' (extChartAt I' (φ x₀)).source)) :=
      (isOpen_extChartAt_source (I := I) x₀).inter
        (Φ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Φ.open_source
          (isOpen_extChartAt_source (I := I') (φ x₀)))
    have hW : IsOpen W := hc.isOpen_inter_preimage hU hV
    have hyW : y ∈ W := ⟨hy, mem_extChartAt_source x₀, hΦy, by
      show Φ.toFun x₀ ∈ (extChartAt I' (φ x₀)).source
      have h : φ x₀ = Φ.toFun x₀ := hΦe hΦy
      rw [← h]
      exact mem_extChartAt_source (φ x₀)⟩
    have hGc : ContinuousOn (extChartAt I x₀ ∘ f) W :=
      (continuousOn_extChartAt x₀).comp (hc.mono inter_subset_left) fun z hz => hz.2.1
    have hGi : InjOn (extChartAt I x₀ ∘ f) W := fun a ha b hb e =>
      hi ha.1 hb.1 ((extChartAt I x₀).injOn ha.2.1 hb.2.1 e)
    have hopen : IsOpen ((extChartAt I x₀ ∘ f) '' W) :=
      Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hW hGc hGi
    have hsub : (extChartAt I x₀ ∘ f) '' W ⊆ range I := by
      rintro _ ⟨w, hw, rfl⟩
      exact extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hw.2.1)
    have hnhds : (extChartAt I x₀ ∘ f) '' W ∈ 𝓝 (extChartAt I x₀ x₀) :=
      hopen.mem_nhds ⟨y, hyW, rfl⟩
    have hd₀ : MDifferentiableAt I I' φ x₀ :=
      (IsLocalDiffeomorphAt.mdifferentiableAt ⟨Φ, hΦy, hΦe⟩ (by simp))
    have hT : HasFDerivAt T (mfderiv I I' φ x₀) (extChartAt I x₀ x₀) :=
      hd₀.hasMFDerivAt.2.hasFDerivAt (mem_of_superset hnhds hsub)
    let B' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
      Bl.symm.toContinuousLinearEquiv
    have hd : HasFDerivAt (B' ∘ T) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (extChartAt I x₀ x₀) := by
      refine ((B' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).hasFDerivAt.comp
        (extChartAt I x₀ x₀) hT).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      show Bl.symm (mfderiv I I' φ x₀ v) = v
      rw [← hB v]
      exact Bl.symm_apply_apply v
    have hTc : ∀ᶠ w in 𝓝 (extChartAt I x₀ x₀), ContinuousAt (B' ∘ T) w := by
      filter_upwards [hnhds] with w hw
      refine B'.continuous.continuousAt.comp ?_
      obtain ⟨v, hv, rfl⟩ := hw
      have hv' : (extChartAt I x₀).symm (extChartAt I x₀ (f v)) = f v :=
        (extChartAt I x₀).left_inv hv.2.1
      have h1' : ContinuousAt (extChartAt I x₀).symm (extChartAt I x₀ (f v)) :=
        continuousAt_extChartAt_symm' hv.2.1
      have h2 : ContinuousAt φ (f v) :=
        (Φ.contMDiffOn_toFun.continuousOn.continuousAt (Φ.open_source.mem_nhds hv.2.2.1)).congr
          (eventually_of_mem (Φ.open_source.mem_nhds hv.2.2.1) fun z hz => (hΦe hz).symm)
      have h3 : ContinuousAt (extChartAt I' (φ x₀)) (φ (f v)) :=
        (continuousOn_extChartAt _).continuousAt ((isOpen_extChartAt_source (I := I') _).mem_nhds
          (by rw [hΦe hv.2.2.1]; exact hv.2.2.2))
      have h4 : ContinuousAt (fun z => extChartAt I' (φ x₀) (φ z))
          ((extChartAt I x₀).symm (extChartAt I x₀ (f v))) := by
        rw [hv']
        exact h3.comp h2
      exact h4.comp h1'
    let Λ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
      A.symm.toContinuousLinearEquiv
    have h6 := (isOrientationPreservingAt_of_hasFDerivAt_id hd hTc).conj Λ
    refine (IsOrientationPreservingAt.comp (g := Λ ∘ (extChartAt I x₀ ∘ f)) h6 hop).congr ?_
    filter_upwards [hW.mem_nhds hyW] with w hw
    simp only [Function.comp_apply, Λ, B', T, LinearEquiv.coe_toContinuousLinearEquiv',
      LinearEquiv.coe_toContinuousLinearEquiv_symm', LinearEquiv.symm_symm,
      LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      (extChartAt I x₀).left_inv hw.2.1]
    rfl

end Manifold.Orientation

end
