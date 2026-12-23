/-
Orientation of plane charts of a surface.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.ProdLine
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Lemmas.Surface.PreservesOrientation
import Canon.Lemmas.Topology.LocalDegreeNormed

/-!
# Orientation in the twist construction

* `BordismPresentation.Twist.preservesAt_of_preservesOrientationAt`: a local diffeomorphism of the
  plane onto a surface which has local degree one preserves orientation in the differential sense.
* `BordismPresentation.Twist.preservesOrientationAt_comp_isotopy`: an isotopy supported in the
  image of a chart does not change its local degree.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Module

noncomputable section

namespace BordismPresentation.Twist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-- A local diffeomorphism of the plane onto a surface with local degree one preserves
orientation in the sense of its differential. -/
theorem preservesAt_of_preservesOrientationAt {Φ : ℂ → S} {z : ℂ}
    (hΦ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ Φ z) (h : Surface.PreservesOrientationAt o Φ z) :
    PlanarDomain.planeOrientation.PreservesAt o Φ z := by
  obtain ⟨A, hA, hd⟩ := h
  set g : ℂ → E := fun w => extChartAt I (Φ z) (Φ w) with hg
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) I Φ z := hΦ.contMDiffAt.mdifferentiableAt (by simp)
  let M : ℂ ≃L[ℝ] E := hΦ.mfderivToContinuousLinearEquiv (by simp)
  have hM : ∀ v : ℂ, M v = mfderiv 𝓘(ℝ, ℂ) I Φ z v := fun v => by
    rw [← hΦ.mfderivToContinuousLinearEquiv_coe (by simp)]
    rfl
  have hfd : HasFDerivAt g (M : ℂ →L[ℝ] E) z := by
    have h1 := hmd.hasMFDerivAt
    have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, ℂ) I z Φ)
        (mfderiv 𝓘(ℝ, ℂ) I Φ z) (range 𝓘(ℝ, ℂ)) (extChartAt 𝓘(ℝ, ℂ) z z) := h1.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, modelWithCornersSelf_coe, range_id, Function.comp_id, id_eq] at h2
    exact (hasFDerivWithinAt_univ.1 h2).congr_fderiv (ContinuousLinearMap.ext fun v => (hM v).symm)
  let A' : ℂ ≃ₗ[ℝ] E := A
  let D : ℂ ≃ₗ[ℝ] ℂ := M.toLinearEquiv.trans A'.symm
  have hkd : HasFDerivAt (fun w => A.symm (g w))
      ((A'.symm.toContinuousLinearEquiv : E →L[ℝ] ℂ).comp (M : ℂ →L[ℝ] E)) z :=
    (A'.symm.toContinuousLinearEquiv : E →L[ℝ] ℂ).hasFDerivAt.comp z hfd
  have hdet : 0 < LinearMap.det (D : ℂ →ₗ[ℝ] ℂ) := by
    refine (lt_or_gt_of_ne (LinearEquiv.isUnit_det' D).ne_zero).resolve_left fun hneg => ?_
    exact not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg hkd hneg hd
  have hω : _root_.Orientation.map (Fin 2) D Complex.orientation = Complex.orientation :=
    (_root_.Orientation.map_eq_iff_det_pos _ D
      (by rw [Fintype.card_fin, Complex.finrank_real_complex])).2 hdet
  refine ⟨D.trans A, fun v => ?_, ?_⟩
  · show A' (A'.symm (M v)) = _
    exact (A'.apply_symm_apply _).trans (hM v)
  · have h2 := Manifold.Orientation.PreservesAt.reindex_map_trans
      (LinearEquiv.refl ℝ ℂ) (D.trans A) Complex.finrank_real_complex.symm A.finrank_eq
      (Complex.finrank_real_complex.symm.trans A.finrank_eq) Complex.orientation
    rw [_root_.Orientation.map_refl] at h2
    refine h2.symm.trans ?_
    rw [← hA]
    show _root_.Orientation.reindex ℝ E _ (_root_.Orientation.map (Fin 2) (D.trans A')
      Complex.orientation) = _root_.Orientation.reindex ℝ E _
        (_root_.Orientation.map (Fin 2) A' Complex.orientation)
    have h3 : _root_.Orientation.map (Fin 2) (D.trans A') Complex.orientation =
        _root_.Orientation.map (Fin 2) A'
          (_root_.Orientation.map (Fin 2) D Complex.orientation) := by
      induction Complex.orientation using Module.Ray.ind with | h v hv => rfl
    rw [h3, hω]
    rfl

/-- The last stage of a family of injective maps of a plane open set which starts at the identity
has local degree one. -/
theorem isOrientationPreservingAt_of_family {W : Set ℂ} (hW : IsOpen W) {τ : ℝ → ℂ → ℂ}
    (hτc : ContinuousOn (fun p : ℝ × ℂ => τ p.1 p.2) (univ ×ˢ W)) (hτi : ∀ t, InjOn (τ t) W)
    (hτ0 : ∀ w ∈ W, τ 0 w = w) {z : ℂ} (hz : z ∈ W) : IsOrientationPreservingAt (τ 1) z := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hW z hz
  have h1 : ContinuousOn (τ 1) W :=
    hτc.comp (continuousOn_const.prodMk continuousOn_id) fun u hu => ⟨trivial, hu⟩
  refine isOrientationPreservingAt_of_homotopy (h1.continuousAt (hW.mem_nhds hz)) hδ
    (fun t u => τ (1 - t) u - τ (1 - t) z) ?_ (fun u hu => ?_) (fun u hu => ?_)
    fun t _ u hu h0 => hu.2 (hτi _ (hball hu.1) hz (sub_eq_zero.1 h0))
  · have ha : Continuous fun p : ℝ × ℂ => (1 - p.1, p.2) := by fun_prop
    have hb : Continuous fun p : ℝ × ℂ => (1 - p.1, z) := by fun_prop
    exact (hτc.comp ha.continuousOn fun p hp => ⟨trivial, hball hp.2.1⟩).sub
      (hτc.comp hb.continuousOn fun p _ => ⟨trivial, hz⟩)
  · simp
  · simp [hτ0 u (hball hu.1), hτ0 z hz]

omit [FiniteDimensional ℝ E] in
/-- An isotopy supported in the image of a chart does not change its local degree. -/
theorem preservesOrientationAt_comp_isotopy [T2Space S] {ψ : ℂ → S} {W : Set ℂ} (hW : IsOpen W)
    (e : OpenPartialHomeomorph ℂ S) (hes : e.source = W) (hee : ∀ z, e z = ψ z)
    (hψ : ∀ z ∈ W, Surface.PreservesOrientationAt o ψ z) {T : unitInterval → S ≃ₜ S}
    (hT : Continuous fun p : unitInterval × S => T p.1 p.2) (hT0 : T 0 = 1)
    (hTf : ∀ t, ∀ x, x ∉ e.target → T t x = x) {z : ℂ} (hz : z ∈ W) :
    Surface.PreservesOrientationAt o (T 1 ∘ ψ) z := by
  have hmem : ∀ t, ∀ x ∈ e.target, T t x ∈ e.target := fun t x hx => by
    by_contra h
    have h2 : T t (T t x) = T t x := hTf t _ h
    exact h (((T t).injective h2).symm ▸ hx)
  set τ : ℝ → ℂ → ℂ := fun t w => e.symm (T (projIcc 0 1 zero_le_one t) (e w)) with hτ
  have hτW : ∀ t, ∀ w ∈ W, τ t w ∈ W := fun t w hw =>
    hes ▸ e.map_target (hmem _ _ (e.map_source (hes.symm ▸ hw)))
  have hτc : ContinuousOn (fun p : ℝ × ℂ => τ p.1 p.2) (univ ×ˢ W) := by
    refine e.continuousOn_symm.comp (hT.comp_continuousOn
      (((continuous_projIcc (h := zero_le_one (α := ℝ))).comp continuous_fst).continuousOn.prodMk
        (e.continuousOn.comp continuousOn_snd fun p hp => hes.symm ▸ hp.2))) fun p hp => ?_
    exact hmem _ _ (e.map_source (hes.symm ▸ hp.2))
  have hτi : ∀ t, InjOn (τ t) W := fun t u hu v hv h =>
    e.injOn (hes.symm ▸ hu) (hes.symm ▸ hv) ((T _).injective
      (e.symm.injOn (hmem _ _ (e.map_source (hes.symm ▸ hu)))
        (hmem _ _ (e.map_source (hes.symm ▸ hv))) h))
  have hτ0 : ∀ w ∈ W, τ 0 w = w := fun w hw => by
    simp only [hτ, projIcc_left]
    rw [show T (⟨0, left_mem_Icc.2 zero_le_one⟩ : unitInterval) = 1 from hT0]
    exact e.left_inv (hes.symm ▸ hw)
  have hpres : IsOrientationPreservingAt (τ 1) z :=
    isOrientationPreservingAt_of_family hW hτc hτi hτ0 hz
  refine ((hψ _ (hτW 1 z hz)).comp_right hpres).congr ?_
  filter_upwards [hW.mem_nhds hz] with w hw
  show ψ (τ 1 w) = T 1 (ψ w)
  simp only [hτ, projIcc_right]
  rw [← hee, ← hee w]
  exact e.right_inv (hmem _ _ (e.map_source (hes.symm ▸ hw)))

end BordismPresentation.Twist
