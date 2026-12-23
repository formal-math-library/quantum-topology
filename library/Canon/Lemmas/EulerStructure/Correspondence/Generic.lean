/-
Replacing a regular vector field by a generic constant field inside a chart.
-/
import Canon.Lemmas.EulerStructure.Correspondence.Index
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Generic constants

Inside a chart a regular vector field is deformed, by a cutoff function, to a constant vector.
For almost every constant vector the deformed field is regular again.  So finitely many fields
can be made equal near a point of the interior, without leaving the regular fields.

## Main definitions

* `VectorFieldTrace.replace`: the deformed field.

## Main results

* `VectorFieldTrace.exists_isRegular_replace`: a constant vector for finitely many fields.
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold Topology ContDiff

noncomputable section

namespace VectorFieldTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Generic constants.**  Let the zeros of `F` at which the function `l ≥ 0` vanishes be
nondegenerate.  Then for almost every vector `s` all zeros of `(1 - l) F + l s` are
nondegenerate. -/
theorem ae_det_fderiv_ne_zero [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {F : E → E} {l : E → ℝ}
    (hF : ContDiffOn ℝ 1 F U) (hl : ContDiffOn ℝ 1 l U) (h0 : ∀ y ∈ U, 0 ≤ l y)
    (hreg : ∀ y ∈ U, l y = 0 → F y = 0 → (fderiv ℝ F y).det ≠ 0) :
    ∀ᵐ s ∂μ, ∀ y ∈ U, (1 - l y) • F y + l y • s = 0 →
      (fderiv ℝ (fun z => (1 - l z) • F z + l z • s) y).det ≠ 0 := by
  have hFd : ∀ y ∈ U, HasFDerivAt F (fderiv ℝ F y) y := fun y hy =>
    ((hF.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
  have hld : ∀ y ∈ U, HasFDerivAt l (fderiv ℝ l y) y := fun y hy =>
    ((hl.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
  let Φ : E → E := fun z => -((1 - l z) * (l z)⁻¹) • F z
  let C : Set E := {y | y ∈ U ∧ 0 < l y ∧ (fderiv ℝ Φ y).det = 0}
  have hΦ : ∀ y ∈ U, 0 < l y → HasFDerivAt Φ (fderiv ℝ Φ y) y := fun y hy hly => by
    have h1 := (hld y hy).differentiableAt
    have h2 := (hFd y hy).differentiableAt
    have h3 := hly.ne'
    exact DifferentiableAt.hasFDerivAt (by fun_prop (disch := assumption))
  have hC : μ (Φ '' C) = 0 := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (fun y hy => (hΦ y hy.1 hy.2.1).hasFDerivWithinAt) fun y hy => hy.2.2
  filter_upwards [compl_mem_ae_iff.2 hC] with s hs y hy hsy
  rcases (h0 y hy).eq_or_lt with hly | hly
  · -- the function has a minimum at the point
    have hFy : F y = 0 := by simpa [← hly] using hsy
    have hmin : IsLocalMin l y := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact hly ▸ h0 z hz
    have hdl := hmin.fderiv_eq_zero
    have h1 := ((((hld y hy).const_sub 1).smul (hFd y hy)).add ((hld y hy).smul_const s)).fderiv
    erw [h1]
    simpa [← hly, hdl] using hreg y hy hly.symm hFy
  · have hΦs : ∀ z, l z ≠ 0 → (1 - l z) • F z + l z • s = l z • (s - Φ z) := fun z hz => by
      simp only [Φ]
      match_scalars <;> field_simp
    have hsΦ : s - Φ y = 0 := by
      rw [hΦs y hly.ne'] at hsy
      exact (smul_eq_zero.1 hsy).resolve_left hly.ne'
    have h1 := (hld y hy).smul ((hΦ y hy hly).const_sub s)
    have h2 : (fun z => (1 - l z) • F z + l z • s) =ᶠ[𝓝 y] fun z => l z • (s - Φ z) := by
      filter_upwards [(hld y hy).continuousAt.eventually_ne hly.ne'] with z hz using hΦs z hz
    rw [(h1.congr_of_eventuallyEq h2).fderiv, hsΦ]
    intro h3
    refine hs ⟨y, ⟨hy, hly, ?_⟩, (sub_eq_zero.1 hsΦ).symm⟩
    have h4 : l y • -fderiv ℝ Φ y + (fderiv ℝ l y).smulRight (0 : E) = (-l y) • fderiv ℝ Φ y := by
      simp
    rw [h4] at h3
    have h5 : (-l y) ^ Module.finrank ℝ E * (fderiv ℝ Φ y).det = 0 :=
      (LinearMap.det_smul _ _).symm.trans h3
    exact (mul_eq_zero.1 h5).resolve_left (pow_ne_zero _ (neg_ne_zero.2 hly.ne'))

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The constant vector field `s` of the preferred chart at `c`. -/
def constField (c : M) (s : E) (x : M) : TangentSpace I x := tangentCoordChange I c x x s

/-- The vector field `w` deformed to the constant vector field `s` of the preferred chart at `c`,
by the cutoff function `f`. -/
def replace (c : M) (f : M → ℝ) (s : E) (w : ∀ x : M, TangentSpace I x) (x : M) :
    TangentSpace I x :=
  (1 - f x) • w x + f x • constField I c s x

variable {I} {c x : M} {f : M → ℝ} {s : E} {w : ∀ x : M, TangentSpace I x}

theorem fieldIn_constField (hx : x ∈ (extChartAt I c).source) :
    fieldIn I c (constField I c s) (extChartAt I c x) = s := by
  rw [fieldIn_extChartAt hx]
  exact (tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source x⟩, hx⟩).trans
    (tangentCoordChange_self hx)

theorem fieldIn_replace (hx : x ∈ (extChartAt I c).source) :
    fieldIn I c (replace I c f s w) (extChartAt I c x) =
      (1 - f x) • fieldIn I c w (extChartAt I c x) + f x • s := by
  rw [fieldIn_extChartAt hx, fieldIn_extChartAt hx]
  exact (map_add (tangentCoordChange I x c x) _ _).trans (congrArg₂ _ (map_smul _ _ _)
    ((map_smul _ _ _).trans (congrArg _
      ((fieldIn_extChartAt hx).symm.trans (fieldIn_constField hx)))))

theorem replace_of_eq_zero (h : f x = 0) : replace I c f s w x = w x := by
  simp [replace, h]

theorem replace_of_eq_one (h : f x = 1) : replace I c f s w x = constField I c s x := by
  simp [replace, h]

variable [IsManifold I ∞ M]

/-- A constant field of a chart is smooth there. -/
theorem contMDiffOn_constField :
    ContMDiffOn I I.tangent ∞ (fun x => (⟨x, constField I c s x⟩ : TangentBundle I M))
      (extChartAt I c).source := by
  have hs : (extChartAt I c).source = (trivializationAt E (TangentSpace I) c).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, extChartAt_source I]
  rw [hs]
  refine (trivializationAt E (TangentSpace I) c).contMDiffOn_section_baseSet_iff.2 ?_
  refine (contMDiffOn_const (c := s)).congr fun x hx => ?_
  exact (fieldIn_extChartAt (hs ▸ hx)).symm.trans (fieldIn_constField (hs ▸ hx))

/-- The deformed field is smooth. -/
theorem contMDiff_replace (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hfc : tsupport f ⊆ (extChartAt I c).source)
    (hw : ContMDiff I I.tangent ∞ fun x => (⟨x, w x⟩ : TangentBundle I M)) :
    ContMDiff I I.tangent ∞ fun x => (⟨x, replace I c f s w x⟩ : TangentBundle I M) :=
  ((contMDiff_const.sub hf).smul_section hw).add_section
    (hf.contMDiffOn.smul_section_of_tsupport (isOpen_extChartAt_source c) hfc
      contMDiffOn_constField)

/-- **Replacing finitely many fields near a point.**  Let the zeros in an open set `D` of finitely
many smooth fields be nondegenerate.  For some constant vector the deformations of these fields have
only nondegenerate zeros in `D` and where the cutoff function does not vanish. -/
theorem exists_index_replace_ne_zero [FiniteDimensional ℝ E] {S : Set (∀ x : M, TangentSpace I x)}
    (hS : S.Finite)
    (hsm : ∀ w ∈ S, ContMDiff I I.tangent ∞ fun x => (⟨x, w x⟩ : TangentBundle I M))
    {D : Set M} (hD : IsOpen D) (hreg : ∀ w ∈ S, ∀ x ∈ D, w x = 0 → index I w x ≠ 0)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf0 : ∀ x, 0 ≤ f x) (hfc : tsupport f ⊆ (extChartAt I c).source)
    (hfi : tsupport f ⊆ I.interior M) : ∃ s : E, ∀ w ∈ S, ∀ x, x ∈ D ∨ f x ≠ 0 →
      replace I c f s w x = 0 → index I (replace I c f s w) x ≠ 0 := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (Module.finBasis ℝ E).addHaar
  set e := extChartAt I c
  let U : Set E := interior e.target ∩ e.symm ⁻¹' (D ∪ {x | f x ≠ 0})
  have hU : IsOpen U :=
    ((continuousOn_extChartAt_symm c).mono interior_subset).isOpen_inter_preimage
    isOpen_interior (hD.union (isOpen_ne_fun hf.continuous continuous_const))
  have hUm : ∀ y ∈ U, e.symm y ∈ e.source ∧ I.IsInteriorPoint (e.symm y) ∧ e (e.symm y) = y :=
    fun y hy => by
      have hy' := interior_subset hy.1
      refine ⟨e.map_target hy', ?_, e.right_inv hy'⟩
      rw [isInteriorPoint_iff_extChartAt I (e.map_target hy')]
      exact (e.right_inv hy').symm ▸ hy.1
  have hl : ContDiffOn ℝ 1 (fun y => f (e.symm y)) U := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f ∘ e.symm) U :=
      hf.comp_contMDiffOn ((contMDiffOn_extChartAt_symm c).mono fun y hy => interior_subset hy.1)
    exact h1.contDiffOn.of_le (by simp)
  have hwd : ∀ w ∈ S, ∀ y ∈ U, ContDiffAt ℝ ∞ (fieldIn I c w) y := fun w hw y hy => by
    obtain ⟨h1, h2, h3⟩ := hUm y hy
    exact h3 ▸ contDiffAt_fieldIn h1 h2 (hsm w hw _)
  have hgen : ∀ᵐ s ∂μ, ∀ w ∈ S, ∀ y ∈ U, (1 - f (e.symm y)) • fieldIn I c w y +
      f (e.symm y) • s = 0 → (fderiv ℝ (fun z => (1 - f (e.symm z)) • fieldIn I c w z +
        f (e.symm z) • s) y).det ≠ 0 := by
    refine (ae_ball_iff hS.countable).2 fun w hw => ?_
    refine ae_det_fderiv_ne_zero μ hU
      (fun y hy => ((hwd w hw y hy).of_le (by simp)).contDiffWithinAt)
      hl (fun y _ => hf0 _) fun y hy hy0 h0 h => ?_
    obtain ⟨h1, h2, h3⟩ := hUm y hy
    have h4 : w (e.symm y) = 0 := (fieldIn_eq_zero_iff h1).1 (by rw [h3, h0])
    refine hreg w hw _ (hy.2.resolve_right fun h => h hy0) h4 ?_
    rw [index_eq_sign h1 h2 h4 (h3.symm ▸ (hwd w hw y hy).differentiableAt (by simp)), h3, h]
    simp
  obtain ⟨s, hs⟩ := hgen.exists
  refine ⟨s, fun w hw x hxD hx => ?_⟩
  by_cases hxf : x ∈ tsupport f
  · have hc := hfc hxf
    have hxU : e x ∈ U := ⟨(isInteriorPoint_iff_extChartAt I hc).1 (hfi hxf), by
      rw [mem_preimage, e.left_inv hc]
      exact hxD⟩
    have heq : ∀ y ∈ U, fieldIn I c (replace I c f s w) y =
        (1 - f (e.symm y)) • fieldIn I c w y + f (e.symm y) • s := fun y hy => by
      obtain ⟨h1, -, h3⟩ := hUm y hy
      have := fieldIn_replace (f := f) (s := s) (w := w) h1
      rwa [h3] at this
    have hd := (contDiffAt_fieldIn hc (hfi hxf) (contMDiff_replace (s := s) hf hfc
      (hsm w hw) x)).differentiableAt (by simp)
    rw [index_eq_sign hc (hfi hxf) hx hd, Filter.EventuallyEq.fderiv_eq
      (eventually_of_mem (hU.mem_nhds hxU) heq)]
    have h0 := hs w hw (e x) hxU
    rw [← heq _ hxU] at h0
    exact coe_sign_ne_zero (h0 ((fieldIn_eq_zero_iff hc).2 hx))
  · have hx0 := image_eq_zero_of_notMem_tsupport hxf
    rw [replace_of_eq_zero hx0] at hx
    rw [index_congr (w' := w)]
    · exact hreg w hw x (hxD.resolve_right fun h => h hx0) hx
    · filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hxf] with z hz
      exact replace_of_eq_zero (image_eq_zero_of_notMem_tsupport hz)

/-- **Replacing finitely many regular fields near a point.**  For some constant vector the
deformations of finitely many regular fields are regular. -/
theorem exists_isRegular_replace [FiniteDimensional ℝ E] {S : Set (∀ x : M, TangentSpace I x)}
    (hS : S.Finite) (hreg : ∀ w ∈ S, IsRegular I w) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf0 : ∀ x, 0 ≤ f x) (hfc : tsupport f ⊆ (extChartAt I c).source)
    (hfi : tsupport f ⊆ I.interior M) : ∃ s : E, ∀ w ∈ S, IsRegular I (replace I c f s w) := by
  obtain ⟨s, hs⟩ := exists_index_replace_ne_zero hS (fun w hw => (hreg w hw).contMDiff) isOpen_univ
    (fun w hw x _ => (hreg w hw).index_ne_zero x) hf hf0 hfc hfi
  refine ⟨s, fun w hw => ⟨contMDiff_replace hf hfc (hreg w hw).contMDiff, fun x hx => ?_,
    fun x => hs w hw x (Or.inl (mem_univ x))⟩⟩
  by_cases hxf : x ∈ tsupport f
  · exact hfi hxf
  · rw [replace_of_eq_zero (image_eq_zero_of_notMem_tsupport hxf)] at hx
    exact (hreg w hw).isInteriorPoint x hx

end VectorFieldTrace
