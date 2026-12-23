/-
The feet of a handle of index one are smoothly embedded planes.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Feet
import Canon.Lemmas.BordismPresentation.Generation.Handle.DiscSquash

/-!
# Smoothness of the feet

The foot depends smoothly on the point of the chart, and near a foot there is a smooth section of
it with values on one level.  When the negative part of the chart is a line, the feet of the wall
`‖x‖² = η` are two disjoint smoothly embedded spaces, each slightly larger than the disc in which
the handle meets the bottom face.

## Main results

* `BordismPresentation.Handle.IsHandleDatum.exists_smooth_foot`: the foot and a section of it.
* `BordismPresentation.Handle.IsHandleDatum.exists_foot_discs`: the two embedded spaces.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Function

noncomputable section

namespace BordismPresentation.Handle

section Wall

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {η : ℝ} {v : U} {w : V}

/-- The wall slightly beyond the contact set lies in the slab of twice the height, at or above the
level `-η`. -/
theorem regionParam_mem_wall (hη : 0 < η) (hv : ‖v‖ = 1) (hw : ‖w‖ ^ 2 < 3 / 2) :
    regionParam η (v, w) ∈ slab (2 * η) (2 * η) ∧ ‖(regionParam η (v, w)).1‖ ^ 2 = η ∧
      -η ≤ quad (regionParam η (v, w)) ∧ (regionParam η (v, w)).1 ≠ 0 := by
  obtain ⟨e1, e2⟩ := norm_sq_regionParam hη (v, w)
  have h1 : ‖(regionParam η (v, w)).1‖ ^ 2 = η := by
    rw [e1, hv]
    ring
  have h2 : ‖(regionParam η (v, w)).2‖ ^ 2 = 2 * η * ‖w‖ ^ 2 := by
    rw [e2, hv]
    ring
  have hq : quad (regionParam η (v, w)) = η * (2 * ‖w‖ ^ 2 - 1) := by
    rw [quad, h1, h2]
    ring
  refine ⟨⟨?_, ?_⟩, h1, ?_, fun h => ?_⟩
  · rw [hq, abs_le]
    constructor <;> nlinarith [sq_nonneg ‖w‖]
  · refine (sq_lt_sq₀ (by positivity) (by linarith)).1 ?_
    rw [mul_pow, h1, h2]
    nlinarith [mul_lt_mul_of_pos_left hw (show 0 < η * (2 * η) by positivity)]
  · rw [hq]
    nlinarith [sq_nonneg ‖w‖]
  · rw [h, norm_zero] at h1
    linarith

/-- The standard curve through a point off the axis `x = 0` meets the wall at the point with the
coordinates `x / ‖x‖` and `‖x‖ y / (√2 η)`. -/
theorem isLive_and_stdCurve_eq (hη : 0 < η) {z : U × V} (hv : ‖v‖ = 1)
    (h1 : z.1 = ‖z.1‖ • v) (h0 : z.1 ≠ 0) (hw : (‖z.1‖ / (√2 * η)) • z.2 = w) :
    IsLive z (quad (regionParam η (v, w)) - quad z) ∧
      stdCurve z (quad (regionParam η (v, w)) - quad z) = regionParam η (v, w) := by
  obtain ⟨e1, e2⟩ := norm_sq_regionParam hη (v, w)
  have hA : 0 < ‖z.1‖ := norm_pos_iff.2 h0
  have hq : ‖w‖ ^ 2 = ‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 / (2 * η ^ 2) := by
    rw [← hw, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
      Real.sq_sqrt zero_le_two]
    ring
  have ht : quad (regionParam η (v, w)) = ‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 / η - η := by
    rw [quad, e1, e2, hv, hq]
    field_simp
    ring
  set t := quad (regionParam η (v, w)) with ht'
  have hl : IsLive z (t - quad z) :=
    ⟨fun h => absurd h h0, fun h => by
      rw [add_sub_cancel, ht, h, norm_zero]
      simpa using hη⟩
  refine ⟨hl, ?_⟩
  have hR : stdRoot z t = ‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 / η + η := by
    rw [stdRoot, ← Real.sqrt_sq (by positivity : 0 ≤ ‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 / η + η), ht]
    congr 1
    field_simp
    ring
  have ha : √((stdRoot z t - t) / (2 * ‖z.1‖ ^ 2)) = √η / ‖z.1‖ := by
    rw [hR, ht, show (‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 / η + η - (‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 / η - η)) /
      (2 * ‖z.1‖ ^ 2) = η / ‖z.1‖ ^ 2 by field_simp; ring, Real.sqrt_div hη.le,
      Real.sqrt_sq hA.le]
  simp only [stdCurve, add_sub_cancel, regionParam, hv, ← hw, smul_smul]
  refine Prod.ext ?_ ?_
  · show √((stdRoot z t - t) / (2 * ‖z.1‖ ^ 2)) • z.1 = √η • v
    rw [ha]
    conv_lhs => rw [h1, smul_smul, norm_smul, Real.norm_eq_abs, abs_norm, hv, mul_one,
      div_mul_cancel₀ _ hA.ne']
  · show √((stdRoot z t + t) / (2 * ‖z.2‖ ^ 2)) • z.2 = _
    by_cases h2 : z.2 = 0
    · simp [h2]
    congr 1
    have hB : 0 < ‖z.2‖ := norm_pos_iff.2 h2
    rw [hR, ht, show (‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 / η + η + (‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 / η - η)) /
      (2 * ‖z.2‖ ^ 2) = ‖z.1‖ ^ 2 / η by field_simp; ring, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq hA.le, show η * 1 ^ 2 + η = 2 * η by ring, Real.sqrt_mul zero_le_two]
    have : √η * √η = η := Real.mul_self_sqrt hη.le
    field_simp
    linear_combination (norm := ring_nf) -this

end Wall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {J : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HF G]
  {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]
  {f : W → ℝ} {X : (x : W) → TangentSpace I x} {p : W} {a b : ℝ}
  {e₀ : EuclideanHalfSpace 1 × F → W} {e₁ : EuclideanHalfSpace 1 × G → W}
  {χ : OpenPartialHomeomorph W (U × V)} {ρ η : ℝ}

namespace IsHandleDatum

/-- **The foot is smooth.**  Near a point of the slab of twice the height at or above the level
`-η` the foot is a smooth map, and near its foot there is a smooth section of this map with values
on one level. -/
theorem exists_smooth_foot (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) {z₀ : U × V}
    (hz : z₀ ∈ slab (2 * η) (2 * η)) (hq : -η ≤ quad z₀) {y₀ : F}
    (hy : IsFoot I f X p a e₀ χ z₀ y₀) :
    ∃ (φ : U × V → F) (ψ : F → U × V), ψ y₀ = z₀ ∧
      (∀ᶠ z in 𝓝 z₀, ContMDiffAt 𝓘(ℝ, U × V) J ∞ φ z ∧ IsFoot I f X p a e₀ χ z (φ z)) ∧
      ∀ᶠ y in 𝓝 y₀, ContMDiffAt J 𝓘(ℝ, U × V) ∞ ψ y ∧ quad (ψ y) = quad z₀ ∧
        IsFoot I f X p a e₀ χ (ψ y) y := by
  have hη := D.pos
  obtain ⟨ε, hε, -, hval, -, hfl⟩ := D.isSlab.bottom
  -- the foot is first followed up to a level slightly above the bottom face
  set s₀ := min ε (f p - η - a) / 2 with hs₀
  have hs : 0 < s₀ ∧ s₀ < ε ∧ s₀ < f p + quad z₀ - a := by
    have h0 : 0 < min ε (f p - η - a) := lt_min hε (by linarith [D.lt_low])
    have h1 := min_le_left ε (f p - η - a)
    have h2 := min_le_right ε (f p - η - a)
    exact ⟨by linarith, by linarith, by linarith⟩
  have hc : (halfLineMk s₀).1 0 = s₀ := halfLineCoord_mk_of_nonneg hs.1.le
  have hq₀ : ∀ y : F, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) I ∞ e₀ (halfLineMk s₀, y) ∧
      f (e₀ (halfLineMk s₀, y)) = a + s₀ := fun y => by
    simpa [hc] using hval (halfLineMk s₀, y) (by rw [hc]; exact hs.2.1)
  have hcollar : ∀ y : F, FlowLine I X p s₀ (e₀ (halfLineMk 0, y)) (e₀ (halfLineMk s₀, y)) :=
    fun y => (hfl 0 s₀ y le_rfl hs.1.le hs.2.1).congr_time (sub_zero _)
  set τ₀ := f p + quad z₀ - a with hτ₀
  obtain ⟨x₀, hx, hline⟩ := hy.exists_split (σ := s₀) ⟨hs.1.le, hs.2.2.le⟩
  rw [D.isSlab.unique_right hx (hcollar y₀)] at hline
  have htar : z₀ ∈ χ.target := D.isMorseChart.slab_subset_target D.wide_le hz
  have hfz : f (χ.symm z₀) < b := by
    rw [D.isMorseChart.apply_symm _ htar]
    linarith [(abs_le.1 hz.1).2, D.high_lt]
  obtain ⟨Θ, O, δ, hΘ, hΘ0, hgroup, hO, hmem, hδ, hflow⟩ :=
    D.isSlab.exists_flow hline (by rw [(hq₀ y₀).2]; linarith) hfz
  have hend : Θ (τ₀ - s₀) (e₀ (halfLineMk s₀, y₀)) = χ.symm z₀ :=
    D.isSlab.unique_right (hflow _ hmem _ (by linarith) (by linarith)) hline
  obtain ⟨Φ, hΦ, heq⟩ := (hq₀ y₀).1
  -- the flow back to the level `a + s₀`
  set back : U × V → W := fun z => Θ (-(f p + quad z - a - s₀)) (χ.symm z) with hback
  have hback₀ : back z₀ = e₀ (halfLineMk s₀, y₀) := by
    show Θ (-(τ₀ - s₀)) (χ.symm z₀) = _
    rw [← hend, ← hgroup, neg_add_cancel, hΘ0]
  have hquad : ContDiff ℝ ∞ (quad : U × V → ℝ) :=
    (contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)
  have hbackd : ∀ z ∈ χ.target, ContMDiffAt 𝓘(ℝ, U × V) I ∞ back z := fun z hz' => by
    have h1 : ContMDiffAt 𝓘(ℝ, U × V) 𝓘(ℝ, ℝ) ∞ (fun z => -(f p + quad z - a - s₀)) z :=
      (((contDiff_const.add hquad).sub contDiff_const).sub contDiff_const).neg.contMDiff.contMDiffAt
    exact hΘ.contMDiffAt.comp z (h1.prodMk ((D.isMorseChart.contMDiffOn_symm z hz').contMDiffAt
      (χ.open_target.mem_nhds hz')))
  -- the flow up to the level of `z₀`
  set up : F → W := fun y => Θ (τ₀ - s₀) (e₀ (halfLineMk s₀, y)) with hup
  have hupd : ∀ y, ContMDiffAt J I ∞ up y := fun y => by
    have h2 : ContMDiffAt J I ∞ (fun y => e₀ (halfLineMk s₀, y)) y :=
      (hq₀ y).1.contMDiffAt.comp y (contMDiffAt_const.prodMk contMDiffAt_id)
    exact hΘ.contMDiffAt.comp y (contMDiffAt_const.prodMk h2)
  have hsrc : up y₀ ∈ χ.source := by
    rw [hup]
    simp only [hend]
    exact χ.map_target htar
  refine ⟨fun z => (Φ.symm (back z)).2, fun y => χ (up y), ?_, ?_, ?_⟩
  · simp only [hup, hend]
    exact χ.right_inv htar
  · have hmem' : back z₀ ∈ Φ.target := by
      rw [hback₀, heq hΦ]
      exact Φ.map_source hΦ
    have hcz := (hbackd z₀ htar).continuousAt
    have hc' : ContinuousAt (fun z => (Φ.symm (back z)).1.1 0) z₀ :=
      (Manifold.continuous_halfLineCoord.comp continuous_fst).continuousAt.comp
        ((Φ.contMDiffOn_invFun.continuousOn.continuousAt (Φ.open_target.mem_nhds hmem')).comp hcz)
    filter_upwards [χ.open_target.mem_nhds htar, hcz.eventually (Φ.open_target.mem_nhds hmem'),
      hcz.eventually (hO.mem_nhds (by rwa [hback₀])),
      hc'.eventually (isOpen_Iio.mem_nhds (show (Φ.symm (back z₀)).1.1 0 < ε by
        rw [hback₀, heq hΦ]
        show (Φ.toPartialEquiv.symm (Φ.toPartialEquiv (halfLineMk s₀, y₀))).1.1 0 < ε
        rw [Φ.toPartialEquiv.left_inv hΦ, hc]
        exact hs.2.1)),
      hquad.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds
        (show quad z₀ ∈ Ioo (a + s₀ - f p) (quad z₀ + δ) from ⟨by linarith [hs.2.2], by linarith⟩))]
      with z hzt hzΦ hzO hzε hzq
    refine ⟨contMDiff_snd.contMDiffAt.comp z
      (((Φ.contMDiffOn_invFun _ hzΦ).contMDiffAt (Φ.open_target.mem_nhds hzΦ)).comp z
        (hbackd z hzt)), ?_⟩
    have hfl' : FlowLine I X p (f p + quad z - a - s₀) (back z) (χ.symm z) := by
      have := hflow (back z) hzO (f p + quad z - a - s₀) (by linarith [hzq.1])
        (by linarith [hzq.2])
      rwa [← hgroup, add_neg_cancel, hΘ0] at this
    set q := Φ.symm (back z) with hq'
    have heq' : e₀ q = back z := (heq (Φ.map_target hzΦ)).trans (Φ.right_inv hzΦ)
    have hlevel := D.isSlab.apply_eq hfl'
    rw [D.isMorseChart.apply_symm _ hzt, ← heq', (hval q hzε).2] at hlevel
    have hq1 : q.1 = halfLineMk s₀ := by
      refine Manifold.halfLine_ext ?_
      rw [halfLineCoord_mk_of_nonneg hs.1.le]
      show q.1.1 0 = s₀
      linarith
    rw [← heq', show q = (halfLineMk s₀, q.2) from Prod.ext hq1 rfl] at hfl'
    exact ((hcollar q.2).trans hfl').congr_time (by ring)
  · filter_upwards [(hupd y₀).continuousAt.eventually (χ.open_source.mem_nhds hsrc),
      ((hq₀ y₀).1.contMDiffAt.continuousAt.comp
        (continuous_const.prodMk continuous_id).continuousAt).eventually (hO.mem_nhds hmem)]
      with y hys hyO
    have hfl' : FlowLine I X p τ₀ (e₀ (halfLineMk 0, y)) (up y) :=
      ((hcollar y).trans (hflow _ hyO (τ₀ - s₀) (by linarith [hs.2.2]) (by linarith))).congr_time
        (add_sub_cancel _ _)
    have hlevel : quad (χ (up y)) = quad z₀ := by
      have e := D.isSlab.apply_eq hfl'
      rw [D.apply_bottom, ← χ.left_inv hys,
        D.isMorseChart.apply_symm _ (χ.map_source hys)] at e
      linarith
    refine ⟨((D.isMorseChart.contMDiffOn _ hys).contMDiffAt (χ.open_source.mem_nhds hys)).comp y
      (hupd y), hlevel, ?_⟩
    rw [IsFoot, hlevel, χ.left_inv hys]
    exact hfl'

variable [FiniteDimensional ℝ V]

/-- **The feet of a handle of index one.**  When the first factor of the chart is the line through
the unit vector `u`, the feet of the contact set are the closed unit discs of two disjoint
smoothly embedded spaces. -/
theorem exists_foot_discs (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η)
    (hU : Module.finrank ℝ U = 1) {u : U} (hu : ‖u‖ = 1) :
    ∃ d : Bool → V → F, (∀ i, IsLocalDiffeomorph 𝓘(ℝ, V) J ∞ (d i)) ∧ Injective (uncurry d) ∧
      ∀ i w, ‖w‖ ≤ 1 → IsFoot I f X p a e₀ χ (regionParam η (if i then u else -u, w)) (d i w) := by
  have hη := D.pos
  set v : Bool → U := fun i => if i then u else -u with hvdef
  have hv : ∀ i, ‖v i‖ = 1 := fun i => by cases i <;> simp [hvdef, hu]
  set B : Set V := {w | ‖w‖ ^ 2 < 3 / 2} with hBdef
  have hB : IsOpen B := isOpen_lt (continuous_norm.pow 2) continuous_const
  have hwall := fun i (w : V) (hw : w ∈ B) => regionParam_mem_wall hη (hv i) hw
  have hex : ∀ i (w : V), w ∈ B → ∃! y, IsFoot I f X p a e₀ χ (regionParam η (v i, w)) y :=
    fun i w hw =>
      D.existsUnique_foot (hwall i w hw).1 (hwall i w hw).2.2.1 (hwall i w hw).2.2.2
  obtain ⟨y', -⟩ := (hex true 0 (by norm_num [hBdef])).exists
  have hex' : ∀ i (w : V), ∃ y, w ∈ B → IsFoot I f X p a e₀ χ (regionParam η (v i, w)) y := by
    intro i w
    by_cases hw : w ∈ B
    · obtain ⟨y, hy⟩ := (hex i w hw).exists
      exact ⟨y, fun _ => hy⟩
    · exact ⟨y', fun h => absurd h hw⟩
  choose g hg using hex'
  have hinj : ∀ i i' w w', w ∈ B → w' ∈ B → g i w = g i' w' → i = i' ∧ w = w' := by
    intro i i' w w' hw hw' h
    have e := injective_regionParam hη (D.eq_of_isFoot_of_norm_eq (hwall i w hw).1
      (hwall i' w' hw').1 (hwall i w hw).2.1 (hwall i' w' hw').2.1 (hg i w hw) (h ▸ hg i' w' hw'))
    refine ⟨?_, (Prod.ext_iff.1 e).2⟩
    have he : v i = v i' := (Prod.ext_iff.1 e).1
    have hne : u ≠ -u := fun h' => by
      have h2 : (2 : ℝ) • u = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 h'
      have := congrArg norm h2
      simp [norm_smul, hu] at this
    cases i <;> cases i' <;> simp_all [eq_comm]
  have hlin : ∀ i, ContDiff ℝ ∞ fun w : V => regionParam η (v i, w) := fun i => by
    unfold regionParam
    exact (contDiff_const (c := √η • v i)).prodMk
      ((contDiff_id (𝕜 := ℝ) (E := V)).const_smul (√(η * ‖v i‖ ^ 2 + η)))
  have hgd : ∀ i, ∀ w ∈ B, IsLocalDiffeomorphAt 𝓘(ℝ, V) J ∞ (g i) w := by
    intro i w₀ hw₀
    obtain ⟨φ, ψ, hψ₀, hφ, hψ⟩ :=
      D.exists_smooth_foot (hwall i w₀ hw₀).1 (hwall i w₀ hw₀).2.2.1 (hg i w₀ hw₀)
    -- the map is smooth near `w₀`
    have hgs : ∀ᶠ w in 𝓝 w₀, ContMDiffAt 𝓘(ℝ, V) J ∞ (g i) w := by
      have hev := ((hlin i).continuous.continuousAt.eventually hφ).and (hB.mem_nhds hw₀)
      filter_upwards [hev.eventually_nhds] with w hw
      refine ((hw.self_of_nhds.1.1).comp w (hlin i).contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hw] with w' hw'
      exact (hex i w' hw'.2).unique (hg i w' hw'.2) hw'.1.2
    -- a smooth right inverse near the foot of `w₀`
    set h : F → V := fun y => (‖(ψ y).1‖ / (√2 * η)) • (ψ y).2 with hh
    obtain ⟨hw2, hw1, -, -⟩ := hwall i w₀ hw₀
    have hsη : 0 < √η := Real.sqrt_pos.2 hη
    have hn₁ : ‖(regionParam η (v i, w₀)).1‖ = √η :=
      (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hw1)
    have hh₀ : h (g i w₀) = w₀ := by
      simp only [hh, hψ₀]
      rw [hn₁]
      simp only [regionParam, hv i, smul_smul]
      rw [show η * 1 ^ 2 + η = 2 * η by ring, Real.sqrt_mul zero_le_two,
        show √η / (√2 * η) * (√2 * √η) = 1 by
          field_simp
          rw [Real.sq_sqrt hη.le], one_smul]
    have hψc : ContinuousAt ψ (g i w₀) := hψ.self_of_nhds.1.continuousAt
    have hhd : ∀ y, ContMDiffAt J 𝓘(ℝ, U × V) ∞ ψ y → (ψ y).1 ≠ 0 →
        ContMDiffAt J 𝓘(ℝ, V) ∞ h y := fun y hy h0 =>
      ContDiffAt.comp_contMDiffAt (g := fun z : U × V => (‖z.1‖ / (√2 * η)) • z.2)
        (((contDiffAt_norm ℝ h0).comp (ψ y) contDiffAt_fst).div_const _ |>.smul contDiffAt_snd) hy
    have hN : ∀ᶠ y in 𝓝 (g i w₀), ContMDiffAt J 𝓘(ℝ, V) ∞ h y ∧ h y ∈ B ∧ g i (h y) = y := by
      have h0 : (ψ (g i w₀)).1 ≠ 0 := by rw [hψ₀]; exact (hwall i w₀ hw₀).2.2.2
      have hside : ∀ᶠ y in 𝓝 (g i w₀), ‖(ψ y).1 - √η • v i‖ < √η :=
        (((continuous_fst.sub continuous_const).norm.continuousAt).comp hψc).eventually
          (isOpen_Iio.mem_nhds (by simp [hψ₀, regionParam, hsη]))
      have hwidth : ∀ᶠ y in 𝓝 (g i w₀), ‖(ψ y).1‖ * ‖(ψ y).2‖ < 2 * η :=
        ((continuous_fst.norm.mul continuous_snd.norm).continuousAt.comp hψc).eventually
          (isOpen_Iio.mem_nhds (by
            show ‖(ψ (g i w₀)).1‖ * ‖(ψ (g i w₀)).2‖ < 2 * η
            rw [hψ₀]; exact hw2.2))
      have hball : ∀ᶠ y in 𝓝 (g i w₀), h y ∈ B :=
        (hhd _ hψ.self_of_nhds.1 h0).continuousAt.eventually
          (hB.mem_nhds (by rw [hh₀]; exact hw₀))
      filter_upwards [hψ, hside, hwidth, hball] with y ⟨hyd, hyq, hyf⟩ hys hyw hyB
      obtain ⟨t, ht⟩ :=
        (finrank_eq_one_iff_of_nonzero' u (norm_ne_zero_iff.1 (hu ▸ one_ne_zero))).1 hU (ψ y).1
      have hpos : 0 < (if i then t else -t) := by
        rw [← ht] at hys
        cases i <;> simp only [hvdef, Bool.false_eq_true, if_false, if_true] at hys ⊢
        · rw [smul_neg, sub_neg_eq_add, ← add_smul, norm_smul, hu, mul_one, Real.norm_eq_abs,
            abs_lt] at hys
          linarith
        · rw [← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_lt] at hys
          linarith
      have hz1 : (ψ y).1 = (if i then t else -t) • v i := by
        rw [← ht]
        cases i <;> simp [hvdef]
      have hnorm : ‖(ψ y).1‖ = if i then t else -t := by
        rw [hz1, norm_smul, hv i, mul_one, Real.norm_eq_abs, abs_of_pos hpos]
      have hne : (ψ y).1 ≠ 0 := fun e => by
        rw [e, norm_zero] at hnorm
        linarith
      refine ⟨hhd y hyd hne, hyB, ?_⟩
      obtain ⟨hl, hcurve⟩ :=
        isLive_and_stdCurve_eq (z := ψ y) hη (hv i) (by rwa [hnorm]) hne rfl
      obtain ⟨hm, -, hlow, -⟩ := hwall i (h y) hyB
      have hfoot := D.isFoot_stdCurve (z := ψ y) ⟨hyq ▸ hw2.1, hyw⟩
        (hyq ▸ (hwall i w₀ hw₀).2.2.1) (fun e => hne (by rw [e]; rfl)) hl
        (by rw [add_sub_cancel]; exact hlow) (by rw [add_sub_cancel]; exact (abs_le.1 hm.1).2) hyf
      rw [hcurve] at hfoot
      exact (hex i (h y) hyB).unique (hg i (h y) hyB) hfoot
    obtain ⟨N, hN', hNo, hwN⟩ := eventually_nhds_iff.1 hN
    obtain ⟨O, hO', hOo, hwO⟩ := eventually_nhds_iff.1 (hgs.and (hB.mem_nhds hw₀))
    have hgO : ContinuousOn (g i) O := fun w hw => (hO' w hw).1.continuousAt.continuousWithinAt
    have hhN : ContinuousOn h N := fun y hy => (hN' y hy).1.continuousAt.continuousWithinAt
    exact ⟨{
      toFun := g i
      invFun := h
      source := O ∩ g i ⁻¹' N
      target := N ∩ h ⁻¹' O
      map_source' := fun w hw => ⟨hw.2, by
        obtain ⟨-, hB', e⟩ := hN' _ hw.2
        show h (g i w) ∈ O
        rw [(hinj i i _ _ hB' (hO' w hw.1).2 e).2]
        exact hw.1⟩
      map_target' := fun y hy => ⟨hy.2, by
        show g i (h y) ∈ N
        rw [(hN' y hy.1).2.2]
        exact hy.1⟩
      left_inv' := fun w hw => by
        obtain ⟨-, hB', e⟩ := hN' _ hw.2
        exact (hinj i i _ _ hB' (hO' w hw.1).2 e).2
      right_inv' := fun y hy => (hN' y hy.1).2.2
      open_source := hgO.isOpen_inter_preimage hOo hNo
      open_target := hhN.isOpen_inter_preimage hNo hOo
      contMDiffOn_toFun := fun w hw => (hO' w hw.1).1.contMDiffWithinAt
      contMDiffOn_invFun := fun y hy => (hN' y hy.1).1.contMDiffWithinAt }, ⟨hwO, hwN⟩,
      fun _ _ => rfl⟩
  obtain ⟨r, hr, hri, hrB, hr1⟩ := exists_squash V (show (1 : ℝ) < 3 / 2 by norm_num)
  refine ⟨fun i => g i ∘ r, fun i w => IsLocalDiffeomorphAt.comp J F (hr w) (hgd i _ (hrB w)), ?_,
    fun i w hw => ?_⟩
  · rintro ⟨i, w⟩ ⟨i', w'⟩ h
    obtain ⟨e, e'⟩ := hinj i i' _ _ (hrB w) (hrB w') h
    exact Prod.ext e (hri e')
  · have := hg i (r w) (hrB w)
    rw [hr1 w hw] at this
    simpa [hr1 w hw, hvdef] using this

end IsHandleDatum

end BordismPresentation.Handle
