/-
A birth between ordered heights moved into a thin range of values.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.BirthVia
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Interior
import Canon.Lemmas.HandleCalculus.Proofs.Ends.OrderedSteps.SmallBirth
import Canon.Lemmas.Manifold.FiberwiseCritical
import Canon.Lemmas.Manifold.MorsePostcomp

/-!
# Births of ordered heights with a short range of values

A birth between ordered heights shrinks, through ordered heights, to one whose chart meets only
values near one number: the centre of the two new values, or the threshold between them.  Along
the shrinking the two new critical values move straight towards that number, so they stay on
their sides of `1/3` and `2/3`.

## Main results

* `FloerAnalysis.Piece.morseIndexB_height_axisPoint`: the indices of the model;
* `FloerAnalysis.Piece.IsBirth.exists_thin`: the shrunk birth.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Manifold
open HandleCalculus HandleCalculus.BirthModel

noncomputable section

namespace FloerAnalysis.Piece

variable {X X' : BasedThreeManifold}

/-- The two critical points of the model with a birth have the indices `j` and `j + 1`. -/
theorem morseIndexB_height_axisPoint {j : ℕ} (hj : j ≤ 3) {u : ℝ} (hu : u = 1 ∨ u = -1) :
    morseIndexB (𝓡 4) (height (Canon.morseSign j) 0) (axisPoint 3 u) =
      if u = 1 then j else j + 1 := by
  set e := OpenPartialHomeomorph.refl (Space 3)
  have he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Space 3) := by
    have h := IsManifold.chart_mem_maximalAtlas (I := 𝓡 4) (n := ∞) (0 : Space 3)
    rwa [chartAt_self_eq] at h
  have h : HandleCalculus.IsBirth (flat (Canon.morseSign j)) (height (Canon.morseSign j) 0) j 1 0
      e :=
    ⟨hj, one_pos, he, fun z _ => trivial, fun x _ => by simp [e], fun x _ => by simp [e],
      fun x hx => absurd trivial hx⟩
  obtain ⟨-, A, hA⟩ := h.exists_chartHessian_eq (contDiff_height _ 0).contMDiff hu
  exact HandleCalculus.morseIndexB_eq_of_chartHessian (by split_ifs <;> omega) hA

/-- The model with a birth is critical at its two points only. -/
theorem eq_axisPoint_of_isCriticalPoint {j : ℕ} {z : Space 3}
    (hz : Manifold.IsCriticalPoint (𝓡 4) (height (Canon.morseSign j) 0) z) :
    ∃ u : ℝ, (u = 1 ∨ u = -1) ∧ z = axisPoint 3 u := by
  by_contra! hne
  have h := fderiv_height_field_pos (morseSign_sq (m := 3) j) (m := 0) ⟨le_rfl, zero_le_one⟩
    (hne 1 (.inl rfl)) (hne (-1) (.inr rfl))
  simp [(Manifold.isCriticalPoint_iff_fderiv.1 hz).2] at h

variable {W : BasedCobordism X X'} {f g : W.bordism.carrier → ℝ} {j : ℕ}

/-- Where a function is an increasing affine change of a function of chart coordinates it has the
critical points and the indices of that function. -/
theorem isCriticalPoint_iff_model {h : W.bordism.carrier → ℝ}
    {e : W.bordism.carrier → Space 3} {G : Space 3 → ℝ} (hG : ContDiff ℝ ∞ G)
    {x : W.bordism.carrier}
    (he : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡 4) ∞ e x) (hx : (𝓡∂ 4).IsInteriorPoint x) {A B : ℝ}
    (hA : 0 < A) (hev : h =ᶠ[𝓝 x] fun y => A * G (e y) + B) :
    (IsCriticalPoint (𝓡∂ 4) h x ↔ IsCriticalPoint (𝓡 4) G (e x)) ∧
      (IsCriticalPoint (𝓡 4) G (e x) →
        (IsNondegenerateCriticalPointB (𝓡∂ 4) h x ↔
          IsNondegenerateCriticalPointB (𝓡 4) G (e x)) ∧
        morseIndexB (𝓡∂ 4) h x = morseIndexB (𝓡 4) G (e x)) := by
  set φ : ℝ → ℝ := fun z => A * z + B
  have hφ : ContDiff ℝ ∞ φ := (contDiff_const.mul contDiff_id).add contDiff_const
  have hd : 0 < deriv φ (G (e x)) := by
    have h1 : HasDerivAt φ (A * 1) (G (e x)) :=
      ((hasDerivAt_id (G (e x))).const_mul A).add_const B
    rw [h1.deriv, mul_one]
    exact hA
  have hφ2 : ContDiffAt ℝ 2 φ (G (e x)) := hφ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hGs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G := hG.contMDiff
  have hG2 : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) 2 G (e x) := (hGs _).of_le (WithTop.coe_le_coe.2 le_top)
  have hs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (φ ∘ G) := hφ.contMDiff.comp hGs
  have hev' : h =ᶠ[𝓝 x] (φ ∘ G) ∘ e := hev
  have hpost : IsCriticalPoint (𝓡 4) (φ ∘ G) (e x) ↔ IsCriticalPoint (𝓡 4) G (e x) :=
    isCriticalPoint_postcomp_iff (hG2.mdifferentiableAt (by norm_num))
      (hφ2.differentiableAt (by norm_num)) hd.ne'
  refine ⟨((isCriticalPoint_congr_of_eventuallyEq hev').trans
    (isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt he
      (hs.mdifferentiableAt (by simp)))).trans hpost, fun hc => ⟨?_, ?_⟩⟩
  · rw [isNondegenerateCriticalPoint_congr_of_eventuallyEq hev',
      isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt he
        (Eventually.of_forall fun y => hs y) hx BoundarylessManifold.isInteriorPoint,
      isNondegenerateCriticalPointB_postcomp_iff hG2 hφ2 hd.ne']
  · rw [morseIndex_congr_of_eventuallyEq hev',
      morseIndex_comp_of_isLocalDiffeomorphAt he (hs _) (hpost.2 hc) hx
        BoundarylessManifold.isInteriorPoint,
      morseIndexB_postcomp hG2 hφ2 hd hc]

/-- **Shrinking.**  A birth between ordered heights can be moved, through ordered heights, to one
with all values on the chart near one number `θ`, the threshold between the two new indices if
there is one. -/
theorem IsBirth.exists_thin (hf : IsOrdered ⟨W, f⟩) (hg : IsOrdered ⟨W, g⟩)
    (h : IsBirth W f g j) :
    ∃ θ : ℝ, (j = 0 → θ < 1 / 3) ∧ (j = 1 → θ = 1 / 3) ∧ (j = 2 → θ = 2 / 3) ∧
      (j = 3 → 2 / 3 < θ) ∧ ∀ ε > (0 : ℝ), ∃ (H : ℝ → W.bordism.carrier → ℝ) (a c : ℝ)
        (ψ : OpenPartialHomeomorph W.bordism.carrier (Space 3)),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, ℝ) ∞ (uncurry H) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, IsOrdered ⟨W, H t⟩) ∧ H 0 = g ∧
        IsBirthVia W f (H 1) j a c ψ ∧ ∀ x ∈ ψ.source, |f x - θ| < ε ∧ |H 1 x - θ| < ε := by
  obtain ⟨a, c, ψ, h⟩ := isBirth_iff.1 h
  have ha := h.scale_pos
  have hj := h.le
  set s : Fin 3 → ℝ := Canon.morseSign j
  have hs : ∀ i, s i ^ 2 = 1 := morseSign_sq j
  have hint : ∀ x ∈ ψ.source, (𝓡∂ 4).IsInteriorPoint x := h.source_subset
  -- the two new critical points
  set v : ℝ → ℝ := fun u => c - 2 / 3 * a * u with hv
  have hnew : ∀ u : ℝ, u = 1 ∨ u = -1 →
      v u ∈ Ioo (0 : ℝ) 1 ∧ IsNondegenerateCriticalPointB (𝓡 4) (height s 0) (axisPoint 3 u) ∧
      ((if u = 1 then j else j + 1) ≤ 1 → v u < 1 / 3) ∧
      ((if u = 1 then j else j + 1) = 2 → 1 / 3 < v u ∧ v u < 2 / 3) ∧
      (3 ≤ (if u = 1 then j else j + 1) → 2 / 3 < v u) := fun u hu => by
    have hu2 : u ^ 2 = 1 := sq_eq_one_iff.2 hu
    have ht : axisPoint 3 u ∈ ψ.target := h.closedBall_subset (mem_closedBall_zero_iff.2 (by
      have : ‖axisPoint 3 u‖ ^ 2 = 1 := by rw [norm_sq_eq]; simp [transSq, hu2]
      nlinarith [norm_nonneg (axisPoint 3 u)]))
    have hxs := ψ.map_target ht
    have hmod := isCriticalPoint_iff_model (h := g) (contDiff_height s 0)
      (h.isLocalDiffeomorphAt hxs) (hint _ hxs) ha
      (eventually_of_mem (ψ.open_source.mem_nhds hxs) h.eq_height)
    rw [ψ.right_inv ht] at hmod
    have hm : IsCriticalPoint (𝓡 4) (height s 0) (axisPoint 3 u) :=
      Manifold.isCriticalPoint_iff_fderiv.2 ⟨(contDiff_height s 0).differentiable (by simp) _,
        (fderiv_height_point s 0 hu2).1⟩
    obtain ⟨hnd, hidx⟩ := hmod.2 hm
    have hgv : g (ψ.symm (axisPoint 3 u)) = v u := by
      rw [h.eq_height _ hxs, ψ.right_inv ht, height_axisPoint _ hu2, hv]
      ring
    have hl := hg.2 _ (hmod.1.2 hm)
    dsimp only at hl
    rw [hidx, morseIndexB_height_axisPoint hj hu, hgv] at hl
    exact ⟨hgv ▸ hg.1.mem_Ioo_of_isInteriorPoint (hint _ hxs),
      hnd.1 (hg.1.nondegenerate _ (hmod.1.2 hm)), hl⟩
  -- the number
  obtain ⟨θ, ⟨h0, h1, h2, h3⟩, hθc, hθl⟩ : ∃ θ : ℝ, ((j = 0 → θ < 1 / 3) ∧
      (j = 1 → θ = 1 / 3) ∧ (j = 2 → θ = 2 / 3) ∧ (j = 3 → 2 / 3 < θ)) ∧ |θ - c| ≤ 2 / 3 * a ∧
      ∀ i, i = j ∨ i = j + 1 → (i ≤ 1 → θ ≤ 1 / 3) ∧ (i = 2 → 1 / 3 ≤ θ ∧ θ ≤ 2 / 3) ∧
        (3 ≤ i → 2 / 3 ≤ θ) := by
    have hlo := (hnew 1 (.inl rfl)).2.2
    have hhi := (hnew (-1) (.inr rfl)).2.2
    simp only [hv, if_true, if_neg (by norm_num : ¬(-1 : ℝ) = 1), mul_one, mul_neg,
      sub_neg_eq_add] at hlo hhi
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      simp at hlo hhi
    · exact ⟨c, ⟨fun _ => by linarith, by omega, by omega, by omega⟩, by simp [ha.le],
        fun i hi => ⟨fun _ => by linarith, fun e => by omega, fun e => by omega⟩⟩
    · exact ⟨1 / 3, ⟨by omega, fun _ => rfl, by omega, by omega⟩,
        abs_le.2 ⟨by linarith, by linarith⟩,
        fun i hi => ⟨fun _ => le_rfl, fun _ => by norm_num, fun e => by omega⟩⟩
    · exact ⟨2 / 3, ⟨by omega, by omega, fun _ => rfl, by omega⟩,
        abs_le.2 ⟨by linarith, by linarith⟩,
        fun i hi => ⟨fun e => by omega, fun _ => by norm_num, fun _ => le_rfl⟩⟩
    · exact ⟨c, ⟨by omega, by omega, by omega, fun _ => by linarith⟩, by simp [ha.le],
        fun i hi => ⟨fun e => by omega, fun e => by omega, fun _ => by linarith⟩⟩
  refine ⟨θ, h0, h1, h2, h3, fun ε hε => ?_⟩
  have hθ01 : θ ∈ Ioo (0 : ℝ) 1 := by
    have hb₁ := (hnew 1 (.inl rfl)).1
    have hb₂ := (hnew (-1) (.inr rfl)).1
    simp only [hv, mem_Ioo, mul_one, mul_neg, sub_neg_eq_add] at hb₁ hb₂
    obtain ⟨e₁, e₂⟩ := abs_le.1 hθc
    exact ⟨by linarith, by linarith⟩
  set q : Space 3 := EuclideanSpace.single 0 ((θ - c) / a)
  have hq0 : q 0 = (θ - c) / a := by simp [q]
  have hq : q ∈ shrinkBox := by
    refine ⟨?_, by simp [q, transSq]⟩
    have : |(θ - c) / a| ≤ 2 / 3 := by rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]; exact hθc
    rw [hq0]
    exact this.trans (by norm_num)
  set S := flatCoord (n := 3) s with hS
  have hqt : S.symm q ∈ ψ.target := h.closedBall_subset (mem_closedBall_zero_iff.2
    (norm_le_of_flatCoord_mem_shrinkBox hs (by rw [← hS, S.apply_symm_apply]; exact hq)))
  have hfp : f (ψ.symm (S.symm q)) = θ := by
    rw [h.eq_flat _ (ψ.map_target hqt), ψ.right_inv hqt, ← flatCoord_apply_zero (s := s),
      ← hS, S.apply_symm_apply, hq0]
    field_simp
    ring
  set O : Set W.bordism.carrier := {x | |f x - θ| < ε}
  have hO : IsOpen O := isOpen_lt (hf.1.contMDiff.continuous.sub continuous_const).abs
    continuous_const
  have hWn : ψ.target ∩ ψ.symm ⁻¹' O ∈ 𝓝 (S.symm q) :=
    (ψ.isOpen_inter_preimage_symm hO).mem_nhds
      ⟨hqt, show |f (ψ.symm (S.symm q)) - θ| < ε by simpa [hfp] using hε⟩
  -- a small scale
  have hev : ∀ᶠ k in 𝓝 (0 : ℝ), ∀ z ∈ closedBall (0 : Space 3) 128,
      contract s q k z ∈ ψ.target ∩ ψ.symm ⁻¹' O ∧ |k * (a * height s 0 z + c - θ)| < ε :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
      (P := fun k z => contract s q k z ∈ ψ.target ∩ ψ.symm ⁻¹' O ∧
        |k * (a * height s 0 z + c - θ)| < ε) fun z _ => by
      have hc : Continuous fun w : ℝ × Space 3 => contract s q w.1 w.2 := by
        unfold contract
        fun_prop
      have hc' : Continuous fun w : ℝ × Space 3 => |w.1 * (a * height s 0 w.2 + c - θ)| := by
        have := (contDiff_height s 0).continuous
        fun_prop
      refine ((hc.tendsto (0, z)).eventually ?_).and ((hc'.tendsto (0, z)).eventually
        (eventually_lt_nhds (by simpa using hε)))
      rw [show contract s q ((0 : ℝ), z).1 ((0 : ℝ), z).2 = S.symm q by simp [contract, ← hS]]
      exact hWn
  obtain ⟨k₁, ⟨hk₁W, hk₁h⟩, (hk₁ : 0 < k₁)⟩ :=
    (((hev.and (eventually_le_nhds one_half_pos)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  set k : ℝ → ℝ := fun t => 1 - Real.smoothTransition t * (1 - k₁)
  have hk : ContDiff ℝ ∞ k :=
    contDiff_const.sub (Real.smoothTransition.contDiff.mul contDiff_const)
  have hk0 : ∀ t, 0 < k t := fun t => by
    simp only [k]
    nlinarith [Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t]
  have hk1 : ∀ t, k t ≤ 1 := fun t => by
    simp only [k]
    nlinarith [Real.smoothTransition.nonneg t]
  have hkone : k 1 = k₁ := by simp [k, Real.smoothTransition.one]
  -- the family
  set H : ℝ → W.bordism.carrier → ℝ :=
    fun t x => f x + ψ.source.indicator (fun x => bump s a q (k t) (ψ x)) x with hH
  set K : Set W.bordism.carrier := ψ.symm '' closedBall 0 128
  have hK : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (ψ.continuousOn_symm.mono h.closedBall_subset)).isClosed
  have hKs : K ⊆ ψ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact ψ.map_target (h.closedBall_subset hz)
  have hzero : ∀ t, ∀ x ∉ K, ψ.source.indicator (fun x => bump s a q (k t) (ψ x)) x = 0 :=
    fun t x hx => indicator_apply_eq_zero.2 fun hxs => by_contra fun hb => hx
      ⟨ψ x, mem_closedBall_zero_iff.2 (norm_le_of_flatCoord_mem_shrinkBox hs
        (flatCoord_mem_of_bump_ne_zero hs hq (hk0 t) (hk1 t) hb).2), ψ.left_inv hxs⟩
  have hHs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, ℝ) ∞ (uncurry H) := by
    refine (hf.1.contMDiff.comp contMDiff_snd).add fun p => ?_
    by_cases hp : p.2 ∈ ψ.source
    · -- on the model space the changes are smooth in the time and the point
      obtain ⟨hb, -⟩ := contMDiff_shrinkFamily (n := 3) (M := Space 3)
        (ψ := OpenPartialHomeomorph.refl _) (G := fun _ => (0 : ℝ)) (a := a) hs
        (by
          have h := IsManifold.chart_mem_maximalAtlas (I := 𝓡 4) (n := ∞) (0 : Space 3)
          rwa [chartAt_self_eq] at h)
        (fun z _ => trivial) contMDiff_const hq hk hk0 hk1
      have hb' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞
          fun w : ℝ × Space 3 => bump s a q (k w.1) w.2 := by
        refine hb.congr fun w => ?_
        simp
      refine ((hb'.contMDiffAt).comp p (contMDiffAt_fst.prodMk
        ((h.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hp)).comp p
          contMDiffAt_snd))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (ψ.open_source.mem_nhds hp)] with w hw
      simp [indicator_of_mem hw]
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (hK.isOpen_compl.mem_nhds fun h' => hp (hKs h'))]
        with w hw using hzero _ _ hw
  have hHev : ∀ t, ∀ x ∉ ψ.source, H t =ᶠ[𝓝 x] f := fun t x hx =>
    eventually_of_mem (hK.isOpen_compl.mem_nhds fun h' => hx (hKs h')) fun y hy => by
      simp [hH, hzero t y hy]
  have heq : ∀ t, ∀ x ∈ ψ.source, H t x =
      a * k t * height s 0 (dilate s q (k t) (ψ x)) + (θ + k t * (c - θ)) := fun t x hx => by
    simp only [hH, indicator_of_mem hx, bump, flat_dilate, h.eq_flat x hx, hq0]
    field_simp [(hk0 t).ne', ha.ne']
    ring
  have hsrc : ∀ x ∈ ψ.source, f x ∈ Ioo (0 : ℝ) 1 := fun x hx =>
    hf.1.mem_Ioo_of_isInteriorPoint (hint x hx)
  have hval : ∀ t, ∀ x ∈ ψ.source, H t x ∈ Ioo (0 : ℝ) 1 := fun t x hx => by
    rcases le_or_gt ‖dilate s q (k t) (ψ x)‖ 128 with hz | hz
    · have ht := h.closedBall_subset (mem_closedBall_zero_iff.2 hz)
      have hg01 := hg.1.mem_Ioo_of_isInteriorPoint (hint _ (ψ.map_target ht))
      simp only [h.eq_height _ (ψ.map_target ht), ψ.right_inv ht, mem_Ioo] at hg01
      rw [heq t x hx]
      obtain ⟨u₁, u₂⟩ := hθ01
      constructor <;> nlinarith [hk0 t, hk1 t, hg01.1, hg01.2]
    · have hb : bump s a q (k t) (ψ x) = 0 := by
        rw [bump, height_zero_eq_flat _ (by nlinarith), sub_self, mul_zero]
      simpa [hH, indicator_of_mem hx, hb] using hsrc x hx
  -- the members are ordered heights
  have hloc : ∀ (r : ℝ) (hr : r ≠ 0), ∀ x ∈ ψ.source,
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡 4) ∞ (fun y => dilate s q r (ψ y)) x := fun r hr x hx => by
    let D : Diffeomorph (𝓡 4) (𝓡 4) (Space 3) (Space 3) ∞ :=
      { toEquiv := (dilation s q hr).toEquiv
        contMDiff_toFun := (((contDiff_flatCoord_symm s).comp
          (((contDiff_flatCoord s).sub contDiff_const).const_smul r⁻¹))).contMDiff
        contMDiff_invFun := (((contDiff_flatCoord_symm s).comp
          (((contDiff_flatCoord s).const_smul r).add contDiff_const))).contMDiff }
    exact IsLocalDiffeomorphAt.comp (g := D) _ _ (h.isLocalDiffeomorphAt hx)
      (D.isLocalDiffeomorph _)
  have hmodel : ∀ t, ∀ x ∈ ψ.source, IsCriticalPoint (𝓡∂ 4) (H t) x →
      IsNondegenerateCriticalPointB (𝓡∂ 4) (H t) x ∧
      ∃ u : ℝ, (u = 1 ∨ u = -1) ∧ H t x = θ + k t * (v u - θ) ∧
        morseIndexB (𝓡∂ 4) (H t) x = if u = 1 then j else j + 1 := fun t x hx hc => by
    have hm := isCriticalPoint_iff_model (h := H t) (contDiff_height s 0)
      (hloc _ (hk0 t).ne' x hx) (hint x hx) (mul_pos ha (hk0 t))
      (eventually_of_mem (ψ.open_source.mem_nhds hx) (heq t))
    obtain ⟨u, hu, hzu⟩ := eq_axisPoint_of_isCriticalPoint (hm.1.1 hc)
    obtain ⟨hnd, hidx⟩ := hm.2 (hm.1.1 hc)
    rw [hzu] at hnd hidx
    refine ⟨hnd.2 (hnew u hu).2.1, u, hu, ?_, hidx.trans (morseIndexB_height_axisPoint hj hu)⟩
    rw [heq t x hx, hzu, height_axisPoint _ (sq_eq_one_iff.2 hu), hv]
    ring
  have hord : ∀ t, IsOrdered ⟨W, H t⟩ := fun t => by
    have hfix : ∀ x ∉ ψ.source, H t x = f x := fun x hx => (hHev t x hx).self_of_nhds
    have hends : ∀ r : ℝ, r ∉ Ioo (0 : ℝ) 1 → ∀ x, H t x = r ↔ f x = r := fun r hr x => by
      by_cases hx : x ∈ ψ.source
      · exact ⟨fun e => absurd (e ▸ hval t x hx) hr, fun e => absurd (e ▸ hsrc x hx) hr⟩
      · rw [hfix x hx]
    refine ⟨⟨hHs.comp (contMDiff_const.prodMk contMDiff_id), fun x => ?_,
      fun x => (hends 0 (by simp) x).trans (hf.1.eq_zero_iff x),
      fun x => (hends 1 (by simp) x).trans (hf.1.eq_one_iff x), fun x hc => ?_, fun x hc => ?_⟩,
      fun x hc => ?_⟩
    · by_cases hx : x ∈ ψ.source
      · exact Ioo_subset_Icc_self (hval t x hx)
      · show H t x ∈ _
        rw [hfix x hx]
        exact hf.1.mem_Icc x
    · by_cases hx : x ∈ ψ.source
      · exact hint x hx
      · exact hf.1.isInteriorPoint x
          ((isCriticalPoint_congr_of_eventuallyEq (hHev t x hx)).1 hc)
    · by_cases hx : x ∈ ψ.source
      · exact (hmodel t x hx hc).1
      · exact (isNondegenerateCriticalPoint_congr_of_eventuallyEq (hHev t x hx)).2
          (hf.1.nondegenerate x ((isCriticalPoint_congr_of_eventuallyEq (hHev t x hx)).1 hc))
    · by_cases hx : x ∈ ψ.source
      · obtain ⟨-, u, hu, he, hi⟩ := hmodel t x hx hc
        show (morseIndexB (𝓡∂ 4) (H t) x ≤ 1 → H t x < 1 / 3) ∧
          (morseIndexB (𝓡∂ 4) (H t) x = 2 → 1 / 3 < H t x ∧ H t x < 2 / 3) ∧
          (3 ≤ morseIndexB (𝓡∂ 4) (H t) x → 2 / 3 < H t x)
        rw [hi, he]
        obtain ⟨-, -, l1, l2, l3⟩ := hnew u hu
        obtain ⟨g1, g2, g3⟩ := hθl (if u = 1 then j else j + 1) (by split_ifs <;> simp)
        have hk0' := hk0 t
        have hk1' := hk1 t
        exact ⟨fun e => by nlinarith [g1 e, l1 e],
          fun e => ⟨by nlinarith [(g2 e).1, (l2 e).1], by nlinarith [(g2 e).2, (l2 e).2]⟩,
          fun e => by nlinarith [g3 e, l3 e]⟩
      · show (morseIndexB (𝓡∂ 4) (H t) x ≤ 1 → H t x < 1 / 3) ∧
          (morseIndexB (𝓡∂ 4) (H t) x = 2 → 1 / 3 < H t x ∧ H t x < 2 / 3) ∧
          (3 ≤ morseIndexB (𝓡∂ 4) (H t) x → 2 / 3 < H t x)
        rw [morseIndex_congr_of_eventuallyEq (hHev t x hx), hfix x hx]
        exact hf.2 x ((isCriticalPoint_congr_of_eventuallyEq (hHev t x hx)).1 hc)
  have hH0 : H 0 = g := funext fun x => by
    by_cases hx : x ∈ ψ.source
    · rw [heq 0 x hx, h.eq_height x hx]
      simp [k, Real.smoothTransition.zero, dilate_one, s]
    · rw [(hHev 0 x hx).self_of_nhds, h.eq_outside x hx]
  -- the shrunk chart
  set ψ' := (ψ.restr O).transHomeomorph (dilation s q (k := k₁) hk₁.ne')
  have hsrc' : ψ'.source = ψ.source ∩ O := ψ.restr_source' _ hO
  refine ⟨H, a * k₁, θ + k₁ * (c - θ), ψ', hHs, fun t _ => hord t, hH0,
    ⟨hj, mul_pos ha hk₁, fun x hx => ?_, ?_, ?_, fun z hz => ?_, fun x hx => ?_, fun x hx => ?_,
      fun x hx => ?_⟩, fun x hx => ?_⟩
  · rw [hsrc'] at hx
    exact h.source_subset hx.1
  · exact (((contDiff_flatCoord_symm s).comp
      (((contDiff_flatCoord s).sub contDiff_const).const_smul k₁⁻¹)).contMDiff).comp_contMDiffOn
        (h.contMDiffOn.mono (hsrc'.subset.trans inter_subset_left))
  · refine h.contMDiffOn_symm.comp ((((contDiff_flatCoord_symm s).comp
      (((contDiff_flatCoord s).const_smul k₁).add contDiff_const))).contMDiff.contMDiffOn)
      fun z hz => ?_
    exact ((show contract s q k₁ z ∈ (ψ.restr O).target from hz).1 :)
  · change contract s q k₁ z ∈ (ψ.restr O).target
    simpa [hO.interior_eq] using (hk₁W z hz).1
  · rw [hsrc'] at hx
    change f x = a * k₁ * flat s (dilate s q k₁ (ψ x)) + (θ + k₁ * (c - θ))
    rw [flat_dilate, h.eq_flat x hx.1, hq0]
    field_simp [hk₁.ne', ha.ne']
    ring
  · rw [hsrc'] at hx
    rw [heq 1 x hx.1, hkone]
    rfl
  · rw [hsrc'] at hx
    simp only [hH, add_eq_left, indicator_apply_eq_zero]
    intro hxs
    by_contra hb
    rw [hkone] at hb
    have h46 := (flatCoord_mem_of_bump_ne_zero hs hq hk₁ (by linarith) hb).1
    have := (hk₁W _ (mem_closedBall_zero_iff.2 (h46.trans (by norm_num)))).1.2
    rw [contract, dilate, Homeomorph.apply_symm_apply, smul_smul, mul_inv_cancel₀ hk₁.ne',
      one_smul, sub_add_cancel, Homeomorph.symm_apply_apply, mem_preimage, ψ.left_inv hxs] at this
    exact hx ⟨hxs, this⟩
  · rw [hsrc'] at hx
    refine ⟨hx.2, ?_⟩
    rw [heq 1 x hx.1, hkone]
    rcases le_or_gt ‖dilate s q k₁ (ψ x)‖ 128 with hz | hz
    · refine lt_of_eq_of_lt (congrArg _ ?_) (hk₁W _ (mem_closedBall_zero_iff.2 hz)).2
      ring
    · rw [height_zero_eq_flat _ (by nlinarith), flat_dilate]
      refine lt_of_eq_of_lt (congrArg _ ?_) hx.2
      rw [h.eq_flat x hx.1, hq0]
      field_simp [hk₁.ne', ha.ne']
      ring

end FloerAnalysis.Piece

end
