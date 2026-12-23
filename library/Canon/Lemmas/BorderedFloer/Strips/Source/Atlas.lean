/-
The structure of the source in which a deformed projection is holomorphic.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.Deform
import Canon.Lemmas.RiemannSurface.Recoordinatisation

/-!
# The sources of the deformed maps

For small parameters a deformed map to the strip is, off small discs where it is holomorphic, a
local diffeomorphism that respects the two lines.  So the smooth surface carries a second structure
of Riemann surface with boundary in which the deformed map is holomorphic, and in it the deformed
map is again a map to the strip with the same punctures.

## Main results

* `BorderedFloer.Strips.DeformationData.eventually_regular`: the conjugate derivative is small.
* `BorderedFloer.Strips.DeformationData.eventually_exists_adapted`: the structures.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric StableMappingClass.Moduli

noncomputable section

namespace StripCover.IsStripMap

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [T2Space X]
  {v : X → ℂ} {P Q : Set X}

/-- The points over a compact set of the plane form a closed set. -/
theorem isClosed_setOf_mem_of_isCompact (hv : IsStripMap v P Q) {K : Set ℂ} (hK : IsCompact K) :
    IsClosed {p | p ∉ P ∪ Q ∧ v p ∈ K} := by
  obtain ⟨R, hR⟩ := hK.bddAbove_image Complex.continuous_im.abs.continuousOn
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  by_cases hpq : p ∈ P ∪ Q
  · have hev : ∀ᶠ r in 𝓝[≠] p, R < |(v r).im| := by
      rcases hpq with h | h
      · filter_upwards [(hv.tendsto_bot p h).eventually_lt_atBot (-|R|)] with r hr
        linarith [le_abs_self R, neg_le_abs (v r).im]
      · filter_upwards [(hv.tendsto_top p h).eventually_gt_atTop |R|] with r hr
        linarith [le_abs_self R, le_abs_self (v r).im]
    filter_upwards [eventually_nhdsWithin_iff.1 hev] with r hr
    rintro ⟨hrpq, hrK⟩
    by_cases hrp : r = p
    · exact hrpq (hrp ▸ hpq)
    · exact (hr hrp).not_ge (hR ⟨v r, hrK, rfl⟩)
  · have hnK : v p ∉ K := fun h => hp ⟨hpq, h⟩
    filter_upwards [(hv.continuousOn.continuousAt
      (hv.finite.isClosed.isOpen_compl.mem_nhds hpq)).eventually
        (hK.isClosed.isOpen_compl.mem_nhds hnK)] with r hr
    exact fun h => hr h.2

end StripCover.IsStripMap

namespace BorderedFloer.Strips

open EuclideanHalfSpace DiscBranchedCover BorderedRiemannSurface

/-- A map with conjugate derivative less than the derivative has injective real derivative. -/
theorem injective_fderiv_of_norm_lt {f : ℂ → ℂ} {z : ℂ}
    (h : ‖wirtingerBar f z‖ < ‖wirtinger f z‖) : Function.Injective (fderiv ℝ f z) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_apply_eq] at hv
  by_contra hne
  have h1 := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left hv)
  simp only [norm_neg, norm_mul, Complex.norm_conj] at h1
  exact h.ne' (mul_right_cancel₀ (norm_ne_zero_iff.2 hne) h1)

/-- A holomorphic change of coordinates keeps the conjugate derivative less than the derivative. -/
theorem norm_wirtingerBar_comp_lt {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (g z))
    (hg : DifferentiableAt ℂ g z) (hg' : deriv g z ≠ 0)
    (h : ‖wirtingerBar f (g z)‖ < ‖wirtinger f (g z)‖) :
    ‖wirtingerBar (f ∘ g) z‖ < ‖wirtinger (f ∘ g) z‖ := by
  obtain ⟨h1, h2⟩ := wirtinger_of_differentiableAt hg
  obtain ⟨h3, h4⟩ := wirtinger_comp hf (hg.restrictScalars ℝ)
  rw [h3, h4, h1, h2, mul_zero, zero_add, map_zero, mul_zero, add_zero, norm_mul, norm_mul,
    Complex.norm_conj]
  exact mul_lt_mul_of_pos_right h (norm_pos_iff.2 hg')

namespace DeformationData

variable {X : Type*} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  {v : X → ℂ} {ι κ : Type*} [Fintype ι] [Fintype κ] (D : DeformationData v ι κ)

/-- The parameters for which both models are regular. -/
def IsRegular (b : D.Parameter) : Prop :=
  (∀ i z, (D.cut i).rIn ≤ ‖z‖ → ‖wirtingerBar (unfolding (D.cut i) (D.order i) (b.1 i)) z‖ <
    ‖wirtinger (unfolding (D.cut i) (D.order i) (b.1 i)) z‖) ∧
  ∀ w, ‖wirtingerBar (heightShift D.bump b.2) w‖ < ‖wirtinger (heightShift D.bump b.2) w‖

/-- Small parameters are regular. -/
theorem eventually_regular : ∀ᶠ b in 𝓝 0, D.IsRegular b := by
  refine (eventually_all.2 fun i => ?_).and ?_
  · filter_upwards [((continuous_apply i).comp continuous_fst).tendsto' (0 : D.Parameter) 0 rfl
      |>.eventually (eventually_regular_unfolding (D.cut i) (D.order_pos i))] with b hb z hz
    exact (le_mul_of_one_le_left (norm_nonneg _) one_le_two).trans_lt (hb z hz)
  · filter_upwards [continuous_snd.tendsto' (0 : D.Parameter) 0 rfl
      |>.eventually (eventually_regular_heightShift D.bump)] with b hb w
    exact (le_mul_of_one_le_left (norm_nonneg _) one_le_two).trans_lt (hb w)

/-- The inner discs, on which the deformed maps are holomorphic. -/
def inner : Set X := ⋃ i, (D.disc i).source ∩ D.disc i ⁻¹' ball 0 (D.cut i).rIn

omit [Fintype ι] [Fintype κ] in
/-- The inner discs are open. -/
theorem isOpen_inner : IsOpen D.inner :=
  isOpen_iUnion fun i => (D.disc i).isOpen_inter_preimage isOpen_ball

omit [Fintype ι] [Fintype κ] in
/-- A point of a disc off the inner discs has a coordinate off the inner disc. -/
theorem rIn_le_norm_disc {i : ι} {p : X} (hp : p ∈ (D.disc i).source) (h : p ∉ D.inner) :
    (D.cut i).rIn ≤ ‖D.disc i p‖ := by
  by_contra hlt
  exact h (mem_iUnion.2 ⟨i, hp, mem_ball_zero_iff.2 (not_le.1 hlt)⟩)

variable [BorderedRiemannSurface X] {P Q : Set X}

omit [Fintype ι] [BorderedRiemannSurface X] in
/-- On the inner discs the deformed map is holomorphic. -/
theorem differentiableAt_deform_inner (b : D.Parameter)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {z : ℂ} (hz : 0 < z.im)
    (ht : ofComplex z ∈ e.target) (hp : param e z ∈ D.inner) :
    DifferentiableAt ℂ (fun w => D.deform b (param e w)) z := by
  obtain ⟨i, hi, hball⟩ := mem_iUnion.1 hp
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (D.eventually_deform_eq_unfolding b ht hi)
  exact (((differentiableOn_unfolding (D.cut i) (b.1 i)).differentiableAt
    (isOpen_ball.mem_nhds hball)).comp z (D.holomorphic i e he z hz ht hi).1).const_add _

/-- Off the inner discs the conjugate derivative of a deformed map is less than the derivative. -/
theorem norm_wirtingerBar_deform_lt (hv : StripCover.IsStripMap v P Q) {b : D.Parameter}
    (hb : D.IsRegular b) {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {z : ℂ} (hz : 0 < z.im)
    (ht : ofComplex z ∈ e.target) (hp : param e z ∉ D.inner) :
    ‖wirtingerBar (fun w => D.deform b (param e w)) z‖ <
      ‖wirtinger (fun w => D.deform b (param e w)) z‖ := by
  by_cases hex : ∃ i, param e z ∈ (D.disc i).source
  · obtain ⟨i, hi⟩ := hex
    obtain ⟨hφ, hφ'⟩ := D.holomorphic i e he z hz ht hi
    have hu : DifferentiableAt ℝ (unfolding (D.cut i) (D.order i) (b.1 i))
        (D.disc i (param e z)) :=
      ((contDiff_unfolding (D.cut i)).comp ((contDiff_const (c := b.1 i)).prodMk
        contDiff_id)).differentiable (by simp) _
    have h := norm_wirtingerBar_comp_lt hu hφ hφ' (hb.1 i _ (D.rIn_le_norm_disc hi hp))
    obtain ⟨h1, h2⟩ := wirtinger_congr (D.eventually_deform_eq_unfolding b ht hi)
    have hcomp : DifferentiableAt ℝ
        (fun w => unfolding (D.cut i) (D.order i) (b.1 i) (D.disc i (param e w))) z := by
      simpa only [Function.comp_def] using DifferentiableAt.comp
        (g := unfolding (D.cut i) (D.order i) (b.1 i)) z hu (hφ.restrictScalars ℝ)
    obtain ⟨h3, h4⟩ := wirtinger_add (f := fun _ => D.value i)
      (g := fun w => unfolding (D.cut i) (D.order i) (b.1 i) (D.disc i (param e w))) (z := z)
      (differentiableAt_const _) hcomp
    obtain ⟨h5, h6⟩ := wirtinger_of_differentiableAt (f := fun _ : ℂ => D.value i) (z := z)
      (differentiableAt_const _)
    rw [h1, h2, h3, h4, h5, h6, deriv_const, zero_add, zero_add]
    exact h
  · have hcore : param e z ∈ (⋃ i, D.core i)ᶜ := by
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact fun i h => hex ⟨i, D.core_subset i h⟩
    have hev : (fun w => D.deform b (param e w)) =ᶠ[𝓝 z]
        heightShift D.bump b.2 ∘ fun w => v (param e w) := by
      filter_upwards [((continuousOn_param e).continuousAt
        ((isOpen_preimage_target e).mem_nhds ht)).eventually
          (D.isClosed_iUnion_core.isOpen_compl.mem_nhds hcore)] with w hw
      exact D.deform_of_notMem_core b fun i h => hw (mem_iUnion.2 ⟨i, h⟩)
    have hvz : DifferentiableAt ℂ (fun w => v (param e w)) z :=
      (hv.holomorphic e he).differentiableAt (((isOpen_lt continuous_const
        Complex.continuous_im).inter (isOpen_preimage_target e)).mem_nhds ⟨hz, ht⟩)
    have hv' : deriv (fun w => v (param e w)) z ≠ 0 := fun h0 => by
      obtain ⟨i, hi, -⟩ := D.critical e he z hz ht h0
      exact hex ⟨i, hi⟩
    obtain ⟨h1, h2⟩ := wirtinger_congr hev
    rw [h1, h2]
    exact norm_wirtingerBar_comp_lt (((contDiff_heightShift D.bump).comp
      ((contDiff_const (c := b.2)).prodMk contDiff_id)).differentiable (by simp) _) hvz hv'
      (hb.2 _)

/-- For small parameters the deformed maps send the interior inside the strip. -/
theorem eventually_re_deform_mem_Ioo (hv : StripCover.IsStripMap v P Q) :
    ∀ᶠ b in 𝓝 (0 : D.Parameter), ∀ p ∉ (𝓡∂ 2).boundary X,
      (D.deform b p).re ∈ Ioo (0 : ℝ) 1 := by
  have hcore : ∀ i, ∀ᶠ b in 𝓝 (0 : D.Parameter), ∀ p ∈ D.core i,
      (D.deform b p).re ∈ Ioo (0 : ℝ) 1 := fun i => by
    have hKc : IsCompact (v '' D.core i) := (D.isCompact_core i).image_of_continuousOn
      (hv.continuousOn.mono fun p hp h =>
        D.inside i p (D.core_subset i hp) (hv.subset_boundary h))
    have hsub : v '' D.core i ⊆ Complex.re ⁻¹' Ioo (0 : ℝ) 1 :=
      image_subset_iff.2 fun p hp => hv.re_mem_Ioo (D.inside i p (D.core_subset i hp))
    obtain ⟨δ, hδ, hδsub⟩ := hKc.exists_cthickening_subset_open
      (isOpen_Ioo.preimage Complex.continuous_re) hsub
    filter_upwards [((continuous_apply i).comp continuous_fst).tendsto' (0 : D.Parameter) 0 rfl
      |>.eventually (eventually_dist_unfolding_le (D.cut i) hδ)] with b hb p hp
    have hp' := D.core_subset i hp
    rw [D.deform_of_mem b hp']
    refine hδsub (mem_cthickening_of_dist_le _ (v p) _ _ ⟨p, hp, rfl⟩ ?_)
    rw [D.eq_pow i p hp', dist_add_left]
    exact hb _
  filter_upwards [eventually_all.2 hcore] with b hb p hp
  by_cases h : ∃ i, p ∈ D.core i
  · exact hb _ p h.choose_spec
  · rw [D.deform_of_notMem_core b fun i hi => h ⟨i, hi⟩, re_heightShift]
    exact hv.re_mem_Ioo hp

/-- For small parameters the deformed maps stay over the strip. -/
theorem eventually_re_deform_mem (hv : StripCover.IsStripMap v P Q) :
    ∀ᶠ b in 𝓝 (0 : D.Parameter), ∀ p ∉ P ∪ Q, (D.deform b p).re ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [D.eventually_re_deform_mem_Ioo hv] with b hb p hp
  by_cases h : p ∈ (𝓡∂ 2).boundary X
  · rw [D.deform_of_notMem_core b fun i hi => D.inside i p (D.core_subset i hi) h, re_heightShift]
    exact hv.strip p hp
  · exact Ioo_subset_Icc_self (hb p h)

/-- Off the cores and off the preimages of the discs of the plane the deformed maps are
holomorphic. -/
theorem differentiableAt_deform_of_notMem {b : D.Parameter}
    (hv : StripCover.IsStripMap v P Q) {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {z : ℂ} (hz : 0 < z.im)
    (ht : ofComplex z ∈ e.target)
    (hp : param e z ∈ ((⋃ i, D.core i) ∪
      {p | p ∉ P ∪ Q ∧ v p ∈ ⋃ l, closedBall (D.centre l) (D.bump l).rOut})ᶜ) :
    DifferentiableAt ℂ (fun w => D.deform b (param e w)) z := by
  have hop : IsOpen ((⋃ i, D.core i) ∪
      {p | p ∉ P ∪ Q ∧ v p ∈ ⋃ l, closedBall (D.centre l) (D.bump l).rOut})ᶜ :=
    (D.isClosed_iUnion_core.union (hv.isClosed_setOf_mem_of_isCompact
      (isCompact_iUnion fun l => isCompact_closedBall _ _))).isOpen_compl
  refine DifferentiableAt.congr_of_eventuallyEq ((hv.holomorphic e he).differentiableAt
    (((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_preimage_target e)).mem_nhds ⟨hz, ht⟩)) ?_
  filter_upwards [((continuousOn_param e).continuousAt
    ((isOpen_preimage_target e).mem_nhds ht)).eventually (hop.mem_nhds hp),
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz,
    (isOpen_preimage_target e).mem_nhds ht] with w hw hwi hwt
  refine D.deform_eq_self b (fun i h => hw (.inl (mem_iUnion.2 ⟨i, h⟩))) fun l => ?_
  by_contra hlt
  refine hw (.inr ⟨fun h => hwi.ne' ?_, mem_iUnion.2 ⟨l, mem_closedBall.2 (not_le.1 hlt).le⟩⟩)
  have h1 := (coord_im_eq_zero_iff he (param_mem_source e ⟨hwi.le, hwt⟩)).2 (hv.subset_boundary h)
  rwa [coord_param e ⟨hwi.le, hwt⟩] at h1

/-- At a point where it is regular a deformed map is, after an affine change, a coordinate of the
half-plane. -/
theorem exists_halfPlane_coordinate (hv : StripCover.IsStripMap v P Q) {b : D.Parameter}
    (hb : D.IsRegular b) {p : X} (hp : p ∉ P ∪ Q) (hpi : p ∉ D.inner) :
    ∃ e ∈ atlas (EuclideanHalfSpace 2) X, p ∈ e.source ∧
      ∃ Θ : OpenPartialHomeomorph ℂ ℂ, coord e p ∈ Θ.source ∧
        (∀ z ∈ Θ.source, 0 ≤ (Θ z).im ↔ 0 ≤ z.im) ∧ ContDiffOn ℝ ∞ Θ Θ.source ∧
        ContDiffOn ℝ ∞ Θ.symm Θ.target ∧ ∃ a c : ℂ, a ≠ 0 ∧
          ∀ z ∈ Θ.source, z ∈ half e → Θ z = a * D.deform b (param e z) + c := by
  set e := chartAt (EuclideanHalfSpace 2) p
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ p
  have hpe : p ∈ e.source := mem_chart_source _ p
  refine ⟨e, he, hpe, ?_⟩
  set x := coord e p
  have hx : x ∈ half e := coord_mem_half e hpe
  have hxp : param e x = p := param_coord e hpe
  by_cases hbd : p ∈ (𝓡∂ 2).boundary X
  · -- at a boundary point through the reflection
    obtain ⟨r, hr, V, a, ha, hV, hVv, hV'⟩ := hv.exists_boundary_extension he hpe hbd hp
    set s := (v p).re
    set σ : ℝ := 2 * s - 1 with hσ
    have hs01 : s = 0 ∨ s = 1 := hv.boundary p hbd hp
    have hσ2 : σ * σ = 1 := by rcases hs01 with h | h <;> rw [hσ, h] <;> norm_num
    have hx0 : x.im = 0 := (coord_im_eq_zero_iff he hpe).2 hbd
    have hVx : V x = v p := by
      rw [(hVv x (mem_ball_self hr) hx.1).2.2, hxp]
    set Ψ := heightShift D.bump b.2
    have hΨ : ContDiff ℝ ∞ Ψ :=
      (contDiff_heightShift D.bump).comp ((contDiff_const (c := b.2)).prodMk contDiff_id)
    set k : ℂ := -((σ : ℂ) * Complex.I)
    have hk : k ≠ 0 := by
      simp [k, show σ ≠ 0 from fun h => by simp [h] at hσ2]
    set G : ℂ → ℂ := fun z => k * Ψ (V z) + -(k * (s : ℂ))
    have hVr : ContDiffOn ℝ ∞ V (ball x r) := (hV.contDiffOn isOpen_ball).restrict_scalars ℝ
    set U : Set ℂ := (ball x r ∩ V ⁻¹' {w | |w.re - s| < 1}) ∩
      (ofComplex ⁻¹' e.target ∩ param e ⁻¹' (⋃ i, D.core i)ᶜ)
    have hU : IsOpen U :=
      (hV.continuousOn.isOpen_inter_preimage isOpen_ball
        (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const)).inter
        ((continuousOn_param e).isOpen_inter_preimage (isOpen_preimage_target e)
          D.isClosed_iUnion_core.isOpen_compl)
    have hxU : x ∈ U := by
      refine ⟨⟨mem_ball_self hr, by simp [hVx, s]⟩, hx.2, ?_⟩
      simp only [mem_preimage, hxp, mem_compl_iff, mem_iUnion, not_exists]
      exact fun i h => D.inside i p (D.core_subset i h) hbd
    have hG : ContDiffOn ℝ ∞ G U := (contDiffOn_const.mul
      (hΨ.comp_contDiffOn (hVr.mono fun z hz => hz.1.1))).add contDiffOn_const
    have hval : ∀ z ∈ U, z ∈ half e → G z = k * D.deform b (param e z) + -(k * (s : ℂ)) :=
      fun z hz hzh => by
        simp only [G, Ψ, (hVv z hz.1.1 hzh.1).2.2,
          D.deform_of_notMem_core b fun i h => hz.2.2 (mem_iUnion.2 ⟨i, h⟩)]
    have himG : ∀ z, (G z).im = -σ * ((V z).re - s) := fun z => by
      simp [G, k, Ψ]
      ring
    have hreal : ∀ z ∈ U, z.im = 0 → (G z).im = 0 := fun z hz h0 => by
      obtain ⟨hzh, hzp, hzV⟩ := hVv z hz.1.1 h0.ge
      have hb' : param e z ∈ (𝓡∂ 2).boundary X :=
        (coord_im_eq_zero_iff he (param_mem_source e hzh)).1 (by rw [coord_param e hzh]; exact h0)
      have hzs : |(v (param e z)).re - s| < 1 := by rw [← hzV]; exact hz.1.2
      have h2 : (v (param e z)).re = s := by
        rcases hv.boundary _ hb' hzp with h1 | h1 <;> rcases hs01 with h2 | h2 <;>
          simp only [h1, h2] at hzs ⊢ <;> norm_num at hzs
      rw [himG, hzV, h2, sub_self, mul_zero]
    have hd : ∀ w : ℂ, fderiv ℝ G x w =
        k * fderiv ℝ Ψ (v p) ((((σ * a : ℝ) : ℂ) * Complex.I) * w) := fun w => by
      have h1 := hV'.hasFDerivAt.restrictScalars ℝ
      have h2 : HasFDerivAt Ψ (fderiv ℝ Ψ (v p)) (V x) := by
        rw [hVx]
        exact (hΨ.differentiable (by simp) _).hasFDerivAt
      have h3 : HasFDerivAt G _ x := ((h2.comp x h1).const_mul k).add_const _
      rw [h3.fderiv]
      simp [mul_comm]
    have hinjΨ := injective_fderiv_of_norm_lt (hb.2 (v p))
    have hinj : Function.Injective (fderiv ℝ G x) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      rw [hd] at hw
      have h1 := (injective_iff_map_eq_zero _).1 hinjΨ _ ((mul_eq_zero.1 hw).resolve_left hk)
      have hne : ((σ * a : ℝ) : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero
          (fun h => by simp [h] at hσ2) ha.ne')) Complex.I_ne_zero
      exact (mul_eq_zero.1 h1).resolve_left hne
    have hre : ∀ w, (fderiv ℝ Ψ (v p) w).re = w.re := fun w => by
      have h1 := Complex.reCLM.hasFDerivAt.comp (v p)
        (hΨ.differentiable (by simp) (v p)).hasFDerivAt
      have h2 : (Complex.re ∘ Ψ) = Complex.re := funext fun u => re_heightShift _ _ _
      rw [show (⇑Complex.reCLM ∘ Ψ) = ⇑Complex.reCLM from h2] at h1
      exact congrArg (fun L : ℂ →L[ℝ] ℝ => L w) (h1.unique Complex.reCLM.hasFDerivAt)
    have hup : 0 < (fderiv ℝ G x Complex.I).im := by
      rw [hd]
      simp only [k, Complex.neg_im, Complex.mul_im, neg_mul, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, hre]
      nlinarith
    obtain ⟨Θ, hxΘ, hΘU, hΘG, hsign, hc, hc'⟩ :=
      Complex.exists_openPartialHomeomorph_halfPlane hU hxU hG hinj hreal hx0 hup
    exact ⟨Θ, hxΘ, hsign, hc, hc', k, _, hk,
      fun z hz hzh => (hΘG hz).trans (hval z (hΘU hz) hzh)⟩
  · -- inside
    have hxpos : 0 < x.im := (coord_im_nonneg e p).lt_of_ne' fun h =>
      hbd ((coord_im_eq_zero_iff he hpe).1 h)
    obtain ⟨O, hO, hxO, F, hF, hFd⟩ := D.exists_smooth_extension hv he hx (by rwa [hxp])
    set c : ℂ := Complex.I * ((|(D.deform b p).im| + 1 : ℝ) : ℂ)
    set G : ℂ → ℂ := fun z => 1 * D.deform b (param e z) + c
    have hG : ContDiffOn ℝ ∞ G (O ∩ {z | 0 < z.im}) := by
      refine (contDiffOn_const.mul ?_).add contDiffOn_const
      refine (hF.comp (f := fun z => (b, z)) (contDiff_const.prodMk contDiff_id).contDiffOn
        fun z hz => ⟨mem_univ _, hz.1⟩).congr fun z hz => ?_
      exact ((hFd z hz.1 (le_of_lt hz.2)).2.2 b).symm
    set U : Set ℂ := (O ∩ {z | 0 < z.im}) ∩ G ⁻¹' {w | 0 < w.im}
    have hU : IsOpen U := hG.continuousOn.isOpen_inter_preimage
      (hO.inter (isOpen_lt continuous_const Complex.continuous_im))
      (isOpen_lt continuous_const Complex.continuous_im)
    have hxU : x ∈ U := by
      refine ⟨⟨hxO, hxpos⟩, ?_⟩
      show 0 < (G x).im
      simp only [G, c, hxp, one_mul, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_add]
      linarith [neg_abs_le (D.deform b p).im]
    have hinj : Function.Injective (fderiv ℝ G x) := by
      have h := injective_fderiv_of_norm_lt
        (D.norm_wirtingerBar_deform_lt hv hb he hxpos hx.2 (by rwa [hxp]))
      simpa [G] using h
    obtain ⟨Θ, hxΘ, hΘU, hΘG, hc, hc'⟩ :=
      Complex.exists_openPartialHomeomorph_of_injective_fderiv hU hxU (hG.mono inter_subset_left)
        hinj
    refine ⟨Θ, hxΘ, fun z hz => ?_, hc, hc', 1, c, one_ne_zero, fun z hz _ => hΘG hz⟩
    rw [hΘG hz]
    exact iff_of_true (le_of_lt (hΘU hz).2) (le_of_lt (hΘU hz).1.2)

/-- **The sources of the deformed maps.** For small parameters there is a second structure of
Riemann surface with boundary on the source in which the deformed map is holomorphic, and in it
the deformed map is a map to the strip with the same punctures. -/
theorem eventually_exists_adapted (hv : StripCover.IsStripMap v P Q) :
    ∀ᶠ b in 𝓝 (0 : D.Parameter), let w := D.deform b
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        IsAdapted C (cy := cs) w ∧ @StripCover.IsStripMap X _ C w P Q := by
  filter_upwards [D.eventually_regular, D.eventually_re_deform_mem hv] with b hb hstrip
  set B : Set X := (⋃ i, D.core i) ∪
    {p | p ∉ P ∪ Q ∧ v p ∈ ⋃ l, closedBall (D.centre l) (D.bump l).rOut}
  have hB : IsClosed B := D.isClosed_iUnion_core.union (hv.isClosed_setOf_mem_of_isCompact
    (isCompact_iUnion fun l => isCompact_closedBall _ _))
  -- near the punctures nothing changes
  have hnear : ∀ q ∈ P ∪ Q, ∀ᶠ r in 𝓝[≠] q, D.deform b r = v r := fun q hq => by
    have hqB : q ∈ Bᶜ := by
      rintro (h | h)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact D.inside i q (D.core_subset i hi) (hv.subset_boundary hq)
      · exact h.1 hq
    have hfree : ∀ᶠ r in 𝓝[≠] q, r ∉ P ∪ Q := mem_nhdsWithin.2 ⟨((P ∪ Q) \ {q})ᶜ,
      (hv.finite.subset sdiff_subset).isClosed.isOpen_compl, fun h => h.2 rfl,
      fun r hr h => hr.1 ⟨h, hr.2⟩⟩
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hB.isOpen_compl.mem_nhds hqB),
      hfree] with r hr hrf
    refine D.deform_eq_self b (fun i h => hr (.inl (mem_iUnion.2 ⟨i, h⟩))) fun l => ?_
    by_contra hlt
    exact hr (.inr ⟨hrf, mem_iUnion.2 ⟨l, mem_closedBall.2 (not_le.1 hlt).le⟩⟩)
  have hcont : ContinuousOn (D.deform b) (P ∪ Q)ᶜ := by
    intro q hq
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hex : ∃ i, q ∈ (D.disc i).source
    · obtain ⟨i, hi⟩ := hex
      refine ContinuousAt.congr (f := fun r =>
        D.value i + unfolding (D.cut i) (D.order i) (b.1 i) (D.disc i r)) ?_ ?_
      · exact continuousAt_const.add (((contDiff_unfolding (D.cut i)).continuous.comp
          (continuous_const.prodMk continuous_id)).continuousAt.comp
            ((D.disc i).continuousAt hi))
      · filter_upwards [(D.disc i).open_source.mem_nhds hi] with r hr
        exact (D.deform_of_mem b hr).symm
    · have hq' : q ∈ (⋃ i, D.core i)ᶜ := by
        simp only [mem_compl_iff, mem_iUnion, not_exists]
        exact fun i h => hex ⟨i, D.core_subset i h⟩
      refine ContinuousAt.congr (f := fun r => heightShift D.bump b.2 (v r)) ?_ ?_
      · exact ((contDiff_heightShift D.bump).continuous.comp
          (continuous_const.prodMk continuous_id)).continuousAt.comp
            (hv.continuousOn.continuousAt (hv.finite.isClosed.isOpen_compl.mem_nhds hq))
      · filter_upwards [D.isClosed_iUnion_core.isOpen_compl.mem_nhds hq'] with r hr
        exact (D.deform_of_notMem_core b fun i h => hr (mem_iUnion.2 ⟨i, h⟩)).symm
  have hline : ∀ q ∈ (𝓡∂ 2).boundary X, q ∉ P ∪ Q →
      (D.deform b q).re = 0 ∨ (D.deform b q).re = 1 := fun q hq hq' => by
    rw [D.deform_of_mem_boundary b hq, re_heightShift]
    exact hv.boundary q hq hq'
  have hbot : ∀ q ∈ P, Tendsto (fun r => (D.deform b r).im) (𝓝[≠] q) atBot := fun q hq =>
    (hv.tendsto_bot q hq).congr' (by filter_upwards [hnear q (.inl hq)] with r hr using by rw [hr])
  have htop : ∀ q ∈ Q, Tendsto (fun r => (D.deform b r).im) (𝓝[≠] q) atTop := fun q hq =>
    (hv.tendsto_top q hq).congr' (by filter_upwards [hnear q (.inr hq)] with r hr using by rw [hr])
  have hsub := hv.subset_boundary
  have hfin := hv.finite
  have hdisj := hv.disjoint
  have hmeets := hv.meets
  have hM : IsManifold (𝓡∂ 2) ∞ X := inferInstance
  obtain ⟨C, hC⟩ := exists_isAdapted (f := D.deform b) (O := D.inner ∪ Bᶜ)
    (D.isOpen_inner.union hB.isOpen_compl)
    (fun e he z hz => by
      rcases hz.2.2 with h | h
      · exact (D.differentiableAt_deform_inner b he hz.1 hz.2.1 h).differentiableWithinAt
      · exact (D.differentiableAt_deform_of_notMem hv he hz.1 hz.2.1 h).differentiableWithinAt)
    fun p hp => by
      have hpi : p ∉ D.inner := fun h => hp (.inl h)
      refine D.exists_halfPlane_coordinate hv hb ?_ hpi
      rcases not_not.1 fun h => hp (.inr h) with h | h
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact fun h' => D.inside i p (D.core_subset i hi) (hv.subset_boundary h')
      · exact h.1
  have hiff := @IsAdapted.mem_boundary_iff X _ C cs hM _ hC
  exact ⟨C, hC, @StripCover.IsStripMap.mk X _ C _ P Q hfin
    (fun q hq => (hiff q).2 (hsub hq)) hdisj hcont
    (@IsAdapted.holomorphic X _ C cs _ hC) hstrip
    (fun q hq => hline q ((hiff q).1 hq)) hbot htop hmeets⟩

end DeformationData

end BorderedFloer.Strips
