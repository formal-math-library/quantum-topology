/-
A quartic section of the model of a stabilised diagram.
-/
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.IND.IndexFormula
import Canon.Lemmas.FloerAnalysis.Stab.DiscReplace
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram
import Canon.Lemmas.FloerAnalysis.Stab.ModelPoints

/-!
# A quartic section of the model

A section of the fourth power of the tangent bundle of a diagram, positive along the lower circles
and turned by a phase along the upper ones, gives one of the model: outside the disc of the
connected sum it is the old one, on the torus it is constant, and in the neck it has eight zeros
of sign `-1` in addition.  They stand for the drop by two of the Euler characteristic of the
region of the connected sum.

## Main results

* `FloerAnalysis.Stab.exists_modelSection`: the section.
-/

noncomputable section

open Set Filter Metric HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology Real

namespace FloerAnalysis.Stab

open BoundaryCoordinates IND

/-- Changes of charts of the torus are translations. -/
theorem deriv_torus_change {q y : AngleTorus} (hy : y ∈ (chartAt ℂ q).source) :
    deriv (chartAt ℂ q ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) = 1 := by
  set s : ℂ := ((y.1 : ℂ).arg : ℂ) + ((y.2 : ℂ).arg : ℂ) * Complex.I with hs
  have hsymm : ∀ z : ℂ, (chartAt ℂ y).symm z = AngleTorus.proj (z + s) :=
    AngleTorus.chart_symm_eq_proj y
  have h0 : AngleTorus.proj (chartAt ℂ y y + s) = y := by
    rw [← hsymm, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
  obtain ⟨k, hk⟩ := AngleTorus.eventually_chartAt_proj q (chartAt ℂ y y + s) (h0.symm ▸ hy)
  refine (((hasDerivAt_id _).add_const (s + k)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually hk] with z
    (hz : chartAt ℂ q (AngleTorus.proj (z + s)) = z + s + k)
  rw [Function.comp_apply, hsymm, hz, add_assoc]
  rfl

/-- A constant section of the torus is constant in every chart. -/
theorem quarticComponent_torus_const (τ : ℂ) {q y : AngleTorus} (hy : y ∈ (chartAt ℂ q).source) :
    quarticComponent (fun _ => τ) (chartAt ℂ q) y = τ := by
  rw [quarticComponent, deriv_torus_change hy, one_pow, one_mul]

/-- In the coordinate at the puncture the constant `1 / 256` is one. -/
theorem quarticComponent_torusCoord {y : AngleTorus} (hy : y ∈ (torusCoordinates.coord 0).source) :
    quarticComponent (fun _ => (1 / 256 : ℂ)) (torusCoordinates.coord 0) y = 1 := by
  have hyc : y ∈ (chartAt ℂ torusCenter).source :=
    ((mem_scaledChart_source _ _ _ y).1 hy).1
  have h : HasDerivAt (torusCoordinates.coord 0 ∘ (chartAt ℂ y).symm) (4 * 1) (chartAt ℂ y y) := by
    have hd := (ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas y)
      (IsManifold.chart_mem_maximalAtlas torusCenter) (mem_chart_source ℂ y) hyc).hasDerivAt
    rw [deriv_torus_change hyc] at hd
    exact (hd.sub_const 0).const_mul 4
  rw [quarticComponent, h.deriv]
  norm_num

/-- The horizontal and the vertical direction make a right angle. -/
theorem lineAngle_one_I : lineAngle 1 Complex.I = π / 2 := by
  rw [lineAngle, div_one, if_pos (by simp), Complex.arg_I]

variable (D : PointedDiagram) (c : BoundaryCoordinates D.Surface 1)
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))

include hc hdis in
/-- **A quartic section of the model**, from one of the diagram: the signed sum over its zeros
of a function that extends one of the diagram that is constant on the disc is the old sum less
eight times the value on the disc. -/
theorem exists_modelSection {σ : D.Surface → ℂ}
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface,
      ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset D.Surface} {sgn : D.Surface → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hσa : ∀ k t, ∃ r : ℝ, 0 < r ∧ σ (D.lower k t) = r * velocity (D.lower k) t ^ 4)
    {ψ : D.Surface → ℝ} (hψ : ∀ k, Continuous fun t => ψ (D.upper k t))
    (hσb : ∀ k t, ∃ r : ℝ, 0 < r ∧
      σ (D.upper k t) = r * velocity (D.upper k) t ^ 4 * Complex.exp (ψ (D.upper k t) * Complex.I))
    (hψX : ∀ i j s t, D.lower i s = D.upper j t →
      ψ (D.upper j t) = 2 * π - 4 * lineAngle (velocity (D.lower i) s) (velocity (D.upper j) t)) :
    ∃ (σ' : ModelSurface c → ℂ) (Z' : Finset (ModelSurface c)) (sgn' : ModelSurface c → ℤ)
      (ψ' : ModelSurface c → ℝ),
      (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (ModelSurface c),
        ContinuousOn (quarticComponent σ' φ) φ.source) ∧
      (∀ p, σ' p = 0 ↔ p ∈ Z') ∧
      (∀ q ∈ Z', (sgn' q = 1 ∨ sgn' q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
        HasFDerivAt (fun z => quarticComponent σ' (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
          (chartAt ℂ q q) ∧ 0 < sgn' q * L.det) ∧
      (∀ k t, ∃ r : ℝ, 0 < r ∧ σ' (modelCircles D c D.lower torusLower k t) =
        r * velocity (modelCircles D c D.lower torusLower k) t ^ 4) ∧
      (∀ k, Continuous fun t => ψ' (modelCircles D c D.upper torusUpper k t)) ∧
      (∀ k t, ∃ r : ℝ, 0 < r ∧ σ' (modelCircles D c D.upper torusUpper k t) =
        r * velocity (modelCircles D c D.upper torusUpper k) t ^ 4 *
          Complex.exp (ψ' (modelCircles D c D.upper torusUpper k t) * Complex.I)) ∧
      (∀ i j s t, modelCircles D c D.lower torusLower i s =
          modelCircles D c D.upper torusUpper j t →
        ψ' (modelCircles D c D.upper torusUpper j t) = 2 * π - 4 * lineAngle
          (velocity (modelCircles D c D.lower torusLower i) s)
          (velocity (modelCircles D c D.upper torusUpper j) t)) ∧
      ∀ (f : D.Surface → ℤ) (g : ModelSurface c → ℤ),
        (∀ x ∈ (c.coord 0).source, f x = f (c.point 0)) →
        (∀ x ∈ (oldMap c).source, x ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) →
          g (oldMap c x) = f x) →
        ∑ q ∈ Z', sgn' q * g q = (∑ q ∈ Z, sgn q * f q) - 8 * f (c.point 0) := by
  classical
  set e := c.coord 0 with hedef
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface := c.coord_mem 0
  obtain ⟨hel, heu, -⟩ := notMem_coord_source D c hdis
  -- the zeros leave the disc
  obtain ⟨σ₁, Z₁, sgn₁, hσ₁, hzero₁, hsgn₁, hout, hfar, hsum₁⟩ :=
    exists_section_off_disc he hc hσ hzero hsgn
  have hcurves : ∀ x, x ∈ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
      x ∉ e.source := fun x hx hxe => Set.disjoint_left.1 hdis hxe (Or.inl hx)
  have hσb₁ : ∀ k t, ∃ r : ℝ, 0 < r ∧ σ₁ (D.upper k t) =
      r * velocity (D.upper k) t ^ 4 * Complex.exp (ψ (D.upper k t) * Complex.I) := fun k t => by
    rw [hout _ (heu k t)]; exact hσb k t
  have hσa₁ : ∀ k t, ∃ r : ℝ, 0 < r ∧ σ₁ (D.lower k t) = r * velocity (D.lower k) t ^ 4 :=
    fun k t => by rw [hout _ (hel k t)]; exact hσa k t
  have hZ₁off : ↑Z₁ ⊆ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    zeros_subset_offCurves D.isCurveFamily_lower D.isCurveFamily_upper hzero₁ hσa₁ hσb₁
  -- the neck
  set g₁ : ℂ → ℂ := fun z => quarticComponent σ₁ e (e.symm z) with hg₁
  have hg₁c : ContinuousOn g₁ (ball 0 4) :=
    (hσ₁ e he).comp (e.continuousOn_symm.mono (by rw [hc])) fun z hz =>
      e.map_target (by rw [hc]; exact hz)
  have hg₁0 : ∀ z ∈ ball (0 : ℂ) (16 / 5), g₁ z ≠ 0 := fun z hz h => by
    have hzt : z ∈ e.target := by rw [hc]; exact ball_subset_ball (by norm_num) hz
    have := hfar _ ((hzero₁ _).1 ((quarticComponent_eq_zero_iff he σ₁ (e.map_target hzt)).1 h))
      (e.map_target hzt)
    rw [e.right_inv hzt] at this
    exact absurd (mem_ball_zero_iff.1 hz) (not_lt.2 this.le)
  set σ₂ := discReplace e (neckBlend g₁) σ₁ with hσ₂
  have hagree : ∀ x ∈ e.source, 3 < ‖e x‖ → neckBlend g₁ (e x) = quarticComponent σ₁ e x :=
    fun x hx h => by
      rw [neckBlend_of_nine_le _ (by rw [Complex.normSq_eq_norm_sq]; nlinarith), hg₁]
      simp [e.left_inv hx]
  have hσ₂c : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface,
      ContinuousOn (quarticComponent σ₂ φ) φ.source := fun φ hφ =>
    continuousOn_discReplace he hc (by norm_num) hagree (continuousOn_neckBlend hg₁c) hσ₁ hφ
  have hσ₂out : ∀ x, (x ∈ e.source → 3 < ‖e x‖) → σ₂ =ᶠ[𝓝 x] σ₁ := fun x hx =>
    eventually_discReplace_eq he hc (by norm_num) hagree hx
  -- the two branches
  set K : Set D.Surface := e.symm '' closedBall 0 (1 / 2) with hK
  have hballs : ∀ {r : ℝ}, r < 4 → closedBall (0 : ℂ) r ⊆ e.target := fun hr => by
    rw [hc]; exact closedBall_subset_ball hr
  have hKc : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono (hballs (by norm_num)))).isClosed
  have hKsrc : ∀ x ∉ K, x ∈ (oldMap c).source := fun x hx => by
    rw [oldMap_source]
    exact fun h => hx (image_mono (closedBall_subset_closedBall (by norm_num)) h)
  have hKiff : ∀ x, x ∈ K ↔ x ∈ e.source ∧ ‖e x‖ ≤ 1 / 2 := fun x => by
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e.map_target (hballs (by norm_num) hz),
        by rw [e.right_inv (hballs (by norm_num) hz)]; exact mem_closedBall_zero_iff.1 hz⟩
    · exact fun h => ⟨e x, mem_closedBall_zero_iff.2 h.2, e.left_inv h.1⟩
  set σ' : ModelSurface c → ℂ := fun p =>
    if p ∈ oldMap c '' Kᶜ then quarticComponent σ₂ (oldMap c ≫ₕ chartAt ℂ p) ((oldMap c).symm p)
    else quarticComponent (fun _ => (1 / 256 : ℂ)) (newMap c ≫ₕ chartAt ℂ p) ((newMap c).symm p)
    with hσ'
  have hOo : IsOpen (oldMap c '' Kᶜ) :=
    (oldMap c).isOpen_image_of_subset_source hKc.isOpen_compl hKsrc
  set On : Set (ModelSurface c) := (oldMap c '' (e.symm '' ball 0 1)ᶜ)ᶜ with hOn
  have hBsrc : ∀ x ∉ e.symm '' ball (0 : ℂ) 1, x ∈ (oldMap c).source := fun x hx => by
    rw [oldMap_source]
    exact fun h => hx (image_mono (closedBall_subset_ball (by norm_num)) h)
  have hOno : IsOpen On :=
    ((e.symm.isOpen_image_of_subset_source isOpen_ball (by
      rw [OpenPartialHomeomorph.symm_source, hc]; exact ball_subset_ball (by norm_num))
        ).isClosed_compl.isCompact.image_of_continuousOn
          ((oldMap c).continuousOn.mono hBsrc)).isClosed.isOpen_compl
  have hOnmem : ∀ x ∈ (oldMap c).source, oldMap c x ∈ On → x ∈ e.source ∧ ‖e x‖ < 1 :=
    fun x hx h => by
      by_contra hne
      refine h ⟨x, fun ⟨z, hz, hzx⟩ => hne ?_, rfl⟩
      have hzt : z ∈ e.target := by rw [hc]; exact ball_subset_ball (by norm_num) hz
      exact ⟨hzx ▸ e.map_target hzt, by rw [← hzx, e.right_inv hzt]; exact mem_ball_zero_iff.1 hz⟩
  have hOnnew : ∀ p ∈ On, p ∈ (newMap c).target := fun p hp => by
    rcases mem_oldMap_target_or c p with h | h
    · have hx := (oldMap c).map_target h
      have := oldMap_mem_newMap_target c hx
        (hOnmem _ hx (by rwa [(oldMap c).right_inv h])).1
      rwa [(oldMap c).right_inv h] at this
    · exact h
  have hcover : ∀ p, p ∉ oldMap c '' Kᶜ → p ∈ On := fun p hp ⟨x, hx, hxp⟩ => by
    refine hp ⟨x, fun hxK => hx ?_, hxp⟩
    obtain ⟨z, hz, rfl⟩ := hxK
    exact ⟨z, closedBall_subset_ball (by norm_num) hz, rfl⟩
  -- on the overlap the branches agree
  have hoverlap : ∀ p ∈ On, σ' p =
      quarticComponent (fun _ => (1 / 256 : ℂ)) (newMap c ≫ₕ chartAt ℂ p) ((newMap c).symm p) := by
    intro p hp
    by_cases hpo : p ∈ oldMap c '' Kᶜ
    swap
    · exact if_neg hpo
    obtain ⟨x, hxK, rfl⟩ := hpo
    have hxs := hKsrc x hxK
    obtain ⟨hxe, hx1⟩ := hOnmem x hxs hp
    have hpn := oldMap_mem_newMap_target c hxs hxe
    set y := (newMap c).symm (oldMap c x) with hy
    have hys : y ∈ (newMap c).source := (newMap c).map_target hpn
    obtain ⟨-, hx0, hye, hyv⟩ :=
      coord_of_oldMap_eq_newMap c hxs hys ((newMap c).right_inv hpn).symm
    -- the two coordinates of the model
    set ψz := (oldMap c).symm ≫ₕ e with hψz
    set ψw := (newMap c).symm ≫ₕ torusCoordinates.coord 0 with hψw
    have hψzm : ψz ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (ModelSurface c) :=
      trans_chart_mem_maximalAtlas (contMDiffOn_oldMap c).2 (contMDiffOn_oldMap c).1 he
    have hψwm : ψw ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (ModelSurface c) :=
      trans_chart_mem_maximalAtlas (contMDiffOn_newMap c).2 (contMDiffOn_newMap c).1
        (torusCoordinates.coord_mem 0)
    have hpz : oldMap c x ∈ ψz.source := ⟨(oldMap c).map_source hxs, by
      show (oldMap c).symm (oldMap c x) ∈ e.source; rwa [(oldMap c).left_inv hxs]⟩
    have hpw : oldMap c x ∈ ψw.source := ⟨hpn, hye⟩
    set τn : ModelSurface c → ℂ := fun p =>
      quarticComponent (fun _ => (1 / 256 : ℂ)) (newMap c ≫ₕ chartAt ℂ p) ((newMap c).symm p)
    have h1 : quarticComponent σ' ψz (oldMap c x) = e x ^ 8 := by
      rw [quarticComponent_carried (contMDiffOn_oldMap c).1 (contMDiffOn_oldMap c).2 hψzm
        ((oldMap c).map_source hxs) hpz (if_pos (mem_image_of_mem _ hxK)),
        (oldMap c).left_inv hxs, quarticComponent_congr (χ' := e) σ₂ ?_,
        hσ₂, quarticComponent_discReplace_self he hxe]
      · have hn : Complex.normSq (e x) ≤ 1 := by
          rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (e x)]
        rw [neckBlend_of_le_six (hg₁0 0 (mem_ball_self (by norm_num))) (by linarith),
          neckFactor_of_le hn]
      · filter_upwards [(oldMap c).open_source.mem_nhds hxs] with z hz
        simp [hψz, (oldMap c).left_inv hz]
    have h2 : quarticComponent τn ψw (oldMap c x) = 1 := by
      rw [quarticComponent_carried (contMDiffOn_newMap c).1 (contMDiffOn_newMap c).2 hψwm hpn hpw
        rfl, quarticComponent_congr (χ' := torusCoordinates.coord 0) _ ?_,
        quarticComponent_torusCoord hye]
      filter_upwards [(newMap c).open_source.mem_nhds hys] with z hz
      simp [hψw, (newMap c).left_inv hz]
    have hev : (ψz ∘ ψw.symm) =ᶠ[𝓝 (ψw (oldMap c x))] fun w => w⁻¹ := by
      filter_upwards [(ψw.symm ≫ₕ ψz).open_source.mem_nhds
        (ChartChange.apply_mem_source hpw hpz)] with w hw
      obtain ⟨hw1, hw2⟩ := hw
      obtain ⟨hq1, hq2⟩ := ψw.map_target hw1
      obtain ⟨hr1, hr2⟩ : ψw.symm w ∈ ψz.source := hw2
      obtain ⟨-, -, -, h4⟩ := coord_of_oldMap_eq_newMap c ((oldMap c).map_target hr1)
        ((newMap c).map_target hq1)
        (((oldMap c).right_inv hr1).trans ((newMap c).right_inv hq1).symm)
      have hval : ψw (ψw.symm w) = w := ψw.right_inv hw1
      change torusCoordinates.coord 0 ((newMap c).symm (ψw.symm w)) = w at hval
      change e ((oldMap c).symm (ψw.symm w)) = w⁻¹
      rw [← inv_inv (e ((oldMap c).symm (ψw.symm w))), ← h4, hval]
    have hw0 : ψw (oldMap c x) = (e x)⁻¹ := hyv
    have h3 : quarticComponent τn ψz (oldMap c x) = e x ^ 8 := by
      rw [quarticComponent_change hψwm hψzm τn hpw hpz, h2, mul_one, chartSlope_self,
        hev.deriv_eq, hw0, deriv_inv]
      field_simp
    have h4 := h1.trans h3.symm
    simp only [quarticComponent] at h4
    exact mul_left_cancel₀ (pow_ne_zero 4 (ChartChange.deriv_ne_zero
      (IsManifold.chart_mem_maximalAtlas _) hψzm (mem_chart_source ℂ _) hpz)) h4
  -- the values on the old part
  have hval : ∀ x ∉ K, σ' (oldMap c x) = σ₂ x := fun x hx => by
    rw [hσ']
    beta_reduce
    rw [if_pos (mem_image_of_mem _ hx), (oldMap c).left_inv (hKsrc x hx)]
    exact carried_eq_apply (hKsrc x hx) (chartAt_oldMap c (hKsrc x hx))
  have hvalout : ∀ x ∉ e.source, σ' (oldMap c x) = σ₁ x := fun x hx => by
    rw [hval x fun h => hx ((hKiff x).1 h).1]
    exact discReplace_of_notMem _ _ hx
  have hvalnew : ∀ y ∉ (torusCoordinates.coord 0).source, σ' (newMap c y) = 1 / 256 :=
      fun y hy => by
    have hys : y ∈ (newMap c).source := by
      rw [newMap_source c hc]; exact notMem_small_disc torusCoordinates hy
    have hnot : newMap c y ∉ oldMap c '' Kᶜ := by
      rintro ⟨x, hx, hxy⟩
      exact hy (coord_of_oldMap_eq_newMap c (hKsrc x hx) hys hxy).2.2.1
    rw [hσ']
    beta_reduce
    rw [if_neg hnot, (newMap c).left_inv hys]
    exact carried_eq_apply hys (chartAt_newMap c hc hy)
  -- the zeros
  set Zn : Finset D.Surface := neckZeros.image e.symm with hZn
  have hZnmem : ∀ x ∈ Zn, x ∈ e.source ∧ Complex.normSq (e x) = 3 / 2 ∧ e x ∈ neckZeros := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    have hn := (normSq_of_mem_neckZeros hz).1
    have hzt : z ∈ e.target := by
      rw [hc, mem_ball_zero_iff]
      nlinarith [Complex.normSq_eq_norm_sq z, norm_nonneg z]
    exact ⟨e.map_target hzt, by rw [e.right_inv hzt]; exact hn,
      by rw [e.right_inv hzt]; exact hz⟩
  have hZ₂K : ∀ x ∈ Z₁ ∪ Zn, x ∉ K := by
    intro x hx hxK
    obtain ⟨hxe, hx2⟩ := (hKiff x).1 hxK
    rcases Finset.mem_union.1 hx with h | h
    · linarith [hfar x h hxe]
    · have := (hZnmem x h).2.1
      rw [Complex.normSq_eq_norm_sq] at this
      nlinarith [norm_nonneg (e x)]
  have hdisj : Disjoint Z₁ Zn := Finset.disjoint_left.2 fun x h1 h2 => by
    obtain ⟨hxe, hn, -⟩ := hZnmem x h2
    have := hfar x h1 hxe
    rw [Complex.normSq_eq_norm_sq] at hn
    nlinarith [norm_nonneg (e x)]
  have hz2 : ∀ x ∉ K, σ₂ x = 0 ↔ x ∈ Z₁ ∪ Zn := by
    intro x hxK
    rw [Finset.mem_union]
    by_cases hxe : x ∈ e.source
    · by_cases hr : ‖e x‖ < 16 / 5
      · have hne : e x ≠ 0 := fun h => hxK ((hKiff x).2 ⟨hxe, by simp [h]⟩)
        rw [hσ₂, discReplace_eq_zero_iff he hxe,
          neckBlend_eq_zero_iff hg₁0 (mem_ball_zero_iff.2 hr) hne]
        refine ⟨fun h => Or.inr (Finset.mem_image.2 ⟨_, h, e.left_inv hxe⟩), ?_⟩
        rintro (h | h)
        · exact absurd (hfar x h hxe) (not_lt.2 hr.le)
        · exact (hZnmem x h).2.2
      · rw [(hσ₂out x fun _ => by linarith).self_of_nhds, hzero₁]
        refine (or_iff_left fun h => hr ?_).symm
        have := (hZnmem x h).2.1
        rw [Complex.normSq_eq_norm_sq] at this
        nlinarith [norm_nonneg (e x)]
    · rw [(hσ₂out x fun h => absurd h hxe).self_of_nhds, hzero₁]
      exact (or_iff_left fun h => hxe (hZnmem x h).1).symm
  refine ⟨σ', (Z₁ ∪ Zn).image (oldMap c),
    fun p => if (oldMap c).symm p ∈ Z₁ then sgn₁ ((oldMap c).symm p) else -1,
    fun p => if p ∈ oldMap c '' Manifold3.circleSet D.upper then ψ ((oldMap c).symm p) else 0,
    fun φ hφ p hp => ?_, fun p => ?_, fun p hp => ?_, ?_, ?_, ?_, ?_, fun f g hf hg => ?_⟩
  · by_cases hpo : p ∈ oldMap c '' Kᶜ
    · have h := continuousOn_quarticComponent_carried (contMDiffOn_oldMap c).1
        (contMDiffOn_oldMap c).2 hφ hσ₂c (τ := σ') (O := oldMap c '' Kᶜ)
        (by rintro _ ⟨x, hx, rfl⟩; exact (oldMap c).map_source (hKsrc x hx))
        (fun q hq => if_pos hq)
      exact (h.continuousAt ((hOo.inter φ.open_source).mem_nhds ⟨hpo, hp⟩)).continuousWithinAt
    · have h := continuousOn_quarticComponent_carried (contMDiffOn_newMap c).1
        (contMDiffOn_newMap c).2 hφ (σ := fun _ => (1 / 256 : ℂ)) (τ := σ') ?_ hOnnew hoverlap
      · exact (h.continuousAt
          ((hOno.inter φ.open_source).mem_nhds ⟨hcover p hpo, hp⟩)).continuousWithinAt
      · intro χ hχ y hy
        have hev : quarticComponent (fun _ => (1 / 256 : ℂ)) χ =ᶠ[𝓝 y] fun z =>
            deriv (χ ∘ (chartAt ℂ y).symm) (chartAt ℂ y z) ^ 4 * (1 / 256) := by
          filter_upwards [((chartAt ℂ y).open_source.inter χ.open_source).mem_nhds
            ⟨mem_chart_source ℂ y, hy⟩] with z hz
          rw [quarticComponent_change (IsManifold.chart_mem_maximalAtlas y) hχ _ hz.1 hz.2,
            chartSlope_self, quarticComponent_torus_const _ hz.1]
        refine (ContinuousAt.congr ?_ hev.symm).continuousWithinAt
        exact (((ChartChange.continuousOn_deriv (IsManifold.chart_mem_maximalAtlas y) hχ
          ).continuousAt (((chartAt ℂ y).open_source.inter χ.open_source).mem_nhds
            ⟨mem_chart_source ℂ y, hy⟩)).pow 4).mul continuousAt_const
  · by_cases hpo : p ∈ oldMap c '' Kᶜ
    · obtain ⟨x, hx, rfl⟩ := hpo
      rw [hval x hx, hz2 x hx, Finset.mem_image]
      exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨x', hx', h⟩ =>
        (oldMap c).injOn (hKsrc _ (hZ₂K x' hx')) (hKsrc x hx) h ▸ hx'⟩
    · have hne : σ' p ≠ 0 := by
        have hpn := hOnnew p (hcover p hpo)
        rw [hσ']
        beta_reduce
        rw [if_neg hpo, ne_eq, quarticComponent_eq_zero_iff (χ := newMap c ≫ₕ chartAt ℂ p)
          (trans_chart_mem_maximalAtlas (contMDiffOn_newMap c).1 (contMDiffOn_newMap c).2
            (IsManifold.chart_mem_maximalAtlas p)) _ ⟨(newMap c).map_target hpn, by
              show newMap c ((newMap c).symm p) ∈ (chartAt ℂ p).source
              rw [(newMap c).right_inv hpn]; exact mem_chart_source ℂ p⟩]
        norm_num
      refine iff_of_false hne fun h => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      exact hpo (mem_image_of_mem _ (hZ₂K x hx))
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    have hxK := hZ₂K x hx
    have hxs := hKsrc x hxK
    beta_reduce
    rw [(oldMap c).left_inv hxs]
    obtain ⟨s, hs1, L, hL, hdet, hs⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
        HasFDerivAt (fun z => quarticComponent σ₂ (chartAt ℂ x) ((chartAt ℂ x).symm z)) L
          (chartAt ℂ x x) ∧ 0 < s * L.det ∧ (if x ∈ Z₁ then sgn₁ x else -1) = s := by
      by_cases h1 : x ∈ Z₁
      · obtain ⟨hs, L, hL, hdet⟩ := hsgn₁ x h1
        refine ⟨sgn₁ x, hs, L, hL.congr_of_eventuallyEq ?_, hdet, if_pos h1⟩
        have hev := quarticComponent_eventuallyEq (χ := chartAt ℂ x)
          (hσ₂out x fun h => by linarith [hfar x h1 h])
        exact ((chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source (mem_chart_source ℂ x)))
          |>.eventually (by rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)])
      · obtain ⟨hxe, hn, hw⟩ := hZnmem x ((Finset.mem_union.1 hx).resolve_left h1)
        obtain ⟨L₀, hL₀, hd₀⟩ :=
          exists_hasFDerivAt_neckBlend (hg₁0 0 (mem_ball_self (by norm_num))) hw
        have hL₂ : HasFDerivAt (fun z => quarticComponent σ₂ e (e.symm z)) L₀ (e x) := by
          refine hL₀.congr_of_eventuallyEq ?_
          filter_upwards [e.open_target.mem_nhds (e.map_source hxe)] with z hz
          rw [hσ₂, quarticComponent_discReplace_self he (e.map_target hz), e.right_inv hz]
        obtain ⟨L, hL, hdet⟩ := exists_hasFDerivAt_change he
          (IsManifold.chart_mem_maximalAtlas x) hxe (mem_chart_source ℂ x)
          ((quarticComponent_eq_zero_iff he σ₂ hxe).2 ((hz2 x hxK).2 hx)) (s := (-1 : ℝ)) hL₂
          (by linarith)
        exact ⟨-1, Or.inr rfl, L, hL, by push_cast; linarith, if_neg h1⟩
    rw [hs]
    refine ⟨hs1, L, ?_, hdet⟩
    rw [show chartAt ℂ (oldMap c x) (oldMap c x) = chartAt ℂ x x by
      rw [chartAt_oldMap c hxs]; simp [(oldMap c).left_inv hxs]]
    refine hL.congr_of_eventuallyEq ?_
    filter_upwards [((chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source
      (mem_chart_source ℂ x))).eventually
        (show ∀ᶠ x' in 𝓝 ((chartAt ℂ x).symm (chartAt ℂ x x)), x' ∉ K ∧ x' ∈ (chartAt ℂ x).source by
          rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
          filter_upwards [hKc.isOpen_compl.mem_nhds hxK,
            (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with v h1 h2
          exact ⟨h1, h2⟩)] with z hz
    have hzs := hKsrc _ hz.1
    rw [chartAt_oldMap c hxs]
    show quarticComponent σ' ((oldMap c).symm ≫ₕ chartAt ℂ x)
      (oldMap c ((chartAt ℂ x).symm z)) = _
    rw [quarticComponent_carried (contMDiffOn_oldMap c).1 (contMDiffOn_oldMap c).2
      (trans_chart_mem_maximalAtlas (contMDiffOn_oldMap c).2 (contMDiffOn_oldMap c).1
        (IsManifold.chart_mem_maximalAtlas x)) ((oldMap c).map_source hzs)
      ⟨(oldMap c).map_source hzs, by
        simp [(oldMap c).left_inv hzs, hz.2]⟩
      (if_pos (mem_image_of_mem _ hz.1)), (oldMap c).left_inv hzs]
    refine quarticComponent_congr σ₂ ?_
    filter_upwards [(oldMap c).open_source.mem_nhds hzs] with v hv
    simp [(oldMap c).left_inv hv]
  · intro k t
    induction k using Fin.lastCases with
    | last =>
      refine ⟨1 / 256, by norm_num, ?_⟩
      rw [modelCircles, Fin.snoc_last, Function.comp_apply,
        hvalnew (torusLower t) (mk_notMem_torusCoord_source t).1,
        velocity_newMap_comp c hc (a := torusLower) fun t => (mk_notMem_torusCoord_source t).1,
        show velocity torusLower t = 1 from AngleTorus.deriv_chartAt_fst 1 t]
      norm_num
    | cast k =>
      obtain ⟨r, hr, hrv⟩ := hσa₁ k t
      refine ⟨r, hr, ?_⟩
      rw [modelCircles, Fin.snoc_castSucc, Function.comp_apply, hvalout _ (hel k t), hrv,
        velocity_oldMap_comp c fun t => by
          rw [oldMap_source]; exact notMem_small_disc c (hel k t)]
  · intro k
    induction k using Fin.lastCases with
    | last =>
      refine continuous_const.congr fun t => (if_neg ?_).symm
      rw [modelCircles, Fin.snoc_last, Function.comp_apply]
      rintro ⟨x, hx, hxy⟩
      exact oldMap_notMem_newMap_image c
        (by rw [oldMap_source]; exact notMem_small_disc c (hcurves x (Or.inr hx)))
        (T := range torusUpper) disjoint_torusCoord_source.2 hc
        (⟨_, ⟨t, rfl⟩, hxy.symm⟩ : oldMap c x ∈ newMap c '' range torusUpper)
    | cast k =>
      refine (hψ k).congr fun t => ?_
      simp only [modelCircles, Fin.snoc_castSucc, Function.comp_apply]
      rw [if_pos (mem_image_of_mem _
          (show D.upper k t ∈ Manifold3.circleSet D.upper from mem_iUnion.2 ⟨k, t, rfl⟩)),
        (oldMap c).left_inv (by rw [oldMap_source]; exact notMem_small_disc c (heu k t))]
  · intro k t
    induction k using Fin.lastCases with
    | last =>
      refine ⟨1 / 256, by norm_num, ?_⟩
      rw [modelCircles, Fin.snoc_last, Function.comp_apply,
        hvalnew (torusUpper t) (mk_notMem_torusCoord_source t).2,
        velocity_newMap_comp c hc (a := torusUpper) fun t => (mk_notMem_torusCoord_source t).2,
        show velocity torusUpper t = Complex.I from AngleTorus.deriv_chartAt_snd 1 t]
      beta_reduce
      rw [if_neg ?_]
      · norm_num [Complex.I_sq, pow_succ]
      · rintro ⟨x, hx, hxy⟩
        exact oldMap_notMem_newMap_image c
          (by rw [oldMap_source]; exact notMem_small_disc c (hcurves x (Or.inr hx)))
          (T := range torusUpper) disjoint_torusCoord_source.2 hc
          (⟨_, ⟨t, rfl⟩, hxy.symm⟩ : oldMap c x ∈ newMap c '' range torusUpper)
    | cast k =>
      obtain ⟨r, hr, hrv⟩ := hσb₁ k t
      refine ⟨r, hr, ?_⟩
      rw [modelCircles, Fin.snoc_castSucc, Function.comp_apply, hvalout _ (heu k t), hrv,
        velocity_oldMap_comp c fun t => by
          rw [oldMap_source]; exact notMem_small_disc c (heu k t)]
      beta_reduce
      rw [if_pos (mem_image_of_mem _ (show D.upper k t ∈ Manifold3.circleSet D.upper from
          mem_iUnion.2 ⟨k, t, rfl⟩)),
        (oldMap c).left_inv (by rw [oldMap_source]; exact notMem_small_disc c (heu k t))]
  · have hsl : ∀ k t, D.lower k t ∈ (oldMap c).source := fun k t => by
      rw [oldMap_source]; exact notMem_small_disc c (hel k t)
    have hsu : ∀ k t, D.upper k t ∈ (oldMap c).source := fun k t => by
      rw [oldMap_source]; exact notMem_small_disc c (heu k t)
    have hnl : ∀ t, torusLower t ∈ (newMap c).source := fun t => by
      rw [newMap_source c hc]
      exact notMem_small_disc torusCoordinates (mk_notMem_torusCoord_source t).1
    have hnu : ∀ t, torusUpper t ∈ (newMap c).source := fun t => by
      rw [newMap_source c hc]
      exact notMem_small_disc torusCoordinates (mk_notMem_torusCoord_source t).2
    intro i j s t
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        intro _
        simp only [modelCircles, Fin.snoc_last, Function.comp_apply]
        rw [velocity_newMap_comp c hc (a := torusLower) fun t => (mk_notMem_torusCoord_source t).1,
          velocity_newMap_comp c hc (a := torusUpper) fun t => (mk_notMem_torusCoord_source t).2,
          show velocity torusLower s = 1 from AngleTorus.deriv_chartAt_fst 1 s,
          show velocity torusUpper t = Complex.I from AngleTorus.deriv_chartAt_snd 1 t,
          lineAngle_one_I, if_neg ?_]
        · ring
        · rintro ⟨x, hx, hxy⟩
          exact (mk_notMem_torusCoord_source t).2
            (coord_of_oldMap_eq_newMap c
              (by rw [oldMap_source]; exact notMem_small_disc c (hcurves x (Or.inr hx)))
              (hnu t) hxy).2.2.1
      | cast j =>
        simp only [modelCircles, Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply]
        exact fun h => absurd (coord_of_oldMap_eq_newMap c (hsu j t) (hnl s) h.symm).1 (heu j t)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [modelCircles, Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply]
        exact fun h => absurd (coord_of_oldMap_eq_newMap c (hsl i s) (hnu t) h).1 (hel i s)
      | cast j =>
        simp only [modelCircles, Fin.snoc_castSucc, Function.comp_apply]
        intro h
        rw [velocity_oldMap_comp c (hsl i), velocity_oldMap_comp c (hsu j),
          if_pos (mem_image_of_mem _ (show D.upper j t ∈ Manifold3.circleSet D.upper from
            mem_iUnion.2 ⟨j, t, rfl⟩)), (oldMap c).left_inv (hsu j t)]
        exact hψX i j s t ((oldMap c).injOn (hsl i s) (hsu j t) h)
  · rw [Finset.sum_image fun x hx y hy h => (oldMap c).injOn (hKsrc _ (hZ₂K x hx))
      (hKsrc _ (hZ₂K y hy)) h, Finset.sum_union hdisj]
    have h1 : ∀ x ∈ Z₁, (if (oldMap c).symm (oldMap c x) ∈ Z₁ then
        sgn₁ ((oldMap c).symm (oldMap c x)) else -1) * g (oldMap c x) = sgn₁ x * f x := by
      intro x hx
      have hs := hKsrc x (hZ₂K x (Finset.mem_union_left _ hx))
      rw [(oldMap c).left_inv hs, if_pos hx, hg x hs (hZ₁off hx)]
    have h2 : ∀ x ∈ Zn, (if (oldMap c).symm (oldMap c x) ∈ Z₁ then
        sgn₁ ((oldMap c).symm (oldMap c x)) else -1) * g (oldMap c x) = -f (c.point 0) := by
      intro x hx
      have hs := hKsrc x (hZ₂K x (Finset.mem_union_right _ hx))
      obtain ⟨hxe, -, -⟩ := hZnmem x hx
      rw [(oldMap c).left_inv hs, if_neg (Finset.disjoint_right.1 hdisj hx),
        hg x hs fun h => hcurves x h hxe, hf x hxe]
      ring
    have hcard : Zn.card = 8 := by
      rw [hZn, Finset.card_image_of_injOn fun z hz z' hz' h => ?_, card_neckZeros]
      have hmem : ∀ {v : ℂ}, v ∈ neckZeros → v ∈ e.target := fun {v} hv => by
        rw [hc, mem_ball_zero_iff]
        nlinarith [Complex.normSq_eq_norm_sq v, norm_nonneg v, (normSq_of_mem_neckZeros hv).1]
      exact e.symm.injOn (hmem hz) (hmem hz') h
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, hcard,
      hsum₁ f _ hf]
    simp
    ring

end FloerAnalysis.Stab
