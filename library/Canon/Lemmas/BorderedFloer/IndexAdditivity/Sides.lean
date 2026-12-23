/-
The alternating form of two functions on the regions at the two sides of a curve.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerAnalysis.CLS.Sides
import Canon.Lemmas.FloerAnalysis.IND.Quarters

/-!
# The alternating form at the two sides of a curve

For two integer functions `f`, `g` that are constant on the regions cut out by two sets of curves,
`f R * g L - f L * g R` is constant along a curve between crossings, `L` and `R` being its left
and right sides.  At a crossing its increases along the two curves differ by half of the
antisymmetrised product of the alternating sum and the sum of the values on the four quarters.

## Main results

* `BorderedFloer.IndexAdditivity.sideForm_eq_of_chart`: the form read in a chart along the curve.
* `BorderedFloer.IndexAdditivity.eventually_sideForm_eq`: it is locally constant off the crossings.
* `BorderedFloer.IndexAdditivity.eventually_sideForm_crossing`: its increases at a crossing.
-/

noncomputable section

open Set Filter Metric Topology Complex HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open scoped Manifold ContDiff ComplexConjugate

namespace BorderedFloer.IndexAdditivity

variable {S : Type*}

/-- The alternating product of two functions at two points. -/
def crossPair (f g : S → ℤ) (a b : S) : ℤ :=
  f a * g b - f b * g a

/-- The area that a real linear map gives to two vectors is their area times the determinant. -/
theorem im_conj_map_mul (L : ℂ →L[ℝ] ℂ) (w z : ℂ) :
    (conj (L w) * L z).im = (conj w * z).im * L.det := by
  have e : ∀ z : ℂ, L z = z.re • L 1 + z.im • L I := fun z => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [← FloerAnalysis.Index.im_conj_mul_eq_det, e w, e z]
  simp only [map_add, Complex.real_smul, map_mul, Complex.conj_ofReal]
  simp only [mul_im, mul_re, add_im, add_re, conj_re, conj_im, ofReal_re, ofReal_im]
  ring

variable [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The alternating product at the right and the left side of a curve, as the sides close in. -/
def sideForm (f g : S → ℤ) (c : Circle → S) (θ : ℝ) : ℤ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε => crossPair f g (sidePoint c θ (-ε)) (sidePoint c θ ε)

/-- The form has the period of the circle. -/
theorem sideForm_add_two_pi (f g : S → ℤ) (c : Circle → S) (θ : ℝ) :
    sideForm f g c (θ + 2 * Real.pi) = sideForm f g c θ := by
  simp [sideForm, sidePoint, Circle.exp_add]

variable [RiemannSurface S]

/-- The velocity of a curve is its derivative in the chart at its point, for a curve that is
differentiable there only. -/
theorem hasDerivAt_coordVelocity_of_at {c : Circle → S} {x : S} {θ : ℝ}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fun t : ℝ => c (Circle.exp t)) θ)
    (hx : c (Circle.exp θ) ∈ (chartAt ℂ x).source) :
    HasDerivAt (fun t : ℝ => chartAt ℂ x (c (Circle.exp t)))
      (coordVelocity c x (Circle.exp θ)) θ := by
  set p := c (Circle.exp θ) with hp
  have hd : ContDiffAt ℝ 1 (fun t : ℝ => chartAt ℂ p (c (Circle.exp t))) θ :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 1)
      (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source ℂ p)).comp θ hc)
  have hvel : HasDerivAt (fun t : ℝ => chartAt ℂ p (c (Circle.exp t)))
      (velocity c (Circle.exp θ)) θ := by
    refine (hd.differentiableAt one_ne_zero).hasDerivAt.congr_deriv ?_
    unfold velocity
    rw [show (fun t : ℝ => chartAt ℂ (c (Circle.exp θ)) (c (Circle.exp θ * Circle.exp t))) =
      fun t : ℝ => chartAt ℂ p (c (Circle.exp (θ + t))) from funext fun t => by rw [Circle.exp_add],
      deriv_comp_const_add (fun t : ℝ => chartAt ℂ p (c (Circle.exp t))), add_zero]
  have hT := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ)) (x := p) (y := x) (z := p)
    ⟨mem_extChartAt_source p, by rw [extChartAt_source]; exact hx⟩
  simp only [mfld_simps, hasFDerivWithinAt_univ] at hT
  refine ((hT.restrictScalars ℝ).comp_hasDerivAt θ hvel).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with t ht
  simp only [Function.comp_apply]
  rw [(chartAt ℂ p).left_inv ht]

/-- In a positive chart in which the curve runs along the direction `w`, the side points leave the
curve to the left of this direction. -/
theorem eventually_sidePoint_side {c : Circle → S} {p : S} {Ψ : OpenPartialHomeomorph S ℂ}
    (hΨ : IsStraightening 1 p Ψ) {θ : ℝ}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fun t : ℝ => c (Circle.exp t)) θ)
    {u w : ℂ} {r : ℝ} (hr : 0 < r) (hw : w ≠ 0) (hu : u ∈ ball (0 : ℂ) 1)
    (hline : ∀ᶠ s : ℝ in 𝓝 0, Ψ.symm (u + s * w) = c (Circle.exp (θ + r * s))) :
    Tendsto (fun ε => Ψ (sidePoint c θ ε)) (𝓝 0) (𝓝 u) ∧ ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      sidePoint c θ ε ∈ Ψ.source ∧ 0 < ε * (conj w * (Ψ (sidePoint c θ ε) - u)).im := by
  set φ := chartAt ℂ p
  have hut : u ∈ Ψ.target := hΨ.target_eq ▸ hu
  have hq : Ψ.symm u = c (Circle.exp θ) := by simpa using hline.self_of_nhds
  have hqs : c (Circle.exp θ) ∈ Ψ.source := hq ▸ Ψ.map_target hut
  have hqφ : c (Circle.exp θ) ∈ φ.source := hΨ.source_subset hqs
  set G := φ ∘ Ψ.symm with hG
  set L := fderiv ℝ G u
  have hGd : HasFDerivAt G L u :=
    ((hΨ.contDiffOn.differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds hu)).hasFDerivAt
  set V := coordVelocity c p (Circle.exp θ)
  have hline' : HasDerivAt (fun s : ℝ => u + s * w) w 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const w).const_add u
  have hLw : L w = (r : ℂ) * V := by
    have h1 : HasDerivAt (fun s : ℝ => G (u + s * w)) (L w) 0 :=
      hGd.comp_hasDerivAt_of_eq (0 : ℝ) hline' (by simp)
    have h2 : HasDerivAt (fun s : ℝ => φ (c (Circle.exp (θ + r * s)))) ((r : ℂ) * V) 0 := by
      have := (hasDerivAt_coordVelocity_of_at hc hqφ).scomp_of_eq (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).const_mul r).const_add θ) (by simp)
      simpa [Function.comp_def, Complex.real_smul] using this
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [hline] with s hs
    simp [hG, hs]
  have hdet : 0 < L.det := hΨ.det_pos u hu
  set σ := sidePoint c θ
  have hσ0 : σ 0 = c (Circle.exp θ) := by
    simp only [σ, sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
    exact (chartAt ℂ _).left_inv (mem_chart_source ℂ _)
  have hσt : Tendsto σ (𝓝 0) (𝓝 (c (Circle.exp θ))) := tendsto_sidePoint c θ
  have hσd : HasDerivAt (fun ε => φ (σ ε)) (I * V) 0 := hasDerivAt_chartAt_sidePoint hqφ
  have hK : DifferentiableAt ℝ (Ψ ∘ φ.symm) (φ (σ 0)) :=
    (hΨ.contDiffOn_symm.differentiableOn (by simp)).differentiableAt
      ((φ.isOpen_image_of_subset_source Ψ.open_source hΨ.source_subset).mem_nhds
        ⟨σ 0, hσ0.symm ▸ hqs, rfl⟩)
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), σ ε ∈ Ψ.source :=
    hσt.eventually_mem (Ψ.open_source.mem_nhds hqs)
  have hΨu : Ψ (σ 0) = u := by rw [hσ0, ← hq, Ψ.right_inv hut]
  set z := fderiv ℝ (Ψ ∘ φ.symm) (φ (σ 0)) (I * V)
  have hζ : HasDerivAt (fun ε => Ψ (σ ε)) z 0 := by
    refine (hK.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hσd).congr_of_eventuallyEq ?_
    filter_upwards [hev] with ε hε
    simp only [Function.comp_apply]
    rw [φ.left_inv (hΨ.source_subset hε)]
  have hLz : L z = I * V := by
    refine (hGd.comp_hasDerivAt_of_eq (0 : ℝ) hζ hΨu.symm).unique
      (hσd.congr_of_eventuallyEq ?_)
    filter_upwards [hev] with ε hε
    simp [hG, Ψ.left_inv hε]
  have hV : V ≠ 0 := fun h => by
    have h0 : L w = 0 := by rw [hLw, h, mul_zero]
    exact hw ((L.toContinuousLinearEquivOfDetNeZero hdet.ne').injective
      (by simpa using h0))
  have hpos : 0 < (conj w * z).im := by
    have h := im_conj_map_mul L w z
    rw [hLw, hLz, map_mul, Complex.conj_ofReal, mul_assoc, mul_left_comm (conj V),
      ← Complex.normSq_eq_conj_mul_self, Complex.im_ofReal_mul, Complex.I_mul_im,
      Complex.ofReal_re] at h
    exact pos_of_mul_pos_left (h ▸ mul_pos hr (Complex.normSq_pos.2 hV)) hdet.le
  refine ⟨by simpa [hΨu] using hζ.continuousAt.tendsto, ?_⟩
  have him : HasDerivAt (fun ε => (conj w * (Ψ (σ ε) - u)).im) (conj w * z).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hζ.sub_const u).const_mul (conj w))
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds,
    (hasDerivAt_iff_tendsto_slope.1 him).eventually (eventually_gt_nhds hpos),
    self_mem_nhdsWithin] with ε hε hs hne
  have hne' : ε ≠ 0 := hne
  refine ⟨hε, ?_⟩
  rw [slope_def_field, hΨu] at hs
  simp only [sub_self, mul_zero, Complex.zero_im, sub_zero] at hs
  have : ε * (conj w * (Ψ (σ ε) - u)).im =
      (conj w * (Ψ (σ ε) - u)).im / ε * (ε * ε) := by field_simp
  rw [this]
  exact mul_pos hs (mul_self_pos.2 hne')

/-- The form is read off the values of the two functions on the two sides of the direction. -/
theorem sideForm_eq_of_chart {f g : S → ℤ} {c : Circle → S} {p : S}
    {Ψ : OpenPartialHomeomorph S ℂ} (hΨ : IsStraightening 1 p Ψ) {θ : ℝ}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fun t : ℝ => c (Circle.exp t)) θ)
    {u w : ℂ} {r : ℝ} (hr : 0 < r) (hw : w ≠ 0) (hu : u ∈ ball (0 : ℂ) 1)
    (hline : ∀ᶠ s : ℝ in 𝓝 0, Ψ.symm (u + s * w) = c (Circle.exp (θ + r * s)))
    {a b : S}
    (hleft : ∀ᶠ z in 𝓝 u, 0 < (conj w * (z - u)).im →
      f (Ψ.symm z) = f b ∧ g (Ψ.symm z) = g b)
    (hright : ∀ᶠ z in 𝓝 u, (conj w * (z - u)).im < 0 →
      f (Ψ.symm z) = f a ∧ g (Ψ.symm z) = g a) :
    sideForm f g c θ = crossPair f g a b := by
  obtain ⟨ht, hs⟩ := eventually_sidePoint_side hΨ hc hr hw hu hline
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
      exact neg_ne_zero.2 hε.ne'
  refine Tendsto.limUnder_eq (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [(ht.eventually hleft).filter_mono nhdsWithin_le_nhds,
    hneg.eventually ((ht.eventually hright).filter_mono nhdsWithin_le_nhds),
    hs.filter_mono (nhdsWithin_mono _ fun ε hε => hε.ne'), hneg.eventually hs,
    self_mem_nhdsWithin] with ε hl hR hp hm (hε : (0 : ℝ) < ε)
  obtain ⟨hl1, hl2⟩ := hl (pos_of_mul_pos_right hp.2 hε.le)
  obtain ⟨hr1, hr2⟩ := hR (by nlinarith [hm.2])
  rw [Ψ.left_inv hp.1] at hl1 hl2
  rw [Ψ.left_inv hm.1] at hr1 hr2
  simp [crossPair, hl1, hl2, hr1, hr2]

/-! ### Branches and their charts -/

/-- Near its point at the angle `θ` the set `A` is the regular arc of the closed curve `c`. -/
structure IsBranch (A : Set S) (c : Circle → S) (θ : ℝ) : Prop where
  /-- The curve is smooth at the nearby angles. -/
  smooth : ∀ᶠ a in 𝓝 θ, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fun t : ℝ => c (Circle.exp t)) a
  /-- It is regular at the angle. -/
  velocity_ne : velocity c (Circle.exp θ) ≠ 0
  /-- It runs in the set. -/
  subset : range c ⊆ A
  /-- The nearby points of the set lie on the nearby part of it. -/
  near : ∀ ρ > 0, ∀ᶠ x in 𝓝 (c (Circle.exp θ)), x ∈ A →
    ∃ a, |a - θ| < ρ ∧ c (Circle.exp a) = x

/-- A branch read backwards or forwards is a differentiable arc in the chart at its point. -/
theorem IsBranch.arc {A : Set S} {c : Circle → S} {θ : ℝ} (h : IsBranch A c θ) (s : ℝ) :
    (∀ᶠ u in 𝓝 (0 : ℝ), c (Circle.exp (θ + s * u)) ∈ (chartAt ℂ (c (Circle.exp θ))).source ∧
      ContDiffAt ℝ 1 (chartAt ℂ (c (Circle.exp θ)) ∘ fun u => c (Circle.exp (θ + s * u))) u) ∧
    HasDerivAt (chartAt ℂ (c (Circle.exp θ)) ∘ fun u => c (Circle.exp (θ + s * u)))
      ((s : ℂ) * velocity c (Circle.exp θ)) 0 := by
  set p := c (Circle.exp θ) with hp
  have hl : Tendsto (fun u : ℝ => θ + s * u) (𝓝 0) (𝓝 θ) :=
    (show Continuous fun u : ℝ => θ + s * u by fun_prop).tendsto' 0 θ (by simp)
  have hsrc : ∀ᶠ a in 𝓝 θ, c (Circle.exp a) ∈ (chartAt ℂ p).source :=
    h.smooth.self_of_nhds.continuousAt.preimage_mem_nhds
      ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))
  refine ⟨(hl.eventually (h.smooth.and hsrc)).mono fun u hu => ⟨hu.2, ?_⟩, ?_⟩
  · have h1 : ContDiffAt ℝ 1 (fun t : ℝ => chartAt ℂ p (c (Circle.exp t))) (θ + s * u) :=
      contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 1)
        (IsManifold.chart_mem_maximalAtlas p) hu.2).comp (θ + s * u) hu.1)
    exact ContDiffAt.comp (g := fun t : ℝ => chartAt ℂ p (c (Circle.exp t))) u h1
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
  · have h1 : HasDerivAt (fun u : ℝ => θ + s * u) s 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul s).const_add θ
    have h2 := (hasDerivAt_coordVelocity_of_at h.smooth.self_of_nhds
      (mem_chart_source ℂ p)).scomp_of_eq (0 : ℝ) h1 (by simp)
    rw [coordVelocity, tangentCoordChange_self (mem_extChartAt_source p), Complex.real_smul]
      at h2
    exact h2

/-- Along a branch that meets no point of the other set there is a positive chart in which both
sets lie in the real axis, the curve running along it. -/
theorem exists_chart_of_branch {A B : Set S} (hB : IsClosed B) {c : Circle → S} {θ : ℝ}
    (h : IsBranch A c θ) (hθB : c (Circle.exp θ) ∉ B) :
    ∃ (r : ℝ) (Ψ : OpenPartialHomeomorph S ℂ), 0 < r ∧
      IsStraightening 1 (c (Circle.exp θ)) Ψ ∧
      (∀ u : ℝ, |u| < 1 → Ψ.symm u = c (Circle.exp (θ + r * u))) ∧
      ∀ x ∈ Ψ.source, x ∈ A ∪ B → (Ψ x).im = 0 := by
  set p := c (Circle.exp θ) with hp
  set φ := chartAt ℂ p
  set v := velocity c (Circle.exp θ) with hv
  set g : ℝ → S := fun t => φ.symm (φ p + t * (I * v)) with hg
  have hline : Continuous fun t : ℝ => φ p + t * (I * v) := by fun_prop
  have hev : ∀ᶠ t : ℝ in 𝓝 0, φ p + t * (I * v) ∈ φ.target :=
    hline.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds (by simp [φ]))
  have hg₂ : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ φ.source ∧ ContDiffAt ℝ 1 (φ ∘ g) t := by
    filter_upwards [hev.eventually_nhds] with t ht
    exact ⟨φ.map_target ht.self_of_nhds, ((contDiffAt_const.add
      (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const) :
      ContDiffAt ℝ 1 (fun t : ℝ => φ p + t * (I * v)) t)).congr_of_eventuallyEq
      (ht.mono fun w hw => φ.right_inv hw)⟩
  have hd₂ : HasDerivAt (φ ∘ g) (I * v) 0 := by
    have hd : HasDerivAt (fun t : ℝ => φ p + t * (I * v)) (I * v) 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (I * v)).const_add (φ p)
    exact hd.congr_of_eventuallyEq (hev.mono fun w hw => φ.right_inv hw)
  obtain ⟨r, ρ, hr, hrρ, -, Ψ, hΨ, hsub, hsa, -, haxis⟩ := exists_straightening_pair (n := 1)
    one_ne_zero (γ₁ := fun u => c (Circle.exp (θ + 1 * u))) (γ₂ := g) (by simp)
    (by simpa [hg] using φ.left_inv (mem_chart_source ℂ p)) (h.arc 1).1 hg₂ (h.arc 1).2 hd₂
    (by
      rw [← hv, show conj (((1 : ℝ) : ℂ) * v) * (I * v) = I * (conj v * v) by push_cast; simp; ring,
        ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im, Complex.ofReal_re]
      exact Complex.normSq_pos.2 h.velocity_ne)
    (U := fun ρ => {x | x ∉ B ∧ (0 < ρ → x ∈ A → ∃ a, |a - θ| < ρ ∧ c (Circle.exp a) = x)})
    (fun ρ hρ => by
      filter_upwards [hB.isOpen_compl.mem_nhds hθB, h.near ρ hρ] with x hx hxa
      exact ⟨hx, fun _ => hxa⟩)
    (δ := 1) one_pos
  refine ⟨r, Ψ, hr, hΨ, fun u hu => by simpa using hsa u hu, fun x hx hxm => ?_⟩
  obtain ⟨hxB, hxA⟩ := hsub hx
  obtain ⟨a, ha, rfl⟩ := hxA (hr.trans_le hrρ) (hxm.resolve_right hxB)
  exact (haxis _ hx (a - θ) ha).1 (by simp)

/-- At a crossing of two branches there is a positive crossing chart along both. -/
theorem exists_chart_of_crossing {A B : Set S} {a b : Circle → S} {θ φ : ℝ}
    (ha : IsBranch A a θ) (hb : IsBranch B b φ) (hab : a (Circle.exp θ) = b (Circle.exp φ))
    (hcross : (conj (velocity a (Circle.exp θ)) * velocity b (Circle.exp φ)).im ≠ 0) :
    ∃ (r s : ℝ) (Ψ : OpenPartialHomeomorph S ℂ), 0 < r ∧ (s = 1 ∨ s = -1) ∧
      IsStraightening 1 (a (Circle.exp θ)) Ψ ∧
      (∀ u : ℝ, |u| < 1 → Ψ.symm u = a (Circle.exp (θ + r * u))) ∧
      (∀ u : ℝ, |u| < 1 → Ψ.symm (u * I) = b (Circle.exp (φ + s * (r * u)))) ∧
      ∀ x ∈ Ψ.source, (x ∈ A ↔ (Ψ x).im = 0) ∧ (x ∈ B ↔ (Ψ x).re = 0) := by
  set p := a (Circle.exp θ) with hp
  obtain ⟨s, hs, hspos⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      0 < s * (conj (velocity a (Circle.exp θ)) * velocity b (Circle.exp φ)).im := by
    rcases lt_or_gt_of_ne hcross with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have harcb := hb.arc s
  rw [← hab] at harcb
  obtain ⟨r, ρ, hr, hrρ, -, Ψ, hΨ, hsub, hsa, hsb, haxis⟩ := exists_straightening_pair (n := 1)
    one_ne_zero (γ₁ := fun u => a (Circle.exp (θ + 1 * u)))
    (γ₂ := fun u => b (Circle.exp (φ + s * u))) (by simp) (by simpa using hab.symm)
    (ha.arc 1).1 harcb.1 (ha.arc 1).2 harcb.2
    (by simpa [Complex.conj_ofReal, mul_left_comm, Complex.im_ofReal_mul] using hspos)
    (U := fun ρ => {x | (0 < ρ → x ∈ A → ∃ t, |t - θ| < ρ ∧ a (Circle.exp t) = x) ∧
      (0 < ρ → x ∈ B → ∃ t, |t - φ| < ρ ∧ b (Circle.exp t) = x)})
    (fun ρ hρ => by
      have hb' := hb.near ρ hρ
      rw [← hab] at hb'
      filter_upwards [ha.near ρ hρ, hb'] with x hxa hxb
      exact ⟨fun _ => hxa, fun _ => hxb⟩)
    (δ := 1) one_pos
  have hρ : 0 < ρ := hr.trans_le hrρ
  refine ⟨r, s, Ψ, hr, hs, hΨ, fun u hu => by simpa using hsa u hu, fun u hu => hsb u hu,
    fun x hx => ?_⟩
  obtain ⟨hxA, hxB⟩ := hsub hx
  have hb1 : Ψ x ∈ ball (0 : ℂ) 1 := hΨ.target_eq ▸ Ψ.map_source hx
  refine ⟨⟨fun hm => ?_, fun h0 => ?_⟩, ⟨fun hm => ?_, fun h0 => ?_⟩⟩
  · obtain ⟨t, ht, rfl⟩ := hxA hρ hm
    exact (haxis _ hx (t - θ) ht).1 (by simp)
  · have hu : |(Ψ x).re| < 1 := (abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 hb1)
    refine ha.subset ⟨Circle.exp (θ + r * (Ψ x).re), ?_⟩
    have := hsa _ hu
    rw [show ((Ψ x).re : ℂ) = Ψ x from Complex.ext rfl (by simp [h0]), Ψ.left_inv hx] at this
    simpa using this.symm
  · obtain ⟨t, ht, rfl⟩ := hxB hρ hm
    refine (haxis _ hx (s * (t - φ)) ?_).2 ?_
    · rcases hs with rfl | rfl <;> simpa [abs_sub_comm] using ht
    · rw [← mul_assoc, hss, one_mul, add_sub_cancel]
  · have hu : |(Ψ x).im| < 1 := (abs_im_le_norm _).trans_lt (mem_ball_zero_iff.1 hb1)
    refine hb.subset ⟨Circle.exp (φ + s * (r * (Ψ x).im)), ?_⟩
    have := hsb _ hu
    rw [show ((Ψ x).im : ℂ) * I = Ψ x from Complex.ext (by simp [h0]) (by simp), Ψ.left_inv hx]
      at this
    exact this.symm

end BorderedFloer.IndexAdditivity
