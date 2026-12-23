/-
Kernel fields of a disc of a small free pair that the projection kills.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.StripDisk
import Canon.Lemmas.FloerAnalysis.LINK.FreeIntertwining
import Canon.Lemmas.FloerAnalysis.LINK.FreeShape
import Canon.Lemmas.FloerAnalysis.LINK.FreeVariation

/-!
# A kernel field killed by the projection vanishes

Along a disc of the shape of a disc of the diagram and a rational function, a kernel field killed
by the projection gives a variation of the function: the variation of the inner coordinate over
`l`, or that of the product over `l` times the sum.  It is holomorphic, of order below two at the
poles, tangent to the two circles on the edges and zero at the ends, hence zero; and then so is
the field.

## Main results

* `FloerAnalysis.Link.cauchyRiemann_comp_stripForm`: an intertwining function of a disc is
  holomorphic.
* `FloerAnalysis.Link.eq_zero_of_kernelField_shape`: the field vanishes.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Link

open GLUA (mapDeriv valueDeriv)
open GLUB (flatPath)

/-- A function of a holomorphic disc that intertwines the structure with `i` satisfies the
Cauchy-Riemann equation in the time. -/
theorem cauchyRiemann_comp_stripForm {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M]
    {J : ℝ → ∀ z : M, TangentSpace 𝓘(ℝ, Fin n → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) z}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (z : M) (v : TangentSpace 𝓘(ℝ, Fin n → ℂ) z),
      J s z (J s z v) = -v)
    {u : C(closedBall (0 : ℂ) 1, M)} (hu : IsHolomorphicDisk 𝓘(ℝ, Fin n → ℂ) J u) {F : M → ℂ}
    {q : ℝ × ℝ} (hq : q ∈ interior strip)
    (hF : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) F (stripForm u q))
    (hint : ∀ v : Fin n → ℂ, valueDeriv F (stripForm u q) (flatPath J q.1 (stripForm u q) v) =
      Complex.I * valueDeriv F (stripForm u q) v) :
    DifferentiableAt ℝ (F ∘ stripForm u) q ∧
      fderiv ℝ (F ∘ stripForm u) q (1, 0) +
        Complex.I * fderiv ℝ (F ∘ stripForm u) q (0, 1) = 0 := by
  rw [strip, interior_prod_eq, interior_Icc, interior_univ] at hq
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin n → ℂ) (stripForm u) q :=
    ((StripDisc.contMDiffOn_stripForm hu.1).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)).mdifferentiableAt (by simp)
  have hc : fderiv ℝ (F ∘ stripForm u) q = (valueDeriv (d := n) F (stripForm u q)).comp
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin n → ℂ) (stripForm u) q) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp q hF hd
  refine ⟨(hF.comp q hd).differentiableAt, ?_⟩
  rw [hc]
  have h := StripDisc.mfderiv_stripForm_equation hJ hu hq.1
  change valueDeriv F (stripForm u q) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin n → ℂ) (stripForm u) q (1, 0)) +
    Complex.I * valueDeriv F (stripForm u q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin n → ℂ) (stripForm u) q (0, 1)) = 0
  refine (congrArg (fun z => valueDeriv F (stripForm u q)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin n → ℂ) (stripForm u) q (1, 0)) + z)
      (hint (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin n → ℂ) (stripForm u) q (0, 1))).symm).trans ?_
  refine (map_add (valueDeriv (d := n) F (stripForm u q)) _ _).symm.trans ?_
  exact (congrArg (valueDeriv (d := n) F (stripForm u q)) h).trans (map_zero _)

/-! ### The ends of the quadrant -/

/-- Times near the origin of the quadrant are near the first end. -/
theorem tendsto_stripTime_zero :
    Tendsto stripTime (𝓝[closedQuadrant \ {0}] 0) GLUB.stripBot := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
  · have h : Tendsto (fun z : ℂ => 2 / π * Real.log ‖z‖) (𝓝[closedQuadrant \ {0}] 0) atBot := by
      refine Tendsto.const_mul_atBot (by positivity) (Real.tendsto_log_nhdsGT_zero.comp ?_)
      exact tendsto_nhdsWithin_iff.2 ⟨(tendsto_norm_zero).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z hz => norm_pos_iff.2 hz.2⟩
    refine h.congr' (eventually_nhdsWithin_of_forall fun z _ => ?_)
    simp [stripTime, Complex.log_re]
  · exact eventually_nhdsWithin_of_forall fun z hz => (quadrantTime_stripTime hz.1 hz.2).1

/-- Times near infinity of the quadrant are near the second end. -/
theorem tendsto_stripTime_cocompact :
    Tendsto stripTime (cocompact ℂ ⊓ 𝓟 closedQuadrant) GLUB.stripTop := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
  · have h : Tendsto (fun z : ℂ => 2 / π * Real.log ‖z‖) (cocompact ℂ ⊓ 𝓟 closedQuadrant) atTop :=
      (Tendsto.const_mul_atTop (by positivity)
        (Real.tendsto_log_atTop.comp tendsto_norm_cocompact_atTop)).mono_left inf_le_left
    refine h.congr' (Eventually.of_forall fun z => ?_)
    simp [stripTime, Complex.log_re]
  · filter_upwards [mem_inf_of_left (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact,
      mem_inf_of_right (mem_principal_self closedQuadrant)] with z h0 hz
    exact (quadrantTime_stripTime hz h0).1

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {c : BoundaryCoordinates X 1} {d : ℕ} {β : ℝ → ℝ} {ρ : ℝ}

/-- The sum of two values in the unit disc is in it. -/
theorem norm_pairSum_lt_one (hρ : 4 * ρ ≤ 1) (hI : ∀ r, β r ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ r, 2 * ρ ≤ r → β r = 0) {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ‖pairSum β {a, b}‖ < 1 := by
  rw [pairSum_pair]
  have hle : ∀ r : ℝ, ∀ z : ℂ, ‖(β r : ℂ) * z‖ ≤ ‖z‖ := fun r z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hI r).1]
    exact mul_le_of_le_one_left (norm_nonneg z) (hI r).2
  rcases le_or_gt (2 * ρ) ‖a‖ with h | h
  · rw [h0 _ h, Complex.ofReal_zero, zero_mul, add_zero]
    exact (hle _ _).trans_lt ha
  rcases le_or_gt (2 * ρ) ‖b‖ with h' | h'
  · rw [h0 _ h', Complex.ofReal_zero, zero_mul, zero_add]
    exact (hle _ _).trans_lt hb
  · exact ((norm_add_le _ _).trans (add_le_add (hle _ _) (hle _ _))).trans_lt (by linarith)

omit [RiemannSurface X] in
/-- On the first region the sum is in the disc, and the projection has the point with it. -/
theorem pairRegion_sum (hρ : 4 * ρ ≤ 1) (hI : ∀ r, β r ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ r, 2 * ρ ≤ r → β r = 0) {y : SymmetricProductSpace X (d + 1)}
    (hy : y ∈ pairRegion c β ρ) :
    ‖pairSum β (discValues c 1 y)‖ < 1 ∧
      ∃ w ∈ points (freeProjection c β ρ y), w ∈ coordDisc c 1 ∧
        c.coord 0 w = pairSum β (discValues c 1 y) := by
  obtain ⟨x, r, hyr, hr, hx, -, hZ⟩ := hy
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.1 (card_points x)
  have ha := hx a (by rw [hab]; simp)
  have hb := hx b (by rw [hab]; simp)
  obtain ⟨h1, h2⟩ := points_freeProjection_of_pair (β := β) (ρ := ρ) (hab ▸ hyr) ha hb
    fun z hz h => hr z hz (subset_closure (coordDisc_mono c one_le_two h))
  have hlt := norm_pairSum_lt_one hρ hI h0 (mem_ball_zero_iff.1 ha.2) (mem_ball_zero_iff.1 hb.2)
  rw [hab, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    ← Multiset.insert_eq_cons] at hZ
  rw [h2]
  refine ⟨hlt, _, h1 ▸ Multiset.mem_cons_self _ _, ?_, (c.coord 0).right_inv hZ⟩
  exact ⟨(c.coord 0).map_target hZ, by
    rw [mem_preimage, (c.coord 0).right_inv hZ]; exact mem_ball_zero_iff.2 hlt⟩

omit [RiemannSurface X] in
/-- On the second region the centre is not among the points of the projection. -/
theorem point_notMem_freeProjection (hρ : 0 < ρ) (hρ' : 2 * ρ ≤ 1) (h1 : ∀ r ≤ ρ, β r = 1)
    (h0 : ∀ r, 2 * ρ ≤ r → β r = 0) {y : SymmetricProductSpace X (d + 1)}
    (hy : y ∈ innerRegion c ρ) : c.point 0 ∉ points (freeProjection c β ρ y) := by
  rw [freeProjection_of_inner hρ' h1 h0 hy]
  intro h
  have := (Stab.mem_splitChart_source _ _ _).1 (OpenPartialHomeomorph.map_target _ hy.1)
  refine this.1 _ h (subset_closure ⟨c.point_mem 0, ?_⟩)
  rw [mem_preimage, c.coord_point 0]
  exact mem_ball_self (by positivity)

omit [RiemannSurface X] in
/-- Where both regions meet the product is the inner coordinate times the sum. -/
theorem prod_eq_innerValue_mul (hρ' : 2 * ρ ≤ 1) (h1 : ∀ r ≤ ρ, β r = 1)
    (h0 : ∀ r, 2 * ρ ≤ r → β r = 0) {y : SymmetricProductSpace X (d + 1)}
    (hy : y ∈ pairRegion c β ρ ∩ innerRegion c ρ) :
    (discValues c 1 y).prod = innerValue c ρ y * pairSum β (discValues c 1 y) := by
  classical
  obtain ⟨⟨x, r, hyr, hr, hx, -, -⟩, hyT, -, hw⟩ := hy
  set Θ := Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
    (disjoint_coordOuter_coordDisc c _)
  obtain ⟨hout, hw2⟩ := (Stab.mem_splitChart_source _ _ _).1 (Θ.map_target hyT)
  have hpts : points y = (Θ.symm y).2 ::ₘ points (Θ.symm y).1 := by
    conv_lhs => rw [← Θ.right_inv hyT]
    exact points_splitChart_coordOuter _ _
  have hrd : ∀ z ∈ r, z ∉ coordDisc c 1 := fun z hz h =>
    hr z hz (subset_closure (coordDisc_mono c one_le_two h))
  have hfil : (points y).filter (· ∈ coordDisc c 1) = points x := by
    rw [hyr, Multiset.filter_add, Multiset.filter_eq_self.2 hx, Multiset.filter_eq_nil.2 hrd,
      add_zero]
  obtain ⟨a, ha⟩ : ∃ a, (points (Θ.symm y).1).filter (· ∈ coordDisc c 1) = {a} := by
    refine Multiset.card_eq_one.1 (Nat.succ_injective ?_)
    have := congrArg Multiset.card hfil
    rwa [hpts, Multiset.filter_cons_of_pos _ (coordDisc_mono c hρ' hw2), Multiset.card_cons,
      card_points] at this
  have ham := Multiset.mem_filter.1 (ha ▸ Multiset.mem_singleton_self a :
    a ∈ (points (Θ.symm y).1).filter (· ∈ coordDisc c 1))
  have hval : discValues c 1 y = {innerValue c ρ y, c.coord 0 a} := by
    rw [discValues, hpts, Multiset.filter_cons_of_pos _ (coordDisc_mono c hρ' hw2), ha]
    simp [innerValue, Θ]
  rw [hval, pairSum_pair, h0 _ (le_norm_of_mem_coordOuter (hout a ham.1) ham.2.1),
    h1 _ (show ‖innerValue c ρ y‖ ≤ ρ from (mem_ball_zero_iff.1 hw.2).le)]
  simp

/-- Where both regions meet a variation killed by the projection varies the product by the sum
times the variation of the inner coordinate. -/
theorem valueDeriv_prod_eq_mul (hρ : 0 < ρ) (hρ' : 4 * ρ ≤ 1) (hβ : ContDiff ℝ ∞ β)
    (h1 : ∀ r ≤ ρ, β r = 1) (h0 : ∀ r, 2 * ρ ≤ r → β r = 0) (hI : ∀ r, β r ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace X (d + 1)} (hy : y ∈ pairRegion c β ρ ∩ innerRegion c ρ)
    {v : Fin (d + 1) → ℂ} (hπ : mapDeriv (e := d) (freeProjection c β ρ) y v = 0) :
    valueDeriv (fun z => (discValues c 1 z).prod) y v =
      pairSum β (discValues c 1 y) * valueDeriv (innerValue c ρ) y v := by
  have hopen := (isOpen_pairRegion (c := c) (d := d) hβ hρ h1).inter
    (isOpen_innerRegion (c := c) (d := d) (ρ := ρ))
  have hF : HasMFDerivAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ) (innerValue c ρ) y _ :=
    ((contMDiffOn_innerValue.contMDiffAt (isOpen_innerRegion.mem_nhds hy.2)).mdifferentiableAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).hasMFDerivAt
  have hS : HasMFDerivAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ)
      (fun z => pairSum β (discValues c 1 z)) y _ :=
    (((contMDiffOn_discSum hρ hβ h1).contMDiffAt
      ((isOpen_pairRegion hβ hρ h1).mem_nhds hy.1)).mdifferentiableAt
        (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).hasMFDerivAt
  have hev : (fun z => (discValues c 1 z).prod) =ᶠ[𝓝 y]
      innerValue c ρ * fun z => pairSum β (discValues c 1 z) := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact prod_eq_innerValue_mul (by linarith) h1 h0 hz
  have hS0 := valueDeriv_pairSum_eq_zero hρ (by linarith) hβ h1 h0 hy.1
    (pairRegion_sum hρ' hI h0 hy.1).1 hπ
  show mfderiv _ _ _ y v = _
  rw [hev.mfderiv_eq, (hF.mul hS).mfderiv]
  change innerValue c ρ y * valueDeriv (fun z => pairSum β (discValues c 1 z)) y v +
    pairSum β (discValues c 1 y) * valueDeriv (innerValue c ρ) y v = _
  rw [hS0, mul_zero, zero_add]

/-- A circle function of a value: its derivative. -/
theorem valueDeriv_circle {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
    {F : M → ℂ} {z : M} (hF : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) F z) (l A B : ℝ)
    (v : Fin n → ℂ) :
    valueDeriv (fun z => A * (F z / l).im + B * (Complex.normSq (F z / l) - 1)) z v =
      A * (valueDeriv F z v / l).im +
        B * (2 * ((starRingEnd ℂ) (F z / l) * (valueDeriv F z v / l)).re) := by
  have hn : ∀ w : ℂ, HasFDerivAt (fun w : ℂ => A * w.im + B * (Complex.normSq w - 1))
      (A • Complex.imCLM + B • ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM) :
        ℂ →L[ℝ] ℝ) w := by
    intro w
    have h1 : HasFDerivAt (fun w : ℂ => w.re * w.re + w.im * w.im)
        ((w.re • Complex.reCLM + w.re • Complex.reCLM) +
          (w.im • Complex.imCLM + w.im • Complex.imCLM) : ℂ →L[ℝ] ℝ) w :=
      (Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add
        (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt)
    refine ((Complex.imCLM.hasFDerivAt.const_mul A).add
      ((h1.sub_const 1).const_mul B)).congr_fderiv ?_ |>.congr_of_eventuallyEq ?_
    · ext
      simp
      ring
    · exact Eventually.of_forall fun w => by simp [Complex.normSq_apply]
  have hdiv : HasFDerivAt (fun w : ℂ => w / l) ((l : ℂ)⁻¹ • ContinuousLinearMap.id ℝ ℂ) (F z) := by
    simp only [div_eq_inv_mul]
    exact (hasFDerivAt_id (𝕜 := ℝ) (F z)).const_smul ((l : ℂ)⁻¹)
  have h := ((hn (F z / l)).comp (F z) hdiv).hasMFDerivAt.comp z hF.hasMFDerivAt
  show mfderiv _ _ _ z v = _
  rw [show (fun z => A * (F z / l).im + B * (Complex.normSq (F z / l) - 1)) =
    ((fun w : ℂ => A * w.im + B * (Complex.normSq w - 1)) ∘ fun w : ℂ => w / l) ∘ F from rfl,
    h.mfderiv]
  change A * ((l : ℂ)⁻¹ * valueDeriv F z v).im + B * (2 * (F z / l).re *
    ((l : ℂ)⁻¹ * valueDeriv F z v).re + 2 * (F z / l).im * ((l : ℂ)⁻¹ * valueDeriv F z v).im) = _
  rw [inv_mul_eq_div, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **The field vanishes.**  Let `u` have the shape of `v` and a rational function with poles at
the times `F` at which `v` is at the centre, each met to order below two.  A kernel field along
`u` killed by the derivative of the projection is zero. -/
theorem eq_zero_of_kernelField_shape {l τ L : ℝ} {a : Bool} (hρ : 0 < ρ) (hρ' : 4 * ρ ≤ 1)
    (hβ : ContDiff ℝ ∞ β) (h1 : ∀ r ≤ ρ, β r = 1) (h0 : ∀ r, 2 * ρ ≤ r → β r = 0)
    (hI : ∀ r, β r ∈ Icc (0 : ℝ) 1) (hL : ∀ r, |deriv β r| ≤ L) (hl : l ≠ 0)
    {F : Finset ℂ} (hF : ↑F ⊆ quadrant) {x : Fin (2 * F.card) → ℝ}
    (hN : ∀ z ∈ closedQuadrant, freePoly (innerWeight a τ) x z = 0 ↔ z ∈ F)
    {J : ℝ → ∀ z : SymmetricProductSpace X (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) z}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (z : SymmetricProductSpace X (d + 1))
      (v : TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) z), J s z (J s z v) = -v)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X (d + 1))}
    (hu : IsFreeShape c β ρ l a τ x v u) (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin (d + 1) → ℂ) J u)
    (hcross : ∀ q ∈ strip, c.point 0 ∈ points (stripForm v q) ↔ quadrantTime q ∈ F)
    {g : ℂ → ℂ}
    (hg : ∀ p ∈ F, ∀ᶠ z in 𝓝 p, ∀ w ∈ points (stripForm v (stripTime z)),
      w ∈ coordDisc c 1 → c.coord 0 w = g z)
    (hg2 : ∀ p ∈ F, Tendsto (fun z => (z - p) ^ 2 / g z) (𝓝[≠] p) (𝓝 0))
    (hpair : ∀ q ∈ interior strip, stripForm u q ∈ pairRegion c β ρ →
      stripForm u q ∉ innerRegion c ρ →
      (L * ρ + 1) * ‖(discValues c 1 (stripForm u q)).prod‖ < ρ ^ 2 ∧
      ∀ᶠ y in 𝓝 (stripForm u q), ∀ w : Fin (d + 1) → ℂ,
        valueDeriv (fun y => (discValues c 1 y).prod) y (flatPath J q.1 y w) =
            Complex.I * valueDeriv (fun y => (discValues c 1 y).prod) y w ∧
          valueDeriv (fun y => pairSum β (discValues c 1 y)) y (flatPath J q.1 y w) =
            Complex.I * valueDeriv (fun y => pairSum β (discValues c 1 y)) y w)
    (hinner : ∀ q ∈ interior strip, stripForm u q ∈ innerRegion c ρ →
      ∀ᶠ y in 𝓝 (stripForm u q), ∀ w : Fin (d + 1) → ℂ,
        valueDeriv (innerValue c ρ) y (flatPath J q.1 y w) =
          Complex.I * valueDeriv (innerValue c ρ) y w)
    {Tα Tβ : Set (SymmetricProductSpace X (d + 1))} {x₁ y₁ : SymmetricProductSpace X (d + 1)}
    (hW : IsWhitneyDisk Tα Tβ x₁ y₁ u) (hx₁ : x₁ ∈ innerRegion c ρ) (hy₁ : y₁ ∈ innerRegion c ρ)
    (hTα : ∀ z ∈ Tα, z ∈ pairRegion c β ρ ∪ innerRegion c ρ → z ∉ pairRegion c β ρ ∧
      2 * (innerValue c ρ z / l).im + τ * (Complex.normSq (innerValue c ρ z / l) - 1) = 0)
    (hTβ : ∀ z ∈ Tβ, z ∈ pairRegion c β ρ ∪ innerRegion c ρ → z ∉ pairRegion c β ρ ∧
      -(2 * τ) * (innerValue c ρ z / l).im + 1 * (Complex.normSq (innerValue c ρ z / l) - 1) = 0)
    (hedge : ∀ t : ℝ, stripForm u (0, t) ∈ Tβ ∧ stripForm u (1, t) ∈ Tα)
    {w : ℝ × ℝ → Fin (d + 1) → ℂ} (hw : GLUA.IsKernelField J Tα Tβ x₁ y₁ u w)
    (hπw : ∀ q ∈ interior strip,
      mapDeriv (e := d) (freeProjection c β ρ) (stripForm u q) (w q) = 0) :
    ∀ q ∈ interior strip, w q = 0 := by
  classical
  set U := stripForm u
  set P : SymmetricProductSpace X (d + 1) → ℂ := fun y => (discValues c 1 y).prod
  set Z : SymmetricProductSpace X (d + 1) → ℂ := fun y => pairSum β (discValues c 1 y)
  set I₀ : SymmetricProductSpace X (d + 1) → ℂ := innerValue c ρ
  have hP : IsOpen (pairRegion (d := d) c β ρ) := isOpen_pairRegion hβ hρ h1
  have hIo : IsOpen (innerRegion (d := d) c ρ) := isOpen_innerRegion
  set DI : ℝ × ℝ → ℂ := fun q => valueDeriv I₀ (U q) (w q)
  set DP : ℝ × ℝ → ℂ := fun q => valueDeriv P (U q) (w q)
  have hDI : ContinuousOn DI (strip ∩ U ⁻¹' innerRegion c ρ) :=
    hw.continuousOn _ _ hIo contMDiffOn_innerValue
  have hDP : ContinuousOn DP (strip ∩ U ⁻¹' pairRegion c β ρ) :=
    hw.continuousOn _ _ hP contMDiffOn_discProd
  have hUc : ContinuousOn U strip := StripDisc.continuousOn_stripForm u
  have hUi : ∀ {q}, q ∈ interior strip → ContinuousAt U q := fun hq =>
    hUc.continuousAt (mem_interior_iff_mem_nhds.1 hq)
  -- inner times are not crossings, crossings are times of pairs
  have hnotF : ∀ q ∈ strip, U q ∈ innerRegion c ρ → quadrantTime q ∉ F := fun q hq hqi h => by
    have := point_notMem_freeProjection hρ (by linarith) h1 h0 hqi
    rw [hu.projection q hq] at this
    exact this ((hcross q hq).2 h)
  have hZne : ∀ q ∈ strip, U q ∈ pairRegion c β ρ → quadrantTime q ∉ F → Z (U q) ≠ 0 := by
    intro q hq hqp hqF h
    obtain ⟨-, p, hp, hp1, hpZ⟩ := pairRegion_sum hρ' hI h0 hqp
    rw [hu.projection q hq] at hp
    refine hqF ((hcross q hq).1 ?_)
    rwa [← (c.coord 0).left_inv hp1.1, hpZ, show pairSum β (discValues c 1 (U q)) = 0 from h,
      ← c.coord_point 0, (c.coord 0).left_inv (c.point_mem 0)] at hp
  have hbool : ∀ q ∈ interior strip, U q ∈ pairRegion c β ρ ∩ innerRegion c ρ →
      DP q = Z (U q) * DI q := fun q hq hqb =>
    valueDeriv_prod_eq_mul hρ hρ' hβ h1 h0 hI hqb (hπw q hq)
  set τ' : ℝ := if a then -τ else τ
  have hγ : innerWeight a τ = 1 - (τ' : ℂ) * Complex.I := by
    cases a <;> simp [innerWeight, τ']
  rw [hγ] at hN
  set σ : ℂ := innerSign a
  set f : ℂ → ℂ := fun z =>
    if z = 0 then 0
    else if U (stripTime z) ∈ innerRegion c ρ then σ * DI (stripTime z) / l
    else σ * DP (stripTime z) / (l * Z (U (stripTime z)))
  have hfI : ∀ z, z ≠ 0 → U (stripTime z) ∈ innerRegion c ρ →
      f z = σ * DI (stripTime z) / l := fun z hz hzi => by simp [f, hz, hzi]
  have hfP : ∀ z, z ≠ 0 → stripTime z ∈ interior strip → z ∉ F →
      U (stripTime z) ∈ pairRegion c β ρ → z ∈ closedQuadrant →
      f z = σ * DP (stripTime z) / (l * Z (U (stripTime z))) := by
    intro z hz hzi hzF hzp hzq
    by_cases hin : U (stripTime z) ∈ innerRegion c ρ
    · have hne := hZne _ (interior_subset hzi) hzp (by rwa [(quadrantTime_stripTime hzq hz).2])
      rw [hfI z hz hin, hbool _ hzi ⟨hzp, hin⟩]
      field_simp
    · simp [f, hz, hin]
  have hne0 : ∀ z ∈ quadrant, z ≠ (0 : ℂ) := fun z hz h => by simp [h, quadrant] at hz
  have hquad : IsOpen quadrant :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hsub : quadrant ⊆ closedQuadrant := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hTq : ∀ z ∈ quadrant, ContinuousAt stripTime z := fun z hz =>
    continuousOn_stripTime.continuousAt
      (mem_of_superset (hquad.mem_nhds hz) fun y hy => ⟨hsub hy, hne0 y hy⟩)
  -- the edges
  have hedge' : ∀ z ∈ closedQuadrant, z ≠ 0 → z ∉ quadrant →
      U (stripTime z) ∈ innerRegion c ρ := by
    intro z hz hz0 hzq
    obtain ⟨hm, he⟩ := quadrantTime_stripTime hz hz0
    have hmem := hu.mem _ hm
    refine hmem.resolve_left ?_
    rcases hm.1.1.eq_or_lt with h | h
    · have hb := (hedge (stripTime z).2).1
      rw [show ((0 : ℝ), (stripTime z).2) = stripTime z from Prod.ext h rfl] at hb
      exact (hTβ _ hb hmem).1
    rcases hm.1.2.eq_or_lt with h' | h'
    · have hb := (hedge (stripTime z).2).2
      rw [show ((1 : ℝ), (stripTime z).2) = stripTime z from Prod.ext h'.symm rfl] at hb
      exact (hTα _ hb hmem).1
    · refine absurd ?_ hzq
      rw [← he]
      refine quadrantTime_mem_quadrant ?_
      rw [strip, interior_prod_eq, interior_Icc, interior_univ]
      exact ⟨⟨h, h'⟩, mem_univ _⟩
  have htan : ∀ z ∈ closedQuadrant, z ≠ 0 → (z.im = 0 ∨ z.re = 0) →
      (z.im = 0 → (f z).im + τ' * ((starRingEnd ℂ)
        (freeQuotient (1 - τ' * Complex.I) x z) * f z).re = 0) ∧
      (z.re = 0 → ((starRingEnd ℂ) (freeQuotient (1 - τ' * Complex.I) x z) * f z).re -
        τ' * (f z).im = 0) := by
    intro z hz hz0 hax
    have hzq : z ∉ quadrant := fun h => hax.elim h.2.ne' h.1.ne'
    have hin := hedge' z hz hz0 hzq
    obtain ⟨hm, he⟩ := quadrantTime_stripTime hz hz0
    have hIz : I₀ (U (stripTime z)) = l * (σ * freeQuotient (1 - τ' * Complex.I) x z) := by
      obtain ⟨hT, -, hd⟩ := id hin
      have h := hu.inner _ hm hin _ ?_ hd
      · rwa [innerQuotient_eq, he, hγ] at h
      · have hp := points_splitChart_coordOuter (c := c) (r := 2 * ρ)
          ((Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
            (disjoint_coordOuter_coordDisc c _)).symm (U (stripTime z))).1
          ((Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
            (disjoint_coordOuter_coordDisc c _)).symm (U (stripTime z))).2
        rw [Prod.mk.eta, OpenPartialHomeomorph.right_inv _ hT] at hp
        exact hp ▸ Multiset.mem_cons_self _ _
    have hd : MDifferentiableAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ) I₀ (U (stripTime z)) :=
      (contMDiffOn_innerValue.contMDiffAt (hIo.mem_nhds hin)).mdifferentiableAt (by simp)
    have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl
    have hdiv : I₀ (U (stripTime z)) / l = σ * freeQuotient (1 - τ' * Complex.I) x z := by
      rw [hIz]; field_simp
    have hsm : ∀ A B : ℝ, ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℝ) ∞
        (fun z => A * (I₀ z / l).im + B * (Complex.normSq (I₀ z / l) - 1)) (innerRegion c ρ) := by
      intro A B
      refine ((contMDiff_iff_contDiff.2 (?_ : ContDiff ℝ ∞
        fun w : ℂ => A * (w / l).im + B * (Complex.normSq (w / l) - 1))).comp_contMDiffOn
        contMDiffOn_innerValue)
      simp only [div_eq_inv_mul]
      have hm : ContDiff ℝ ∞ fun w : ℂ => (l : ℂ)⁻¹ * w := contDiff_const.mul contDiff_id
      have hre := Complex.reCLM.contDiff.comp hm
      have him := Complex.imCLM.contDiff.comp hm
      simp only [Complex.normSq_apply]
      exact (contDiff_const.mul him).add
        (contDiff_const.mul (((hre.mul hre).add (him.mul him)).sub contDiff_const))
    rw [hfI z hz0 hin]
    refine ⟨fun him => ?_, fun hre => ?_⟩
    · have hs : (stripTime z).1 = 1 := by
        have h0' : Complex.arg z = 0 := Complex.arg_eq_zero_iff.2 ⟨hz.1, him⟩
        simp [stripTime, Complex.log_im, h0']
      have hz' : ((1 : ℝ), (stripTime z).2) = stripTime z := Prod.ext hs.symm rfl
      have h := hw.tangent_one (innerRegion c ρ) _ hIo (hsm 2 τ)
        (fun y hy => (hTα y hy.2 (Or.inr hy.1)).2) (stripTime z).2 (by rw [hz']; exact hin)
      rw [hz', valueDeriv_circle hd, hdiv] at h
      simp only [σ, τ', DI] at h ⊢
      cases a <;> simp [innerSign, Complex.mul_re, Complex.div_ofReal_re,
        Complex.div_ofReal_im] at h ⊢ <;> ring_nf at h ⊢ <;> linarith
    · have hs : (stripTime z).1 = 0 := by
        have hip : 0 < z.im := hz.2.lt_of_ne fun h => hz0 (Complex.ext hre h.symm)
        have h0' : Complex.arg z = π / 2 := Complex.arg_eq_pi_div_two_iff.2 ⟨hre, hip⟩
        simp [stripTime, Complex.log_im, h0']
      have hz' : ((0 : ℝ), (stripTime z).2) = stripTime z := Prod.ext hs.symm rfl
      have h := hw.tangent_zero (innerRegion c ρ) _ hIo (hsm (-(2 * τ)) 1)
        (fun y hy => (hTβ y hy.2 (Or.inr hy.1)).2) (stripTime z).2 (by rw [hz']; exact hin)
      rw [hz', valueDeriv_circle hd, hdiv] at h
      simp only [σ, τ', DI] at h ⊢
      cases a <;> simp [innerSign, Complex.mul_re, Complex.div_ofReal_re,
        Complex.div_ofReal_im] at h ⊢ <;> ring_nf at h ⊢ <;> linarith
  -- the two ends
  have hlim : ∀ {G : Filter ℂ} {z₀ : SymmetricProductSpace X (d + 1)} {E : Filter (ℝ × ℝ)},
      Tendsto stripTime G E → Tendsto U E (𝓝 z₀) → z₀ ∈ innerRegion c ρ →
      Tendsto DI E (𝓝 0) → (∀ᶠ z in G, z ≠ 0) → Tendsto f G (𝓝 0) := by
    intro G z₀ E hT hU hz₀ hD hne
    have h := ((hD.comp hT).const_mul (σ / (l : ℂ)))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [(hU.comp hT).eventually_mem (hIo.mem_nhds hz₀), hne] with z hz hz0
    rw [hfI z hz0 hz, Function.comp_apply]
    ring
  -- continuity
  have hcont : ContinuousOn f (closedQuadrant \ ↑F) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      have h := hlim tendsto_stripTime_zero (GLUB.tendsto_stripForm_atBot hW) hx₁
        (hw.tendsto_atBot _ _ hIo contMDiffOn_innerValue hx₁)
        (eventually_nhdsWithin_of_forall fun z hz => hz.2)
      have h' : ContinuousWithinAt f (closedQuadrant \ {0}) 0 := by
        simpa [ContinuousWithinAt, f] using h
      rw [← continuousWithinAt_sdiff_self] at h' ⊢
      exact h'.mono fun y hy => ⟨⟨hy.1.1, hy.2⟩, hy.2⟩
    obtain ⟨hm, he⟩ := quadrantTime_stripTime hz.1 hz0
    have hne : {y : ℂ | y ≠ 0} ∈ 𝓝 z := isOpen_ne.mem_nhds hz0
    have hTc : ContinuousWithinAt stripTime ((closedQuadrant \ ↑F) ∩ {y | y ≠ 0}) z :=
      (continuousOn_stripTime z ⟨hz.1, hz0⟩).mono fun y hy => ⟨hy.1.1, hy.2⟩
    have hmaps : MapsTo stripTime ((closedQuadrant \ ↑F) ∩ {y | y ≠ 0}) strip :=
      fun y hy => (quadrantTime_stripTime hy.1.1 hy.2).1
    refine (continuousWithinAt_inter hne).1 ?_
    by_cases hin : U (stripTime z) ∈ innerRegion c ρ
    · have hev : ∀ᶠ y in 𝓝[(closedQuadrant \ ↑F) ∩ {y | y ≠ 0}] z,
          stripTime y ∈ strip ∩ U ⁻¹' innerRegion c ρ ∧ y ≠ 0 := by
        filter_upwards [((hUc _ hm).comp hTc hmaps).eventually_mem (hIo.mem_nhds hin),
          self_mem_nhdsWithin] with y hy hy'
        exact ⟨⟨hmaps hy', hy⟩, hy'.2⟩
      have hD : ContinuousWithinAt (DI ∘ stripTime) ((closedQuadrant \ ↑F) ∩ {y | y ≠ 0}) z :=
        Tendsto.comp (hDI _ ⟨hm, hin⟩)
          (tendsto_nhdsWithin_iff.2 ⟨hTc, hev.mono fun y hy => hy.1⟩)
      refine ((hD.const_mul σ).div_const (l : ℂ)).congr_of_eventuallyEq
        (hev.mono fun y hy => ?_) (hfI z hz0 hin)
      exact hfI y hy.2 hy.1.2
    · have hzq : z ∈ quadrant := by_contra fun h => hin (hedge' z hz.1 hz0 h)
      have hzi := stripTime_mem_interior hzq
      have hp := (hu.mem _ hm).resolve_right hin
      have hZ := hZne _ hm hp (by rw [he]; exact hz.2)
      refine ContinuousAt.continuousWithinAt ?_
      have hev : ∀ᶠ y in 𝓝 z, y ∈ quadrant ∧ y ∉ F ∧
          U (stripTime y) ∈ pairRegion c β ρ := by
        filter_upwards [hquad.mem_nhds hzq, F.finite_toSet.isClosed.isOpen_compl.mem_nhds hz.2,
          ((hUi hzi).comp (hTq z hzq)).eventually_mem (hP.mem_nhds hp)] with y h1 h2 h3
        exact ⟨h1, h2, h3⟩
      have hD : ContinuousAt (DP ∘ stripTime) z :=
        (hDP.continuousAt (inter_mem (mem_interior_iff_mem_nhds.1 hzi)
          ((hUi hzi).preimage_mem_nhds (hP.mem_nhds hp)))).comp (hTq z hzq)
      have hZc : ContinuousAt (Z ∘ U ∘ stripTime) z :=
        ContinuousAt.comp (g := Z) (f := U ∘ stripTime)
          ((contMDiffOn_discSum hρ hβ h1).continuousOn.continuousAt (hP.mem_nhds hp))
          ((hUi hzi).comp (hTq z hzq))
      refine ((hD.const_mul σ).div (hZc.const_mul (l : ℂ))
        (mul_ne_zero (Complex.ofReal_ne_zero.2 hl) hZ)).congr_of_eventuallyEq
        (hev.mono fun y hy => ?_)
      exact hfP y (hne0 y hy.1) (stripTime_mem_interior hy.1) hy.2.1 hy.2.2 (hsub hy.1)
  -- holomorphy
  have hdiff : DifferentiableOn ℂ f (quadrant \ ↑F) := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have hzi := stripTime_mem_interior hz.1
    obtain ⟨hm, he⟩ := quadrantTime_stripTime (hsub hz.1) (hne0 z hz.1)
    by_cases hin : U (stripTime z) ∈ innerRegion c ρ
    · obtain ⟨hd1, hd2⟩ := hw.holomorphic _ _ hIo contMDiffOn_innerValue _ hzi hin
        (hinner _ hzi hin)
      refine (((differentiableAt_comp_stripTime hz.1 hd1 hd2).const_mul σ).div_const
        (l : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hquad.mem_nhds hz.1,
        ((hUi hzi).comp (hTq z hz.1)).eventually_mem (hIo.mem_nhds hin)] with y hy hy'
      exact hfI y (hne0 y hy) hy'
    · have hp := (hu.mem _ hm).resolve_right hin
      obtain ⟨-, hint⟩ := hpair _ hzi hp hin
      obtain ⟨hd1, hd2⟩ := hw.holomorphic _ P hP contMDiffOn_discProd _ hzi hp
        (hint.mono fun y hy v => (hy v).1)
      have hZs := cauchyRiemann_comp_stripForm hJ hhol hzi
        (((contMDiffOn_discSum hρ hβ h1).contMDiffAt (hP.mem_nhds hp)).mdifferentiableAt
          (by simp)) fun v => (hint.self_of_nhds v).2
      have hZ := hZne _ hm hp (by rw [he]; exact hz.2)
      refine (((differentiableAt_comp_stripTime hz.1 hd1 hd2).const_mul σ).div
        ((differentiableAt_comp_stripTime hz.1 hZs.1 hZs.2).const_mul (l : ℂ))
        (mul_ne_zero (Complex.ofReal_ne_zero.2 hl) hZ)).congr_of_eventuallyEq ?_
      filter_upwards [hquad.mem_nhds hz.1,
        F.finite_toSet.isClosed.isOpen_compl.mem_nhds hz.2,
        ((hUi hzi).comp (hTq z hz.1)).eventually_mem (hP.mem_nhds hp)] with y h1' h2' h3'
      exact hfP y (hne0 y h1') (stripTime_mem_interior h1') h2' h3' (hsub h1')
  -- the poles
  have hpF : ∀ p ∈ F, U (stripTime p) ∈ pairRegion c β ρ := by
    intro p hp
    have hpq := hF hp
    obtain ⟨hm, he⟩ := quadrantTime_stripTime (hsub hpq) (hne0 p hpq)
    exact (hu.mem _ hm).resolve_right fun h => hnotF _ hm h (he.symm ▸ hp)
  have hDPc : ∀ p ∈ F, ContinuousAt DP (stripTime p) := fun p hp =>
    hDP.continuousAt (inter_mem (mem_interior_iff_mem_nhds.1 (stripTime_mem_interior (hF hp)))
      ((hUi (stripTime_mem_interior (hF hp))).preimage_mem_nhds (hP.mem_nhds (hpF p hp))))
  have hpole : ∀ p ∈ F, Tendsto (fun z => (z - p) ^ 2 * f z) (𝓝[≠] p) (𝓝 0) := by
    intro p hp
    have hpq := hF hp
    have hlim : Tendsto (fun z => (z - p) ^ 2 / g z * (σ * DP (stripTime z) / l)) (𝓝[≠] p)
        (𝓝 0) := by
      have := (hg2 p hp).mul (((((hDPc p hp).comp (hTq p hpq)).const_mul σ).div_const
        (l : ℂ)).tendsto.mono_left nhdsWithin_le_nhds)
      rwa [zero_mul] at this
    refine hlim.congr' ?_
    have hall : ∀ᶠ z in 𝓝[≠] p, z ∈ quadrant ∧ z ∉ F ∧ U (stripTime z) ∈ pairRegion c β ρ ∧
        ∀ w ∈ points (stripForm v (stripTime z)), w ∈ coordDisc c 1 → c.coord 0 w = g z := by
      filter_upwards [nhdsWithin_le_nhds (hquad.mem_nhds hpq),
        nhdsWithin_le_nhds (((hUi (stripTime_mem_interior hpq)).comp (hTq p hpq)).eventually_mem
          (hP.mem_nhds (hpF p hp))),
        nhdsWithin_le_nhds (hg p hp), self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((F.finite_toSet.subset
          (Set.sdiff_subset (s := (↑F : Set ℂ)) (t := {p}))).isClosed.isOpen_compl.mem_nhds
            (by simp))] with z h1' h2' h3' h4' h5'
      exact ⟨h1', fun h => h5' ⟨h, h4'⟩, h2', h3'⟩
    filter_upwards [hall] with z hz
    obtain ⟨hzq, hzF, hzp, hzg⟩ := hz
    obtain ⟨hm, -⟩ := quadrantTime_stripTime (hsub hzq) (hne0 z hzq)
    obtain ⟨-, p', hp', hp1, hpZ⟩ := pairRegion_sum hρ' hI h0 hzp
    rw [hu.projection _ hm] at hp'
    have hgZ : g z = Z (U (stripTime z)) := (hzg p' hp' hp1).symm.trans hpZ
    rw [hfP z (hne0 z hzq) (stripTime_mem_interior hzq) hzF hzp (hsub hzq), hgZ]
    ring
  have hinf : Tendsto f (cocompact ℂ ⊓ 𝓟 closedQuadrant) (𝓝 0) :=
    hlim tendsto_stripTime_cocompact (GLUB.tendsto_stripForm_atTop hW) hy₁
      (hw.tendsto_atTop _ _ hIo contMDiffOn_innerValue hy₁)
      (mem_inf_of_left (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact)
  have hzero := eqOn_zero_of_tangent hF hN hcont hdiff hpole
    (fun z hz him => by
      by_cases hz0 : z = 0
      · simp [f, hz0]
      · exact (htan z hz hz0 (Or.inl him)).1 him)
    (fun z hz hre => by
      by_cases hz0 : z = 0
      · simp [f, hz0]
      · exact (htan z hz hz0 (Or.inr hre)).2 hre)
    (by simp [f]) hinf
  -- back to the field
  have hσ : σ ≠ 0 := by cases a <;> simp [σ, innerSign]
  have hoff : ∀ q ∈ interior strip, quadrantTime q ∉ F →
      (U q ∈ innerRegion c ρ → DI q = 0) ∧ (U q ∈ pairRegion c β ρ → DP q = 0) := by
    intro q hq hqF
    have hqz := quadrantTime_mem_quadrant hq
    have he := stripTime_quadrantTime (interior_subset hq)
    have hf0 := hzero ⟨hsub hqz, hqF⟩
    refine ⟨fun hin => ?_, fun hp => ?_⟩
    · rw [hfI _ (hne0 _ hqz) (by rwa [he]), he] at hf0
      simpa [hσ, hl] using hf0
    · rw [hfP _ (hne0 _ hqz) (by rwa [he]) hqF (by rwa [he]) (hsub hqz), he] at hf0
      simpa [hσ, hl, hZne q (interior_subset hq) hp hqF] using hf0
  intro q hq
  have hπ := hπw q hq
  by_cases hqF : quadrantTime q ∈ F
  · have hp : U q ∈ pairRegion c β ρ := (hu.mem q (interior_subset hq)).resolve_right
      fun h => hnotF q (interior_subset hq) h hqF
    refine eq_zero_of_pair_deriv hρ (by linarith) hβ h1 h0 hI hL hp
      (pairRegion_sum hρ' hI h0 hp).1
      (hpair q hq hp fun h => hnotF q (interior_subset hq) h hqF).1 hπ ?_
    -- limit of the zeros at nearby times
    have he := stripTime_quadrantTime (interior_subset hq)
    have hqz := quadrantTime_mem_quadrant hq
    have hc : ContinuousAt (DP ∘ stripTime) (quadrantTime q) :=
      (hDPc _ hqF).comp (hTq _ hqz)
    have hev : ∀ᶠ z in 𝓝[≠] quadrantTime q, (DP ∘ stripTime) z = 0 := by
      filter_upwards [nhdsWithin_le_nhds (hquad.mem_nhds hqz),
        nhdsWithin_le_nhds (((hUi (by rwa [he])).comp (hTq _ hqz)).eventually_mem
          (hP.mem_nhds (by rwa [Function.comp_apply, he]))),
        self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((F.finite_toSet.subset (Set.sdiff_subset
          (s := (↑F : Set ℂ)) (t := {quadrantTime q}))).isClosed.isOpen_compl.mem_nhds (by simp))]
        with z h1' h2' h3' h4'
      refine (hoff _ (stripTime_mem_interior h1') ?_).2 h2'
      rw [(quadrantTime_stripTime (hsub h1') (hne0 z h1')).2]
      exact fun h => h4' ⟨h, h3'⟩
    have h := tendsto_nhds_unique ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      tendsto_const_nhds
    simpa [Function.comp_apply, he, DP] using h
  · by_cases hin : U q ∈ innerRegion c ρ
    · exact eq_zero_of_inner_deriv (by linarith) h1 h0 hin hπ ((hoff q hq hqF).1 hin)
    · have hp := (hu.mem q (interior_subset hq)).resolve_right hin
      exact eq_zero_of_pair_deriv hρ (by linarith) hβ h1 h0 hI hL hp
        (pairRegion_sum hρ' hI h0 hp).1 (hpair q hq hp hin).1 hπ ((hoff q hq hqF).2 hp)

end FloerAnalysis.Link

end
