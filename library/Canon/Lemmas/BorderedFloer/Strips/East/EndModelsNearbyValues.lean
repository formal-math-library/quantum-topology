/-
Late curves through a collision as maps near the merged curve.
-/
import Canon.Lemmas.BorderedFloer.CurveOccupancy
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsEquation
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsNearbyForm
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.NearbySection

/-!
# Late curves as maps near the merged curve

In a disc of a split level a late curve is the value with the offsets times the exponential of a
small exponent, which is smooth, real on the axis and solves the equation up to the term of the
cut off correction.  The map that is the centre times this exponential in the closed inner parts
and the late curve elsewhere has the punctures of the merged curve and tends to it with
holomorphic readings at them.

## Main definitions

* `BorderedFloer.Strips.East.LevelSplit.regularExponent`: the exponent.

## Main results

* `BorderedFloer.Strips.East.LevelSplit.equation_regularExponent`: its equation.
* `BorderedFloer.Strips.East.LevelSplit.exists_late_values`: the maps.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis SectorPuncture
open StableMappingClass.Moduli BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips.East.LevelSplit

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (S : LevelSplit M t₀)

/-- What the regular part `g` of a late curve has beyond that of the disc, with the correction
where it is cut off. -/
def regularExponent (q : X) (δ : Fin 2 → ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  g z - S.holo q z + ((1 - S.cut z : ℝ) : ℂ) * correction (S.exps q) δ z

/-- In the inner part there is no correction. -/
theorem regularExponent_of_near (q : X) (δ : Fin 2 → ℝ) (g : ℂ → ℂ) {z : ℂ}
    (hz : ‖z‖ ≤ S.cut.rIn) : S.regularExponent q δ g z = g z - S.holo q z := by
  simp [regularExponent, S.cut.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz)]

variable {q : X} {δ : Fin 2 → ℝ} {g : ℂ → ℂ} {r : ℝ}

/-- **The value times the exponential** is that of the late curve. -/
theorem value_mul_exp (hδ : ‖δ‖ < S.innerRadius) {x : ℝ × ℝ} (hx : x.1 ≤ 1) :
    S.value δ q x * Complex.exp (S.regularExponent q δ g (edgeCoord t₀ x)) =
      Complex.exp ((S.angle q : ℂ) * Complex.I + g (edgeCoord t₀ x)) *
        mergedPower (S.exps q) δ (edgeCoord t₀ x) := by
  obtain ⟨hi, -, -⟩ := S.innerRadius_spec
  set z := edgeCoord t₀ x
  rw [value, mergedFactor]
  split_ifs with h
  · rw [S.regularExponent_of_near q δ g (by
      rw [innerRadius] at h
      linarith [S.cut.rIn_pos]), mul_right_comm, ← Complex.exp_add]
    simp only [z]
    ring_nf
  · have hb : ∀ j, |δ j| < ‖z‖ := abs_apply_lt hδ (not_lt.1 h)
    have h0 : z ≠ 0 := norm_pos_iff.1 (hi.trans_le (not_lt.1 h))
    rw [mergedPower_eq_exp (edgeCoord_im_nonneg hx) hb, upperPower_of_ne _ h0, cutCorrection]
    simp only [← Complex.exp_add, regularExponent, bump]
    congr 1
    push_cast
    ring

variable (hq : q ∈ S.level) (hr : r ≤ S.radius) (hg : DifferentiableOn ℂ g (ball 0 r))
include hq hr hg

/-- The exponent is smooth. -/
theorem contDiffOn_regularExponent (hδ : ‖δ‖ < S.innerRadius) :
    ContDiffOn ℝ ∞ (S.regularExponent q δ g) (ball 0 r) := fun z hz => by
  have hd : DifferentiableOn ℂ (fun w => g w - S.holo q w) (ball 0 r) :=
    hg.sub ((S.isMergeDisc hq).holomorphic.1.mono (ball_subset_ball hr))
  have h1 : ContDiffAt ℝ ∞ (fun w => g w - S.holo q w) z :=
    ((hd.analyticAt (isOpen_ball.mem_nhds hz)).contDiffAt).restrict_scalars ℝ
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_ge ‖z‖ S.cut.rIn with h | h
  · refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with w hw
    exact S.regularExponent_of_near q δ g (le_of_lt hw)
  · have hb : ∀ j, |δ j| < ‖z‖ := fun j => ((norm_le_pi_norm δ j).trans_lt hδ).trans_le
      (le_trans (by rw [innerRadius]; linarith [S.cut.rIn_pos]) h)
    exact h1.add ((Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (contDiffAt_const.sub S.cut.contDiff.contDiffAt)).mul
      ((contDiffAt_correction (S.exps q) hb).comp z (f := fun w : ℂ => (δ, w))
        (contDiffAt_const.prodMk contDiffAt_id)))

omit hg in
/-- The exponent is real on the axis. -/
theorem regularExponent_im (hreal : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (g z).im = 0)
    (hδ : ‖δ‖ < S.innerRadius) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) (hi : z.im = 0) :
    (S.regularExponent q δ g z).im = 0 := by
  have h1 := hreal z hz hi
  have h2 := (S.isMergeDisc hq).holomorphic.2 z (ball_subset_ball hr hz) hi
  rcases le_or_gt ‖z‖ S.cut.rIn with h | h
  · simp [S.regularExponent_of_near q δ g h, h1, h2]
  · have hb : ∀ j, |δ j| < ‖z‖ := fun j => ((norm_le_pi_norm δ j).trans_lt hδ).trans_le
      (le_trans (by rw [innerRadius]; linarith [S.cut.rIn_pos]) h.le)
    have h3 := correction_conj (κ := S.exps q) hb
    rw [Complex.conj_eq_iff_im.2 hi] at h3
    rw [regularExponent]
    simp [h1, h2, Complex.conj_eq_iff_im.1 h3.symm]

/-- **The equation of the exponent**: the term, with the opposite sign. -/
theorem equation_regularExponent (hδ : ‖δ‖ < S.innerRadius) {x : ℝ × ℝ}
    (hx : x ∈ openMergeRegion t₀ r) :
    fderiv ℝ (fun y => S.regularExponent q δ g (edgeCoord t₀ y)) x (1, 0) +
        Complex.I * fderiv ℝ (fun y => S.regularExponent q δ g (edgeCoord t₀ y)) x (0, 1) =
      -S.term δ (S.chart q) x := by
  set z := edgeCoord t₀ x
  have hec : Continuous (edgeCoord t₀) := (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous
  have hzr : z ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 hx.2
  have hd : DifferentiableAt ℂ (fun w => g w - S.holo q w) z :=
    (hg.differentiableAt (isOpen_ball.mem_nhds hzr)).sub
      ((S.isMergeDisc hq).holomorphic.1.differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball hr hzr)))
  rw [S.term_of_mem hq]
  rcases lt_or_ge ‖z‖ (2 * S.innerRadius) with h | h
  · have hnear : ∀ᶠ y in 𝓝 x, ‖edgeCoord t₀ y‖ < 2 * S.innerRadius :=
      (isOpen_lt hec.norm continuous_const).mem_nhds h
    have hev : (fun y => S.regularExponent q δ g (edgeCoord t₀ y)) =ᶠ[𝓝 x]
        fun y => g (edgeCoord t₀ y) - S.holo q (edgeCoord t₀ y) := by
      filter_upwards [hnear] with y hy
      refine S.regularExponent_of_near q δ g (le_of_lt ?_)
      rwa [innerRadius, mul_div_cancel₀ _ two_ne_zero] at hy
    rw [hev.fderiv_eq, correctionTerm_of_eventuallyEq (hnear.mono fun y hy => S.bump_spec.2.1 y hy),
      neg_zero]
    exact equation_comp_edgeCoord (f := fun w => g w - S.holo q w) hd
  · have hb : ∀ j, |δ j| < ‖z‖ :=
      abs_apply_lt hδ (by linarith [S.innerRadius_spec.1])
    set f : ℂ → ℂ := fun w => g w - S.holo q w + correction (S.exps q) δ w
    have hf : DifferentiableAt ℂ f z := hd.add (differentiableAt_correction _ hb)
    have heq : (fun y => S.regularExponent q δ g (edgeCoord t₀ y)) =
        fun y => f (edgeCoord t₀ y) - cutCorrection (S.exps q) t₀ S.bump δ y := by
      funext y
      simp only [regularExponent, f, cutCorrection, bump]
      push_cast
      ring
    have h1 : DifferentiableAt ℝ (fun y => f (edgeCoord t₀ y)) x :=
      (hf.restrictScalars ℝ).comp x (hasFDerivAt_edgeCoord x).differentiableAt
    have h2 : DifferentiableAt ℝ (cutCorrection (S.exps q) t₀ S.bump δ) x :=
      ((contDiffAt_cutCorrection S.bump_spec.1 hb).comp (f := fun y : ℝ × ℝ => (δ, y)) x
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    rw [heq, fderiv_fun_sub h1 h2]
    simp only [sub_apply]
    linear_combination equation_comp_edgeCoord (t₀ := t₀) (x := x) hf -
      equation_cutCorrection (κ := S.exps q) (δ := δ)
        ((S.bump_spec.1.differentiable (by simp)) x) hb

omit hq hr hg in
/-- The exponents tend to zero uniformly with the offsets. -/
theorem tendstoUniformlyOn_regularExponent {δ : ℕ → Fin 2 → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {g : ℕ → ℂ → ℂ} (hg : TendstoUniformlyOn g (S.holo q) atTop (closedBall 0 r)) :
    TendstoUniformlyOn (fun n => S.regularExponent q (δ n) (g n)) 0 atTop (closedBall 0 r) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have hev : ∀ᶠ d : Fin 2 → ℝ in 𝓝 0, ∀ z ∈ closedBall (0 : ℂ) r,
      ‖((1 - S.cut z : ℝ) : ℂ) * correction (S.exps q) d z‖ < ε / 2 := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun z _ => ?_
    rcases lt_or_ge ‖z‖ S.cut.rIn with h | h
    · filter_upwards [continuousAt_snd.eventually_mem
        ((isOpen_lt continuous_norm continuous_const).mem_nhds (x := z) h)] with a ha
      rw [S.cut.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (le_of_lt ha)), sub_self]
      simp [half_pos hε]
    · have hb : ∀ j, |(0 : Fin 2 → ℝ) j| < ‖z‖ := fun j => by
        simpa using S.cut.rIn_pos.trans_le h
      have hc : ContinuousAt (fun a : (Fin 2 → ℝ) × ℂ =>
          ((1 - S.cut a.2 : ℝ) : ℂ) * correction (S.exps q) a.1 a.2) (0, z) :=
        (Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.sub ((S.cut.contDiff (n := (⊤ : ℕ∞))).continuous.continuousAt.comp
            continuousAt_snd))).mul (contDiffAt_correction (n := ⊤) _ hb).continuousAt
      exact hc.norm.eventually_lt continuousAt_const (by simp [correction_zero, half_pos hε])
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hg (ε / 2) (half_pos hε), hδ.eventually hev]
    with n h1 h2 z hz
  have h3 := h1 z hz
  rw [dist_eq_norm, norm_sub_rev] at h3
  rw [Pi.zero_apply, dist_zero_left]
  exact (norm_add_le _ _).trans_lt (by linarith [h2 z hz])

omit hr hg in
/-- The closed inner part is the part of the disc with a small coordinate. -/
theorem mem_rim_iff {p : X} (hp : p ∈ S.disc q) :
    p ∈ S.rim q ↔ ‖S.coord q p‖ ≤ S.cut.rOut := by
  refine ⟨?_, fun h => ⟨_, ⟨hp.2.1, h⟩, M.chartPoint_coord hp.1⟩⟩
  rintro ⟨x, hx, rfl⟩
  have hd := S.isMergeDisc hq
  have hxm : x ∈ mergeRegion t₀ S.radius := ⟨hx.1, hx.2.trans_lt S.cut_lt⟩
  have h := (M.chartPoint_mem ⟨mem_strip_of_mem_mergeRegion hd.radius.2 hxm, (hd.part x hxm).1⟩).2
  rw [coord, h, ContinuousLinearEquiv.apply_symm_apply]
  exact hx.2

omit hr hg in
/-- Only the puncture of a disc is at east infinity. -/
theorem mem_east_iff_of_mem_disc {p : X} (hp : p ∈ S.disc q) : p ∈ E ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ hq.1⟩
  have := (S.isMergeDisc hq).east _ hp.2
  rw [M.chartPoint_coord hp.1] at this
  exact this.2 (this.1.1 h)

omit hq hr hg

variable [BorderedRiemannSurface X] [CompactSpace X] {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {ρ σ : Finset (Fin (4 * k) × Fin (4 * k))} {pt md tp : X → Fin (4 * k)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
  {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ} {xn yn : ℕ → H.Generator}
  {ρn : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))} {b : ℕ → M.data.Parameter} {d : ℕ → ℝ}
  {Φ : ∀ n, X → Xn n}

/-- **Late curves as maps near the merged curve.**  They are the late curves off the closed inner
parts and tend to the merged curve; in the discs their readings are exponents that solve the
equation up to the term, and the late curves are the values with the offsets times their
exponentials. -/
theorem exists_late_values (hS : S.IsSplitAlong ρ σ pt md tp)
    (h : IsSimpleCurve H Js x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hE : ∀ q ∈ E, ∃ l, M.data.centre l = v q)
    {l₀ : κ} (hl₀ : M.data.centre l₀ = 1 + t₀ * Complex.I)
    (hn : ∀ n, IsSimpleCurve H Js (xn n) (yn n) (ρn n) (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hlow : ∀ᶠ n in atTop, ∀ q ∈ En n, vn n q = 1 + t₀ * Complex.I →
      ∀ c, H.HasChord (un n) q c → c ∈ ρ)
    (hb : Tendsto b atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0))
    (hsrc : ∀ᶠ n in atTop, (b n).2 l₀ = 0 ∧ 0 < d n ∧ IsHomeomorph (Φ n) ∧ Φ n '' Pm = Pmn n ∧
      Φ n '' Pp = Ppn n ∧ Φ n '' S.splitEast ![0, d n] = En n ∧
      (∀ r, Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X) ∧
      ∀ r ∉ Pm ∪ Pp, vn n (Φ n r) = M.data.deform (b n) r)
    (hlim : ∀ r, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2)) (atTop ×ˢ 𝓝 r) (𝓝 (u r))) :
    ∃ (r : ℝ) (f : ℕ → X → H.Surface) (w : X → ℕ → ℂ → ℂ),
      S.cut.rOut < r ∧ r < S.radius ∧
      (∀ᶠ n in atTop, ∀ p, IsCurveLikeAt v Pm Pp E (f n) p) ∧
      (∀ p, Tendsto (fun a : ℕ × X => f a.1 a.2) (atTop ×ˢ 𝓝 p) (𝓝 (u p))) ∧
      (∀ j, ∀ q ∈ E, q ∈ M.cover.nbhd j → M.HasEastReadings f j q) ∧
      ∀ᶠ n in atTop, (∀ p, (∀ q ∈ S.level, p ∉ S.rim q) → f n p = un n (Φ n p)) ∧
        ∀ q ∈ S.level, ContDiffOn ℝ ∞ (w q n) (ball 0 r) ∧
          (∀ x ∈ openMergeRegion t₀ r,
            fderiv ℝ (fun y => w q n (edgeCoord t₀ y)) x (1, 0) +
              Complex.I * fderiv ℝ (fun y => w q n (edgeCoord t₀ y)) x (0, 1) =
                -S.term ![0, d n] (S.chart q) x) ∧
          ∀ p ∈ S.disc q, ‖S.coord q p‖ < r →
            (p ≠ q → M.cover.fibreReading M.system M.centre (S.chart q) p (f n p) =
              scalarEquiv.symm (w q n (S.coord q p))) ∧
            un n (Φ n p) = H.endChart.symm (S.value ![0, d n] q
              (Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun p)) *
                Complex.exp (w q n (S.coord q p))) := by
  classical
  have : T2Space X := BorderedRiemannSurface.toT2Space
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hfin : S.level.Finite :=
    (h.punctures.1.subset subset_union_right).subset fun q hq => hq.1
  set r := (S.cut.rOut + S.radius) / 2
  have hr1 : S.cut.rOut < r := by simp only [r]; linarith [S.cut_lt]
  have hr2 : r < S.radius := by simp only [r]; linarith [S.cut_lt]
  have hr0 : 0 < r := S.cut.rOut_pos.trans hr1
  choose! g hglim hg using fun q (hq : q ∈ S.level) =>
    S.exists_late_form hq hS h hJ hsep hl₀ hn hlow hb hd hsrc hlim hr0 hr2
  set δn : ℕ → Fin 2 → ℝ := fun n => ![0, d n]
  have hδ : Tendsto δn atTop (𝓝 0) := tendsto_pi_nhds.2 fun j => by
    fin_cases j
    · exact tendsto_const_nhds
    · exact hd
  set w : X → ℕ → ℂ → ℂ := fun q n => S.regularExponent q (δn n) (g q n)
  have hwlim : ∀ q ∈ S.level, TendstoUniformlyOn (w q) 0 atTop (closedBall 0 r) := fun q hq =>
    S.tendstoUniformlyOn_regularExponent hδ (hglim q hq)
  -- the maps
  let f : ℕ → X → H.Surface := fun n p => if hp : ∃ q ∈ S.level, p ∈ S.rim q then
      H.endChart.symm (H.endChart (M.centre p) *
        Complex.exp (w hp.choose n (S.coord hp.choose p)))
    else un n (Φ n p)
  have hfoff : ∀ n p, (∀ q ∈ S.level, p ∉ S.rim q) → f n p = un n (Φ n p) := fun n p hp =>
    dif_neg fun ⟨q, hq, hpq⟩ => hp q hq hpq
  set Λ : Set X := ⋃ q ∈ S.level, S.rim q
  have hΛ : IsClosed Λ := hfin.isClosed_biUnion fun q hq => (S.rim_spec hq).1
  have hΛiff : ∀ p, p ∈ Λᶜ ↔ ∀ q ∈ S.level, p ∉ S.rim q := fun p => by simp [Λ]
  have heast : ∀ q ∈ S.level, ¬ Disjoint (M.cover.nbhd (S.chart q)) E := fun q hq =>
    not_disjoint_iff.2 ⟨q, (S.isMergeDisc hq).puncture.2.1, hq.1⟩
  have hgood : ∀ᶠ n in atTop, ‖δn n‖ < S.innerRadius ∧ ∀ q ∈ S.level,
      DifferentiableOn ℂ (g q n) (ball 0 r) ∧
      (∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (g q n z).im = 0) ∧
      ∀ p ∈ S.disc q, ‖S.coord q p‖ < r →
        f n p = H.endChart.symm (H.endChart (M.centre p) * Complex.exp (w q n (S.coord q p))) ∧
        H.endChart (M.centre p) * Complex.exp (w q n (S.coord q p)) ∈ H.endChart.target ∧
        (p ≠ q → M.cover.fibreReading M.system M.centre (S.chart q) p (f n p) =
          scalarEquiv.symm (w q n (S.coord q p))) ∧
        un n (Φ n p) = H.endChart.symm (S.value (δn n) q
          (Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun p)) *
            Complex.exp (w q n (S.coord q p))) := by
    filter_upwards [hδ.norm.eventually (gt_mem_nhds (by simpa using S.innerRadius_spec.1)),
      hfin.eventually_all.2 fun q hq => (hg q hq).and
        (Metric.tendstoUniformlyOn_iff.1 (hwlim q hq) _ (lt_min M.radius_pos Real.pi_pos))]
      with n hδn hall
    refine ⟨hδn, fun q hq => ?_⟩
    obtain ⟨⟨hgd, hgr, hge⟩, hw⟩ := hall q hq
    refine ⟨hgd, hgr, fun p hp hlt => ?_⟩
    have hw' : ‖w q n (S.coord q p)‖ < min M.radius π := by
      simpa using hw _ (mem_closedBall_zero_iff.2 hlt.le)
    have hpn := M.cover.mem_nbhd hp.1
    have hy := (M.east_value (heast q hq) hpn
      (w := scalarEquiv.symm (w q n (S.coord q p))) (by
        rw [norm_scalarEquiv_symm]; exact hw'.trans_le (min_le_left _ _))).1
    rw [ContinuousLinearEquiv.apply_symm_apply] at hy
    obtain ⟨hz, -, hinv⟩ := S.coord_spec hq hp
    set x := Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun p)
    have hval : un n (Φ n p) =
        H.endChart.symm (S.value (δn n) q x * Complex.exp (w q n (S.coord q p))) := by
      obtain ⟨hs, he⟩ := hge _ ⟨mem_ball_zero_iff.2 hlt, hz.2⟩
      rw [hinv] at hs he
      rw [← H.endChart.left_inv hs, he]
      exact congrArg H.endChart.symm (S.value_mul_exp hδn hp.2.1).symm
    suffices hfp : f n p =
        H.endChart.symm (H.endChart (M.centre p) * Complex.exp (w q n (S.coord q p))) by
      refine ⟨hfp, hy, fun hpq => ?_, hval⟩
      have hpE : p ∉ E := fun hh => hpq ((S.mem_east_iff_of_mem_disc hq hp).1 hh)
      have him := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt (hw'.trans_le (min_le_right _ _)))
      rw [M.east_spec.2.2.2.2 _ (heast q hq) p hpn (M.centre_ne_puncture hpE), hfp,
        H.endChart.right_inv hy, mul_div_cancel_left₀ _ (FlatSystem.endChart_ne_zero
          (M.norm_endChart_centre (heast q hq) hpn).1 (M.centre_ne_puncture hpE)),
        Complex.log_exp him.1 him.2.le]
    by_cases hrim : ∃ q' ∈ S.level, p ∈ S.rim q'
    · have hc : hrim.choose = q := S.eq_of_mem_disc hrim.choose_spec.1 hq
        ((S.rim_spec hrim.choose_spec.1).2 hrim.choose_spec.2) hp
      simp only [f, dif_pos hrim, hc]
    · simp only [f, dif_neg hrim]
      push Not at hrim
      rw [hval, S.value_of_far (δn n) hq hp
        (not_le.1 fun hle => hrim q hq ((S.mem_rim_iff hq hp).2 hle)).le]
  have hEiff : ∀ᶠ n in atTop, ∀ z ∈ Λᶜ, Φ n z ∈ En n ↔ z ∈ E := by
    filter_upwards [hsrc, hδ.norm.eventually (gt_mem_nhds (by simpa using S.cut.rOut_pos))]
      with n ⟨_, _, hΦ, _, _, hEn, _, _⟩ hδo z hz
    rw [← hEn, hΦ.injective.mem_set_image]
    refine ⟨fun hh => hh.elim (fun hh => hh.1) fun ⟨q, hq, j, hj, e⟩ => ?_, fun hh => .inl ⟨hh,
      fun hl => (hΛiff z).1 hz z hl ((S.mem_rim_iff hl (S.mem_disc_self hl)).2 ?_)⟩⟩
    · refine absurd ⟨_, ⟨le_rfl, ?_⟩, e.symm⟩ ((hΛiff z).1 hz q hq)
      rw [edgeCoord_one, Complex.norm_real, add_sub_cancel_left]
      exact ((norm_le_pi_norm (δn n) j).trans_lt hδo).le
    · rw [show S.coord z z = 0 by simpa [S.discPoint_zero hl] using
        (S.discPoint_spec hl ⟨mem_ball_self (S.isMergeDisc hl).radius.1, le_refl (0 : ℝ)⟩).2.1]
      simpa using S.cut.rOut_pos.le
  -- on the open part of a disc
  have hnear : ∀ q ∈ S.level, ∀ p ∈ S.rim q, ∀ᶠ p' in 𝓝 p,
      p' ∈ S.disc q ∧ ‖S.coord q p'‖ < r := fun q hq p hp => by
    have hpd := (S.rim_spec hq).2 hp
    have hc : ContinuousAt (S.coord q) p :=
      (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.continuousAt.comp
        (Complex.equivRealProdCLM.continuous.continuousAt.comp
          ((M.cover.chart _).continuousOn_toFun.continuousAt
            ((M.cover.chart _).open_source.mem_nhds hpd.1)))
    exact ((S.isOpen_disc q).eventually_mem hpd).and
      (hc.norm.eventually_lt continuousAt_const (((S.mem_rim_iff hq hpd).1 hp).trans_lt hr1))
  refine ⟨r, f, w, hr1, hr2, ?_, fun p => ?_, fun j q hq hqj => ?_, ?_⟩
  · filter_upwards [hgood, hsrc, hEiff,
      hb.eventually (M.data.eventually_exists_adapted h.isStripMap)]
      with n ⟨hδn, hall⟩ ⟨_, _, hΦ, hPm, hPp, _, hside, hvn⟩ hiff hada p
    by_cases hp : ∃ q ∈ S.level, p ∈ S.rim q
    · obtain ⟨q, hq, hpq⟩ := hp
      obtain ⟨hpd, hlt⟩ := (hnear q hq p hpq).self_of_nhds
      obtain ⟨hgd, hgr, hform⟩ := hall q hq
      obtain ⟨hzD, hvp, -⟩ := S.coord_spec hq hpd
      have hzr : S.coord q p ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 hlt
      have hpn := M.cover.mem_nbhd hpd.1
      have hP : p ∉ Pm ∪ Pp := disjoint_left.1 (M.cover.disjoint_source _) hpd.1
      obtain ⟨hcs, hclt⟩ := M.norm_endChart_centre (heast q hq) hpn
      obtain ⟨hfp, hy, -, -⟩ := hform p hpd hlt
      refine ⟨fun hoff => ?_, ?_, fun hbd => ?_, fun hh => absurd hh hP, fun hh => absurd hh hP⟩
      · have hpE : p ∉ E := fun hh => hoff (.inr hh)
        have hco : ContDiff ℝ ∞ fun a : ℂ => -Complex.I * (a - (1 + t₀ * Complex.I)) :=
          contDiff_const.mul (contDiff_id.sub contDiff_const)
        have hcoord : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞
            (levelCoord v (1 + t₀ * Complex.I)) p :=
          hco.contDiffAt.contMDiffAt.comp p (CurveRegularity.contMDiffAt_stripMap h.isStripMap hP)
        have hz : levelCoord v (1 + t₀ * Complex.I) p = S.coord q p := levelCoord_eq hvp
        have hw : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞
            (fun p' => Complex.exp (w q n (levelCoord v (1 + t₀ * Complex.I) p'))) p := by
          have h1 : ContDiffAt ℝ ∞ (fun z => Complex.exp (w q n z))
              (levelCoord v (1 + t₀ * Complex.I) p) := by
            rw [hz]
            exact ((S.contDiffOn_regularExponent hq hr2.le hgd hδn).contDiffAt
              (isOpen_ball.mem_nhds hzr)).cexp
          exact h1.contMDiffAt.comp p hcoord
        have hc : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun p' => H.endChart (M.centre p')) p :=
          ((contMDiffOn_endChart H).1.contMDiffAt (H.endChart.open_source.mem_nhds hcs)).comp p
            (M.isCentre.smooth p hpE)
        have hm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ H.endChart.symm
            (H.endChart (M.centre p) *
              Complex.exp (w q n (levelCoord v (1 + t₀ * Complex.I) p))) := by
          rw [hz]
          exact (contMDiffOn_endChart H).2.contMDiffAt (H.endChart.open_target.mem_nhds hy)
        have hprod : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun p' => H.endChart (M.centre p') *
            Complex.exp (w q n (levelCoord v (1 + t₀ * Complex.I) p'))) p :=
          ((contDiff_mul (𝕜 := ℝ) (n := ∞)).contMDiff.contMDiffAt).comp p (hc.prodMk_space hw)
        refine (hm.comp p hprod).congr_of_eventuallyEq ?_
        filter_upwards [hnear q hq p hpq] with p' hp'
        rw [Function.comp_apply, levelCoord_eq (S.coord_spec hq hp'.1).2.1]
        exact (hform p' hp'.1 hp'.2).1
      · rw [hfp]
        refine ⟨fun e => by_contra fun hpE => ?_, fun hpE => ?_⟩
        · have h0 := congrArg H.endChart e
          rw [H.endChart.right_inv hy, H.endChart_spec.2.1] at h0
          exact FlatSystem.endChart_ne_zero hcs (M.centre_ne_puncture hpE)
            ((mul_eq_zero.1 h0).resolve_right (Complex.exp_ne_zero _))
        · simp only [(M.isCentre.eq_puncture_iff p).2 hpE, H.endChart_spec.2.1, zero_mul]
          rw [← H.endChart_spec.2.1]
          exact H.endChart.left_inv H.endChart_spec.1
      · have hpE : p ∉ E := fun hh => hbd.2 (.inr hh)
        have hvr : (v p).re = 1 := by
          rcases h.boundary p hbd with hh | hh
          · exact hh.1
          · rw [hvp, eastPoint_re] at hh
            linarith [hh.1, (Complex.im_le_norm (S.coord q p)).trans_lt
              (hlt.trans (hr2.trans_le (S.isMergeDisc hq).radius.2))]
        refine .inl ⟨hvr, ?_⟩
        have hzi : (S.coord q p).im = 0 := by
          rw [hvp, eastPoint_re] at hvr
          linarith
        have hwi := S.regularExponent_im hq hr2.le hgr hδn hzr hzi
        have hc0 := M.isCentre.eqOn_east _ (not_disjoint_iff_nonempty_inter.1 (heast q hq)) hpn
        obtain ⟨a, ha⟩ := EastInfinity.exists_angle_of_mem_curves hcs (M.centre_ne_puncture hpE)
          (hc0 ▸ (h.boundary p hbd).elim (fun hh => .inl hh.2) fun hh => .inr hh.2)
        rw [hfp]
        refine .inr (mem_iUnion.2 ⟨Z.matching a, CurveOccupancy.mem_arc_of_polar
          (H.endChart.map_target hy) ?_⟩)
        rw [H.endChart.right_inv hy]
        have e : Complex.exp (w q n (S.coord q p)) =
            (Real.exp (w q n (S.coord q p)).re : ℂ) := by
          rw [Complex.ofReal_exp]
          congr 1
          exact Complex.ext rfl hwi
        rw [norm_mul, e, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        conv_lhs => rw [ha]
        push_cast
        ring
    · have hpO : p ∈ Λᶜ := (hΛiff p).2 (by push Not at hp; exact hp)
      refine (hn n).isCurveLikeAt_of_lift hJ h.isStripMap M.data (hada.imp fun C hC => hC.1)
        hΛ.isOpen_compl hΦ.continuous.continuousOn hΦ.injective.injOn
        (fun z _ => ⟨hPm ▸ hΦ.injective.mem_set_image, hPp ▸ hΦ.injective.mem_set_image⟩)
        hiff (fun z _ => hside z) (fun z _ => hvn z)
        (fun z hz => hfoff n z ((hΛiff z).1 hz)) hpO
  · by_cases hp : ∃ q ∈ S.level, p ∈ S.rim q
    · obtain ⟨q, hq, hpq⟩ := hp
      have hpd := (S.rim_spec hq).2 hpq
      have hpn := M.cover.mem_nbhd hpd.1
      have hne := not_disjoint_iff_nonempty_inter.1 (heast q hq)
      have hus : u p ∈ H.endChart.source := (M.cover.image_east _ hne hpn).1
      have hw : Tendsto (fun a : ℕ × X => w q a.1 (S.coord q a.2)) (atTop ×ˢ 𝓝 p) (𝓝 0) := by
        refine Metric.tendsto_nhds.2 fun ε hε => ?_
        filter_upwards [((Metric.tendstoUniformlyOn_iff.1 (hwlim q hq) ε hε).prod_mk
          (hnear q hq p hpq))] with a ha
        simpa [dist_comm] using ha.1 _ (mem_closedBall_zero_iff.2 ha.2.2.le)
      have hprod := (((H.endChart.continuousAt hus).tendsto.comp
        ((h.continuous.1.tendsto p).comp (tendsto_snd (f := (atTop : Filter ℕ))))).mul
          ((Complex.continuous_exp.tendsto _).comp hw))
      rw [Complex.exp_zero, mul_one] at hprod
      have := (H.endChart.continuousAt_symm (H.endChart.map_source hus)).tendsto.comp hprod
      rw [H.endChart.left_inv hus] at this
      refine this.congr' ?_
      filter_upwards [hgood.prod_mk (hnear q hq p hpq)] with a ⟨ha, hd', hlt'⟩
      simp only [Function.comp_apply]
      rw [((ha.2 q hq).2.2 a.2 hd' hlt').1,
        M.isCentre.eqOn_east _ hne (M.cover.mem_nbhd hd'.1)]
    · push Not at hp
      refine (hlim p).congr' ?_
      filter_upwards [tendsto_snd.eventually (hΛ.isOpen_compl.eventually_mem ((hΛiff p).2 hp))]
        with a ha
      exact (hfoff _ _ ((hΛiff _).1 ha)).symm
  · by_cases hql : q ∈ S.level
    · obtain rfl := M.cover.puncture_unique q (.inr hq) j (S.chart q) hqj
        (S.isMergeDisc hql).puncture.2.1
      set r' := min S.innerRadius r
      have hr' : 0 < r' := lt_min S.innerRadius_spec.1 hr0
      refine ⟨r', hr', fun n z => g q n z - S.holo q z, ?_, ?_⟩
      · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
        filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hglim q hql) ε hε] with n hn' z hz
        simpa [dist_eq_norm, norm_sub_rev] using
          hn' z (closedBall_subset_closedBall (min_le_right _ _) hz)
      filter_upwards [hgood] with n ⟨hδn, hall⟩
      obtain ⟨hgd, hgr, hform⟩ := hall q hql
      have hball : ball (0 : ℂ) r' ⊆ ball 0 r := ball_subset_ball (min_le_right _ _)
      refine ⟨(hgd.mono hball).sub ((S.isMergeDisc hql).holomorphic.1.mono
        (hball.trans (ball_subset_ball hr2.le))), fun z hz hi => ?_, fun p hp hlt => ?_⟩
      · rw [Complex.sub_im, hgr z (hball hz) hi,
          (S.isMergeDisc hql).holomorphic.2 z (ball_subset_ball hr2.le (hball hz)) hi, sub_zero]
      set z := levelCoord v (v q) p with hz_def
      have hco : S.coord q p = z := by
        have hcv := M.cover.coord_eq _ ⟨q, hqj, h.punctures.2.1 (.inr hq)⟩ hp
        rw [coord, hcv, edgeCoord, ContinuousLinearEquiv.symm_apply_apply, hz_def, levelCoord,
          hql.2]
        ring
      have hzr : ‖z‖ < r := hlt.trans_le (min_le_right _ _)
      have hpd : p ∈ S.disc q := ⟨hp, by
        simpa [closedStrip] using (((M.cover.chart _).mem_region hp).2).2,
        (show ‖S.coord q p‖ < S.radius by rw [hco]; exact hzr.trans hr2)⟩
      have hin : S.regularExponent q (δn n) (g q n) z = g q n z - S.holo q z :=
        S.regularExponent_of_near q _ _ ((hlt.trans_le (min_le_left _ _)).le.trans (by
          rw [innerRadius]; linarith [S.cut.rIn_pos]))
      obtain ⟨hfp, hy, hread, -⟩ := hform p hpd (hco ▸ hzr)
      refine ⟨hfp ▸ H.endChart.map_target hy, fun hpq => ?_⟩
      rw [hread hpq, hco]
      exact congrArg scalarEquiv.symm hin
    · have hqΛ : q ∈ Λᶜ := (hΛiff q).2 fun q' hq' hrim => hql
        ((S.mem_east_iff_of_mem_disc hq' ((S.rim_spec hq').2 hrim)).1 hq ▸ hq')
      exact M.exists_east_values (Jn := fun _ => Js) (b := b)
        (Φ := Φ) h hV hJ hsep hE (fun _ => hJ) hn hΛ.isOpen_compl (by
          filter_upwards [hsrc, hEiff] with n ⟨_, _, hΦ, hPm, hPp, _, _, hvn⟩ hiff
          exact ⟨hΦ.continuous.continuousOn, hΦ.injective.injOn,
            fun A _ hA => hΦ.isOpenMap A hA, fun z hz => ⟨hPm ▸ hΦ.injective.mem_set_image,
              hPp ▸ hΦ.injective.mem_set_image, hiff z hz, hvn z⟩⟩)
        (fun p _ => hlim p) hq hqΛ hqj
        (Eventually.of_forall fun n r hr => hfoff n r ((hΛiff r).1 hr))
  · filter_upwards [hgood] with n ⟨hδn, hall⟩
    refine ⟨hfoff n, fun q hq => ?_⟩
    obtain ⟨hgd, hgr, hform⟩ := hall q hq
    exact ⟨S.contDiffOn_regularExponent hq hr2.le hgd hδn,
      fun x hx => S.equation_regularExponent hq hr2.le hgd hδn hx,
      fun p hp hlt => (hform p hp hlt).2.2⟩

end BorderedFloer.Strips.East.LevelSplit
