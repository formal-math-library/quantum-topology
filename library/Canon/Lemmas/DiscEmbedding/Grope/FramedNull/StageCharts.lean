import Canon.Lemmas.DiscEmbedding.Grope.FramedNull.Corner
import Canon.Lemmas.DiscEmbedding.Grope.StageChart
import Canon.Lemmas.DiscEmbedding.Grope.StoreyCollar

/-!
# Sheet charts along a stage

Outside the stages of tubed discs, the kept part of a disc, the middle of a tube and the torus are
sheets, and the two ends of a tube are corners, in the coordinates of the disc and of the torus.

## Main definitions

* `DiscEmbedding.footAxes`, `DiscEmbedding.tubeAxes`, `DiscEmbedding.topAxes`: the axes of the
  three charts along a tube.
* `DiscEmbedding.polarShift`: exponential polar coordinates about a point in the first factor.
* `DiscEmbedding.sheetDomain`: the part of a domain where a chart shows a given model.

## Main results

* `DiscEmbedding.isSheetChart_sheetDomain`, `DiscEmbedding.isCornerChart_sheetDomain`.
* `DiscEmbedding.TubedDiscs.exists_isSheetChart_kept` and its companions along a stage.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The axes at the foot of a tube: the corner `w = |Re z|` is the disc, then the tube. -/
def footAxes (q : ℂ × ℂ) : ℂ × ℂ :=
  (⟨(q.2.re - q.1.re) / 2, q.1.im⟩, ⟨(q.2.re + q.1.re) / 2, q.2.im⟩)

/-- The axes at the top of a tube: the corner `w = |Re z|` is the tube, then the torus. -/
def topAxes (q : ℂ × ℂ) : ℂ × ℂ :=
  (⟨(q.2.re + q.1.re) / 2, q.1.im⟩, ⟨(q.1.re - q.2.re) / 2, q.2.im⟩)

/-- The axes along a tube: the sheet `w = 0` is the tube, the real direction its height. -/
def tubeAxes (q : ℂ × ℂ) : ℂ × ℂ := (⟨q.2.re, q.1.im⟩, ⟨q.1.re, q.2.im⟩)

/-- Exponential polar coordinates about `p`, based at radius `ρ`, in the first factor. -/
def polarShift (p : ℂ) (ρ : ℝ) (q : ℂ × ℂ) : ℂ × ℂ := (p + ρ * Complex.exp q.1, q.2)

theorem contDiff_footAxes : ContDiff ℝ ∞ footAxes :=
  (Complex.equivRealProdCLM.symm.contDiff.comp
    ((((reCLM.contDiff.comp contDiff_snd).sub (reCLM.contDiff.comp contDiff_fst)).div_const
      2).prodMk (imCLM.contDiff.comp contDiff_fst))).prodMk
  (Complex.equivRealProdCLM.symm.contDiff.comp
    ((((reCLM.contDiff.comp contDiff_snd).add (reCLM.contDiff.comp contDiff_fst)).div_const
      2).prodMk (imCLM.contDiff.comp contDiff_snd)))

theorem contDiff_topAxes : ContDiff ℝ ∞ topAxes :=
  (Complex.equivRealProdCLM.symm.contDiff.comp
    ((((reCLM.contDiff.comp contDiff_snd).add (reCLM.contDiff.comp contDiff_fst)).div_const
      2).prodMk (imCLM.contDiff.comp contDiff_fst))).prodMk
  (Complex.equivRealProdCLM.symm.contDiff.comp
    ((((reCLM.contDiff.comp contDiff_fst).sub (reCLM.contDiff.comp contDiff_snd)).div_const
      2).prodMk (imCLM.contDiff.comp contDiff_snd)))

theorem contDiff_tubeAxes : ContDiff ℝ ∞ tubeAxes :=
  (Complex.equivRealProdCLM.symm.contDiff.comp
    ((reCLM.contDiff.comp contDiff_snd).prodMk (imCLM.contDiff.comp contDiff_fst))).prodMk
  (Complex.equivRealProdCLM.symm.contDiff.comp
    ((reCLM.contDiff.comp contDiff_fst).prodMk (imCLM.contDiff.comp contDiff_snd)))

theorem injective_footAxes : Injective footAxes := fun p q h => by
  simp only [footAxes, Prod.ext_iff, Complex.ext_iff] at h ⊢
  refine ⟨⟨?_, h.1.2⟩, ?_, h.2.2⟩ <;> linarith [h.1.1, h.2.1]

theorem injective_topAxes : Injective topAxes := fun p q h => by
  simp only [topAxes, Prod.ext_iff, Complex.ext_iff] at h ⊢
  refine ⟨⟨?_, h.1.2⟩, ?_, h.2.2⟩ <;> linarith [h.1.1, h.2.1]

theorem injective_tubeAxes : Injective tubeAxes := fun p q h => by
  simp only [tubeAxes, Prod.ext_iff, Complex.ext_iff] at h ⊢
  exact ⟨⟨h.2.1, h.1.2⟩, h.1.1, h.2.2⟩

theorem isLocalDiffeomorphAt_footAxes (q : ℂ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ footAxes q := by
  refine isLocalDiffeomorphAt_of_leftInverse
    (g := fun p : ℂ × ℂ => (⟨p.2.re - p.1.re, p.1.im⟩, ⟨p.2.re + p.1.re, p.2.im⟩))
    (Eventually.of_forall fun _ => contDiff_footAxes.contDiffAt) ?_
    (Eventually.of_forall fun p => ?_)
  · simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  · refine Prod.ext (Complex.ext ?_ rfl) (Complex.ext ?_ rfl) <;> simp [footAxes] <;> ring

theorem isLocalDiffeomorphAt_topAxes (q : ℂ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ topAxes q := by
  refine isLocalDiffeomorphAt_of_leftInverse
    (g := fun p : ℂ × ℂ => (⟨p.1.re + p.2.re, p.1.im⟩, ⟨p.1.re - p.2.re, p.2.im⟩))
    (Eventually.of_forall fun _ => contDiff_topAxes.contDiffAt) ?_
    (Eventually.of_forall fun p => ?_)
  · simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  · refine Prod.ext (Complex.ext ?_ rfl) (Complex.ext ?_ rfl) <;> simp [topAxes] <;> ring

theorem isLocalDiffeomorphAt_tubeAxes (q : ℂ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ tubeAxes q :=
  isLocalDiffeomorphAt_of_leftInverse (g := tubeAxes)
    (Eventually.of_forall fun _ => contDiff_tubeAxes.contDiffAt)
    (contDiff_tubeAxes.differentiable (by simp) _) (Eventually.of_forall fun _ => rfl)

/-- In the axes at a foot, the corner is the union of the two halves. -/
theorem footAxes_mem_iff (q : ℂ × ℂ) :
    ((footAxes q).2.im = 0 ∧ ((0 ≤ (footAxes q).1.re ∧ (footAxes q).2.re = 0) ∨
      ((footAxes q).1.re = 0 ∧ 0 ≤ (footAxes q).2.re))) ↔ q.2 = ((|q.1.re| : ℝ) : ℂ) := by
  simp only [footAxes, Complex.ext_iff, ofReal_re, ofReal_im]
  constructor
  · rintro ⟨h0, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> refine ⟨?_, h0⟩
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  · rintro ⟨h1, h0⟩
    refine ⟨h0, ?_⟩
    rcases le_total q.1.re 0 with h | h
    · rw [abs_of_nonpos h] at h1; left; constructor <;> linarith
    · rw [abs_of_nonneg h] at h1; right; constructor <;> linarith

/-- In the axes at a top, the corner is the union of the two halves. -/
theorem topAxes_mem_iff (q : ℂ × ℂ) :
    ((topAxes q).2.im = 0 ∧ ((0 ≤ (topAxes q).1.re ∧ (topAxes q).2.re = 0) ∨
      ((topAxes q).1.re = 0 ∧ (topAxes q).2.re ≤ 0))) ↔ q.2 = ((|q.1.re| : ℝ) : ℂ) := by
  simp only [topAxes, Complex.ext_iff, ofReal_re, ofReal_im]
  constructor
  · rintro ⟨h0, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> refine ⟨?_, h0⟩
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  · rintro ⟨h1, h0⟩
    refine ⟨h0, ?_⟩
    rcases le_total q.1.re 0 with h | h
    · rw [abs_of_nonpos h] at h1; right; constructor <;> linarith
    · rw [abs_of_nonneg h] at h1; left; constructor <;> linarith

variable {p : ℂ} {ρ : ℝ}

theorem norm_polarShift_sub (hρ : 0 < ρ) (q : ℂ × ℂ) :
    ‖(polarShift p ρ q).1 - p‖ = ρ * Real.exp q.1.re := by
  simp [polarShift, Complex.norm_exp, hρ.le]

theorem le_norm_polarShift_iff (hρ : 0 < ρ) (q : ℂ × ℂ) :
    (ρ ≤ ‖(polarShift p ρ q).1 - p‖ ↔ 0 ≤ q.1.re) ∧
      (‖(polarShift p ρ q).1 - p‖ = ρ ↔ q.1.re = 0) := by
  rw [norm_polarShift_sub hρ]
  exact ⟨by rw [le_mul_iff_one_le_right hρ, Real.one_le_exp_iff],
    by rw [mul_eq_left₀ hρ.ne', Real.exp_eq_one_iff]⟩

theorem contDiff_polarShift (p : ℂ) (ρ : ℝ) : ContDiff ℝ ∞ (polarShift p ρ) :=
  (contDiff_const.add (contDiff_const.mul
    ((Complex.contDiff_exp (𝕜 := ℝ)).comp contDiff_fst))).prodMk contDiff_snd

theorem injOn_polarShift (hρ : ρ ≠ 0) :
    InjOn (polarShift p ρ) {q | |q.1.im| < Real.pi} := fun q hq q' hq' h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext (Complex.exp_inj_of_neg_pi_lt_of_le_pi (abs_lt.1 hq).1 (abs_lt.1 hq).2.le
    (abs_lt.1 hq').1 (abs_lt.1 hq').2.le (mul_left_cancel₀ (ofReal_ne_zero.2 hρ)
      (add_left_cancel (show p + (ρ : ℂ) * Complex.exp q.1 = p + ρ * Complex.exp q'.1 from h1)))) h2

theorem isLocalDiffeomorphAt_polarShift (p : ℂ) (hρ : ρ ≠ 0) (q : ℂ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (polarShift p ρ) q := by
  obtain ⟨v, hv⟩ : ∃ v : ℂ, v * ((ρ : ℂ) * Complex.exp q.1) = 1 :=
    ⟨_, inv_mul_cancel₀ (mul_ne_zero (ofReal_ne_zero.2 hρ) (Complex.exp_ne_zero _))⟩
  refine isLocalDiffeomorphAt_of_leftInverse
    (g := fun r : ℂ × ℂ => (q.1 + Complex.log (v * (r.1 - p)), r.2))
    (Eventually.of_forall fun _ => (contDiff_polarShift p ρ).contDiffAt) ?_ ?_
  · have h1 : v * ((polarShift p ρ q).1 - p) = 1 := by simpa [polarShift] using hv
    refine DifferentiableAt.prodMk (DifferentiableAt.const_add _ ?_) differentiableAt_snd
    have : DifferentiableAt ℝ Complex.log (v * ((polarShift p ρ q).1 - p)) :=
      (Complex.differentiableAt_log (by rw [h1]; exact Or.inl (by simp))).restrictScalars ℝ
    exact DifferentiableAt.comp (g := Complex.log) _ this (by fun_prop)
  · have him : ∀ᶠ r in 𝓝 q, (r.1 - q.1).im ∈ Ioo (-Real.pi) Real.pi :=
      ((by fun_prop : Continuous fun r : ℂ × ℂ => (r.1 - q.1).im).continuousAt (x := q))
        |>.eventually_mem (isOpen_Ioo.mem_nhds (by simp [Real.pi_pos]))
    filter_upwards [him] with r hr
    refine Prod.ext ?_ rfl
    show q.1 + Complex.log (v * (p + (ρ : ℂ) * Complex.exp r.1 - p)) = r.1
    rw [show v * (p + (ρ : ℂ) * Complex.exp r.1 - p) = Complex.exp (r.1 - q.1) by
      rw [Complex.exp_sub, add_sub_cancel_left, eq_div_iff (Complex.exp_ne_zero _)]
      linear_combination Complex.exp r.1 * hv, Complex.log_exp hr.1 hr.2.le, add_sub_cancel]

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {W S : Set M} {C : ℂ × ℂ → M}
  {U : Set (ℂ × ℂ)}

/-- The part of `U` sent by `C` into `W`, where `S` is the set `P`. -/
def sheetDomain (W S : Set M) (C : ℂ × ℂ → M) (U : Set (ℂ × ℂ)) (P : ℂ × ℂ → Prop) :
    Set (ℂ × ℂ) :=
  interior {q ∈ U | C q ∈ W ∧ (C q ∈ S ↔ P q)}

/-- Points of the domain near which `S` is the model. -/
theorem mem_sheetDomain (hW : IsOpen W) (hU : IsOpen U) {q : ℂ × ℂ} (hq : q ∈ U)
    (hC : ContinuousAt C q) (hqW : C q ∈ W) {P : ℂ × ℂ → Prop}
    (hev : ∀ᶠ r in 𝓝 q, C r ∈ S ↔ P r) : q ∈ sheetDomain W S C U P :=
  mem_interior_iff_mem_nhds.2 (by
    filter_upwards [hU.mem_nhds hq, hC.preimage_mem_nhds (hW.mem_nhds hqW), hev] with r h1 h2 h3
    exact ⟨h1, h2, h3⟩)

/-- Where `S` is the sheet the chart is a sheet chart of `W \ S`. -/
theorem isSheetChart_sheetDomain (hWi : W ⊆ J.interior M)
    (hd : ∀ q ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ C q) (hi : InjOn C U) :
    IsSheetChart J (W \ S) C (sheetDomain W S C U fun q => q.2 = 0) :=
  ⟨isOpen_interior, fun q hq => hd q (interior_subset hq).1,
    hi.mono fun _ hq => (interior_subset hq).1, fun _ hq => hWi (interior_subset hq).2.1,
    fun _ hq => ⟨fun h h0 => h.2 ((interior_subset hq).2.2.2 h0),
      fun h => ⟨(interior_subset hq).2.1, fun h0 => h ((interior_subset hq).2.2.1 h0)⟩⟩⟩

/-- Where `S` is the corner the chart is a corner chart of `W \ S`. -/
theorem isCornerChart_sheetDomain (hWi : W ⊆ J.interior M)
    (hd : ∀ q ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ C q) (hi : InjOn C U) :
    IsCornerChart J (W \ S) C (sheetDomain W S C U fun q => q.2 = ((|q.1.re| : ℝ) : ℂ)) :=
  ⟨isOpen_interior, fun q hq => hd q (interior_subset hq).1,
    hi.mono fun _ hq => (interior_subset hq).1, fun _ hq => hWi (interior_subset hq).2.1,
    fun _ hq => ⟨fun h h0 => h.2 ((interior_subset hq).2.2.2 h0),
      fun h => ⟨(interior_subset hq).2.1, fun h0 => h ((interior_subset hq).2.2.1 h0)⟩⟩⟩

/-- A Gaussian integer shorter than one in both directions is zero. -/
theorem eq_zero_of_mem_gaussLattice_of_abs_lt {l : ℂ} (hl : l ∈ gaussLattice) (hre : |l.re| < 1)
    (him : |l.im| < 1) : l = 0 := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
  rw [hm] at hre
  rw [hn] at him
  have hm0 : |m| < 1 := by exact_mod_cast hre
  have hn0 : |n| < 1 := by exact_mod_cast him
  exact Complex.ext (by simp [hm, Int.abs_lt_one_iff.1 hm0])
    (by simp [hn, Int.abs_lt_one_iff.1 hn0])

/-- A torus is injective over a set which no period shifts into itself. -/
theorem IsTube.injOn_of_abs_sub_lt {R : ℂ × ℂ → M} (h : IsTube J gaussLattice R) {A : Set ℂ}
    (hA : ∀ z ∈ A, ∀ z' ∈ A, |(z' - z).re| < 1 ∧ |(z' - z).im| < 1) :
    InjOn R {q : ℂ × ℂ | q.1 ∈ A} := fun q hq q' hq' he => by
  obtain ⟨h2, h1⟩ := (h.eq_iff q q').1 he
  obtain ⟨h3, h4⟩ := hA _ hq _ hq'
  exact Prod.ext (sub_eq_zero.1 (eq_zero_of_mem_gaussLattice_of_abs_lt h1 h3 h4)).symm h2

namespace TubedDiscs

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [T2Space M] {ι : Type*} [Finite ι]
  (T : TubedDiscs J M ι) {pq : (ι × ℂ) × (ι × ℂ)}

/-- The open disc off the feet of the tubes. -/
def inner (i : ι) : Set ℂ :=
  {x | ‖x‖ < 1 ∧ ∀ pq ∈ T.pairs, pq.1.1 = i → T.tubeRadius < ‖x - pq.1.2‖}

omit [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [T2Space M] [Finite ι] in
theorem isOpen_inner (i : ι) : IsOpen (T.inner i) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  refine (continuous_norm.continuousAt.eventually_lt continuousAt_const hx.1).and
    ((eventually_all_finset T.pairs).2 fun pq hpq => ?_)
  by_cases hi : pq.1.1 = i
  · exact ((continuousAt_const (y := T.tubeRadius)).eventually_lt
      (by fun_prop : ContinuousAt (fun x' : ℂ => ‖x' - pq.1.2‖) x) (hx.2 pq hpq hi)).mono
      fun _ h _ => h
  · exact Eventually.of_forall fun _ h => absurd h hi

omit [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [T2Space M] [Finite ι] in
theorem inner_subset_kept (i : ι) : T.inner i ⊆ T.kept i := fun _ hx =>
  ⟨hx.1.le, fun pq h hi => (hx.2 pq h hi).le⟩

omit [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [T2Space M] [Finite ι] in
/-- The open disc off the feet is connected. -/
theorem isPreconnected_inner (i : ι) : IsPreconnected (T.inner i) := by
  classical
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  have hev : ∀ᶠ r in 𝓝[>] T.tubeRadius, r < T.radius ∧ ∀ pq ∈ T.pairs, pq.1.1 = i →
      r ≤ ‖a - pq.1.2‖ ∧ r ≤ ‖b - pq.1.2‖ := by
    refine (eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds T.tubeRadius_lt_radius)).and
      ((eventually_all_finset T.pairs).2 fun pq h => ?_)
    by_cases hi : pq.1.1 = i
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (ha.2 pq h hi)), eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (hb.2 pq h hi))] with r h1 h2 _
      exact ⟨h1.le, h2.le⟩
    · exact Eventually.of_forall fun _ h' => absurd h' hi
  obtain ⟨r, ⟨hr, hab⟩, hρr⟩ := (hev.and self_mem_nhdsWithin).exists
  set S : Set ℂ := (fun pq : (ι × ℂ) × (ι × ℂ) => pq.1.2) '' ↑(T.pairs.filter fun pq => pq.1.1 = i)
  have hmem : ∀ {c}, c ∈ S ↔ ∃ pq ∈ T.pairs, pq.1.1 = i ∧ pq.1.2 = c := by
    intro c
    simp [S, and_assoc]
  have hK := isPreconnected_holedDisc (S := S) (Set.Finite.image _ (Finset.finite_toSet _))
    (T.tubeRadius_pos.1.trans hρr) (fun c hc d hd hne => by
      obtain ⟨pq, hp, hi, rfl⟩ := hmem.1 hc
      obtain ⟨pq', hp', hi', rfl⟩ := hmem.1 hd
      linarith [(T.separated _ hp _ hp').1 (hi.trans hi'.symm) fun he =>
        hne (congrArg (fun q : (ι × ℂ) × (ι × ℂ) => q.1.2) he)]) fun c hc => by
      obtain ⟨pq, hp, -, rfl⟩ := hmem.1 hc
      linarith [(T.norm_pairs pq hp).1]
  refine ⟨_, ?_, ?_, ?_, hK⟩
  · exact fun x hx => ⟨hx.1, fun pq h hi => hρr.trans_le (hx.2 _ (hmem.2 ⟨pq, h, hi, rfl⟩))⟩
  · refine ⟨ha.1, fun c hc => ?_⟩
    obtain ⟨pq, hp, hi, rfl⟩ := hmem.1 hc
    exact (hab pq hp hi).1
  · refine ⟨hb.1, fun c hc => ?_⟩
    obtain ⟨pq, hp, hi, rfl⟩ := hmem.1 hc
    exact (hab pq hp hi).2

/-- The kept open disc is a sheet. -/
theorem exists_isSheetChart_kept (hW : IsOpen W) (hWi : W ⊆ J.interior M) (i : ι) :
    ∃ U, IsSheetChart J (W \ ⋃ j, T.stage j) (T.toFun i) U ∧
      ∀ x ∈ T.inner i, T.toFun i (x, 0) ∈ W → (x, (0 : ℂ)) ∈ U := by
  set U : Set (ℂ × ℂ) := T.inner i ×ˢ ball 0 T.tubeRadius
  have hdom : U ⊆ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) T.radius := fun q hq =>
    ⟨mem_ball_zero_iff.2 (hq.1.1.trans one_lt_two),
      ball_subset_ball T.tubeRadius_lt_radius.le hq.2⟩
  refine ⟨_, isSheetChart_sheetDomain hWi (U := U)
    (fun q hq => T.isLocalDiffeomorphAt_toFun i (hdom hq)) ?_, fun x hx hxW => ?_⟩
  · rintro ⟨x, v⟩ ⟨hx, hv⟩ ⟨y, w⟩ ⟨hy, hw⟩ he
    rw [mem_ball_zero_iff] at hv hw
    rcases PlumbedDiscs.eq_cases (mem_closedBall_zero_iff.2 hx.1.le)
        (mem_closedBall_zero_iff.2 hy.1.le) (hv.trans T.tubeRadius_lt_radius)
        (hw.trans T.tubeRadius_lt_radius) he
      with ⟨-, rfl, rfl⟩ | ⟨z, hz, ⟨h1, -, e1, -⟩ | ⟨-, h1, e1, -⟩⟩
    · rfl
    · have := hx.2 z hz h1
      rw [show x = _ from e1, add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip] at this
      exact absurd this hw.le.not_gt
    · have := hy.2 z hz h1
      rw [show y = _ from e1, add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip] at this
      exact absurd this hv.le.not_gt
  · have hd : (x, (0 : ℂ)) ∈ U := ⟨hx, mem_ball_self T.tubeRadius_pos.1⟩
    exact mem_sheetDomain hW ((T.isOpen_inner i).prod isOpen_ball) hd
      (T.isLocalDiffeomorphAt_toFun i (hdom hd)).contMDiffAt.continuousAt hxW
      (T.eventually_mem_stage_kept hx.1 hx.2)

omit [T2Space M] [Finite ι] in
/-- Polar coordinates in the box of a pair form a chart. -/
theorem injOn_boxChart (h : pq ∈ T.pairs) {L : ℂ × ℂ → ℂ × ℂ} (hL : Injective L)
    (hLd : ∀ q, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ L q) :
    InjOn (fun q => T.toFun pq.1.1 (polarShift pq.1.2 T.tubeRadius (L q)))
        (L ⁻¹' ({q | |q.1.im| < Real.pi} ∩ polarShift pq.1.2 T.tubeRadius ⁻¹'
          (ball pq.1.2 T.radius ×ˢ ball 0 T.radius))) ∧
      ∀ q ∈ L ⁻¹' ({q | |q.1.im| < Real.pi} ∩ polarShift pq.1.2 T.tubeRadius ⁻¹'
          (ball pq.1.2 T.radius ×ˢ ball 0 T.radius)),
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞
          (fun q => T.toFun pq.1.1 (polarShift pq.1.2 T.tubeRadius (L q))) q := by
  refine ⟨fun q hq q' hq' he => hL (injOn_polarShift T.tubeRadius_pos.1.ne' hq.1 hq'.1
    (PlumbedDiscs.injOn_box h hq.2 hq'.2 he)), fun q hq => ?_⟩
  refine IsLocalDiffeomorphAt.comp (f := fun q => polarShift pq.1.2 T.tubeRadius (L q))
    (g := T.toFun pq.1.1) _ _ (IsLocalDiffeomorphAt.comp (f := L)
      (g := polarShift pq.1.2 T.tubeRadius) _ _ (hLd q)
      (isLocalDiffeomorphAt_polarShift _ T.tubeRadius_pos.1.ne' _))
    (T.isLocalDiffeomorphAt_toFun _ ⟨?_, hq.2.2⟩)
  rw [mem_ball_zero_iff]
  have h1 := mem_ball.1 hq.2.1
  rw [dist_eq_norm] at h1
  linarith [(T.norm_pairs pq h).1,
    norm_sub_norm_le (polarShift pq.1.2 T.tubeRadius (L q)).1 pq.1.2]

/-- The foot of a tube is a corner. -/
theorem exists_isCornerChart_foot (hW : IsOpen W) (hWi : W ⊆ J.interior M) (h : pq ∈ T.pairs)
    (hx : T.toFun pq.1.1 (pq.1.2 + T.tubeRadius, 0) ∈ W) :
    ∃ U, IsCornerChart J (W \ ⋃ j, T.stage j)
        (fun q => T.toFun pq.1.1 (polarShift pq.1.2 T.tubeRadius (footAxes q))) U ∧
      ((0 : ℂ), (0 : ℂ)) ∈ U := by
  obtain ⟨hi, hd⟩ := T.injOn_boxChart h injective_footAxes isLocalDiffeomorphAt_footAxes
  have h0 : polarShift pq.1.2 T.tubeRadius (footAxes (0, 0)) = (pq.1.2 + T.tubeRadius, 0) := by
    simp [polarShift, footAxes, Complex.mk_eq_add_mul_I]
  have hc := (contDiff_polarShift pq.1.2 T.tubeRadius).continuous.comp
    contDiff_footAxes.continuous
  have hU : ((0 : ℂ), (0 : ℂ)) ∈ footAxes ⁻¹' ({q | |q.1.im| < Real.pi} ∩
      polarShift pq.1.2 T.tubeRadius ⁻¹' (ball pq.1.2 T.radius ×ˢ ball 0 T.radius)) := by
    refine ⟨by simp [footAxes, Real.pi_pos], ?_⟩
    rw [mem_preimage, h0]
    exact ⟨by simp [abs_of_pos T.tubeRadius_pos.1, T.tubeRadius_lt_radius],
      mem_ball_self T.radius_pos⟩
  refine ⟨_, isCornerChart_sheetDomain hWi hd hi, mem_sheetDomain hW
    (((isOpen_lt (continuous_abs.comp (continuous_im.comp continuous_fst)) continuous_const).inter
      ((isOpen_ball.prod isOpen_ball).preimage (contDiff_polarShift _ _).continuous)).preimage
        contDiff_footAxes.continuous) hU (hd _ hU).contMDiffAt.continuousAt
    (by rwa [h0]) ?_⟩
  filter_upwards [(hc.tendsto' _ _ h0).eventually
    (T.eventually_mem_stage_foot h (a := (T.tubeRadius : ℂ)) (by simp [T.tubeRadius_pos.1.le]))]
    with q hq
  rw [← footAxes_mem_iff]
  refine hq.trans ?_
  simp only [comp_apply, (le_norm_polarShift_iff T.tubeRadius_pos.1 _).1,
    (le_norm_polarShift_iff T.tubeRadius_pos.1 _).2]
  rfl

/-- The middle of a tube is a sheet. -/
theorem exists_isSheetChart_tube (hW : IsOpen W) (hWi : W ⊆ J.interior M) (h : pq ∈ T.pairs)
    (htube : T.tube pq ⊆ W) :
    ∃ U, IsSheetChart J (W \ ⋃ j, T.stage j)
        (fun q => T.toFun pq.1.1 (polarShift pq.1.2 T.tubeRadius (tubeAxes q))) U ∧
      ∀ t ∈ Ioo 0 T.height, ((t : ℂ), (0 : ℂ)) ∈ U := by
  obtain ⟨hi, hd⟩ := T.injOn_boxChart h injective_tubeAxes isLocalDiffeomorphAt_tubeAxes
  refine ⟨_, isSheetChart_sheetDomain hWi hd hi, fun t ht => ?_⟩
  have h0 : polarShift pq.1.2 T.tubeRadius (tubeAxes ((t : ℂ), 0)) =
      (pq.1.2 + T.tubeRadius, (t : ℂ)) := by
    simp [polarShift, tubeAxes, Complex.mk_eq_add_mul_I]
  have hc := (contDiff_polarShift pq.1.2 T.tubeRadius).continuous.comp
    contDiff_tubeAxes.continuous
  have hρ : ‖(T.tubeRadius : ℂ)‖ = T.tubeRadius := by simp [T.tubeRadius_pos.1.le]
  have hU : ((t : ℂ), (0 : ℂ)) ∈ tubeAxes ⁻¹' ({q | |q.1.im| < Real.pi} ∩
      polarShift pq.1.2 T.tubeRadius ⁻¹' (ball pq.1.2 T.radius ×ˢ ball 0 T.radius)) := by
    refine ⟨by simp [tubeAxes, Real.pi_pos], ?_⟩
    rw [mem_preimage, h0]
    exact ⟨by simp [abs_of_pos T.tubeRadius_pos.1, T.tubeRadius_lt_radius],
      mem_ball_zero_iff.2 (T.norm_ofReal_lt_radius (Ioo_subset_Icc_self ht))⟩
  refine mem_sheetDomain hW
    (((isOpen_lt (continuous_abs.comp (continuous_im.comp continuous_fst)) continuous_const).inter
      ((isOpen_ball.prod isOpen_ball).preimage (contDiff_polarShift _ _).continuous)).preimage
        contDiff_tubeAxes.continuous) hU (hd _ hU).contMDiffAt.continuousAt
    (by
      rw [h0]
      exact htube ⟨((T.tubeRadius : ℂ), t),
        ⟨mem_sphere_zero_iff_norm.2 hρ, Ioo_subset_Icc_self ht⟩, rfl⟩) ?_
  filter_upwards [(hc.tendsto' _ _ h0).eventually
    (T.eventually_mem_stage_tube h (a := (T.tubeRadius : ℂ)) hρ ht)] with q hq
  refine hq.trans ?_
  simp only [comp_apply, (le_norm_polarShift_iff T.tubeRadius_pos.1 _).2]
  rw [Complex.ext_iff (z := q.2)]
  exact and_comm

/-- The top of a tube is a corner. -/
theorem exists_isCornerChart_top (hW : IsOpen W) (hWi : W ⊆ J.interior M) (h : pq ∈ T.pairs)
    (hx : T.torus pq ((T.tubeRadius : ℂ), 0) ∈ W) :
    ∃ U, IsCornerChart J (W \ ⋃ j, T.stage j)
        (fun q => T.torus pq (polarShift 0 T.tubeRadius (topAxes q))) U ∧
      ((0 : ℂ), (0 : ℂ)) ∈ U := by
  set V : Set (ℂ × ℂ) := {q | |q.1.im| < Real.pi} ∩
    polarShift 0 T.tubeRadius ⁻¹' {q | q.1 ∈ ball (0 : ℂ) (1 / 2)}
  have hV : IsOpen V :=
    (isOpen_lt (continuous_abs.comp (continuous_im.comp continuous_fst)) continuous_const).inter
      ((isOpen_ball.preimage continuous_fst).preimage (contDiff_polarShift _ _).continuous)
  have hd : ∀ q ∈ topAxes ⁻¹' V, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞
      (fun q => T.torus pq (polarShift 0 T.tubeRadius (topAxes q))) q := fun q _ =>
    IsLocalDiffeomorphAt.comp (f := fun q => polarShift 0 T.tubeRadius (topAxes q))
      (g := T.torus pq) _ _ (IsLocalDiffeomorphAt.comp (f := topAxes)
        (g := polarShift 0 T.tubeRadius) _ _ (isLocalDiffeomorphAt_topAxes q)
        (isLocalDiffeomorphAt_polarShift _ T.tubeRadius_pos.1.ne' _))
      ((T.isTube_torus pq h).isLocalDiffeomorphAt _)
  have hi : InjOn (fun q => T.torus pq (polarShift 0 T.tubeRadius (topAxes q)))
      (topAxes ⁻¹' V) := fun q hq q' hq' he => injective_topAxes
    (injOn_polarShift T.tubeRadius_pos.1.ne' hq.1 hq'.1
      ((T.isTube_torus pq h).injOn_of_abs_sub_lt (A := ball (0 : ℂ) (1 / 2))
        (fun z hz z' hz' => by
          rw [mem_ball_zero_iff] at hz hz'
          constructor
          · linarith [abs_re_le_norm (z' - z), norm_sub_le z' z]
          · linarith [abs_im_le_norm (z' - z), norm_sub_le z' z]) hq.2 hq'.2 he))
  have h0 : polarShift 0 T.tubeRadius (topAxes (0, 0)) = ((T.tubeRadius : ℂ), 0) := by
    simp [polarShift, topAxes, Complex.mk_eq_add_mul_I]
  have hc := (contDiff_polarShift 0 T.tubeRadius).continuous.comp contDiff_topAxes.continuous
  have hU : ((0 : ℂ), (0 : ℂ)) ∈ topAxes ⁻¹' V := by
    refine ⟨by simp [topAxes, Real.pi_pos], ?_⟩
    rw [mem_preimage, h0]
    show (T.tubeRadius : ℂ) ∈ ball 0 (1 / 2)
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg T.tubeRadius_pos.1.le]
    linarith [T.tubeRadius_pos.2.2]
  refine ⟨_, isCornerChart_sheetDomain hWi hd hi, mem_sheetDomain hW
    (hV.preimage contDiff_topAxes.continuous) hU (hd _ hU).contMDiffAt.continuousAt
    (by rwa [h0]) ?_⟩
  filter_upwards [(hc.tendsto' _ _ h0).eventually
    (T.eventually_mem_stage_top h (a := (T.tubeRadius : ℂ)) (by simp [T.tubeRadius_pos.1.le]))]
    with q hq
  rw [← topAxes_mem_iff]
  refine hq.trans ?_
  simp only [comp_apply,
    show ‖(polarShift 0 T.tubeRadius (topAxes q)).1‖ =
      ‖(polarShift 0 T.tubeRadius (topAxes q)).1 - 0‖ by rw [sub_zero],
    (le_norm_polarShift_iff T.tubeRadius_pos.1 _).1,
    (le_norm_polarShift_iff T.tubeRadius_pos.1 _).2]
  rfl

/-- The torus over a set which no period shifts into itself is a sheet. -/
theorem exists_isSheetChart_torus (hW : IsOpen W) (hWi : W ⊆ J.interior M) (h : pq ∈ T.pairs)
    {A : Set ℂ} (hA : IsOpen A)
    (hinj : ∀ z ∈ A, ∀ z' ∈ A, |(z' - z).re| < 1 ∧ |(z' - z).im| < 1)
    (hfar : ∀ z ∈ A, ∀ l ∈ gaussLattice, T.tubeRadius < ‖z - l‖)
    (hAW : ∀ z ∈ A, T.torus pq (z, 0) ∈ W) :
    ∃ U, IsSheetChart J (W \ ⋃ j, T.stage j) (T.torus pq) U ∧ ∀ z ∈ A, (z, (0 : ℂ)) ∈ U :=
  ⟨_, isSheetChart_sheetDomain hWi (U := {q : ℂ × ℂ | q.1 ∈ A})
      (fun q _ => (T.isTube_torus pq h).isLocalDiffeomorphAt q)
      ((T.isTube_torus pq h).injOn_of_abs_sub_lt hinj),
    fun z hz => mem_sheetDomain hW (hA.preimage continuous_fst) hz
      (T.isTube_torus pq h).contMDiff.continuous.continuousAt (hAW z hz)
      (T.eventually_mem_stage_punctured h (hfar z hz))⟩

/-- Near a point of its middle a socket is a sheet of the punctured torus. -/
theorem exists_isSheetChart_socket (hW : IsOpen W) (hWi : W ⊆ J.interior M) (s : Bool)
    (a : {pq // pq ∈ T.pairs}) {z : ℂ} (hz : z.re ∈ Ioo 0 1)
    (hfar : ∀ l ∈ gaussLattice, T.tubeRadius < ‖(1 + I) / 2 + (if s then 1 else I) *
      (z.re + OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) z.im * I) - l‖)
    (hzW : T.socket s a (z, 0) ∈ W) :
    ∃ U, IsSheetChart J (W \ ⋃ j, T.stage j) (T.socket s a) U ∧ (z, (0 : ℂ)) ∈ U := by
  refine ⟨_, isSheetChart_sheetDomain hWi (U := {q : ℂ × ℂ | q.1.re ∈ Ioo 0 1})
    (fun q _ => (T.isTube_socket s a).isLocalDiffeomorphAt q) ?_,
    mem_sheetDomain hW (isOpen_Ioo.preimage (continuous_re.comp continuous_fst)) hz
      (T.isTube_socket s a).contMDiff.continuous.continuousAt hzW ?_⟩
  · intro q hq q' hq' he
    obtain ⟨h2, h1⟩ := ((T.isTube_socket s a).eq_iff q q').1 he
    obtain ⟨n, hn⟩ := mem_circlePeriods.1 h1
    have hre := congrArg Complex.re hn
    simp only [Complex.intCast_re, Complex.sub_re] at hre
    have h3 : |(n : ℝ)| < 1 := by
      rw [hre, abs_lt]
      constructor <;> linarith [hq.1, hq.2, hq'.1, hq'.2]
    have h4 : |n| < 1 := by exact_mod_cast h3
    rw [Int.abs_lt_one_iff.1 h4, Int.cast_zero] at hn
    exact Prod.ext (sub_eq_zero.1 hn.symm).symm h2
  · have hg : Continuous (OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)) :=
      OpenPartialHomeomorph.continuous_univBall _ _
    have hc : Continuous fun q : ℂ × ℂ => ((1 + I) / 2 + (if s then 1 else I) *
        (q.1.re + OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) q.1.im * I),
          (if s then 1 else -1) * q.2) := by
      fun_prop
    filter_upwards [(hc.tendsto' (z, 0) _ (by rw [mul_zero])).eventually
      (T.eventually_mem_stage_punctured a.2 hfar)] with q hq
    rw [show T.socket s a q = T.socket s a (q.1, q.2) from rfl, T.socket_apply]
    refine hq.trans ?_
    cases s <;> simp

end TubedDiscs

end DiscEmbedding
