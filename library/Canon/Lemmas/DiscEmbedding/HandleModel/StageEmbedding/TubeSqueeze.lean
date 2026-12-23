import Canon.Lemmas.DiscEmbedding.Good.StageNormal
import Canon.Lemmas.DiscEmbedding.Grope.StageChart
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.FibreStretch

/-!
# Squeezing a thin tube onto a tube

A tube of a pair with a thinner radius is moved onto the given one by a homeomorphism supported
near the solid tube: first in the coordinates of the disc away from its top, then in those of the
torus, which are the same near the top up to the radius of the tube.

## Main results

* `DiscEmbedding.StageEmbedding.exists_squeeze`: the motion at one pair.
-/

open Set Metric Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.StageEmbedding

/-- The closed annulus about `c` between the radii `r` and `R`. -/
def annulus (c : ℂ) (r R : ℝ) : Set ℂ := {x | r ≤ ‖x - c‖ ∧ ‖x - c‖ ≤ R}

/-- A segment of the real line, thickened. -/
def thickSegment (lo hi ε : ℝ) : Set ℂ := Icc (lo - ε) (hi + ε) ×ℂ Icc (-ε) ε

theorem eventually_prod_thickSegment_subset {p : ℂ} {r lo hi : ℝ} (hr : 0 < r) (hlo : lo ≤ hi)
    {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (h : closedBall p r ×ˢ (((↑) : ℝ → ℂ) '' Icc lo hi) ⊆ U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), closedBall p (r + ε) ×ˢ thickSegment lo hi ε ⊆ U := by
  have hK : IsCompact (closedBall p r ×ˢ (((↑) : ℝ → ℂ) '' Icc lo hi)) :=
    (isCompact_closedBall p r).prod (isCompact_Icc.image Complex.continuous_ofReal)
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU h
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_le_nhds (half_pos hδ)).filter_mono nhdsWithin_le_nhds] with ε hε hεδ
  rintro ⟨x, b⟩ ⟨hx, hb1, hb2⟩
  rw [mem_closedBall, dist_eq_norm] at hx
  replace hε : 0 < ε := hε
  obtain ⟨hb1, hb1'⟩ := hb1
  set u := max lo (min hi b.re)
  have hu : u ∈ Icc lo hi := ⟨le_max_left _ _, max_le hlo (min_le_left _ _)⟩
  have hbu : |b.re - u| ≤ ε := by
    rw [abs_le]
    have h1 : u ≤ max lo b.re := max_le_max le_rfl (min_le_right _ _)
    have h2 : min hi b.re ≤ u := le_max_right _ _
    rcases max_choice lo b.re with h3 | h3 <;> rcases min_choice hi b.re with h4 | h4 <;>
      rw [h3] at h1 <;> rw [h4] at h2 <;> constructor <;> linarith
  set s := min 1 (r / ‖x - p‖)
  have hs : ‖s • (x - p)‖ ≤ r ∧ ‖x - p - s • (x - p)‖ ≤ ε := by
    rcases le_or_gt ‖x - p‖ r with h1 | h1
    · rcases (norm_nonneg (x - p)).eq_or_lt with h2 | h2
      · rw [eq_comm, norm_eq_zero] at h2
        simp [h2, hr.le, hε.le]
      · simp [s, min_eq_left ((one_le_div h2).2 h1), h1, hε.le]
    · have h2 : 0 < ‖x - p‖ := hr.trans h1
      have h3 : s = r / ‖x - p‖ := min_eq_right ((div_le_one h2).2 h1.le)
      refine ⟨?_, ?_⟩
      · rw [h3, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le h2.le), div_mul_cancel₀ _ h2.ne']
      · conv_lhs => rw [show x - p - s • (x - p) = (1 - s) • (x - p) by rw [sub_smul, one_smul]]
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (min_le_left _ _)),
          min_eq_right ((div_le_one h2).2 h1.le), sub_mul, div_mul_cancel₀ _ h2.ne']
        linarith
  refine hδU (mem_cthickening_of_dist_le (x, b) (p + s • (x - p), (u : ℂ)) δ _
    ⟨by simpa using hs.1, u, hu, rfl⟩ ?_)
  rw [Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm, ← sub_sub]
  refine ⟨hs.2.trans (by linarith), (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
  linarith [abs_le.2 hb2]

theorem isCompact_thickSegment (lo hi ε : ℝ) : IsCompact (thickSegment lo hi ε) :=
  isCompact_Icc.reProdIm isCompact_Icc

/-- A number cut off to the unit interval. -/
def unitClamp (x : ℝ) : ℝ := max 0 (min 1 x)

theorem unitClamp_mem (x : ℝ) : unitClamp x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem unitClamp_of_one_le {x : ℝ} (h : 1 ≤ x) : unitClamp x = 1 := by simp [unitClamp, h]

theorem unitClamp_of_nonpos {x : ℝ} (h : x ≤ 0) : unitClamp x = 0 :=
  max_eq_left (min_le_of_right_le h)

theorem unitClamp_one_sub (x : ℝ) : unitClamp (1 - x) = 1 - unitClamp x := by
  rcases le_total x 0 with h | h
  · rw [unitClamp_of_nonpos h, unitClamp_of_one_le (by linarith), sub_zero]
  rcases le_total 1 x with h1 | h1
  · rw [unitClamp_of_one_le h1, unitClamp_of_nonpos (by linarith), sub_self]
  · simp [unitClamp, h, h1]

theorem unitClamp_min_of_one_le {x y : ℝ} (h : 1 ≤ y) : unitClamp (min x y) = unitClamp x := by
  unfold unitClamp
  rcases le_total x y with h1 | h1
  · rw [min_eq_left h1]
  · rw [min_eq_right h1, min_eq_left h, min_eq_left (h.trans h1)]

/-- A cut-off along the real line: from `a`, where it reaches one at `a + u`, to `b`, where it
leaves one at `b - v`, with height `ε` across. -/
def segmentCutoff (a u b v ε : ℝ) (z : ℂ) : ℝ :=
  unitClamp (min (min ((z.re - a) / u) ((b - z.re) / v)) ((ε - |z.im|) / ε))

theorem continuous_segmentCutoff (a u b v ε : ℝ) : Continuous (segmentCutoff a u b v ε) := by
  unfold segmentCutoff unitClamp
  fun_prop

theorem segmentCutoff_eq_zero {a u b v ε : ℝ} (hu : 0 < u) (hv : 0 < v) (hε : 0 < ε) {z : ℂ}
    (h : z.re ≤ a ∨ b ≤ z.re ∨ ε ≤ |z.im|) : segmentCutoff a u b v ε z = 0 := by
  refine unitClamp_of_nonpos ?_
  rcases h with h | h | h
  · exact (min_le_of_left_le (min_le_of_left_le
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hu.le)))
  · exact (min_le_of_left_le (min_le_of_right_le
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hv.le)))
  · exact min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

theorem segmentCutoff_ofReal {a u b v ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    segmentCutoff a u b v ε t = unitClamp (min ((t - a) / u) ((b - t) / v)) := by
  rw [segmentCutoff, ofReal_re, ofReal_im, abs_zero, sub_zero, div_self hε.ne',
    unitClamp_min_of_one_le le_rfl]

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {ι : Type*} {T : TubedDiscs J M ι} {pq : (ι × ℂ) × (ι × ℂ)} {ρ : ℝ}

/-- A disc meets the box of a pair in the first sheet or on the axis. -/
theorem eq_or_eq_zero_of_box (h : pq ∈ T.pairs) {x a b : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1)
    (ha : ‖a‖ < T.radius) (hb : ‖b‖ < T.radius)
    (he : T.toFun pq.1.1 (x, 0) = T.toFun pq.1.1 (pq.1.2 + a, b)) :
    (x = pq.1.2 + a ∧ b = 0) ∨ a = 0 := by
  obtain ⟨-, h1, h2⟩ | ⟨pq', h', ⟨-, hj, -, hy⟩ | ⟨-, hi, hy, -⟩⟩ :=
    PlumbedDiscs.eq_cases hx (PlumbedDiscs.add_mem_closedBall_fst h ha)
      (v := 0) (by simpa using T.radius_pos) hb he
  · exact Or.inl ⟨h1, h2.symm⟩
  · exact (PlumbedDiscs.false_of_norm_sub_lt h h' hj.symm (x := pq.1.2 + a) (by simpa)
      (by rw [hy, add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip, norm_zero]
          exact T.radius_pos)).elim
  · have hn : ‖pq.1.2 + a - pq'.1.2‖ < T.radius := by
      rw [hy, add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip, norm_zero]
      exact T.radius_pos
    obtain rfl := PlumbedDiscs.eq_of_norm_sub_lt h h' hi.symm (x := pq.1.2 + a) (by simpa) hn
    right
    simpa [sheetFlip] using hy

/-- **The motion at a pair.** A thinner tube is moved onto the tube by a homeomorphism fixing what
is off the box of the pair and a given closed set off the solid tube, mapping the pieces of the
disc and of the torus next to it onto one another and fixing their rests. -/
theorem exists_squeeze [T2Space M] [IsManifold J ∞ M] (h : pq ∈ T.pairs)
    (hρ : ρ ∈ Ioo 0 T.tubeRadius) {Z : Set M} (hZ : IsClosed Z)
    (hZY : ∀ a : ℂ, ∀ t ∈ Icc 0 T.height, ‖a‖ ≤ T.tubeRadius →
      T.toFun pq.1.1 (pq.1.2 + a, (t : ℂ)) ∉ Z) :
    ∃ (g : M ≃ₜ M) (R : ℝ), T.tubeRadius < R ∧ R < T.radius ∧ R < 1 / 4 ∧
      (∀ y, y ∉ T.toFun pq.1.1 '' (ball pq.1.2 T.radius ×ˢ ball 0 T.radius) ∨ y ∈ Z → g y = y) ∧
      (∀ x ∈ closedBall (0 : ℂ) 1, R ≤ ‖x - pq.1.2‖ →
        g (T.toFun pq.1.1 (x, 0)) = T.toFun pq.1.1 (x, 0)) ∧
      g '' ((fun x => T.toFun pq.1.1 (x, 0)) '' annulus pq.1.2 ρ R) =
        (fun x => T.toFun pq.1.1 (x, 0)) '' annulus pq.1.2 T.tubeRadius R ∧
      g '' (T.narrow hρ).tube pq = T.tube pq ∧
      g '' ((fun z => T.torus pq (z, 0)) '' annulus 0 ρ R) =
        (fun z => T.torus pq (z, 0)) '' annulus 0 T.tubeRadius R ∧
      ∀ z : ℂ, |z.re| ≤ 1 / 2 → |z.im| ≤ 1 / 2 → R ≤ ‖z‖ →
        g (T.torus pq (z, 0)) = T.torus pq (z, 0) := by
  obtain ⟨hr0, hrh, hr4⟩ := T.tubeRadius_pos
  obtain ⟨hh0, hhr⟩ := T.height_pos
  set p := pq.1.2
  set r := T.tubeRadius
  set c := min r T.height with hc
  have hc0 : 0 < c := lt_min hr0 hh0
  have hcr : c ≤ r := min_le_left _ _
  have hch : c ≤ T.height := min_le_right _ _
  set δ := c / 2 with hδ
  -- the disc and the torus as charts
  set f := T.toFun pq.1.1
  set O : Set (ℂ × ℂ) := ball p T.radius ×ˢ ball 0 T.radius
  set O₂ : Set (ℂ × ℂ) := ball 0 (1 / 4) ×ˢ univ
  have hO : IsOpen O := isOpen_ball.prod isOpen_ball
  have hO₂ : IsOpen O₂ := isOpen_ball.prod isOpen_univ
  have hOD : O ⊆ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) T.radius := prod_mono
    (fun x hx => by
      rw [mem_ball, dist_eq_norm] at hx
      rw [mem_ball_zero_iff]
      linarith [norm_le_norm_add_norm_sub' x p, norm_sub_rev x p, (T.norm_pairs pq h).1,
        T.radius_pos]) Subset.rfl
  have hfi : InjOn f O := PlumbedDiscs.injOn_box h
  have hT := T.isTube_torus pq h
  have htor : InjOn (T.torus pq) O₂ := by
    rintro ⟨z, b⟩ ⟨hz, -⟩ ⟨z', b'⟩ ⟨hz', -⟩ he
    obtain ⟨hb, hl⟩ := (hT.eq_iff _ _).1 he
    rw [mem_ball_zero_iff] at hz hz'
    have : z' - z = 0 := by
      by_contra hne
      linarith [one_le_norm_of_mem_gaussLattice hl hne, norm_sub_le z' z]
    exact Prod.ext (sub_eq_zero.1 this).symm hb
  have hf := (T.contMDiffOn pq.1.1).mono hOD
  have hopen : ∀ V : Set (ℂ × ℂ), IsOpen V → V ⊆ O → IsOpen (f '' V) := fun V hV hVO => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨e, hwe, he⟩ := T.exists_chart_toFun (i := pq.1.1) (hOD (hVO hw))
    exact mem_of_superset ((e.isOpen_image_source_inter hV).mem_nhds ⟨w, ⟨hwe, hw⟩, he hwe⟩)
      (by rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩; exact ⟨q, hq', (he hq).symm⟩)
  have heq : ∀ z b : ℂ, ‖z‖ ≤ r → ‖b‖ ≤ r → T.torus pq (z, b) = f (p + z, T.height + b) :=
    T.torus_eq pq h
  -- the supports
  set Vhi : Set (ℂ × ℂ) := O ∩ {w | T.height - c < w.2.re}
  have hVhi : IsOpen Vhi := hO.inter (isOpen_lt continuous_const (by fun_prop))
  set U₁ : Set (ℂ × ℂ) := O ∩ f ⁻¹' (Zᶜ ∩ ((T.narrow hρ).punctured pq)ᶜ)
  have hU₁ : IsOpen U₁ := hf.continuousOn.isOpen_inter_preimage hO
    (hZ.isOpen_compl.inter ((T.narrow hρ).isCompact_punctured h).isClosed.isOpen_compl)
  set U₂ : Set (ℂ × ℂ) := (O₂ ∩ T.torus pq ⁻¹' (Zᶜ ∩ f '' Vhi)) ∩
    ({w | ‖w.1‖ < r} ∪ T.torus pq ⁻¹' (f '' (Vhi ∩ {w | w.1 ≠ p})))
  have hU₂ : IsOpen U₂ := by
    refine (hO₂.inter ((hZ.isOpen_compl.inter (hopen _ hVhi inter_subset_left)).preimage
      hT.contMDiff.continuous)).inter ((isOpen_lt (by fun_prop) continuous_const).union
        ((hopen _ (hVhi.inter (isOpen_ne_fun continuous_fst continuous_const))
          (inter_subset_left.trans inter_subset_left)).preimage hT.contMDiff.continuous))
  have hboxO : ∀ {x : ℂ} {t : ℝ}, ‖x - p‖ ≤ r → t ∈ Icc 0 T.height → (x, (t : ℂ)) ∈ O :=
    fun hx ht => ⟨mem_ball.2 (by rw [dist_eq_norm]; linarith [T.tubeRadius_lt_radius]),
      mem_ball_zero_iff.2 (T.norm_ofReal_lt_radius ht)⟩
  have hY₁ : closedBall p r ×ˢ (((↑) : ℝ → ℂ) '' Icc 0 (T.height - δ / 2)) ⊆ U₁ := by
    rintro ⟨x, _⟩ ⟨hx, t, ⟨ht0, ht1⟩, rfl⟩
    rw [mem_closedBall, dist_eq_norm] at hx
    have ht : t ∈ Icc 0 T.height := ⟨ht0, by linarith⟩
    refine ⟨hboxO hx ht, ?_, ?_⟩
    · have := hZY (x - p) t ht hx
      rwa [add_sub_cancel] at this
    · rintro ⟨z, -, he⟩
      obtain ⟨-, h2, -⟩ := T.torus_mem_tube pq h pq h z (x - p) t ht hx
        (by rw [add_sub_cancel]; exact he)
      linarith
  have hY₂ : closedBall 0 r ×ˢ (((↑) : ℝ → ℂ) '' Icc (-δ) 0) ⊆ U₂ := by
    rintro ⟨z, _⟩ ⟨hz, t, ⟨ht0, ht1⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    have he : T.torus pq (z, (t : ℂ)) = f (p + z, ((T.height + t : ℝ) : ℂ)) := by
      rw [heq z t hz (by rw [norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith)]
      push_cast
      ring_nf
    have hth : T.height + t ∈ Icc 0 T.height := ⟨by linarith, by linarith⟩
    have hm : (p + z, ((T.height + t : ℝ) : ℂ)) ∈ Vhi :=
      ⟨hboxO (by simpa using hz) hth, by
        show T.height - c < (((T.height + t : ℝ) : ℂ)).re
        rw [ofReal_re]; linarith⟩
    refine ⟨⟨⟨mem_ball_zero_iff.2 (hz.trans_lt hr4), trivial⟩, ?_, ?_⟩, ?_⟩
    · rw [he]; exact hZY z _ hth hz
    · rw [he]; exact ⟨_, hm, rfl⟩
    · rcases hz.eq_or_lt with h1 | h1
      · refine Or.inr ⟨_, ⟨hm, fun h2 => ?_⟩, he.symm⟩
        have : z = 0 := by simpa using h2
        rw [this, norm_zero] at h1
        linarith
      · exact Or.inl h1
  obtain ⟨ε, ⟨⟨hεr, hεR, hεq⟩, hK₁, hK₂⟩, hε⟩ :=
    (((((eventually_le_nhds (show 0 < r / 8 by linarith)).and ((eventually_lt_nhds
      (sub_pos.2 T.tubeRadius_lt_radius)).and (eventually_lt_nhds (sub_pos.2 hr4)))).filter_mono
        nhdsWithin_le_nhds).and
      ((eventually_prod_thickSegment_subset hr0 (by linarith) hU₁ hY₁).and
        (eventually_prod_thickSegment_subset hr0 (by linarith) hU₂ hY₂))).and
      (self_mem_nhdsWithin (α := ℝ) (a := 0) (s := Ioi 0))).exists
  replace hε : 0 < ε := hε
  set R := r + ε with hR
  have hrR : r < R := by linarith
  -- the two stretches
  set χ := segmentCutoff (-ε) ε (T.height - δ / 2) (δ / 2) ε
  set ψ := segmentCutoff (-δ) (δ / 2) ε ε ε
  have hδ2 : 0 < δ / 2 := by linarith
  set β₁ : ℂ → ℝ := fun b => ρ + (r - ρ) * χ b with hβ₁
  set α₂ : ℂ → ℝ := fun b => r - (r - ρ) * ψ b with hα₂
  have hmix : ∀ s ∈ Icc (0 : ℝ) 1, ρ + (r - ρ) * s ∈ Icc ρ r := fun s hs =>
    ⟨by nlinarith [hs.1, hρ.2], by nlinarith [hs.2, hρ.2]⟩
  have hρR : ρ ∈ Ioo 0 R := ⟨hρ.1, hρ.2.trans hrR⟩
  have hrR' : r ∈ Ioo 0 R := ⟨hr0, hrR⟩
  have hβ₁m : ∀ b, β₁ b ∈ Icc ρ r := fun b => hmix _ (unitClamp_mem _)
  have hα₂m : ∀ b, α₂ b ∈ Icc ρ r := fun b => by
    have h1 := unitClamp_mem (min (min ((b.re - -δ) / (δ / 2)) ((ε - b.re) / ε))
      ((ε - |b.im|) / ε))
    have := hmix (1 - ψ b) ⟨sub_nonneg.2 h1.2, sub_le_self _ h1.1⟩
    simp only [hα₂]
    constructor <;> linarith [this.1, this.2]
  obtain ⟨W₁, hW₁, hW₁c, hW₁s, hW₁a⟩ := exists_fibreStretch p (R := R) (α := fun _ => ρ) (β := β₁)
    continuous_const (continuous_const.add (continuous_const.mul (continuous_segmentCutoff ..)))
    (fun _ => hρR) fun b => (⟨hρ.1.trans_le (hβ₁m b).1, (hβ₁m b).2.trans_lt hrR⟩ :
      β₁ b ∈ Ioo 0 R)
  obtain ⟨W₂, hW₂, hW₂c, hW₂s, hW₂a⟩ := exists_fibreStretch 0 (R := R) (α := α₂) (β := fun _ => r)
    (continuous_const.sub (continuous_const.mul (continuous_segmentCutoff ..))) continuous_const
    (fun b => (⟨hρ.1.trans_le (hα₂m b).1, (hα₂m b).2.trans_lt hrR⟩ : α₂ b ∈ Ioo 0 R))
    fun _ => hrR'
  set K₁ := closedBall p R ×ˢ thickSegment 0 (T.height - δ / 2) ε
  set K₂ := closedBall (0 : ℂ) R ×ˢ thickSegment (-δ) 0 ε
  have hK₁O : K₁ ⊆ O := hK₁.trans inter_subset_left
  have hK₂O : K₂ ⊆ O₂ := hK₂.trans fun _ hw => hw.1.1
  have hsupp₁ : ∀ w, w ∉ K₁ → W₁ w = w := fun w hw => by
    by_cases h1 : R ≤ ‖w.1 - p‖
    · exact hW₁ w (Or.inl h1)
    refine hW₁ w (Or.inr ?_)
    rw [hβ₁]
    simp only [χ]
    rw [segmentCutoff_eq_zero hε hδ2 hε ?_, mul_zero, add_zero]
    by_contra hcon
    push Not at hcon
    exact hw ⟨mem_closedBall.2 (by rw [dist_eq_norm]; exact (not_le.1 h1).le),
      ⟨by linarith, by linarith⟩, abs_le.1 hcon.2.2.le⟩
  have hsupp₂ : ∀ w, w ∉ K₂ → W₂ w = w := fun w hw => by
    by_cases h1 : R ≤ ‖w.1 - 0‖
    · exact hW₂ w (Or.inl h1)
    refine hW₂ w (Or.inr ?_)
    rw [hα₂]
    simp only [ψ]
    rw [segmentCutoff_eq_zero hδ2 hε hε ?_, mul_zero, sub_zero]
    by_contra hcon
    push Not at hcon
    exact hw ⟨mem_closedBall_zero_iff.2 (by simpa using (not_le.1 h1).le),
      ⟨by linarith, by linarith⟩, abs_le.1 hcon.2.2.le⟩
  obtain ⟨g₁, hg₁, hg₁K⟩ := exists_homeomorph_of_injOn hO hf hfi
    (fun w hw => T.bijective_mfderiv pq.1.1 w (hOD hw))
    (fun w hw => T.mem_interior pq.1.1 w (hOD hw))
    ((isCompact_closedBall p R).prod (isCompact_thickSegment ..)) hK₁O W₁ hsupp₁
  obtain ⟨g₂, hg₂, hg₂K⟩ := exists_homeomorph_of_injOn hO₂ hT.contMDiff.contMDiffOn htor
    (fun w _ => hT.bijective_mfderiv w) (fun w _ => hT.mem_interior w)
    ((isCompact_closedBall 0 R).prod (isCompact_thickSegment ..)) hK₂O W₂ hsupp₂
  -- the second stretch fixes the lower part of the box and its axis
  have hlow : ∀ w ∈ O, w.2.re ≤ T.height - c ∨ w.1 = p → g₂ (f w) = f w := fun w hw hlow => by
    by_cases hy : f w ∈ T.torus pq '' K₂
    · obtain ⟨⟨z, b⟩, hzb, he⟩ := hy
      obtain ⟨⟨-, -, v, hv, hve⟩, hring⟩ := hK₂ hzb
      obtain rfl : v = w := hfi hv.1 hw (hve.trans he)
      have hx : v.1 = p := hlow.resolve_left (not_le.2 hv.2)
      rcases hring with hz | ⟨u, ⟨hu, hu'⟩, hue⟩
      · replace hz : ‖z‖ < r := hz
        have hb : ‖b‖ ≤ r := by
          obtain ⟨⟨hb1, hb1'⟩, hb2⟩ := hzb.2
          linarith [Complex.norm_le_abs_re_add_abs_im b, abs_le.2 hb2,
            abs_le.2 (⟨by linarith, by linarith⟩ : -(δ + ε) ≤ b.re ∧ b.re ≤ δ + ε)]
        have h1 := heq z b hz.le hb
        rw [he] at h1
        have hm : (p + z, (T.height : ℂ) + b) ∈ O → p + z = p := fun hm =>
          (congrArg Prod.fst (hfi hw hm h1)).symm.trans hx
        have hz0 : z = 0 := by
          by_contra hne
          have hb' : ‖(T.height : ℂ) + b‖ < T.radius := by
            refine (norm_add_le _ _).trans_lt ?_
            rw [norm_real, Real.norm_of_nonneg hh0.le]
            linarith
          have hzr : p + z ∈ ball p T.radius := by
            simpa [dist_eq_norm] using hz.trans T.tubeRadius_lt_radius
          exact hne (by simpa using hm ⟨hzr, mem_ball_zero_iff.2 hb'⟩)
        subst hz0
        rw [← he, hg₂ _ (hK₂O hzb), hW₂c]
      · exact absurd ((congrArg Prod.fst (hfi hu.1 hw (hue.trans he))).trans hx) hu'
    · exact hg₂K _ hy
  have hfix₁ : ∀ y, y ∉ f '' K₁ → (g₁.trans g₂) y = g₂ y := fun y hy => congrArg g₂ (hg₁K y hy)
  have hboxR : ∀ {x : ℂ}, ‖x - p‖ ≤ R → (x, (0 : ℂ)) ∈ O := fun hx =>
    ⟨mem_ball.2 (by rw [dist_eq_norm]; linarith), mem_ball_self T.radius_pos⟩
  refine ⟨g₁.trans g₂, R, hrR, by linarith, by linarith, fun y hy => ?_, fun x hx hxR => ?_,
    ?_, ?_, ?_, fun z hz1 hz2 hzR => ?_⟩
  · rw [hfix₁ y ?_]
    · refine hg₂K y ?_
      rintro ⟨w, hw, rfl⟩
      obtain ⟨⟨-, hwZ, v, hv, hve⟩, -⟩ := hK₂ hw
      exact hy.elim (fun h1 => h1 ⟨v, hv.1, hve⟩) hwZ
    · rintro ⟨w, hw, rfl⟩
      exact hy.elim (fun h1 => h1 ⟨w, hK₁O hw, rfl⟩) (hK₁ hw).2.1
  · -- the rest of the disc
    have h1 : g₁ (f (x, 0)) = f (x, 0) := by
      by_cases hy : f (x, 0) ∈ f '' K₁
      · obtain ⟨⟨x', b⟩, hw, he⟩ := hy
        obtain ⟨hx', hb⟩ := hK₁O hw
        rw [mem_ball, dist_eq_norm] at hx'
        rw [← he, hg₁ _ (hK₁O hw)]
        rcases eq_or_eq_zero_of_box h hx hx' (mem_ball_zero_iff.1 hb)
          (he.symm.trans (by rw [add_sub_cancel])) with ⟨h2, -⟩ | h2
        · rw [hW₁ _ (Or.inl (by rw [add_sub_cancel] at h2; exact h2 ▸ hxR))]
        · rw [sub_eq_zero] at h2
          subst h2
          rw [hW₁c]
      · exact hg₁K _ hy
    show g₂ (g₁ (f (x, 0))) = f (x, 0)
    rw [h1]
    by_cases hy : f (x, 0) ∈ T.torus pq '' K₂
    · obtain ⟨w, hw, he⟩ := hy
      obtain ⟨⟨-, -, v, hv, hve⟩, -⟩ := hK₂ hw
      rw [← he, ← hve]
      refine hlow v hv.1 (Or.inr ?_)
      obtain ⟨hv1, hv2⟩ := hv.1
      rw [mem_ball, dist_eq_norm] at hv1
      rcases eq_or_eq_zero_of_box h hx hv1 (mem_ball_zero_iff.1 hv2)
        (he.symm.trans (by rw [add_sub_cancel, ← hve])) with ⟨-, h2⟩ | h2
      · have := hv.2
        simp only [mem_ofPred_eq, h2, zero_re] at this
        linarith
      · exact sub_eq_zero.1 h2
    · exact hg₂K _ hy
  · -- the annulus on the disc
    have hA : ∀ x ∈ annulus p ρ R, (g₁.trans g₂) (f (x, 0)) = f (W₁ (x, 0)) := fun x hx => by
      show g₂ (g₁ _) = _
      rw [hg₁ _ (hboxR hx.2)]
      have hm : W₁ (x, 0) ∈ {y | β₁ 0 ≤ ‖y - p‖ ∧ ‖y - p‖ ≤ R} ×ˢ {(0 : ℂ)} :=
        hW₁a 0 ▸ ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
      obtain ⟨⟨-, h2⟩, h3⟩ := hm
      refine hlow _ ⟨mem_ball.2 (by rw [dist_eq_norm]; linarith), ?_⟩ (Or.inl ?_)
      · rw [mem_singleton_iff.1 h3]; exact mem_ball_self T.radius_pos
      · rw [mem_singleton_iff.1 h3, zero_re]; linarith
    have h0 : β₁ 0 = r := by
      have : χ 0 = 1 := by
        show segmentCutoff _ _ _ _ _ ((0 : ℝ) : ℂ) = 1
        rw [segmentCutoff_ofReal hε]
        refine unitClamp_of_one_le (le_min ?_ ?_)
        · rw [sub_neg_eq_add, zero_add, div_self hε.ne']
        · rw [le_div_iff₀ hδ2]; linarith
      simp [hβ₁, this]
    have himg := hW₁a 0
    simp only [h0] at himg
    rw [image_image, image_congr hA]
    calc (fun x => f (W₁ (x, 0))) '' annulus p ρ R
        = f '' (W₁ '' ({x | ρ ≤ ‖x - p‖ ∧ ‖x - p‖ ≤ R} ×ˢ {(0 : ℂ)})) := by
          rw [prod_singleton, image_image, image_image]; rfl
      _ = _ := by rw [himg, prod_singleton, image_image]; rfl
  · -- the tube
    have hA : ∀ w ∈ (T.narrow hρ).tubeDomain, (g₁.trans g₂) (f (p + w.1, (w.2 : ℂ))) =
        f (p + (r / ρ) • w.1, (w.2 : ℂ)) := by
      rintro ⟨a, t⟩ ⟨ha, ht : t ∈ Icc 0 T.height⟩
      replace ha : ‖a‖ = ρ := mem_sphere_zero_iff_norm.1 ha
      show g₂ (g₁ (f (p + a, (t : ℂ)))) = f (p + (r / ρ) • a, (t : ℂ))
      rw [hg₁ _ (hboxO (by rw [add_sub_cancel_left, ha]; exact hρ.2.le) ht), hW₁s a _ ha]
      set s := β₁ (t : ℂ)
      show g₂ (f _) = _
      have hsn : ‖(s / ρ) • a‖ = s := by
        rw [norm_smul, ha, Real.norm_of_nonneg (div_nonneg (hρ.1.le.trans (hβ₁m _).1) hρ.1.le),
          div_mul_cancel₀ _ hρ.1.ne']
      have hmem : (p + (s / ρ) • a, (t : ℂ)) ∈ O :=
        hboxO (by rw [add_sub_cancel_left, hsn]; exact (hβ₁m _).2) ht
      have hχ : χ t = unitClamp ((T.height - δ / 2 - t) / (δ / 2)) := by
        simp only [χ]
        rw [segmentCutoff_ofReal hε, min_comm, unitClamp_min_of_one_le]
        rw [le_div_iff₀ hε]; linarith [ht.1]
      rcases le_or_gt t (T.height - c) with h1 | h1
      · rw [hlow _ hmem (Or.inl (by simpa using h1))]
        have : χ t = 1 := hχ.trans (unitClamp_of_one_le (by rw [le_div_iff₀ hδ2]; linarith))
        simp [s, hβ₁, this]
      · have hb : ‖((t - T.height : ℝ) : ℂ)‖ ≤ r := by
          rw [norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.2]
        have hback : ∀ z : ℂ, ‖z‖ ≤ r →
            T.torus pq (z, ((t - T.height : ℝ) : ℂ)) = f (p + z, (t : ℂ)) := fun z hz => by
          rw [heq z _ hz hb]; push_cast; ring_nf
        rw [← hback _ (hsn.le.trans (hβ₁m _).2), hg₂ _
          ⟨mem_ball_zero_iff.2 (by linarith [(hβ₁m (t : ℂ)).2, hsn]), trivial⟩]
        have hψ : ψ ((t - T.height : ℝ) : ℂ) = 1 - χ t := by
          rw [hχ, ← unitClamp_one_sub]
          simp only [ψ]
          rw [segmentCutoff_ofReal hε, unitClamp_min_of_one_le
            (by rw [le_div_iff₀ hε]; linarith [ht.2])]
          congr 1
          rw [one_sub_div hδ2.ne']
          ring
        have hα : α₂ ((t - T.height : ℝ) : ℂ) = s := by
          simp only [hα₂, hψ, s, hβ₁]; ring
        have := hW₂s ((s / ρ) • a) ((t - T.height : ℝ) : ℂ) (hsn.trans hα.symm)
        rw [zero_add, zero_add, hα, smul_smul] at this
        rw [this, div_mul_div_comm, mul_comm r s,
          mul_div_mul_left _ _ (hρ.1.trans_le (hβ₁m (t : ℂ)).1).ne']
        refine hback _ ?_
        rw [norm_smul, ha, Real.norm_of_nonneg (div_nonneg hr0.le hρ.1.le),
          div_mul_cancel₀ _ hρ.1.ne']
    rw [TubedDiscs.tube_eq, TubedDiscs.tube_eq, image_image,
      image_congr (f := fun w => (g₁.trans g₂) ((T.narrow hρ).tubePoint pq w)) hA]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩
      refine ⟨((r / ρ) • a, t), ⟨mem_sphere_zero_iff_norm.2 ?_, ht⟩, rfl⟩
      rw [norm_smul, show ‖a‖ = ρ from mem_sphere_zero_iff_norm.1 ha,
        Real.norm_of_nonneg (div_nonneg hr0.le hρ.1.le), div_mul_cancel₀ _ hρ.1.ne']
    · rintro _ ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩
      refine ⟨((ρ / r) • a, t), ⟨mem_sphere_zero_iff_norm.2 ?_, ht⟩, ?_⟩
      · rw [norm_smul, show ‖a‖ = r from mem_sphere_zero_iff_norm.1 ha,
          Real.norm_of_nonneg (div_nonneg hρ.1.le hr0.le), div_mul_cancel₀ _ hr0.ne']
        rfl
      · show f (p + (r / ρ) • (ρ / r) • a, (t : ℂ)) = f (p + a, (t : ℂ))
        rw [smul_smul, show r / ρ * (ρ / r) = 1 by field_simp [hρ.1.ne', hr0.ne'], one_smul]
  · -- the annulus on the torus
    have hA : ∀ z ∈ annulus 0 ρ R, (g₁.trans g₂) (T.torus pq (z, 0)) =
        T.torus pq (W₂ (z, 0)) := fun z hz => by
      obtain ⟨hz1, hz2⟩ : ρ ≤ ‖z‖ ∧ ‖z‖ ≤ R := by simpa [annulus] using hz
      rw [hfix₁ _ ?_, hg₂ _ ⟨mem_ball_zero_iff.2 (by linarith), trivial⟩]
      rintro ⟨w, hw, he⟩
      exact (hK₁ hw).2.2 ⟨z, mem_puncturedPlane (hρ.2.le.trans hr4.le) hz1 (by linarith),
        he.symm⟩
    have h0 : α₂ 0 = ρ := by
      have : ψ 0 = 1 := by
        show segmentCutoff _ _ _ _ _ ((0 : ℝ) : ℂ) = 1
        rw [segmentCutoff_ofReal hε]
        refine unitClamp_of_one_le (le_min ?_ ?_)
        · rw [le_div_iff₀ hδ2]; linarith
        · rw [sub_zero, div_self hε.ne']
      simp [hα₂, this]
    have himg := hW₂a 0
    simp only [h0] at himg
    rw [image_image, image_congr hA]
    calc (fun z => T.torus pq (W₂ (z, 0))) '' annulus 0 ρ R
        = T.torus pq '' (W₂ '' ({x | ρ ≤ ‖x - 0‖ ∧ ‖x - 0‖ ≤ R} ×ˢ {(0 : ℂ)})) := by
          rw [prod_singleton, image_image, image_image]; rfl
      _ = _ := by rw [himg, prod_singleton, image_image]; rfl
  · -- the rest of the torus
    rw [hfix₁ _ ?_]
    · by_cases hy : T.torus pq (z, 0) ∈ T.torus pq '' K₂
      · obtain ⟨w, hw, he⟩ := hy
        rw [← he, hg₂ _ (hK₂O hw), hW₂ w (Or.inl ?_)]
        obtain ⟨-, hl⟩ := (hT.eq_iff _ _).1 he
        have hw1 : ‖w.1‖ < 1 / 4 := mem_ball_zero_iff.1 (hK₂O hw).1
        have : z = w.1 := by
          by_contra hne
          obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
          simp only [sub_re, sub_im] at hm hn
          have hz0 : ∀ (j : ℤ) (x y : ℝ), x - y = j → |x| ≤ 1 / 2 → |y| ≤ 1 / 4 → j = 0 :=
            fun j x y hj hx hy => Int.abs_lt_one_iff.1 (by
              have h1 : |(j : ℝ)| < 1 := by rw [← hj]; linarith [abs_sub x y]
              rw [← Int.cast_abs] at h1
              exact_mod_cast h1)
          have hm0 := hz0 m _ _ hm hz1 ((abs_re_le_norm w.1).trans hw1.le)
          have hn0 := hz0 n _ _ hn hz2 ((abs_im_le_norm w.1).trans hw1.le)
          exact hne (Complex.ext (by simp [hm0] at hm; linarith) (by simp [hn0] at hn; linarith))
        rwa [sub_zero, ← this]
      · exact hg₂K _ hy
    · rintro ⟨w, hw, he⟩
      refine (hK₁ hw).2.2 ⟨z, fun l hl => ?_, he.symm⟩
      rcases eq_or_ne l 0 with rfl | hne
      · rw [sub_zero]; exact (hρ.2.trans hrR).le.trans hzR
      · obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
        have hbig : ∀ (j : ℤ) (x : ℝ), j ≠ 0 → |x| ≤ 1 / 2 → ρ ≤ |x - j| := fun j x hj hx => by
          have h1 : (1 : ℝ) ≤ |(j : ℝ)| := by
            rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hj
          linarith [abs_sub_abs_le_abs_sub (j : ℝ) x, abs_sub_comm x (j : ℝ), hρ.2]
        rcases eq_or_ne m 0 with hm0 | hm0
        · have hn0 : n ≠ 0 := fun hn0 =>
            hne (Complex.ext (by simp [hm, hm0]) (by simp [hn, hn0]))
          refine le_trans ?_ (abs_im_le_norm _)
          rw [sub_im, hn]; exact hbig n _ hn0 hz2
        · refine le_trans ?_ (abs_re_le_norm _)
          rw [sub_re, hm]; exact hbig m _ hm0 hz1

end DiscEmbedding.StageEmbedding
