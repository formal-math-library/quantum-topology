/-
Meridian discs of the middle surfaces of gathered circles.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CornerDisc
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.FramedNull.DualSource

/-!
# Meridian discs on the middle surfaces of gathered circles

The filled corners and the circles of the corners meet the discs over the real line of the corner
plan only, left of a bound inside the disc.  What is left of a disc is connected and holds the
middle surfaces near the circles.  So a dual torus of a disc, compressed off the corners and off a
negligible set meeting the discs in circles of corners only, gives meridian discs there.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_real_places`: the corners lie over the real line.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.eventually_meridian_of_scaled`: the meridian discs from
  a dual torus of a disc which the disc of the corner is trimmed from.
-/

open Set Metric Function Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.PlumbedDiscs.CornerPlan

open PairTube

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)} {η : ℝ}

/-- The diffeomorphisms of the plan carry the open disc onto itself. -/
theorem norm_move_lt_iff (i : ι) (y : ℂ) : ‖P.move i y‖ < 1 ↔ ‖y‖ < 1 := by
  refine ⟨fun h => lt_of_not_ge fun hy => ?_, fun hy => lt_of_not_ge fun h => ?_⟩
  · rw [P.fixed i y hy] at h
    linarith
  · rw [P.injective i (P.fixed i _ h)] at h
    linarith

/-- **The corners lie over the real line**, left of a bound inside the disc. -/
theorem exists_real_places (i : ι) : ∃ ρ < (1 : ℝ), ∀ y : ℂ, ‖y‖ < 1 →
    (P.move i y ∈ C.centres i ∨ C.toFun i (P.move i y, 0) ∈ P.fins ∨
      ∃ pq ∈ C.pairs, ∃ x : ℝ, C.toFun i (P.move i y, 0) = P.loop pq ((x : ℂ), 0)) →
      y.im = 0 ∧ y.re ≤ ρ := by
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  have hlt : ∀ pq ∈ C.pairs, (P.start pq).re + P.len + 4 * P.scale < 1 := fun pq h => by
    have hn : ‖((4 * P.scale : ℝ) : ℂ)‖ < 8 * P.scale := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have h1 : ‖P.start pq + P.len + ((4 * P.scale : ℝ) : ℂ)‖ < 1 := by
      rw [← P.norm_move_lt_iff pq.1.1, P.move_snd pq h _ hn]
      exact (norm_add_le _ _).trans_lt (by linarith [(C.norm_pairs pq h).2])
    simpa using (le_abs_self _).trans_lt ((Complex.abs_re_le_norm _).trans_lt h1)
  obtain ⟨ρ, hρ, hρ1⟩ := ((((Filter.eventually_all_finset C.pairs).2 fun pq h =>
      mem_of_superset (Ioo_mem_nhdsLT (hlt pq h)) fun ρ hρ => hρ.1.le) :
        ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∀ pq ∈ C.pairs, (P.start pq).re + P.len + 4 * P.scale ≤ ρ).and
    self_mem_nhdsWithin).exists
  refine ⟨ρ, hρ1, fun y hy hcase => ?_⟩
  have hplace : ∀ pq ∈ C.pairs, ∀ σ : ℂ, σ.im = 0 → σ.re ≤ P.len + 4 * P.scale →
      y = P.start pq + σ → y.im = 0 ∧ y.re ≤ ρ := fun pq h σ hσ hσ' e => by
    rw [e, Complex.add_im, Complex.add_re, P.real pq h, hσ]
    exact ⟨add_zero 0, by linarith [hρ pq h]⟩
  have hend : ∀ pq ∈ C.pairs, pq.1.1 = i → ∀ b : ℂ, b.im = 0 → ‖b‖ ≤ 3 * P.scale →
      (P.move i y = pq.1.2 + b ∨ P.move i y = pq.2.2 + b) → y.im = 0 ∧ y.re ≤ ρ := by
    intro pq h hi b hb hb' hm
    have hre := (abs_le.1 ((Complex.abs_re_le_norm b).trans hb')).2
    subst hi
    rcases hm with hm | hm
    · exact hplace pq h b hb (by linarith)
        (P.injective _ (hm.trans (P.move_fst pq h b (by linarith)).symm))
    · exact hplace pq h (P.len + b) (by simp [hb]) (by simp; linarith)
        (P.injective _ (by rw [hm, ← P.move_snd pq h b (by linarith), add_assoc]))
  have hcentre : P.move i y ∈ C.centres i → y.im = 0 ∧ y.re ≤ ρ := by
    rintro ⟨pq, h, e | e⟩
    · exact hend pq h (by rw [e]) 0 rfl (by simp; linarith) (Or.inl (by rw [e, add_zero]))
    · exact hend pq h (by rw [P.self pq h, e]) 0 rfl (by simp; linarith)
        (Or.inr (by rw [e, add_zero]))
  have hball : ‖P.move i y‖ ≤ 1 := ((P.norm_move_lt_iff i y).2 hy).le
  have hbox : ∀ pq ∈ C.pairs, ∀ a b : ℂ, a.im = 0 → b.im = 0 → ‖a‖ ≤ 3 * P.scale →
      ‖b‖ ≤ 3 * P.scale →
      C.toFun i (P.move i y, 0) = C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) →
      y.im = 0 ∧ y.re ≤ ρ := by
    intro pq h a b ha hb ha' hb' he
    rcases box_eq_disc_cases h (by linarith) (by linarith) hball he.symm with
      ⟨-, hi, hm⟩ | ⟨-, hi, hm⟩
    · exact hend pq h hi.symm a ha ha' (Or.inl hm)
    · exact hend pq h (by rw [P.self pq h, hi]) _ (by cases C.sign pq <;> simp [sheetFlip, hb])
        (by rwa [norm_sheetFlip]) (Or.inr hm)
  rcases hcase with hc | hc | ⟨pq, h, x, hc⟩
  · exact hcentre hc
  · obtain ⟨pq, h, ⟨s, τ⟩, ⟨hs, hτ⟩, he⟩ := mem_iUnion₂.1 hc
    obtain ⟨h1, h2, h3, -⟩ := P.smul_cornerPlace_bounds hs hτ
    exact hbox pq h _ _ h2 h3 (by linarith [norm_fst_le (s • P.cornerPlace τ)])
      (by linarith [norm_snd_le (s • P.cornerPlace τ)]) he.symm
  rcases row_or_box x with ⟨n, hx⟩ | ⟨n, hx⟩
  · rw [P.loop_line_row h (n := n) ⟨by linarith [hx.1], by linarith [hx.2]⟩] at hc
    have hσ := P.stripPos_mem hx
    have hrow : ‖P.move pq.1.1 (P.start pq + (stripPos P.scale P.len (x - n) : ℝ))‖ ≤ 1 :=
      (P.norm_lt pq h _ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).le
    have h0 : ‖(0 : ℂ)‖ < C.radius := by simpa using C.radius_pos
    rcases C.eq_cases (mem_closedBall_zero_iff.2 hball) (mem_closedBall_zero_iff.2 hrow) h0 h0 hc
      with ⟨e1, e2, -⟩ | ⟨pq', h', ⟨e1, -, e3, -⟩ | ⟨e1, -, -, e4⟩⟩
    · subst e1
      exact hplace pq h _ (by simp) (by simp; linarith [hσ.2]) (P.injective _ e2)
    · exact hcentre ⟨pq', h', Or.inl (Prod.ext e1 (by simpa [sheetFlip_zero] using e3.symm))⟩
    · exact hcentre ⟨pq', h', Or.inr (Prod.ext e1 (by simpa [sheetFlip_zero] using e4.symm))⟩
  · rw [P.loop_line_box h (n := n) ⟨hx.1, by linarith [hx.2]⟩] at hc
    refine hbox pq h _ _ (by simp) (by simp) (P.norm_foot_le (by linarith [hx.2])) ?_ hc
    rw [Complex.ofReal_neg, norm_neg]
    exact P.norm_foot_le (by linarith [hx.1])

/-- The middle surface over a half turn lies off the real line of the plan. -/
theorem eventually_middle_place (h : pq ∈ C.pairs) (hη : 0 < η) (hηt : η ≤ P.scale) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y : ℂ, ‖y‖ < 1 ∧ y.im ≠ 0 ∧
      P.gatheredCircle η pq (⟨1 / 2, t⟩, 0) = C.toFun pq.1.1 (P.move pq.1.1 y, 0) := by
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  set x := cornerGather (1 / 2) with hxdef
  have hfl : ⌊x⌋ = 0 := by rw [hxdef, floor_cornerGather]; norm_num
  have hfr : Int.fract x = x := by rw [Int.fract, hfl]; simp
  have hx0 : 0 ≤ x := hfr ▸ Int.fract_nonneg x
  have hx1 : x ≤ 7 / 16 := not_lt.1 fun hlt => by
    have := lt_of_fract_cornerGather (x := 1 / 2) (by rw [← hxdef, hfr]; exact hlt)
    rw [Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩] at this
    norm_num at this
  have hp : ∀ t, P.gatheredCircle η pq (⟨1 / 2, t⟩, 0) = P.loop pq
      ((x : ℂ) + (OpenPartialHomeomorph.univBall (0 : ℝ) η t : ℂ) * Complex.I, 0) := fun t => by
    simp [gatheredCircle, circle, PairTube.bandCircle, gatherPlace, hxdef,
      OpenPartialHomeomorph.univBall_apply_zero]
  have hu : ∀ t, |OpenPartialHomeomorph.univBall (0 : ℝ) η t| < P.scale := fun t =>
    lt_of_lt_of_le (by simpa using univBall_mem_ball (0 : ℝ) hη t) hηt
  have hu0 : ∀ t, t ≠ 0 → OpenPartialHomeomorph.univBall (0 : ℝ) η t ≠ 0 := fun t ht' h0 =>
    ht' (univBall_injective (0 : ℝ) η
      (h0.trans (OpenPartialHomeomorph.univBall_apply_zero _ _).symm))
  rcases le_or_gt x (1 / 4) with hle | hgt
  · -- on the row
    have hσ := P.stripPos_mem ⟨hx0, hle⟩
    have hc : Continuous fun t => ‖P.start pq + ((stripPos P.scale P.len x : ℝ) : ℂ) +
        (OpenPartialHomeomorph.univBall (0 : ℝ) η t : ℂ) * Complex.I‖ :=
      (continuous_const.add ((Complex.continuous_ofReal.comp
        ((OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).continuous)).mul
          continuous_const)).norm
    have h1 : ‖P.start pq + ((stripPos P.scale P.len x : ℝ) : ℂ)‖ < 1 :=
      (P.norm_move_lt_iff pq.1.1 _).1 (P.norm_lt pq h _ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
    filter_upwards [((hc.tendsto' 0 _ rfl).eventually_lt_const
        (by simpa [OpenPartialHomeomorph.univBall_apply_zero] using h1)).filter_mono
          nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht' (ht0 : 0 < t)
    refine ⟨_, ht', by simpa [P.real pq h] using hu0 t ht0.ne', ?_⟩
    rw [hp, P.loop_eq_row h (n := 0) (by simp; constructor <;> linarith) (by simpa using hu t)]
    simp [rowParam, add_assoc]
  · -- in the box, on the second sheet
    filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
    set u := OpenPartialHomeomorph.univBall (0 : ℝ) η t
    set b : ℂ := ((-(P.scale * (1 - (4 * x - 2))) : ℝ) : ℂ) +
      sheetFlip (C.sign pq) ((u : ℂ) * Complex.I) with hb
    have hbn : ‖b‖ < 8 * P.scale := by
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_sheetFlip, Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos ht,
        abs_of_nonneg (show (0 : ℝ) ≤ 1 - (4 * x - 2) by linarith)]
      nlinarith [hu t]
    have hbn' : ‖sheetFlip (C.sign pq) b‖ < 8 * P.scale := by rwa [norm_sheetFlip]
    refine ⟨P.start pq + P.len + sheetFlip (C.sign pq) b, ?_, ?_, ?_⟩
    · rw [← P.norm_move_lt_iff pq.1.1, P.move_snd pq h _ hbn']
      exact (norm_add_le _ _).trans_lt (by linarith [(C.norm_pairs pq h).2])
    · rw [hb]
      cases C.sign pq <;> simpa [sheetFlip, P.real pq h] using hu0 t ht0.ne'
    · rw [hp, P.loop_eq_box h (n := 0) (by simp; constructor <;> linarith) (by simpa using hu t)
        (by simpa using ht), boxParam, cornerModel_of_le _ _ (by simp; linarith),
        P.move_snd pq h _ hbn']
      simp only [mul_zero, map_zero, sheetFlip_zero]
      rw [toFun_box_eq_snd h (by simpa using C.radius_pos) ?_]
      · simp [hb, u, P.self pq h, sheetFlip_zero]
      · refine lt_of_eq_of_lt ?_ (hbn.trans_le htr)
        simp [hb, u]

/-- A disc of radius at least `1` less a slit of the closed unit disc which stops short of `1` is
connected. -/
private theorem isPreconnected_slit {ρ R : ℝ} (hρ : ρ < 1) (hR : 1 ≤ R) :
    IsPreconnected {y : ℂ | ‖y‖ < R ∧ y ∉ closedBall 0 1 ∩ {y | y.im = 0 ∧ y.re ≤ ρ}} := by
  have hB : {y : ℂ | ‖y‖ < R ∧ y ∉ closedBall 0 1 ∩ {y | y.im = 0 ∧ y.re ≤ ρ}} =
      ball 0 R ∩ {y | 0 < y.im} ∪ ball 0 R ∩ {y | ρ < y.re} ∪ ball 0 R ∩ {y | y.im < 0} ∪
        ball 0 R ∩ {y | y.re < -1} := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_union, mem_inter_iff, mem_ball_zero_iff,
      mem_closedBall_zero_iff, not_and_or, not_le]
    constructor
    · rintro ⟨hy, h0 | h0 | h0⟩
      · by_cases him : y.im = 0
        · have hn : ‖y‖ = |y.re| := by
            rw [← Complex.re_add_im y, him]; simp [Complex.norm_real]
          rw [hn, lt_abs] at h0
          rcases h0 with h0 | h0
          exacts [Or.inl (Or.inl (Or.inr ⟨hy, by linarith⟩)), Or.inr ⟨hy, by linarith⟩]
        · rcases lt_or_gt_of_ne him with h | h
          exacts [Or.inl (Or.inr ⟨hy, h⟩), Or.inl (Or.inl (Or.inl ⟨hy, h⟩))]
      · rcases lt_or_gt_of_ne h0 with h | h
        exacts [Or.inl (Or.inr ⟨hy, h⟩), Or.inl (Or.inl (Or.inl ⟨hy, h⟩))]
      · exact Or.inl (Or.inl (Or.inr ⟨hy, h0⟩))
    · rintro (((⟨hy, h0⟩ | ⟨hy, h0⟩) | ⟨hy, h0⟩) | ⟨hy, h0⟩)
      exacts [⟨hy, Or.inr (Or.inl h0.ne')⟩, ⟨hy, Or.inr (Or.inr h0)⟩, ⟨hy, Or.inr (Or.inl h0.ne)⟩,
        ⟨hy, Or.inl (by linarith [neg_le_abs y.re, Complex.abs_re_le_norm y])⟩]
  have hin : ∀ u v : ℝ, |u| + |v| < R → (u : ℂ) + (v : ℂ) * Complex.I ∈ ball (0 : ℂ) R :=
    fun u v h => mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt (by simpa using h))
  set a := (max ρ 0 + 1) / 2
  have ha : ρ < a ∧ 0 ≤ a ∧ a < 1 := by
    have h0 : 0 ≤ max ρ 0 := le_max_right _ _
    have h1 : max ρ 0 < 1 := max_lt hρ one_pos
    exact ⟨by simp only [a]; linarith [le_max_left ρ 0], by positivity, by simp only [a]; linarith⟩
  set d := (1 - a) / 2
  have hd : 0 < d := by simp only [d]; linarith
  have had : |a| + |d| < R := by
    rw [abs_of_nonneg ha.2.1, abs_of_pos hd]; simp only [d]; linarith
  have hc' : ∀ {S : Set ℂ}, Convex ℝ S → IsPreconnected (ball (0 : ℂ) R ∩ S) := fun hS =>
    ((convex_ball 0 R).inter hS).isPreconnected
  rw [hB]
  have h3 : IsPreconnected (ball 0 R ∩ {y : ℂ | 0 < y.im} ∪ ball 0 R ∩ {y | ρ < y.re} ∪
      ball 0 R ∩ {y : ℂ | y.im < 0}) := by
    refine ((hc' (convex_halfSpace_im_gt 0)).union' ?_ (hc' (convex_halfSpace_re_gt ρ))).union' ?_
      (hc' (convex_halfSpace_im_lt 0))
    · exact ⟨(a : ℂ) + (d : ℂ) * Complex.I, ⟨hin a d had, by simpa using hd⟩, hin a d had,
        by simpa using ha.1⟩
    · have hn : |a| + |-d| < R := by rwa [abs_neg]
      exact ⟨(a : ℂ) + ((-d : ℝ) : ℂ) * Complex.I,
        Or.inr ⟨hin a (-d) hn, by simpa using ha.1⟩, hin a (-d) hn, by simpa using hd⟩
  rcases hR.eq_or_lt with rfl | hR'
  · convert h3 using 1
    refine union_eq_left.2 fun y hy => absurd (mem_ball_zero_iff.1 hy.1) ?_
    have : y.re < -1 := hy.2
    linarith [neg_le_abs y.re, Complex.abs_re_le_norm y]
  have hp : |-((1 + R) / 2)| + |(R - 1) / 4| < R := by
    rw [abs_neg, abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  exact h3.union' ⟨((-((1 + R) / 2) : ℝ) : ℂ) + (((R - 1) / 4 : ℝ) : ℂ) * Complex.I,
    Or.inl (Or.inl ⟨hin _ _ hp, by simp; linarith⟩), hin _ _ hp, by simp; linarith⟩
    (hc' (convex_halfSpace_re_lt (-1)))

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [T2Space M] [SecondCountableTopology M]
  [Finite ι]

/-- **Meridian discs from a dual torus of a larger disc.**  When the disc of a corner is the disc
`k` of a family `F` trimmed to radius `c`, and the collar cut off meets no filled corner and no
circle, a dual torus of that disc gives the middle surface of the gathered circle meridian discs
off a closed set `X` holding all these discs, also off a negligible set meeting `X` in circles. -/
theorem eventually_meridian_of_scaled (hdim : finrank ℝ EM = 4) (o : Manifold.Orientation J M)
    (h : pq ∈ C.pairs) (hη : 0 < η) (hηt : η ≤ P.scale)
    (htube : IsTube J circlePeriods (P.circle η pq)) {κ : Type*} [Finite κ]
    (F : PlumbedDiscs J M κ) (k : κ) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hF : ∀ x : ℂ, ‖x‖ ≤ 1 → C.toFun pq.1.1 (x, 0) = F.toFun k (c • x, 0))
    (hFc : ∀ y ∈ F.centres k, ∃ x ∈ C.centres pq.1.1, y = c • x) {X₀ W X Y Y₁ E : Set M}
    (hout : ∀ x : ℂ, c ≤ ‖x‖ → ‖x‖ < 1 →
      F.toFun k (x, 0) ∉ P.fins ∪ ⋃ q ∈ C.pairs, range fun s : ℝ => P.loop q ((s : ℂ), 0))
    (hW : IsOpen W) (hWX₀ : W ⊆ J.interior M \ X₀) (hX : IsClosed X)
    (hXS : C.support ∪ P.fins ⊆ X) (hFX : F.support ⊆ X) (hXY : X ⊆ F.support ∪ P.fins ∪ Y)
    (hY : IsClosed Y) (hXY₁ : X ⊆ C.support ∪ P.fins ∪ Y₁) (hY₁ : IsClosed Y₁)
    (hfins : P.fins ⊆ W) (hdisc : ∀ x : ℂ, ‖x‖ < 1 → F.toFun k (x, 0) ∈ W \ Y)
    (hline : ∀ s : ℝ, P.gatheredCircle η pq ((s : ℂ), 0) ∈ W \ Y₁)
    (DT : DualTori J X₀ F) {N : ℝ}
    (hDTW : ∀ z w, w.re < N → DT.torus k (z, w) ∈ W \ Y)
    (hDTnull : ∀ w, w.re < N → IsNullIn W (DT.torus k) (Complex.I / 2) 1 w ∧
      IsNullIn W (DT.torus k) (1 / 2) Complex.I w)
    (hneg : IsNegligible W X) (hEc : IsCompact E) (hEW : E ⊆ W)
    (hEn : IsNegligible (W \ X) E)
    (hEX : E ∩ X ⊆ ⋃ q ∈ C.pairs, range fun x : ℝ => P.loop q ((x : ℂ), 0))
    (hlineE : ∀ s : ℝ, P.gatheredCircle η pq ((s : ℂ), 0) ∉ E) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      HasMeridianDiscs J (W \ (X ∪ E)) (P.gatheredCircle η pq) ⟨1 / 2, t⟩ := by
  set i := pq.1.1
  set A := P.gatheredCircle η pq
  set g : ℂ → ℂ := fun y => c • P.move i y
  have hfc : IsCompact P.fins := C.pairs.finite_toSet.isCompact_biUnion fun _ h => P.isCompact_fin h
  set W' := W \ (P.fins ∪ (X ∩ Y) ∪ E) with hW'def
  have hW' : IsOpen W' := hW.sdiff ((hfc.isClosed.union (hX.inter hY)).union hEc.isClosed)
  have hWe : W' \ F.support = W \ (X ∪ E) := by
    rw [hW'def, Set.sdiff_sdiff]
    congr 1
    refine subset_antisymm (union_subset (union_subset (union_subset
      (fun y hy => Or.inl (hXS (Or.inr hy))) fun y hy => Or.inl hy.1) subset_union_right)
      fun y hy => Or.inl (hFX hy)) (union_subset (fun y hy => ?_) fun y hy => ?_)
    · rcases hXY hy with (hy' | hy') | hy'
      exacts [Or.inr hy', Or.inl (Or.inl (Or.inl hy')), Or.inl (Or.inl (Or.inr ⟨hy, hy'⟩))]
    · exact Or.inl (Or.inr hy)
  obtain ⟨U, hU, hUx⟩ := F.exists_isSheetChart hW' k
  rw [hWe] at hU
  -- the free part of the disc
  obtain ⟨ρ, hρ, hreal⟩ := P.exists_real_places i
  set S₀ : Set ℂ := closedBall 0 1 ∩ {y | y.im = 0 ∧ y.re ≤ ρ} with hS₀
  set B : Set ℂ := {y | ‖y‖ < c⁻¹ ∧ y ∉ S₀}
  have hcinv : 1 ≤ c⁻¹ := (one_le_inv₀ hc).2 hc1
  have hgy : ∀ y, ‖g y‖ < 1 ↔ ‖P.move i y‖ < c⁻¹ := fun y => by
    show ‖c • P.move i y‖ < 1 ↔ _
    rw [norm_smul, Real.norm_of_nonneg hc.le, ← lt_div_iff₀' hc, one_div]
  have hmv : ∀ y, ‖P.move i y‖ < c⁻¹ ↔ ‖y‖ < c⁻¹ := fun y => by
    rcases lt_or_ge ‖y‖ 1 with h' | h'
    · exact iff_of_true (((P.norm_move_lt_iff i y).2 h').trans_le hcinv) (h'.trans_le hcinv)
    · rw [P.fixed i y h']
  have hgi : Injective g := fun a b he => P.injective i (by simpa [g, hc.ne'] using he)
  have hfree : ∀ y ∈ B, F.IsSimple k (g y) ∧ F.toFun k (g y, 0) ∈ W' := by
    intro y ⟨hy, hne⟩
    have hgy1 : ‖g y‖ < 1 := (hgy y).2 ((hmv y).2 hy)
    refine ⟨F.isSimple_iff.2 ⟨hgy1, fun hm => ?_⟩, (hdisc _ hgy1).1, ?_⟩
    · obtain ⟨x, hx, he⟩ := hFc _ hm
      obtain rfl : P.move i y = x := by simpa [g, hc.ne'] using he
      have hy1 : ‖y‖ < 1 := (P.norm_move_lt_iff i y).1 <| by
        obtain ⟨q, hq, e | e⟩ := hx
        · have := (C.norm_pairs q hq).1
          rw [e] at this
          linarith [C.radius_pos]
        · have := (C.norm_pairs q hq).2
          rw [e] at this
          linarith [C.radius_pos]
      exact hne ⟨mem_closedBall_zero_iff.2 hy1.le, hreal y hy1 (Or.inl hx)⟩
    rintro ((hm | hm) | hm)
    rotate_left
    · exact (hdisc _ hgy1).2 hm.2
    on_goal 1 =>
      obtain ⟨q, hq, x, he⟩ := mem_iUnion₂.1 (hEX ⟨hm, hFX
        (mem_iUnion.2 ⟨k, _, mem_closedBall_zero_iff.2 hgy1.le, rfl⟩)⟩)
    all_goals
      rcases lt_or_ge ‖y‖ 1 with hy1 | hy1
      swap
      · refine hout (g y) ?_ hgy1 ?_
        · show c ≤ ‖c • P.move i y‖
          rw [P.fixed i y hy1, norm_smul, Real.norm_of_nonneg hc.le]
          exact le_mul_of_one_le_right hc.le hy1
        · first
            | exact Or.inl hm
            | exact Or.inr (mem_iUnion₂.2 ⟨q, hq, x, he⟩)
      have hCF := hF _ ((P.norm_move_lt_iff i y).2 hy1).le
      refine hne ⟨mem_closedBall_zero_iff.2 hy1.le, hreal y hy1 (Or.inr ?_)⟩
      first
        | exact Or.inl (hCF.symm ▸ hm)
        | exact Or.inr ⟨q, hq, x, hCF.trans he.symm⟩
  have hg : Continuous g := (P.contDiff i).continuous.const_smul c
  have hBimg : g '' B = ball 0 1 \ g '' S₀ := by
    ext x
    obtain ⟨z, rfl⟩ : ∃ z, x = c • z := ⟨c⁻¹ • x, (smul_inv_smul₀ hc.ne' x).symm⟩
    obtain ⟨y, rfl⟩ := P.surjective i z
    rw [show c • P.move i y = g y from rfl, hgi.mem_set_image, Set.mem_sdiff, hgi.mem_set_image,
      mem_ball_zero_iff, hgy, hmv]
    rfl
  have hBo : IsOpen (g '' B) := by
    rw [hBimg]
    refine isOpen_ball.sdiff (((isCompact_closedBall _ _).inter_right ?_).image hg).isClosed
    exact (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le Complex.continuous_re continuous_const)
  have hBc : IsPreconnected (g '' B) := (isPreconnected_slit hρ hcinv).image _ hg.continuousOn
  -- the dual discs of the torus
  obtain ⟨N₁, hN₁⟩ := DT.thin (P.fins ∪ E)
    (fun y hy => hWX₀ (hy.elim (fun h => hfins h) fun h => hEW h)) (hfc.union hEc)
  set N' := min N (min N₁ 0)
  have hlow : ∀ {w : ℂ}, w.re < N' → w.re < N ∧ w.re < N₁ ∧ w.re ≤ 0 := fun {w} hw =>
    ⟨hw.trans_le (min_le_left _ _),
      hw.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      (hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le⟩
  have hmemS : ∀ z w, w.re < N' → (DT.torus k (z, w) ∈ X ∪ E ↔ z ∈ gaussLattice) := by
    intro z w hw
    obtain ⟨h1, h2, h3⟩ := hlow hw
    refine ⟨fun hm => DT.mem_support k z w h3 ?_, fun hz => Or.inl (hFX ?_)⟩
    · rcases hm with hm | hm
      · rcases hXY hm with (hm | hm) | hm
        exacts [hm, absurd (Or.inl hm) (hN₁ k z w h2), absurd hm (hDTW z w h1).2]
      · exact absurd (Or.inr hm) (hN₁ k z w h2)
    · rw [((DT.isTube k).eq_iff (z, w) (0, w)).2 ⟨rfl, by simpa using gaussLattice.neg_mem hz⟩]
      exact mem_iUnion.2 ⟨k, DT.mem_disc k w h3⟩
  have hnot : ∀ s : ℝ, Complex.I / 2 + s * 1 ∉ gaussLattice ∧
      1 / 2 + s * Complex.I ∉ gaussLattice := fun s => by
    have hhalf : ¬∃ n : ℤ, (1 / 2 : ℝ) = n := by
      rintro ⟨n, hn⟩
      have : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_inj.1 this
      omega
    constructor <;> rw [mem_gaussLattice] <;> rintro ⟨⟨m, hm⟩, n, hn⟩
    · exact hhalf ⟨n, by simpa using hn⟩
    · exact hhalf ⟨m, by simpa using hm⟩
  obtain ⟨Ω, hΩ, ⟨x₀, hx₀⟩, hΩd⟩ := DT.exists_open_hasDualDiscs hdim o k hW hWX₀
    (hX.union hEc.isClosed) (N := N') (fun z w hw => (hDTW z w (hlow hw).1).1) hmemS
    (fun w hw => DT.mem_disc k w (hlow hw).2.2) fun w hw => by
      obtain ⟨h1, h2⟩ := hDTnull w (hlow hw).1
      exact ⟨h1.of_isNegligible (hneg.union hEn) fun s hm => (hnot s).1 ((hmemS _ _ hw).1 hm),
        h2.of_isNegligible (hneg.union hEn) fun s hm => (hnot s).2 ((hmemS _ _ hw).1 hm)⟩
  obtain ⟨z₀, hz₀⟩ := P.surjective i (c⁻¹ • x₀)
  obtain rfl : g z₀ = x₀ := by show c • P.move i z₀ = x₀; rw [hz₀, smul_inv_smul₀ hc.ne']
  obtain ⟨y, hyΩ, hyim⟩ : ∃ y, g y ∈ Ω ∧ y.im ≠ 0 := by
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, g (z₀ + (t : ℂ) * Complex.I) ∈ Ω ∧ t ≠ -z₀.im := by
      refine (((hg.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).tendsto' 0 _ (by simp)).eventually_mem
          (hΩ.mem_nhds hx₀)).filter_mono nhdsWithin_le_nhds |>.and ?_
      rcases eq_or_ne z₀.im 0 with h0 | h0
      · exact mem_of_superset self_mem_nhdsWithin fun t (ht : t ≠ 0) => by simpa [h0] using ht
      · exact ((eventually_ne_nhds (neg_ne_zero.2 h0).symm)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht, ht'⟩ := hev.exists
    exact ⟨_, ht, by simpa using fun h => ht' (by linarith)⟩
  obtain ⟨hy1, -, -, hdual⟩ := hΩd _ hyΩ
  have hyB : y ∈ B := ⟨(hmv y).1 ((hgy y).1 hy1), fun hc => hyim hc.2.1⟩
  have hBU : ∀ y ∈ B, (g y, (0 : ℂ)) ∈ U := fun y hy => hUx _ (hfree y hy).1 (hfree y hy).2
  have hmer := (hdual U hU (hBU y hyB)).hasMeridianDiscs hU (hBU y hyB)
  -- the chart of the circle
  obtain ⟨r₁, hr₁, hcone⟩ := P.exists_gatheredCircle_notMem h hη hηt htube
  obtain ⟨r₂, hr₂, hmid⟩ := P.exists_gatheredCircle_mem h hη hηt
  obtain ⟨r₃, hr₃, hnear⟩ := P.exists_gatheredCircle_mem_of_line htube
    (hW.sdiff (hY₁.union hEc.isClosed))
    fun s => ⟨(hline s).1, fun hm => hm.elim (hline s).2 (hlineE s)⟩
  set r := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  have hr' : r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ r₃ := ⟨min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hA : IsTube J circlePeriods A := P.isTube_gatheredCircle htube
  set V : Set (ℂ × ℂ) := (Complex.re ⁻¹' Ioo (3 / 32) (29 / 32) ∩ Complex.im ⁻¹' Ioo (-r) r) ×ˢ
    ball (0 : ℂ) r
  have hV : IsSheetChart J (W \ (X ∪ E)) A V := by
    refine ⟨((isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im)).prod isOpen_ball,
      fun p _ => hA.isLocalDiffeomorphAt p, fun p hp q hq he => ?_, fun p _ => hA.mem_interior p,
      fun p hp => ?_⟩
    · obtain ⟨h2, h1⟩ := (hA.eq_iff p q).1 he
      obtain ⟨n, hn⟩ := mem_circlePeriods.1 h1
      have hre := congrArg Complex.re hn
      simp at hre
      obtain ⟨⟨a1, a2⟩, -⟩ := hp.1
      obtain ⟨⟨b1, b2⟩, -⟩ := hq.1
      have h1 : ((n : ℝ) < 1) ∧ (-1 < (n : ℝ)) := ⟨by linarith, by linarith⟩
      have h1' : n < (1 : ℤ) ∧ (-1 : ℤ) < n := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
      obtain rfl : n = 0 := by omega
      exact Prod.ext (sub_eq_zero.1 (by simpa using hn.symm)).symm h2
    · obtain ⟨z, w⟩ := p
      obtain ⟨⟨⟨hz1, hz2⟩, hz3⟩, hw⟩ := hp
      have hzr : |z.im| ≤ r := (abs_lt.2 hz3).le
      have hwr : ‖w‖ ≤ r := (mem_ball_zero_iff.1 hw).le
      refine ⟨fun hm hw0 => hm.2 (Or.inl (hXS (Or.inl ?_))), fun hw0 => ?_⟩
      · rw [show ((z, w) : ℂ × ℂ) = (z, 0) from Prod.ext rfl hw0]
        refine hmid z (hzr.trans hr'.2.1) ?_
        rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
        exact hz2.le
      obtain ⟨hzW, hzY⟩ := hnear z w (hzr.trans hr'.2.2) (hwr.trans hr'.2.2)
      refine ⟨hzW, fun hm => hm.elim (fun hmX => ?_) fun hE => hzY (Or.inr hE)⟩
      refine (hXY₁ hmX).elim (hcone z w (hzr.trans hr'.1) hw0 (hwr.trans hr'.1) fun n hn => ?_)
        fun hmY => hzY (Or.inl hmY)
      exfalso
      obtain ⟨hn1, hn2⟩ := abs_le.1 hn
      rcases le_or_gt n 0 with h0 | h0
      · have : (n : ℝ) ≤ 0 := by exact_mod_cast h0
        linarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
        linarith
  filter_upwards [P.eventually_middle_place h hη hηt, Ioo_mem_nhdsGT hr]
    with t ⟨y₁, hy₁, hy₁0, he⟩ ⟨ht0, htr⟩
  have hy₁B : y₁ ∈ B := ⟨hy₁.trans_le hcinv, fun hc => hy₁0 hc.2.1⟩
  replace he := he.trans (hF _ ((P.norm_move_lt_iff i y₁).2 hy₁).le)
  exact (hmer.slide hU hBo hBc (fun x ⟨y, hy, e⟩ => e ▸ hBU y hy) (mem_image_of_mem _ hyB)
    (mem_image_of_mem _ hy₁B)).transfer hU hV (hBU y₁ hy₁B)
      ⟨⟨show (1 / 2 : ℝ) ∈ Ioo (3 / 32 : ℝ) (29 / 32) by norm_num,
        show t ∈ Ioo (-r) r from ⟨by linarith, htr⟩⟩, mem_ball_self hr⟩ he

end DiscEmbedding.PlumbedDiscs.CornerPlan
