/-
The part of a filled surface outside a small disc at the puncture, mapped onto a surface with
boundary.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Curves

/-!
# The piece of a diagram in the glued manifold

A bordered diagram sits in its manifold as the punctured surface whose end runs out to a circle of
the boundary along the angles of a turn.  Pushed outwards in the chart at the puncture, so that the
circle of radius `1/4` goes to that circle, it becomes an embedding of the surface without the
open disc of radius `1/4`; in between, the angles may be moved through any family of turns which
ends in the given one.

## Main results

* `BorderedFloer.Gluing.exists_embedding_of_fibres`: a map with the fibres of a quotient of a
  compact space is an embedding of the quotient.
* `BorderedFloer.Gluing.exists_pieceEmbedding`: the embedding of the piece.
-/

open scoped Real Topology
open Set Metric Function

noncomputable section

namespace BorderedFloer.Gluing

/-- A map of a compact space with the fibres of a surjection onto a Hausdorff space gives an
embedding of the latter. -/
theorem exists_embedding_of_fibres {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] [CompactSpace X] [T2Space A] [T2Space B] [Nonempty B] {q : X → A}
    {F : X → B} (hq : Continuous q) (hs : Surjective q) (hF : Continuous F)
    (h : ∀ a b, q a = q b ↔ F a = F b) :
    ∃ f : A → B, Topology.IsEmbedding f ∧ range f = range F ∧ ∀ x, f (q x) = F x := by
  let f : A → B := fun a => F (surjInv hs a)
  have hf : ∀ x, f (q x) = F x := fun x => (h _ _).1 (surjInv_eq hs (q x))
  have hc : Continuous f :=
    (hq.isClosedMap.isQuotientMap hq hs).continuous_iff.2 (hF.congr fun x => (hf x).symm)
  have : CompactSpace A := hs.compactSpace hq
  refine ⟨f, (hc.isClosedEmbedding fun a b hab => ?_).isEmbedding, ?_, hf⟩
  · rw [← surjInv_eq hs a, ← surjInv_eq hs b]
    exact (h _ _).2 hab
  · ext y
    refine ⟨?_, fun ⟨x, hx⟩ => ⟨q x, (hf x).trans hx⟩⟩
    rintro ⟨a, rfl⟩
    exact mem_range_self _

/-- Two turns in the unit interval give the same point of the circle. -/
def SameTurn (t t' : ℝ) : Prop :=
  t = t' ∨ t = 0 ∧ t' = 1 ∨ t = 1 ∧ t' = 0

/-- A strictly decreasing turn through `-2π` meets a point of the circle only once. -/
theorem exp_turn_eq_iff {a : ℝ → ℝ} (ha : StrictAntiOn a (Icc 0 1)) (h0 : a 0 = 0)
    (h1 : a 1 = -(2 * π)) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) :
    Complex.exp ((a t : ℂ) * Complex.I) = Complex.exp ((a t' : ℂ) * Complex.I) ↔
      SameTurn t t' := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have hn' : a t = a t' + n * (2 * π) := by
      have := congrArg Complex.im hn
      simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, zero_add, add_zero, zero_mul, Complex.intCast_re,
        Complex.intCast_im, Complex.mul_re] at this
      norm_num at this
      linarith
    have b1 := (ha.antitoneOn h01 ht ht.1).trans_eq h0
    have b2 := h1.symm.trans_le (ha.antitoneOn ht h11 ht.2)
    have b3 := (ha.antitoneOn h01 ht' ht'.1).trans_eq h0
    have b4 := h1.symm.trans_le (ha.antitoneOn ht' h11 ht'.2)
    rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast show n ≤ -1 by omega
      refine .inr (.inr ⟨ha.injOn ht h11 ?_, ha.injOn ht' h01 ?_⟩)
      · rw [h1]; nlinarith [Real.pi_pos]
      · rw [h0]; nlinarith [Real.pi_pos]
    · subst hn0
      exact .inl (ha.injOn ht ht' (by simpa using hn'))
    · have : (1 : ℝ) ≤ n := by exact_mod_cast show 1 ≤ n by omega
      refine .inr (.inl ⟨ha.injOn ht h01 ?_, ha.injOn ht' h11 ?_⟩)
      · rw [h0]; nlinarith [Real.pi_pos]
      · rw [h1]; nlinarith [Real.pi_pos]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    all_goals
      rw [h0, h1]
      push_cast
      rw [neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I]
      simp

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The point of the chart at the puncture with the radius `r` and the angle `θ`. -/
def chartPolar (r θ : ℝ) : H.Surface :=
  H.endChart.symm ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

theorem norm_polar {r θ : ℝ} (hr : 0 ≤ r) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  simp [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]

/-- Polar points of the chart are equal exactly when their coordinates are. -/
theorem chartPolar_eq_iff {r r' θ θ' : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hr' : r' ∈ Ioo (0 : ℝ) 1) :
    chartPolar H r θ = chartPolar H r' θ' ↔
      r = r' ∧ Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((θ' : ℂ) * Complex.I) := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [chartPolar, chartPolar, h1, h2]⟩
  have hn := norm_polar (θ := θ) hr.1.le
  have hn' := norm_polar (θ := θ') hr'.1.le
  have h2 := H.endChart.symm.injOn (mem_endChart_target H (hn.trans_lt hr.2))
    (mem_endChart_target H (hn'.trans_lt hr'.2)) h
  have hrr : r = r' := by rw [← hn, ← hn', h2]
  subst hrr
  exact ⟨rfl, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.1.ne') h2⟩

/-- A polar point lies in an open disc about the puncture exactly when its radius is smaller. -/
theorem chartPolar_mem_ball_iff {r ρ θ : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (hρ : ρ ≤ 1) :
    chartPolar H r θ ∈ H.endChart.symm '' ball 0 ρ ↔ r < ρ := by
  have hn := norm_polar (θ := θ) hr.1
  refine ⟨fun ⟨w, hw, he⟩ => ?_, fun h => ⟨_, mem_ball_zero_iff.2 (hn.trans_lt h), rfl⟩⟩
  rw [mem_ball_zero_iff] at hw
  rw [H.endChart.symm.injOn (mem_endChart_target H (hw.trans_le hρ))
    (mem_endChart_target H (hn.trans_lt hr.2)) he, hn] at hw
  exact hw

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- A turn hits each polar radius by some parameter. -/
theorem exists_turn_eq {a : ℝ → ℝ} (hc : ContinuousOn a (Icc 0 1)) (h0 : a 0 = 0)
    (h1 : a 1 = -(2 * π)) {z : ℂ} :
    ∃ t ∈ Icc (0 : ℝ) 1, z = (‖z‖ : ℂ) * Complex.exp ((a t : ℂ) * Complex.I) := by
  obtain ⟨θ, hθ, he⟩ : ∃ θ ∈ Icc (-(2 * π)) 0,
      z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rcases le_or_gt (Complex.arg z) 0 with h | h
    · exact ⟨Complex.arg z, ⟨by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos], h⟩,
        (Complex.norm_mul_exp_arg_mul_I z).symm⟩
    · refine ⟨Complex.arg z - 2 * π,
        ⟨by linarith, by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩, ?_⟩
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one,
        Complex.norm_mul_exp_arg_mul_I]
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc' zero_le_one hc
    (show θ ∈ Icc (a 1) (a 0) by rwa [h0, h1])
  exact ⟨t, ht, he⟩

/-- **The piece of a diagram.**  The punctured surface with the limit circle of its end is the
embedded image of the surface without the open disc of radius `1/4`, by a map that is the given
one outside radius `1/2` and follows a family of turns in between. -/
theorem exists_pieceEmbedding {e : H.Surface → Y} {bd : ℝ → Y} {turn : ℝ → ℝ}
    (he : Topology.IsEmbedding (({H.puncture}ᶜ : Set H.Surface).domRestrict e))
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, bd t = bd t' ↔ SameTurn t t')
    (hne : ∀ x, x ≠ H.puncture → ∀ t ∈ Icc (0 : ℝ) 1, e x ≠ bd t)
    (hturn : AnalyticBorderedDiagram.IsTurn H.angle turn)
    (hend : ContinuousOn (fun v : ℝ × ℝ =>
        if v.2 = 0 then bd v.1 else e (chartPolar H v.2 (turn v.1))) (Icc 0 1 ×ˢ Ico 0 1))
    {Θ : ℝ → ℝ → ℝ}
    (hΘc : ContinuousOn (uncurry Θ) (Icc (1 / 4) (1 / 2) ×ˢ Icc 0 1))
    (hΘa : ∀ r ∈ Icc (1 / 4 : ℝ) (1 / 2), StrictAntiOn (Θ r) (Icc 0 1))
    (hΘ0 : ∀ r, Θ r 0 = 0) (hΘ1 : ∀ r, Θ r 1 = -(2 * π))
    (hΘh : ∀ t ∈ Icc (0 : ℝ) 1, Θ (1 / 2) t = turn t) :
    ∃ f : H.Surface → Y,
      Topology.IsEmbedding ((H.endChart.symm '' ball 0 (1 / 4))ᶜ.domRestrict f) ∧
      f '' (H.endChart.symm '' ball 0 (1 / 4))ᶜ =
        e '' {H.puncture}ᶜ ∪ bd '' Icc (0 : ℝ) 1 ∧
      (∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), f x = e x) ∧
      ∀ r ∈ Icc (1 / 4 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) 1,
        f (chartPolar H r (Θ r t)) =
          if r = 1 / 4 then bd t else e (chartPolar H (2 * (r - 1 / 4)) (turn t)) := by
  classical
  obtain ⟨htc, hta, ht0, ht1, -⟩ := hturn
  have hpun : ∀ {ρ : ℝ}, 0 < ρ → ∀ x ∉ H.endChart.symm '' ball 0 ρ, x ≠ H.puncture :=
    fun hρ x hx h => hx (h ▸ puncture_mem H hρ)
  have hcp : ∀ {r θ : ℝ}, r ∈ Ioo (0 : ℝ) 1 → chartPolar H r θ ≠ H.puncture := fun {r θ} hr h => by
    have := (chartPolar_mem_ball_iff H (θ := θ) (ρ := r) ⟨hr.1.le, hr.2⟩ hr.2.le).1
      (h ▸ puncture_mem H hr.1)
    exact lt_irrefl _ this
  have hball : ∀ ρ : ℝ, ρ ≤ 1 → IsOpen (H.endChart.symm '' ball 0 ρ) := fun ρ hρ =>
    H.endChart.symm.isOpen_image_of_subset_source isOpen_ball
      (fun z hz => mem_endChart_target H ((mem_ball_zero_iff.1 hz).trans_le hρ))
  -- the two parts of the piece
  set A : Set H.Surface := (H.endChart.symm '' ball 0 (1 / 2))ᶜ with hA
  set K : Set H.Surface := (H.endChart.symm '' ball 0 (1 / 4))ᶜ with hK
  set R : Set (ℝ × ℝ) := Icc (1 / 4 : ℝ) (1 / 2) ×ˢ Icc 0 1 with hR
  have hAK : A ⊆ K := fun x hx h => hx (image_mono (ball_subset_ball (by norm_num)) h)
  have : CompactSpace A :=
    isCompact_iff_compactSpace.1 (hball _ (by norm_num)).isClosed_compl.isCompact
  have : CompactSpace R := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hRK : ∀ p : R, chartPolar H p.1.1 (Θ p.1.1 p.1.2) ∈ K := fun p h => by
    obtain ⟨⟨r, t⟩, ⟨hr1, hr2⟩, ht⟩ := p
    exact absurd ((chartPolar_mem_ball_iff H
      ⟨le_trans (by norm_num) hr1, hr2.trans_lt (by norm_num)⟩ (by norm_num)).1 h) (not_lt.2 hr1)
  let P : A ⊕ R → K := Sum.elim (inclusion hAK) fun p => ⟨_, hRK p⟩
  let F : A ⊕ R → Y := Sum.elim (fun x => e x) fun p =>
    if p.1.1 = 1 / 4 then bd p.1.2 else e (chartPolar H (2 * (p.1.1 - 1 / 4)) (turn p.1.2))
  have hPc : Continuous P := by
    refine continuous_sum_dom.2 ⟨continuous_inclusion hAK, Continuous.subtype_mk ?_ _⟩
    show Continuous fun p : R => chartPolar H p.1.1 (Θ p.1.1 p.1.2)
    refine H.endChart.continuousOn_symm.comp_continuous ?_ fun p => ?_
    · have h3 : Continuous fun p : R => Θ p.1.1 p.1.2 := hΘc.domRestrict
      exact (Complex.continuous_ofReal.comp (by fun_prop)).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp h3).mul continuous_const))
    · exact mem_endChart_target H ((norm_polar (le_trans (by norm_num) p.2.1.1)).trans_lt
        (p.2.1.2.trans_lt (by norm_num)))
  have hFc : Continuous F := by
    refine continuous_sum_dom.2 ⟨?_, ?_⟩
    · exact he.continuous.comp (Continuous.subtype_mk continuous_subtype_val
        (p := fun x => x ∈ ({H.puncture}ᶜ : Set H.Surface))
        fun x : A => hpun (by norm_num) x.1 x.2)
    · have h2 : Continuous fun p : R => ((p.1.2, 2 * (p.1.1 - 1 / 4)) : ℝ × ℝ) := by fun_prop
      refine (hend.comp_continuous h2 fun p => ⟨p.2.2, ?_, ?_⟩).congr fun p => ?_
      · linarith [p.2.1.1]
      · linarith [p.2.1.2]
      · show (if 2 * (p.1.1 - 1 / 4) = 0 then _ else _) =
          if p.1.1 = 1 / 4 then _ else _
        refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl <;> linarith
  -- an end of the piece at the radius `r` is seen at the radius `2 (r - 1/4)`
  have hs : ∀ {r : ℝ}, r ∈ Icc (1 / 4 : ℝ) (1 / 2) → r ≠ 1 / 4 →
      2 * (r - 1 / 4) ∈ Ioo (0 : ℝ) 1 := fun {r} hr hne =>
    ⟨by have := hr.1.lt_of_ne' hne; linarith, by linarith [hr.2]⟩
  have einj : ∀ {x y}, x ≠ H.puncture → y ≠ H.puncture → e x = e y → x = y :=
    fun {x y} hx hy h => congrArg Subtype.val
      (he.injective (show ({H.puncture}ᶜ : Set H.Surface).domRestrict e ⟨x, hx⟩ =
        ({H.puncture}ᶜ : Set H.Surface).domRestrict e ⟨y, hy⟩ from h))
  have hLR : ∀ (x : A) (p : R), P (.inl x) = P (.inr p) ↔ F (.inl x) = F (.inr p) := by
    rintro ⟨x, hx⟩ ⟨⟨r, t⟩, hr, ht⟩
    show (⟨x, _⟩ : K) = ⟨_, _⟩ ↔ e x = (if r = 1 / 4 then bd t else _)
    rw [Subtype.mk.injEq]
    have hxp := hpun (show (0 : ℝ) < 1 / 2 by norm_num) x hx
    constructor
    · intro h
      have hr2 : r = 1 / 2 := by
        refine hr.2.antisymm (not_lt.1 fun hlt => hx ?_)
        rw [h]
        exact (chartPolar_mem_ball_iff H ⟨le_trans (by norm_num) hr.1, by linarith⟩
          (by norm_num)).2 hlt
      subst hr2
      rw [if_neg (by norm_num), h, hΘh t ht]
      norm_num
    · intro h
      split_ifs at h with hq
      · exact absurd h (hne x hxp t ht)
      · have h' := einj hxp (hcp (hs hr hq)) h
        have hr2 : r = 1 / 2 := by
          refine hr.2.antisymm (not_lt.1 fun hlt => hx ?_)
          rw [h']
          exact (chartPolar_mem_ball_iff H ⟨(hs hr hq).1.le, (hs hr hq).2⟩ (by norm_num)).2
            (by linarith)
        subst hr2
        rw [h', hΘh t ht]
        norm_num
  have hfib : ∀ a b, P a = P b ↔ F a = F b := by
    rintro (x | p) (y | q)
    · exact ⟨fun h => congrArg e (congrArg Subtype.val h :), fun h => Subtype.ext
        (einj (hpun (by norm_num) x.1 x.2) (hpun (by norm_num) y.1 y.2) h)⟩
    · exact hLR x q
    · rw [eq_comm, hLR y p, eq_comm]
    · obtain ⟨⟨r, t⟩, hr, ht⟩ := p
      obtain ⟨⟨r', t'⟩, hr', ht'⟩ := q
      show (⟨_, _⟩ : K) = ⟨_, _⟩ ↔
        (if r = 1 / 4 then bd t else _) = (if r' = 1 / 4 then bd t' else _)
      rw [Subtype.mk.injEq, chartPolar_eq_iff H
        ⟨by linarith [hr.1], by linarith [hr.2]⟩ ⟨by linarith [hr'.1], by linarith [hr'.2]⟩]
      by_cases h : r = 1 / 4 <;> by_cases h' : r' = 1 / 4
      · rw [if_pos h, if_pos h']
        subst h h'
        simp only [true_and]
        rw [exp_turn_eq_iff (hΘa _ ⟨le_rfl, by norm_num⟩) (hΘ0 _) (hΘ1 _) ht ht', hbd t ht t' ht']
      · rw [if_pos h, if_neg h']
        refine ⟨fun hh => absurd (hh.1.symm.trans h) h', fun hh => ?_⟩
        exact absurd hh.symm (hne _ (hcp (hs hr' h')) t ht)
      · rw [if_neg h, if_pos h']
        refine ⟨fun hh => absurd (hh.1.trans h') h, fun hh => ?_⟩
        exact absurd hh (hne _ (hcp (hs hr h)) t' ht')
      · rw [if_neg h, if_neg h']
        constructor
        · rintro ⟨rfl, hh⟩
          rw [exp_turn_eq_iff (hΘa _ hr) (hΘ0 _) (hΘ1 _) ht ht'] at hh
          rw [(chartPolar_eq_iff H (hs hr h) (hs hr h)).2
            ⟨rfl, (exp_turn_eq_iff hta ht0 ht1 ht ht').2 hh⟩]
        · intro hh
          obtain ⟨h1, h2⟩ := (chartPolar_eq_iff H (hs hr h) (hs hr' h')).1
            (einj (hcp (hs hr h)) (hcp (hs hr' h')) hh)
          obtain rfl : r = r' := by linarith
          rw [exp_turn_eq_iff hta ht0 ht1 ht ht'] at h2
          exact ⟨rfl, (exp_turn_eq_iff (hΘa _ hr) (hΘ0 _) (hΘ1 _) ht ht').2 h2⟩
  have hPs : Surjective P := by
    rintro ⟨x, hx⟩
    by_cases hxA : x ∈ A
    · exact ⟨.inl ⟨x, hxA⟩, rfl⟩
    rw [hA, mem_compl_iff, not_not] at hxA
    obtain ⟨z, hz, rfl⟩ := hxA
    rw [mem_ball_zero_iff] at hz
    have hz1 : 1 / 4 ≤ ‖z‖ := not_lt.1 fun h => hx ⟨z, mem_ball_zero_iff.2 h, rfl⟩
    have hrm : ‖z‖ ∈ Icc (1 / 4 : ℝ) (1 / 2) := ⟨hz1, hz.le⟩
    have hc : ContinuousOn (Θ ‖z‖) (Icc 0 1) :=
      hΘc.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hrm, ht⟩
    obtain ⟨t, ht, hzt⟩ := exists_turn_eq (a := Θ ‖z‖) (z := z) hc (hΘ0 _) (hΘ1 _)
    exact ⟨.inr ⟨(‖z‖, t), hrm, ht⟩, Subtype.ext (congrArg H.endChart.symm hzt.symm)⟩
  have : Nonempty Y := ⟨bd 0⟩
  obtain ⟨g, hg, hgr, hgP⟩ := exists_embedding_of_fibres hPc hPs hFc hfib
  refine ⟨fun x => if hx : x ∈ K then g ⟨x, hx⟩ else bd 0, ?_, ?_, ?_, ?_⟩
  · convert hg using 1
    exact funext fun x => dif_pos x.2
  · have : (fun x => if hx : x ∈ K then g ⟨x, hx⟩ else bd 0) '' K = range g := by
      ext y
      refine ⟨fun ⟨x, hx, hxy⟩ => ⟨⟨x, hx⟩, by
        simp only at hxy; rw [← hxy, dif_pos hx]⟩, ?_⟩
      rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨x, hx, dif_pos hx⟩
    rw [this, hgr]
    ext y
    constructor
    · rintro ⟨x | ⟨⟨r, t⟩, hr, ht⟩, rfl⟩
      · exact .inl ⟨x, hpun (by norm_num) x.1 x.2, rfl⟩
      · show (if r = 1 / 4 then bd t else _) ∈ _
        split_ifs with h
        · exact .inr ⟨t, ht, rfl⟩
        · exact .inl ⟨_, hcp (hs hr h), rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨t, ht, rfl⟩)
      · by_cases hxA : x ∈ A
        · exact ⟨.inl ⟨x, hxA⟩, rfl⟩
        rw [hA, mem_compl_iff, not_not] at hxA
        obtain ⟨z, hz, rfl⟩ := hxA
        rw [mem_ball_zero_iff] at hz
        obtain ⟨t, ht, hzt⟩ := exists_turn_eq (z := z) htc ht0 ht1
        have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => hx <| by
          rw [mem_singleton_iff, h, ← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]
        refine ⟨.inr ⟨(1 / 4 + ‖z‖ / 2, t), ⟨by linarith, by linarith⟩, ht⟩, ?_⟩
        show (if 1 / 4 + ‖z‖ / 2 = 1 / 4 then bd t else _) = _
        rw [if_neg fun h => hz0.ne' (by linarith),
          show 2 * (1 / 4 + ‖z‖ / 2 - 1 / 4) = ‖z‖ by ring]
        exact congrArg e (congrArg H.endChart.symm hzt.symm)
      · exact ⟨.inr ⟨(1 / 4, t), ⟨le_rfl, by norm_num⟩, ht⟩, if_pos rfl⟩
  · intro x hx
    simp only
    rw [dif_pos (hAK hx)]
    exact hgP (.inl ⟨x, hx⟩)
  · intro r hr t ht
    show (if hx : chartPolar H r (Θ r t) ∈ K then g ⟨_, hx⟩ else bd 0) = _
    rw [dif_pos (hRK ⟨(r, t), hr, ht⟩)]
    exact hgP (.inr ⟨(r, t), hr, ht⟩)

end BorderedFloer.Gluing
