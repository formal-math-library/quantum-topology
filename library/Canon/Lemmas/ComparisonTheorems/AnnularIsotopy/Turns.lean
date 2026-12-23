/-
The points of a plane curve on the horizontal lines near a turning point.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Rows
import Canon.Lemmas.Tangle.Reparam

/-!
# The rows of a plane curve near a turning point

Near a non-degenerate extremum of the height a plane curve is a parabola in a suitable coordinate
on the horizontal axis. So on the horizontal lines near that point it has two points or none, and
the numbers of points of the curve on the left of a moving point change accordingly.
-/

open Set Filter TangleB
open scoped Topology

namespace ComparisonTheorems.AnnularIsotopy

variable {X : Set ℂ} {q : ℂ} {s : ℝ} {a : ℝ → ℝ}

/-- Near its point `q` the curve `X` is a parabola with vertical axis in the coordinate `a` on the
horizontal axis, opening upwards for positive `s` and downwards for negative `s`. -/
def IsParabolaAt (X : Set ℂ) (q : ℂ) (s : ℝ) (a : ℝ → ℝ) : Prop :=
  IsIncrDiffeo a ∧ a q.re = 0 ∧ ∀ᶠ z in 𝓝 q, z ∈ X ↔ z.im = q.im + s * a z.re ^ 2

/-- The number of points of the parabola `a = x ^ 2` at the height `u`. -/
noncomputable def turnCount (u : ℝ) : ℕ :=
  if u < 0 then 0 else if u = 0 then 1 else 2

/-- The coordinate vanishes only at the turning point. -/
theorem IsParabolaAt.eq_zero_iff (h : IsParabolaAt X q s a) {x : ℝ} : a x = 0 ↔ x = q.re :=
  ⟨fun hx => h.1.strictMono.injective (hx.trans h.2.1.symm), fun hx => hx ▸ h.2.1⟩

/-- The turning point is isolated in its row. -/
theorem IsParabolaAt.eventually_eq (h : IsParabolaAt X q s a) (hs : s ≠ 0) :
    ∀ᶠ x in 𝓝 q.re, x ∈ row X q.im → x = q.re := by
  have h1 := (Continuous.prodMk_right q.im).continuousAt.eventually
    (eventually_mk_swap (x := q.re) (y := q.im) h.2.2)
  filter_upwards [h1] with x h1 hx
  have h2 : s * a x ^ 2 = 0 := by
    have := h1.1 hx
    linarith
  exact h.eq_zero_iff.1 (by simpa [hs] using h2)

/-- On the horizontal lines near a turning point `q` the curve coincides with the parabola, over an
interval without other points of the row of `q`. -/
theorem IsParabolaAt.eventually_mem_row_iff (h : IsParabolaAt X q s a) (hX : IsClosed X)
    (hs : s ≠ 0) {b c : ℝ} (hbc : ∀ x ∈ Icc b c, x ∈ row X q.im → x = q.re) :
    ∀ᶠ y in 𝓝 q.im, ∀ x ∈ Icc b c, x ∈ row X y ↔ a x ^ 2 = (y - q.im) / s := by
  have hiff : ∀ x y : ℝ, y = q.im + s * a x ^ 2 ↔ a x ^ 2 = (y - q.im) / s := fun x y => by
    rw [eq_div_iff hs]
    constructor <;> intro h <;> linarith
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
  by_cases hxq : x = q.re
  · subst hxq
    filter_upwards [eventually_mk_swap (x := q.re) (y := q.im) h.2.2] with p hp
    exact hp.trans (hiff _ _)
  · have h1 : ∀ᶠ z in 𝓝 (⟨x, q.im⟩ : ℂ), z ∉ X :=
      hX.isOpen_compl.mem_nhds fun hxr => hxq (hbc x hx hxr)
    have h2 : ContinuousAt (fun p : ℝ × ℝ => a p.2 ^ 2 - (p.1 - q.im) / s) (q.im, x) := by
      have := h.1.contDiff.continuous
      fun_prop
    have h3 : a x ^ 2 - (q.im - q.im) / s ≠ 0 := by
      have : a x ≠ 0 := fun h' => hxq (h.eq_zero_iff.1 h')
      simpa using this
    filter_upwards [eventually_mk_swap h1, h2.eventually_ne h3] with p h1 h3
    exact iff_of_false h1 (sub_ne_zero.1 h3)

/-- On the horizontal lines near a turning point the parabola has two points, one point or none. -/
theorem IsParabolaAt.eventually_ncard (h : IsParabolaAt X q s a) (hX : IsClosed X)
    (hs : s ≠ 0) {b c : ℝ} (hb : b < q.re) (hc : q.re < c)
    (hbc : ∀ x ∈ Icc b c, x ∈ row X q.im → x = q.re) :
    ∀ᶠ y in 𝓝 q.im, (row X y ∩ Icc b c).Finite ∧
      (row X y ∩ Icc b c).ncard = turnCount ((y - q.im) / s) := by
  have hinv : IsIncrDiffeo (Function.invFun a) := h.1.invFun
  have hinv0 : Function.invFun a 0 = q.re := by rw [← h.2.1, h.1.invFun_apply]
  have hcont : Continuous (Function.invFun a) := hinv.contDiff.continuous
  have hr : ∀ σ : ℝ, ∀ᶠ y in 𝓝 q.im, Function.invFun a (σ * √((y - q.im) / s)) ∈ Ioo b c := by
    intro σ
    have h1 : ContinuousAt (fun y => Function.invFun a (σ * √((y - q.im) / s))) q.im := by fun_prop
    refine h1.eventually_mem (isOpen_Ioo.mem_nhds ?_)
    simpa [hinv0] using ⟨hb, hc⟩
  filter_upwards [h.eventually_mem_row_iff hX hs hbc, hr 1, hr (-1)] with y key h1 h2
  have hset : row X y ∩ Icc b c = {x ∈ Icc b c | a x ^ 2 = (y - q.im) / s} := by
    ext x
    exact ⟨fun hx => ⟨hx.2, (key x hx.2).1 hx.1⟩, fun hx => ⟨(key x hx.1).2 hx.2, hx.1⟩⟩
  rw [hset]
  set u := (y - q.im) / s
  rcases lt_trichotomy u 0 with hu | hu | hu
  · have : {x ∈ Icc b c | a x ^ 2 = u} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => absurd (hx.2 ▸ sq_nonneg (a x)) (not_le.2 hu)
    rw [this]
    simp [turnCount, hu]
  · have : {x ∈ Icc b c | a x ^ 2 = u} = {q.re} := by
      ext x
      simp only [mem_ofPred_eq, hu, pow_eq_zero_iff two_ne_zero, h.eq_zero_iff, mem_singleton_iff]
      exact ⟨fun hx => hx.2, fun hx => ⟨hx ▸ ⟨hb.le, hc.le⟩, hx⟩⟩
    rw [this]
    simp [turnCount, hu]
  · have hpos : 0 < √u := Real.sqrt_pos.2 hu
    have : {x ∈ Icc b c | a x ^ 2 = u} =
        {Function.invFun a (1 * √u), Function.invFun a (-1 * √u)} := by
      ext x
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨-, hx⟩
        rw [← Real.sq_sqrt hu.le, sq_eq_sq_iff_eq_or_eq_neg] at hx
        rcases hx with hx | hx
        · exact Or.inl (by rw [one_mul, ← hx, h.1.invFun_apply])
        · exact Or.inr (by rw [neg_one_mul, ← hx, h.1.invFun_apply])
      · rintro (rfl | rfl)
        · exact ⟨Ioo_subset_Icc_self h1, by rw [h.1.apply_invFun, one_mul, Real.sq_sqrt hu.le]⟩
        · exact ⟨Ioo_subset_Icc_self h2, by
            rw [h.1.apply_invFun, neg_one_mul, neg_sq, Real.sq_sqrt hu.le]⟩
    rw [this]
    refine ⟨toFinite _, ?_⟩
    rw [ncard_pair, turnCount, if_neg (not_lt.2 hu.le), if_neg hu.ne']
    intro h3
    have := hinv.strictMono.injective h3
    linarith

/-- A turning point can be separated from the other points of its row. -/
theorem IsParabolaAt.exists_Icc (h : IsParabolaAt X q s a) (hs : s ≠ 0) {m : ℝ} (hm : q.re < m) :
    ∃ b c, b < q.re ∧ q.re < c ∧ c < m ∧ ∀ x ∈ Icc b c, x ∈ row X q.im → x = q.re := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h.eventually_eq hs)
  have h1 : 0 < min (ε / 2) ((m - q.re) / 2) := lt_min (by linarith) (by linarith)
  have h2 := min_le_left (ε / 2) ((m - q.re) / 2)
  have h3 := min_le_right (ε / 2) ((m - q.re) / 2)
  set δ := min (ε / 2) ((m - q.re) / 2)
  refine ⟨q.re - δ, q.re + δ, by linarith, by linarith, by linarith, fun x hx => hball ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.1, hx.2]

/-- **Counting across a turning point.** If `q` is the only turning point on its height on the left
of the moving point `m`, which no point of the curve passes, then the number of points of the curve
on the left of `m` changes near that height as the number of points of the parabola at `q`. -/
theorem IsParabolaAt.eventually_ncard_row_Iio (h : IsParabolaAt X q s a) (hX : IsClosed X)
    (hs : s ≠ 0) {l : ℝ} (hl : ∀ z ∈ X, l < z.re) {m : ℝ → ℝ} (hm : ContinuousAt m q.im)
    (hqm : q.re < m q.im)
    (hg : ∀ x ∈ row X q.im, x < m q.im → x ≠ q.re → ∃ g, IsUprightAt X ⟨x, q.im⟩ g)
    (hleft : ∀ᶠ p : ℝ × ℝ in 𝓝 (q.im, m q.im), p.2 < m p.1 → p.2 ∉ row X p.1) :
    ∀ᶠ y in 𝓝 q.im, (row X y ∩ Iio (m y)).Finite ∧
      (row X y ∩ Iio (m y)).ncard + 1 =
        (row X q.im ∩ Iio (m q.im)).ncard + turnCount ((y - q.im) / s) := by
  obtain ⟨b, c, hb, hc, hcm, hbc⟩ := h.exists_Icc hs hqm
  have hbr : b ∉ row X q.im := fun hr => hb.ne (hbc b ⟨le_rfl, (hb.trans hc).le⟩ hr)
  have hcr : c ∉ row X q.im := fun hr => hc.ne' (hbc c ⟨(hb.trans hc).le, le_rfl⟩ hr)
  have h1 := ComparisonTheorems.AnnularIsotopy.eventually_ncard_row_Iio hX hl (y₀ := q.im)
    (m := fun _ => b) continuousAt_const
    (fun x hx hxb => hg x hx (hxb.trans (hb.trans hqm)) (hxb.trans hb).ne) (by
      have h2 : ∀ᶠ z in 𝓝 (⟨b, q.im⟩ : ℂ), z ∉ X := hX.isOpen_compl.mem_nhds hbr
      filter_upwards [eventually_mk_swap h2] with p hp _
      exact hp)
  have h2 := eventually_ncard_row_inter hX hm hcr
    (fun x hx hcx hxm => hg x hx hxm (hc.trans hcx).ne') hleft
  have h3 := h.eventually_ncard hX hs hb hc hbc
  have h4 : ∀ᶠ y in 𝓝 q.im, c < m y := hm.eventually_const_lt hcm
  have hsplit : ∀ y, c < m y → (row X y ∩ Iio b).Finite → (row X y ∩ Icc b c).Finite →
      (row X y ∩ Ioo c (m y)).Finite → (row X y ∩ Iio (m y)).Finite ∧
      (row X y ∩ Iio (m y)).ncard = (row X y ∩ Iio b).ncard + (row X y ∩ Icc b c).ncard +
        (row X y ∩ Ioo c (m y)).ncard := by
    intro y hy f1 f2 f3
    have hu : row X y ∩ Iio (m y) =
        (row X y ∩ Iio b) ∪ (row X y ∩ Icc b c) ∪ (row X y ∩ Ioo c (m y)) := by
      ext x
      simp only [mem_inter_iff, mem_union, mem_Iio, mem_Icc, mem_Ioo]
      constructor
      · rintro ⟨hx, hxm⟩
        rcases lt_or_ge x b with h1 | h1
        · exact Or.inl (Or.inl ⟨hx, h1⟩)
        rcases le_or_gt x c with h2 | h2
        · exact Or.inl (Or.inr ⟨hx, h1, h2⟩)
        · exact Or.inr ⟨hx, h2, hxm⟩
      · rintro ((⟨hx, h⟩ | ⟨hx, h⟩) | ⟨hx, h⟩)
        · exact ⟨hx, by linarith⟩
        · exact ⟨hx, by linarith⟩
        · exact ⟨hx, h.2⟩
    rw [hu]
    refine ⟨(f1.union f2).union f3, ?_⟩
    rw [ncard_union_eq ?_ (f1.union f2) f3, ncard_union_eq ?_ f1 f2]
    · exact disjoint_left.2 fun x hx hx' => absurd hx.2 (not_lt.2 hx'.2.1)
    · refine disjoint_left.2 fun x hx hx' => ?_
      rcases hx with hx | hx
      · exact absurd (hx.2.trans (hb.trans hc)) (not_lt.2 hx'.2.1.le)
      · exact absurd hx.2.2 (not_le.2 hx'.2.1)
  filter_upwards [h1, h2, h3, h4] with y h1' h2' h3' h4'
  obtain ⟨f, e⟩ := hsplit y h4' h1'.1 h3'.1 h2'.1
  obtain ⟨f₀, e₀⟩ := hsplit q.im hcm h1.self_of_nhds.1 h3.self_of_nhds.1 h2.self_of_nhds.1
  refine ⟨f, ?_⟩
  have h5 := h3.self_of_nhds.2
  rw [sub_self, zero_div] at h5
  have h6 : turnCount 0 = 1 := by simp [turnCount]
  rw [e, e₀, h1'.2, h2'.2, h3'.2, h5, h6]
  ring

/-- **Counting at a turning point.** If `q` is the first turning point on its height, a point of the
curve near `q` has as many points of the curve on its left as `q`, and one more if it is on the
right branch of the parabola. -/
theorem IsParabolaAt.eventually_ncard_row_Iio_re (h : IsParabolaAt X q s a) (hX : IsClosed X)
    (hs : s ≠ 0) {l : ℝ} (hl : ∀ z ∈ X, l < z.re)
    (hg : ∀ x ∈ row X q.im, x < q.re → ∃ g, IsUprightAt X ⟨x, q.im⟩ g) :
    ∀ᶠ z in 𝓝 q, z ∈ X → (row X z.im ∩ Iio z.re).Finite ∧ (row X z.im ∩ Iio z.re).ncard =
      (row X q.im ∩ Iio q.re).ncard + if q.re < z.re then 1 else 0 := by
  obtain ⟨b, c, hb, hc, -, hbc⟩ := h.exists_Icc hs (lt_add_one q.re)
  have hbr : b ∉ row X q.im := fun hr => hb.ne (hbc b ⟨le_rfl, (hb.trans hc).le⟩ hr)
  have h1 := ComparisonTheorems.AnnularIsotopy.eventually_ncard_row_Iio hX hl (y₀ := q.im)
    (m := fun _ => b) continuousAt_const (fun x hx hxb => hg x hx (hxb.trans hb)) (by
      have h2 : ∀ᶠ z in 𝓝 (⟨b, q.im⟩ : ℂ), z ∉ X := hX.isOpen_compl.mem_nhds hbr
      filter_upwards [eventually_mk_swap h2] with p hp _
      exact hp)
  have hrow : row X q.im ∩ Iio b = row X q.im ∩ Iio q.re := by
    refine Subset.antisymm (fun x hx => ⟨hx.1, lt_trans hx.2 hb⟩) fun x hx => ⟨hx.1, ?_⟩
    by_contra hxb
    exact (ne_of_lt hx.2) (hbc x ⟨not_lt.1 hxb, (lt_trans hx.2 hc).le⟩ hx.1)
  rw [hrow] at h1
  have him : ContinuousAt Complex.im q := Complex.continuous_im.continuousAt
  have hre : ContinuousAt Complex.re q := Complex.continuous_re.continuousAt
  have hcont : ContinuousAt (fun z : ℂ => Function.invFun a (-a z.re)) q := by
    have h2 := h.1.contDiff.continuous
    have h3 := h.1.invFun.contDiff.continuous
    fun_prop
  have hval : Function.invFun a (-a q.re) = q.re := by
    have h2 := h.1.invFun_apply q.re
    rw [h.2.1] at h2 ⊢
    rwa [neg_zero]
  filter_upwards [him.eventually h1, him.eventually (h.eventually_mem_row_iff hX hs hbc),
    hre.eventually_mem (isOpen_Ioo.mem_nhds ⟨hb, hc⟩),
    hcont.eventually_mem (isOpen_Ioo.mem_nhds (by rw [hval]; exact ⟨hb, hc⟩))] with z h1 h2 h3 h4 hz
  have hz' : a z.re ^ 2 = (z.im - q.im) / s := (h2 z.re (Ioo_subset_Icc_self h3)).1 hz
  have hmono := h.1.strictMono
  have hsplit : row X z.im ∩ Iio z.re = (row X z.im ∩ Iio b) ∪
      if q.re < z.re then {Function.invFun a (-a z.re)} else ∅ := by
    ext x
    have hx' : x ∈ Ico b z.re → (x ∈ row X z.im ↔ x = Function.invFun a (-a z.re)) := fun hx => by
      rw [h2 x ⟨hx.1, (hx.2.trans h3.2).le⟩, ← hz', sq_eq_sq_iff_eq_or_eq_neg]
      constructor
      · rintro (h5 | h5)
        · exact absurd h5 (hmono hx.2).ne
        · rw [← h5, h.1.invFun_apply]
      · rintro rfl
        exact Or.inr (h.1.apply_invFun _)
    constructor
    · rintro ⟨hx, hxz⟩
      by_cases hxb : x < b
      · exact Or.inl ⟨hx, hxb⟩
      · have h5 := (hx' ⟨not_lt.1 hxb, hxz⟩).1 hx
        right
        have h6 : q.re < z.re := by
          have h7 : a x < a z.re := hmono hxz
          rw [h5, h.1.apply_invFun] at h7
          rw [← hmono.lt_iff_lt, h.2.1]
          linarith
        rw [if_pos h6]
        exact h5
    · rintro (hx | hx)
      · exact ⟨hx.1, lt_trans hx.2 h3.1⟩
      · split_ifs at hx with h6
        · have h7 : x < z.re := by
            rw [mem_singleton_iff] at hx
            have h8 : 0 < a z.re := by rw [← h.2.1]; exact hmono h6
            rw [← hmono.lt_iff_lt, hx, h.1.apply_invFun]
            linarith
          exact ⟨(hx' ⟨by rw [hx]; exact h4.1.le, h7⟩).2 hx, h7⟩
        · exact absurd hx (notMem_empty x)
  rw [hsplit]
  split_ifs with h6
  · refine ⟨h1.1.union (finite_singleton _), ?_⟩
    rw [ncard_union_eq ?_ h1.1 (finite_singleton _), h1.2, ncard_singleton]
    exact disjoint_singleton_right.2 fun h7 => absurd h7.2 (not_lt.2 h4.1.le)
  · rw [union_empty, add_zero]
    exact h1

end ComparisonTheorems.AnnularIsotopy
