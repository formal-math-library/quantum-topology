/-
An explicit block: a punctured torus times an interval with two thickened discs.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.Cone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The saddle block

In `ℝ³` the middle surface is made of two strips crossing in the square `[-1, 1]² × 0`: a strip
which bends down around a trapezoid in the `xz`-plane and its mirror image which bends up in the
`yz`-plane. It is a punctured torus and the strips are neighbourhoods of two curves meeting once.
A family of piecewise linear homeomorphisms moves it to all levels in `[-1, 1]`. Together with
the two holes left inside the strips, which are discs times intervals glued along the first curve
at the bottom level and along the second at the top level, it fills a star-shaped body. We
compute this body and its boundary.
-/

open Set

namespace DiscEmbedding

namespace SaddleBlock

noncomputable section

/-- The distance to the interval `[-1, 1]`. -/
def tail (x : ℝ) : ℝ := max 0 (|x| - 1)

/-- The odd map fixing `[-1, 1]` which stretches the outside by the factor `k`. -/
def bend (k x : ℝ) : ℝ := x + (k - 1) * (x - max (-1) (min 1 x))

theorem tail_nonneg (x : ℝ) : 0 ≤ tail x := le_max_left _ _

theorem tail_eq_zero {x : ℝ} (hx : |x| ≤ 1) : tail x = 0 := max_eq_left (by linarith)

theorem tail_of_le {x : ℝ} (hx : 1 ≤ |x|) : tail x = |x| - 1 := max_eq_right (by linarith)

theorem sub_one_le_tail (x : ℝ) : |x| - 1 ≤ tail x := le_max_right _ _

theorem bend_of_abs_le (k : ℝ) {x : ℝ} (hx : |x| ≤ 1) : bend k x = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [bend, min_eq_right h2, max_eq_right h1, sub_self, mul_zero, add_zero]

theorem bend_of_one_le (k : ℝ) {x : ℝ} (hx : 1 ≤ x) : bend k x = 1 + k * (x - 1) := by
  rw [bend, min_eq_left hx, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
  ring

theorem bend_of_le_neg_one (k : ℝ) {x : ℝ} (hx : x ≤ -1) : bend k x = -1 + k * (x + 1) := by
  rw [bend, min_eq_right (by linarith), max_eq_left hx]
  ring

theorem bend_one (x : ℝ) : bend 1 x = x := by simp [bend]

theorem bend_bend_inv {k : ℝ} (hk : 0 < k) (x : ℝ) : bend k (bend k⁻¹ x) = x := by
  have hk' : 0 < k⁻¹ := inv_pos.2 hk
  rcases le_total |x| 1 with h | h
  · rw [bend_of_abs_le k⁻¹ h, bend_of_abs_le k h]
  · rcases le_abs.1 h with h' | h'
    · rw [bend_of_one_le k⁻¹ h', bend_of_one_le k (by nlinarith), add_sub_cancel_left,
        ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul, add_sub_cancel]
    · rw [bend_of_le_neg_one k⁻¹ (by linarith), bend_of_le_neg_one k (by nlinarith),
        show -1 + k⁻¹ * (x + 1) + 1 = k⁻¹ * (x + 1) by ring, ← mul_assoc, mul_inv_cancel₀ hk.ne']
      ring

theorem bend_injective {k : ℝ} (hk : 0 < k) : Function.Injective (bend k) := fun x y h => by
  have key : ∀ z, bend k⁻¹ (bend k z) = z := fun z => by
    simpa using bend_bend_inv (inv_pos.2 hk) z
  rw [← key x, ← key y, h]

theorem tail_bend {k : ℝ} (hk : 0 < k) (x : ℝ) : tail (bend k x) = k * tail x := by
  rcases le_total |x| 1 with h | h
  · rw [bend_of_abs_le k h, tail_eq_zero h, mul_zero]
  · rcases le_abs.1 h with h' | h'
    · rw [bend_of_one_le k h', tail_of_le h, abs_of_nonneg (by linarith : 0 ≤ x), tail,
        abs_of_nonneg (by nlinarith), add_sub_cancel_left,
        max_eq_right (mul_nonneg hk.le (by linarith))]
    · rw [bend_of_le_neg_one k (by linarith), tail_of_le h, abs_of_nonpos (by linarith : x ≤ 0),
        tail, abs_of_nonpos (by nlinarith),
        show -(-1 + k * (x + 1)) - 1 = k * (-x - 1) by ring,
        max_eq_right (mul_nonneg hk.le (by linarith))]

theorem abs_bend_le_one_iff {k : ℝ} (hk : 0 < k) {x : ℝ} : |bend k x| ≤ 1 ↔ |x| ≤ 1 := by
  refine ⟨fun h => ?_, fun h => by rwa [bend_of_abs_le k h]⟩
  by_contra hx
  have h1 := tail_bend hk x
  rw [tail_eq_zero h, tail_of_le (le_of_not_ge hx)] at h1
  nlinarith

/-- The stretching factor of the lower strip at the level `t`. -/
def slope (t : ℝ) : ℝ := 1 + 3 * t / 4

theorem slope_pos {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : 0 < slope t := by
  unfold slope; linarith [ht.1]

theorem neg_mem_Icc {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : -t ∈ Icc (-1 : ℝ) 1 :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem slope_neg_pos {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : 0 < slope (-t) :=
  slope_pos (neg_mem_Icc ht)

/-- The motion of a point of the middle surface to the level `t`. -/
def move (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (bend (slope t) p.1, bend (slope (-t)) p.2.1,
    t + slope t * min p.2.2 0 + slope (-t) * max p.2.2 0)

theorem continuous_move : Continuous fun q : ℝ × (ℝ × ℝ × ℝ) => move q.1 q.2 := by
  unfold move bend slope
  fun_prop

theorem move_zero (p : ℝ × ℝ × ℝ) : move 0 p = p := by
  have hs : slope 0 = 1 := by simp [slope]
  simp [move, hs, bend_one, min_add_max]

theorem move_injective {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : Function.Injective (move t) := by
  intro p q h
  simp only [move, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine Prod.ext (bend_injective (slope_pos ht) h1)
    (Prod.ext (bend_injective (slope_neg_pos ht) h2) ?_)
  have ha := slope_pos ht
  have hb := slope_neg_pos ht
  have key : ∀ x y : ℝ, x ≤ 0 → 0 ≤ y → slope t * x = slope (-t) * y → x = y := by
    intro x y hx hy he
    have h0 : slope t * x = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos ha.le hx)
      (he.symm ▸ mul_nonneg hb.le hy)
    rw [(mul_eq_zero.1 h0).resolve_left ha.ne',
      (mul_eq_zero.1 (he.symm.trans h0)).resolve_left hb.ne']
  rcases le_total p.2.2 0 with hp | hp <;> rcases le_total q.2.2 0 with hq | hq <;>
    simp only [hp, hq, min_eq_left, min_eq_right, max_eq_left, max_eq_right, mul_zero, add_zero]
      at h3
  · exact mul_left_cancel₀ ha.ne' (by linarith)
  · exact key _ _ hp hq (by linarith)
  · exact (key _ _ hq hp (by linarith)).symm
  · exact mul_left_cancel₀ hb.ne' (by linarith)

/-- The symmetry exchanging the two strips. -/
def swap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.2.1, p.1, -p.2.2)

theorem swap_swap (p : ℝ × ℝ × ℝ) : swap (swap p) = p := by simp [swap]

theorem continuous_swap : Continuous swap := by unfold swap; fun_prop

theorem swap_injective : Function.Injective swap := Function.LeftInverse.injective swap_swap

theorem image_swap (s : Set (ℝ × ℝ × ℝ)) : swap '' s = swap ⁻¹' s :=
  congrFun (Function.Involutive.image_eq_preimage_symm swap_swap) s

theorem swap_move (t : ℝ) (p : ℝ × ℝ × ℝ) : swap (move t p) = move (-t) (swap p) := by
  simp only [swap, move, neg_neg, Prod.mk.injEq, true_and]
  rcases le_total p.2.2 0 with h | h
  · rw [min_eq_left h, max_eq_right h, min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left h, min_eq_left (by linarith), max_eq_right (by linarith)]
    ring

/-- The level of a point around the lower hole: it is `t` on the lower strip moved to level `t`. -/
def depth (q : ℝ × ℝ × ℝ) : ℝ := max (q.2.2 + tail q.1) (-2 * q.2.2 - 4)

theorem continuous_depth : Continuous depth := by unfold depth tail; fun_prop

/-- The lower strip of the middle surface. -/
def stripA : Set (ℝ × ℝ × ℝ) := {p | |p.2.1| ≤ 1 ∧ depth p = 0}

/-- The middle surface, a punctured torus. -/
def surface : Set (ℝ × ℝ × ℝ) := stripA ∪ swap ⁻¹' stripA

/-- The lower hole, a disc times an interval. -/
def holeA : Set (ℝ × ℝ × ℝ) := {q | |q.2.1| ≤ 1 ∧ depth q ≤ -1}

/-- The upper hole. -/
def holeB : Set (ℝ × ℝ × ℝ) := swap ⁻¹' holeA

theorem swap_mem_surface {p : ℝ × ℝ × ℝ} (hp : p ∈ surface) : swap p ∈ surface := by
  rcases hp with h | h
  · exact Or.inr (show swap (swap p) ∈ stripA by rwa [swap_swap])
  · exact Or.inl h

theorem z_mem_of_stripA {p : ℝ × ℝ × ℝ} (hp : p ∈ stripA) : p.2.2 ∈ Icc (-2 : ℝ) 0 := by
  have h1 : p.2.2 + tail p.1 ≤ 0 := (le_max_left _ _).trans_eq hp.2
  have h2 : -2 * p.2.2 - 4 ≤ 0 := (le_max_right _ _).trans_eq hp.2
  exact ⟨by linarith, by linarith [tail_nonneg p.1]⟩

theorem stripA_cases {p : ℝ × ℝ × ℝ} (hp : p ∈ stripA) :
    p.2.2 + tail p.1 = 0 ∨ p.2.2 = -2 := by
  rcases max_choice (p.2.2 + tail p.1) (-2 * p.2.2 - 4) with h | h
  · exact Or.inl (h.symm.trans hp.2)
  · exact Or.inr (by linarith [h.symm.trans hp.2])

theorem move_snd_fst_of_stripA (t : ℝ) {p : ℝ × ℝ × ℝ} (hp : p ∈ stripA) :
    (move t p).2.1 = p.2.1 := bend_of_abs_le _ hp.1

theorem move_z_of_stripA (t : ℝ) {p : ℝ × ℝ × ℝ} (hp : p ∈ stripA) :
    (move t p).2.2 = t + slope t * p.2.2 := by
  have h := (z_mem_of_stripA hp).2
  simp [move, h]

theorem depth_move_of_stripA {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ stripA) : depth (move t p) = t := by
  have hk := slope_pos ht
  have h1 : p.2.2 + tail p.1 ≤ 0 := (le_max_left _ _).trans_eq hp.2
  have h2 := (z_mem_of_stripA hp).1
  have hd : depth (move t p) =
      max (t + slope t * (p.2.2 + tail p.1)) (-2 * (t + slope t * p.2.2) - 4) := by
    rw [depth, move_z_of_stripA t hp, show (move t p).1 = bend (slope t) p.1 from rfl,
      tail_bend hk, mul_add (slope t), add_assoc]
  rw [hd]
  have hs : slope t * (-2) = -2 - 3 * t / 2 := by unfold slope; ring
  rcases stripA_cases hp with h | h
  · rw [h, mul_zero, add_zero, max_eq_left]
    nlinarith [mul_le_mul_of_nonneg_left h2 hk.le]
  · rw [h, hs, max_eq_right] <;> first | linarith | skip
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.le h1]

theorem exists_stripA_move {q : ℝ × ℝ × ℝ} (hy : |q.2.1| ≤ 1)
    (hd : depth q ∈ Icc (-1 : ℝ) 1) : ∃ p ∈ stripA, move (depth q) p = q := by
  set t := depth q with hteq
  have hk := slope_pos hd
  set k := slope t with hkeq
  have h1 : q.2.2 + tail q.1 ≤ t := le_max_left _ _
  have h2 : -2 * q.2.2 - 4 ≤ t := le_max_right _ _
  have hz : (q.2.2 - t) / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (by linarith [tail_nonneg q.1]) hk.le
  let p : ℝ × ℝ × ℝ := (bend k⁻¹ q.1, q.2.1, (q.2.2 - t) / k)
  have hpk : tail p.1 = tail q.1 / k := by
    simp only [p]
    rw [tail_bend (inv_pos.2 hk), div_eq_inv_mul]
  have hp : p ∈ stripA := by
    refine ⟨hy, ?_⟩
    have e1 : p.2.2 + tail p.1 = (q.2.2 + tail q.1 - t) / k := by rw [hpk]; simp only [p]; ring
    have e2 : -2 * p.2.2 - 4 = (-2 * q.2.2 - 4 - t) / k := by
      rw [eq_div_iff hk.ne']
      simp only [p]
      field_simp
      rw [hkeq, slope]
      ring
    rw [depth, e1, e2, max_div_div_right hk.le, max_sub_sub_right]
    show (depth q - t) / k = 0
    rw [← hteq, sub_self, zero_div]
  refine ⟨p, hp, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · exact bend_bend_inv hk q.1
  · exact bend_of_abs_le _ hy
  · rw [move_z_of_stripA t hp]
    simp only [p, ← hkeq, mul_div_cancel₀ _ hk.ne']
    ring

theorem stripA_inter_swap {t t' : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (ht' : t' ∈ Icc (-1 : ℝ) 1)
    {p p' : ℝ × ℝ × ℝ} (hp : p ∈ stripA) (hp' : swap p' ∈ stripA) (h : move t p = move t' p') :
    t = t' ∧ p' ∈ stripA := by
  have hx : |p'.2.1| ≤ 1 := by
    rw [← abs_bend_le_one_iff (slope_neg_pos ht'), show bend _ p'.2.1 = (move t' p').2.1 from rfl,
      ← h, move_snd_fst_of_stripA t hp]
    exact hp.1
  have hpx : |p.1| ≤ 1 := by
    rw [← abs_bend_le_one_iff (slope_pos ht), show bend _ p.1 = (move t p).1 from rfl, h,
      show (move t' p').1 = bend (slope t') p'.1 from rfl]
    exact (abs_bend_le_one_iff (slope_pos ht')).2 hp'.1
  have hx1 : |p'.1| ≤ 1 := hp'.1
  have hz := congrArg (fun r => r.2.2) h
  have hz' : (move t' p').2.2 = t' + slope (-t') * p'.2.2 := by
    have e := congrArg (fun r => r.2.2) (swap_move t' p')
    have e' := move_z_of_stripA (-t') hp'
    simp only [swap] at e e'
    linarith
  simp only [move_z_of_stripA t hp, hz'] at hz
  have a := stripA_cases hp
  rw [tail_eq_zero hpx, add_zero] at a
  have b := stripA_cases hp'
  rw [show (swap p').1 = p'.2.1 from rfl, tail_eq_zero hx, add_zero,
    show (swap p').2.2 = -p'.2.2 from rfl] at b
  obtain ⟨t1, t2⟩ := ht
  obtain ⟨s1, s2⟩ := ht'
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [slope] at hz <;> (try rw [a] at hz) <;>
    (try rw [show p'.2.2 = 0 by linarith] at hz) <;>
    (try rw [show p'.2.2 = 2 by linarith] at hz) <;> try linarith
  refine ⟨by linarith, hx, ?_⟩
  rw [depth, tail_eq_zero hx1, show p'.2.2 = 0 by linarith]
  norm_num

theorem injOn_move :
    InjOn (fun q : ℝ × (ℝ × ℝ × ℝ) => move q.1 q.2) (Icc (-1 : ℝ) 1 ×ˢ surface) := by
  have hA : ∀ {t t' p p'}, t ∈ Icc (-1 : ℝ) 1 → t' ∈ Icc (-1 : ℝ) 1 → p ∈ stripA →
      p' ∈ surface → move t p = move t' p' → t = t' ∧ p = p' := by
    intro t t' p p' ht ht' hp hp' h
    have key : t = t' := by
      rcases hp' with hp' | hp'
      · rw [← depth_move_of_stripA ht hp, h, depth_move_of_stripA ht' hp']
      · exact (stripA_inter_swap ht ht' hp hp' h).1
    exact ⟨key, move_injective ht (h.trans (key ▸ rfl))⟩
  rintro ⟨t, p⟩ ⟨ht, hp⟩ ⟨t', p'⟩ ⟨ht', hp'⟩ h
  simp only at h ht ht' hp hp'
  rcases hp with hp | hp
  · obtain ⟨rfl, rfl⟩ := hA ht ht' hp hp' h
    rfl
  · have h' := congrArg swap h
    rw [swap_move, swap_move] at h'
    obtain ⟨e1, e2⟩ := hA (neg_mem_Icc ht) (neg_mem_Icc ht') hp (swap_mem_surface hp') h'
    rw [swap_injective e2, neg_injective e1]

/-- The surface meets the lower hole at the bottom level only, in the lower strip. -/
theorem move_mem_holeA_iff {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) {p : ℝ × ℝ × ℝ} (hp : p ∈ surface) :
    move t p ∈ holeA ↔ t = -1 ∧ p ∈ stripA := by
  constructor
  · rintro ⟨hy, hd⟩
    obtain ⟨p', hp', he⟩ : ∃ p' ∈ stripA, move (-1) p' = move t p := by
      rcases hp with hp | hp
      · refine ⟨p, hp, ?_⟩
        rw [show t = -1 by linarith [depth_move_of_stripA ht hp, ht.1]]
      · have hx : |(move t p).1| ≤ 1 := by
          exact (abs_bend_le_one_iff (slope_pos ht)).2 hp.1
        have hz : -1 ≤ (move t p).2.2 := by
          have h1 := z_mem_of_stripA hp
          simp only [swap, mem_Icc] at h1
          have h2 : 0 ≤ p.2.2 := by linarith
          simp only [move, min_eq_right h2, max_eq_left h2, mul_zero, add_zero]
          nlinarith [mul_nonneg (slope_neg_pos ht).le h2, ht.1]
        have hd' : depth (move t p) = -1 := by
          refine le_antisymm hd (le_trans ?_ (le_max_left _ _))
          linarith [tail_nonneg (move t p).1]
        obtain ⟨p', hp', he⟩ := exists_stripA_move hy (by rw [hd']; norm_num)
        exact ⟨p', hp', by rwa [hd'] at he⟩
    have := injOn_move (mk_mem_prod (by norm_num : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1) (Or.inl hp'))
      (mk_mem_prod ht hp) he
    rw [Prod.mk.injEq] at this
    exact ⟨this.1.symm, this.2 ▸ hp'⟩
  · rintro ⟨rfl, hp'⟩
    refine ⟨?_, (depth_move_of_stripA ht hp').le⟩
    rw [move_snd_fst_of_stripA _ hp']
    exact hp'.1

theorem disjoint_holes : Disjoint holeA holeB := by
  rw [disjoint_left]
  rintro q ⟨-, h⟩ ⟨-, h'⟩
  have h1 : q.2.2 + tail q.1 ≤ -1 := (le_max_left _ _).trans h
  have h2 : -q.2.2 + tail q.2.1 ≤ -1 := (le_max_left _ _).trans h'
  linarith [tail_nonneg q.1, tail_nonneg q.2.1]

/-! ### The body -/

/-- The gauge of the lower convex part of the block. -/
def gaugeA (q : ℝ × ℝ × ℝ) : ℝ :=
  max |q.2.1| (max q.2.2 (max ((q.2.2 + |q.1|) / 2) (-2 * q.2.2 / 5)))

/-- The gauge of the block. -/
def blockGauge (q : ℝ × ℝ × ℝ) : ℝ := min (gaugeA q) (gaugeA (swap q))

theorem blockGauge_swap (q : ℝ × ℝ × ℝ) : blockGauge (swap q) = blockGauge q := by
  rw [blockGauge, swap_swap, min_comm, blockGauge]

theorem isGauge_gaugeA : IsGauge gaugeA := by
  refine ⟨by unfold gaugeA; fun_prop, fun r hr q => ?_, fun q hq => ?_⟩
  · simp only [gaugeA, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_nonneg hr,
      mul_max_of_nonneg _ _ hr]
    ring_nf
  · by_contra h
    simp only [gaugeA, lt_max_iff, abs_pos, not_or, not_lt, ne_eq, not_not] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hz : q.2.2 = 0 := by linarith
    have hx : |q.1| ≤ 0 := by linarith
    exact hq (Prod.ext (abs_nonpos_iff.1 hx) (Prod.ext h1 hz))

theorem isGauge_blockGauge : IsGauge blockGauge := by
  refine isGauge_gaugeA.min ⟨isGauge_gaugeA.continuous.comp continuous_swap,
    fun r hr q => ?_, fun q hq => isGauge_gaugeA.pos _ fun h => hq ?_⟩
  · rw [← isGauge_gaugeA.smul r hr]
    exact congrArg gaugeA (by simp [swap])
  · rw [← swap_swap q, h]
    simp [swap]

theorem gaugeA_le_one_iff {q : ℝ × ℝ × ℝ} : gaugeA q ≤ 1 ↔ |q.2.1| ≤ 1 ∧ depth q ≤ 1 := by
  simp only [gaugeA, depth, tail, max_le_iff, ← max_add_add_left, add_zero]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, ⟨h2, by linarith⟩, by linarith⟩
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    exact ⟨h1, h2, by linarith, by linarith⟩

theorem gaugeA_move_le {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) {p : ℝ × ℝ × ℝ} (hp : p ∈ stripA) :
    gaugeA (move t p) ≤ 1 :=
  gaugeA_le_one_iff.2 ⟨(move_snd_fst_of_stripA t hp).symm ▸ hp.1,
    (depth_move_of_stripA ht hp).trans_le ht.2⟩

/-- The block is the surface times the interval, with the two holes filled. -/
theorem block_eq :
    {q | blockGauge q ≤ 1} =
      (fun q : ℝ × (ℝ × ℝ × ℝ) => move q.1 q.2) '' (Icc (-1 : ℝ) 1 ×ˢ surface) ∪
        holeA ∪ holeB := by
  ext q
  constructor
  · intro hq
    have key : ∀ r, gaugeA r ≤ 1 →
        (∃ t ∈ Icc (-1 : ℝ) 1, ∃ p ∈ stripA, move t p = r) ∨ r ∈ holeA := fun r hr => by
      obtain ⟨hy, hd⟩ := gaugeA_le_one_iff.1 hr
      rcases le_total (depth r) (-1) with h | h
      · exact Or.inr ⟨hy, h⟩
      · exact Or.inl ⟨_, ⟨h, hd⟩, exists_stripA_move hy ⟨h, hd⟩⟩
    rcases min_le_iff.1 (show min _ _ ≤ (1 : ℝ) from hq) with h | h
    · rcases key q h with ⟨t, ht, p, hp, rfl⟩ | h
      · exact Or.inl (Or.inl ⟨(t, p), ⟨ht, Or.inl hp⟩, rfl⟩)
      · exact Or.inl (Or.inr h)
    · rcases key _ h with ⟨t, ht, p, hp, he⟩ | h
      · refine Or.inl (Or.inl ⟨(-t, swap p), ⟨neg_mem_Icc ht, swap_mem_surface (Or.inl hp)⟩, ?_⟩)
        show move (-t) (swap p) = q
        rw [← swap_move, he, swap_swap]
      · exact Or.inr h
  · rintro ((⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩ | h) | h)
    · show min (gaugeA (move t p)) (gaugeA (swap (move t p))) ≤ 1
      rcases hp with hp | hp
      · exact min_le_of_left_le (gaugeA_move_le ht hp)
      · refine min_le_of_right_le ?_
        show gaugeA (swap (move t p)) ≤ 1
        rw [swap_move]
        exact gaugeA_move_le (neg_mem_Icc ht) hp
    · show min (gaugeA q) (gaugeA (swap q)) ≤ 1
      exact min_le_of_left_le (gaugeA_le_one_iff.2 ⟨h.1, h.2.trans (by norm_num)⟩)
    · show min (gaugeA q) (gaugeA (swap q)) ≤ 1
      exact min_le_of_right_le (gaugeA_le_one_iff.2 ⟨h.1, h.2.trans (by norm_num)⟩)

theorem isClosed_stripA : IsClosed stripA :=
  (isClosed_le (continuous_snd.fst.abs : Continuous fun p : ℝ × ℝ × ℝ => |p.2.1|)
    continuous_const).inter (isClosed_eq continuous_depth continuous_const)

theorem isCompact_surface : IsCompact surface := by
  refine (isGauge_blockGauge.isCompact_le 1).of_isClosed_subset
    (isClosed_stripA.union (isClosed_stripA.preimage continuous_swap)) fun p hp => ?_
  rw [block_eq]
  exact Or.inl (Or.inl ⟨(0, p), ⟨by norm_num, hp⟩, move_zero p⟩)

theorem isCompact_holeA : IsCompact holeA := by
  refine (isGauge_blockGauge.isCompact_le 1).of_isClosed_subset
    ((isClosed_le (continuous_snd.fst.abs : Continuous fun q : ℝ × ℝ × ℝ => |q.2.1|)
      continuous_const).inter (isClosed_le continuous_depth continuous_const)) fun q hq => ?_
  rw [block_eq]
  exact Or.inl (Or.inr hq)

/-! ### The boundary -/

/-- The part of the lower strip away from the square. -/
def outerA : Set (ℝ × ℝ × ℝ) := {p | p ∈ stripA ∧ p.2.2 + 1 ≤ |p.1|}

/-- The free edge of the lower strip. -/
def edgeA : Set (ℝ × ℝ × ℝ) := {p | p ∈ outerA ∧ |p.2.1| = 1}

/-- The boundary curve of the surface. -/
def edge : Set (ℝ × ℝ × ℝ) := edgeA ∪ swap ⁻¹' edgeA

/-- The two ends of the lower hole. -/
def faceA : Set (ℝ × ℝ × ℝ) := {q | |q.2.1| = 1 ∧ depth q ≤ -1}

/-- The bottom of the block: the upper strip at the bottom level and the ends of the lower hole. -/
def bottom : Set (ℝ × ℝ × ℝ) := move (-1) '' (swap ⁻¹' outerA) ∪ faceA

/-- The top of the block. -/
def top : Set (ℝ × ℝ × ℝ) := swap ⁻¹' bottom

/-- The side of the block: the boundary curve times the interval. -/
def side : Set (ℝ × ℝ × ℝ) :=
  (fun q : ℝ × (ℝ × ℝ × ℝ) => move q.1 q.2) '' (Icc (-1 : ℝ) 1 ×ˢ edge)

theorem outerA_cases {p : ℝ × ℝ × ℝ} (hp : p ∈ outerA) : 1 ≤ |p.1| ∨ p.2.2 = -2 := by
  rcases le_or_gt 1 |p.1| with h | h
  · exact Or.inl h
  · rcases stripA_cases hp.1 with e | e
    · rw [tail_eq_zero h.le, add_zero] at e
      linarith [hp.2]
    · exact Or.inr e

theorem edge_subset_surface : edge ⊆ surface :=
  union_subset_union (fun _ h => h.1.1) (fun _ h => h.1.1)

theorem swap_mem_edge {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) : swap p ∈ edge := by
  rcases hp with h | h
  · exact Or.inr (show swap (swap p) ∈ edgeA by rwa [swap_swap])
  · exact Or.inl h

theorem top_eq : top = move 1 '' outerA ∪ holeB ∩ swap ⁻¹' faceA := by
  ext q
  constructor
  · rintro (⟨p, hp, he⟩ | h)
    · refine Or.inl ⟨swap p, hp, ?_⟩
      rw [show (1 : ℝ) = -(-1) by norm_num, ← swap_move, he, swap_swap]
    · exact Or.inr ⟨⟨h.1.le, h.2⟩, h⟩
  · rintro (⟨p, hp, rfl⟩ | h)
    · refine Or.inl ⟨swap p, by rwa [mem_preimage, swap_swap], ?_⟩
      rw [swap_move]
    · exact Or.inr h.2

theorem one_le_gaugeA_swap_of_faceA {q : ℝ × ℝ × ℝ} (hq : q ∈ faceA) :
    1 ≤ gaugeA (swap q) := by
  have h1 : q.2.2 + tail q.1 ≤ -1 := (le_max_left _ _).trans hq.2
  refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
  show (1 : ℝ) ≤ -q.2.2
  linarith [tail_nonneg q.1]

/-- The boundary of the block is its bottom, top and side. -/
theorem boundary_eq : {q | blockGauge q = 1} = bottom ∪ top ∪ side := by
  have hswap : ∀ q, q ∈ bottom ∪ top ∪ side → swap q ∈ bottom ∪ top ∪ side := by
    rintro q ((h | h) | ⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩)
    · exact Or.inl (Or.inr (by rwa [top, mem_preimage, swap_swap]))
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨(-t, swap p), ⟨neg_mem_Icc ht, swap_mem_edge hp⟩, (swap_move t p).symm⟩
  have hA : ∀ q, gaugeA q = 1 → 1 ≤ gaugeA (swap q) → q ∈ bottom ∪ top ∪ side := by
    intro q h1 h2
    obtain ⟨hy, hd⟩ := gaugeA_le_one_iff.1 h1.le
    have hsplit : |q.2.1| = 1 ∨ depth q = 1 := by
      rcases hy.lt_or_eq with hy | hy
      · refine Or.inr (le_antisymm hd ?_)
        by_contra hlt
        obtain ⟨a, b⟩ := max_lt_iff.1 (lt_of_not_ge hlt)
        have : |q.1| - 1 ≤ tail q.1 := sub_one_le_tail _
        refine absurd h1 (ne_of_lt ?_)
        simp only [gaugeA, max_lt_iff]
        exact ⟨hy, by linarith [tail_nonneg q.1], by linarith, by linarith⟩
      · exact Or.inl hy
    rcases le_total (depth q) (-1) with hq | hq
    · rcases hsplit with e | e
      · exact Or.inl (Or.inl (Or.inr ⟨e, hq⟩))
      · linarith
    · obtain ⟨p, hp, he⟩ := exists_stripA_move hy ⟨hq, hd⟩
      by_cases hout : p.2.2 + 1 ≤ |p.1|
      · rcases hsplit with e | e
        · refine Or.inr ⟨(depth q, p), ⟨⟨hq, hd⟩, Or.inl ⟨⟨hp, hout⟩, ?_⟩⟩, he⟩
          rwa [← move_snd_fst_of_stripA (depth q) hp, he]
        · exact Or.inl (Or.inr (top_eq ▸ Or.inl ⟨p, ⟨hp, hout⟩, by rw [← e, he]⟩))
      · have hx : |p.1| < 1 := by
          by_contra hx
          rcases stripA_cases hp with e | e
          · linarith [tail_of_le (not_lt.1 hx)]
          · linarith [abs_nonneg p.1]
        have hz : p.2.2 = 0 := by
          rcases stripA_cases hp with e | e
          · rwa [tail_eq_zero hx.le, add_zero] at e
          · linarith [abs_nonneg p.1]
        have hq1 : q.1 = p.1 := by rw [← he]; exact bend_of_abs_le _ hx.le
        have hq2 : q.2.2 = depth q := by
          have e := move_z_of_stripA (depth q) hp
          rwa [he, hz, mul_zero, add_zero] at e
        rcases eq_or_lt_of_le hq with e | e
        · rcases hsplit with e' | e'
          · exact Or.inl (Or.inl (Or.inr ⟨e', e.ge⟩))
          · linarith
        refine absurd h2 (not_le.2 ?_)
        simp only [gaugeA, swap, hq1, hq2, max_lt_iff]
        exact ⟨hx, by linarith, by linarith, by linarith⟩
  have hback : ∀ q, q ∈ bottom ∪ side → blockGauge q = 1 := by
    have hA1 : ∀ {t p}, t ∈ Icc (-1 : ℝ) 1 → p ∈ outerA → (|p.2.1| = 1 ∨ t = 1) →
        blockGauge (move t p) = 1 := by
      intro t p ht hp hor
      have hy := move_snd_fst_of_stripA t hp.1
      have hdep := depth_move_of_stripA ht hp.1
      have h1 : gaugeA (move t p) = 1 := by
        refine le_antisymm (gaugeA_move_le ht hp.1) ?_
        rcases hor with h | rfl
        · exact le_trans (by rw [hy, h]) (le_max_left _ _)
        · unfold depth at hdep
          unfold gaugeA
          rcases max_choice ((move 1 p).2.2 + tail (move 1 p).1) (-2 * (move 1 p).2.2 - 4)
            with e | e <;> rw [e] at hdep
          · rcases le_total |(move 1 p).1| 1 with hx | hx
            · rw [tail_eq_zero hx, add_zero] at hdep
              exact hdep.ge.trans ((le_max_left _ _).trans (le_max_right _ _))
            · rw [tail_of_le hx] at hdep
              refine le_trans ?_ (((le_max_left _ _).trans (le_max_right _ _)).trans
                (le_max_right _ _))
              linarith
          · refine le_trans ?_ (((le_max_right _ _).trans (le_max_right _ _)).trans
              (le_max_right _ _))
            linarith
      refine (min_eq_left ?_).trans h1
      rw [h1]
      rcases outerA_cases hp with h | h
      · refine le_trans ?_ (le_max_left _ _)
        show (1 : ℝ) ≤ |(move t p).1|
        by_contra hlt
        have h3 := (abs_bend_le_one_iff (slope_pos ht)).1 (not_le.1 hlt).le
        have h4 : (move t p).1 = p.1 := bend_of_abs_le _ h3
        rw [h4] at hlt
        exact hlt h
      · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
        show (1 : ℝ) ≤ -(move t p).2.2
        rw [move_z_of_stripA t hp.1, h, slope]
        linarith [ht.1]
    rintro q ((⟨p, hp, rfl⟩ | h) | ⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩)
    · rw [← blockGauge_swap, swap_move]
      norm_num
      exact hA1 (by norm_num) hp (Or.inr rfl)
    · refine (min_eq_left ?_).trans (le_antisymm ?_ ?_)
      · exact (gaugeA_le_one_iff.2 ⟨h.1.le, h.2.trans (by norm_num)⟩).trans
          (one_le_gaugeA_swap_of_faceA h)
      · exact gaugeA_le_one_iff.2 ⟨h.1.le, h.2.trans (by norm_num)⟩
      · exact h.1.ge.trans (le_max_left _ _)
    · rcases hp with hp | hp
      · exact hA1 ht hp.1 (Or.inl hp.2)
      · show blockGauge (move t p) = 1
        rw [← blockGauge_swap, swap_move]
        exact hA1 (neg_mem_Icc ht) hp.1 (Or.inl hp.2)
  ext q
  constructor
  · intro hq
    have hq' : min (gaugeA q) (gaugeA (swap q)) = 1 := hq
    rcases le_total (gaugeA q) (gaugeA (swap q)) with h | h
    · exact hA q (by rwa [min_eq_left h] at hq') (by rw [min_eq_left h] at hq'; linarith)
    · rw [min_eq_right h] at hq'
      simpa [swap_swap] using hswap _ (hA (swap q) hq' (by rw [swap_swap]; linarith))
  · rintro ((h | h) | h)
    · exact hback q (Or.inl h)
    · show blockGauge q = 1
      rw [← blockGauge_swap]
      exact hback _ (Or.inl h)
    · exact hback q (Or.inr h)

end

end SaddleBlock

end DiscEmbedding
