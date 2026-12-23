/-
The order of the branches of the tilted drawing of the pairing at a height.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.Params

/-!
# The branches of the drawing and their order

Cut at their highest and lowest points the strands of the drawing are branches over the height.
At every height they come hole by hole after the legs, and the four branches at one hole change
their order at the two crossings.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.PairingBranch`, with `lo`, `hi`, `path`, `abscissa`, `group`.
* `SkeinStructure.GraphBasis.Pairing.loopReach`: the least distance of a side of a loop from the
  middle of its hole.

## Main results

* `SkeinStructure.GraphBasis.Pairing.abscissa_lt_of_group_lt`: the order of different holes.
* `abscissa_loop_lt`, `abscissa_hook_lt`, `abscissa_loop_hook`, `abscissa_hook_loop`,
  `abscissa_hook_lt_loop_of_gt`, `abscissa_loop_lt_hook_of_gt`: the order at one hole.
-/

open scoped ContDiff Topology
open RibbonGraphB Real Set
open DGGPR.StateSpace.Handlebody (loopProfile loopProfile_pos loopProfile_neg loopProfile_mid
  loopProfile_of_le loopProfile_of_ge cos_le_loopProfile loopProfile_le_cos abs_loopProfile_le)

noncomputable section

namespace SkeinStructure.GraphBasis.Pairing

/-- The branches of the drawing: the legs, and the left and the right side of each loop and of
each hook. -/
inductive PairingBranch (G n : ℕ)
  /-- A leg. -/
  | leg (i : Fin n)
  /-- A side of the loop round a hole, the right one for `true`. -/
  | loop (j : Fin G) (e : Bool)
  /-- A side of the hook through a hole, the right one for `true`. -/
  | hook (j : Fin G) (e : Bool)
  deriving DecidableEq, Fintype

variable {G n : ℕ} {c : ℝ} (hc : IsSmallTilt G c)

namespace PairingBranch

/-- The lowest height of a branch. -/
def lo : PairingBranch G n → ℝ
  | leg _ => -(3 / 2)
  | loop _ _ => -(3 / 2)
  | hook j _ => hookBottomHeight hc j

/-- The highest height of a branch. -/
def hi : PairingBranch G n → ℝ
  | leg _ => upperLevel G
  | loop j _ => loopTop G j
  | hook _ _ => upperLevel G

/-- The point of space on a branch at a height of the drawing. -/
def path : PairingBranch G n → ℝ → ℝ × ℝ × ℝ
  | leg i => fun y => joinedLeg G n i (legParam hc y)
  | loop j e => fun y => Pairing.loop G n j (loopParam G j e y)
  | hook j e => fun y => Pairing.hook G n j (hookParam hc j e y)

/-- The abscissa of a branch at a height. -/
def abscissa (x : PairingBranch G n) (y : ℝ) : ℝ := (x.path hc y).1

/-- The place among the legs and the holes. -/
def group : PairingBranch G n → ℕ
  | leg i => i
  | loop j _ => n + j
  | hook j _ => n + j

/-- A branch is continuous. -/
theorem continuous_path (x : PairingBranch G n) : Continuous (x.path hc) := by
  cases x with
  | leg i => exact (contDiff_joinedLeg i).continuous.comp (continuous_legParam hc)
  | loop j e => exact (contDiff_loop G n j).continuous.comp (continuous_loopParam _ _)
  | hook j e => exact (contDiff_hook G n j).continuous.comp (continuous_hookParam hc j e)

/-- The tilted height of the point at a height is that height. -/
theorem height_path (x : PairingBranch G n) {y : ℝ} (hy : y ∈ Icc (x.lo hc) x.hi) :
    (x.path hc y).2.1 + c * (x.path hc y).2.2 = y := by
  cases x with
  | leg i =>
    refine (tilted_joinedLeg i _).trans ?_
    exact joinedLegHeight_legParam hc hy
  | loop j e =>
    show loopOrdinate G j (loopParam G j e y) + c * 0 = y
    rw [mul_zero, add_zero]
    exact loopOrdinate_loopParam hy e
  | hook j e => exact hookHeight_hookParam hc j e hy

end PairingBranch

open PairingBranch (abscissa path lo hi group)

/-! ### Where a branch is -/

/-- The abscissa of a joined leg is its side at the fan of its height. -/
theorem fan_joinedLeg (i : Fin n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hc : IsSmallTilt G c) :
    (joinedLeg G n i u).1 = legSide G n (fan G (joinedLegHeight G c u)) i := by
  unfold joinedLeg joinedLegHeight
  split_ifs with h
  · rw [lowerLeg_fst, fan_lowerLegHeight hc ⟨by linarith [hu.1], by linarith⟩]
  · rw [upperLeg_fst, fan_upperLegHeight hc ⟨by linarith [not_le.1 h], by linarith [hu.2]⟩]

/-- The abscissa of a leg at a height. -/
theorem abscissa_leg (i : Fin n) {y : ℝ} (hy : y ∈ Icc (-(3 / 2)) (upperLevel G)) :
    abscissa hc (.leg i : PairingBranch G n) y = legSide G n (fan G y) i := by
  show (joinedLeg G n i (legParam hc y)).1 = _
  rw [fan_joinedLeg i (legParam_mem hc y) hc, joinedLegHeight_legParam hc hy]

/-- The tops of the loops are at `44/25` or lower. -/
theorem loopTop_le (j : Fin G) : loopTop G j ≤ 44 / 25 := by
  have := (loopRise_mem G j).2
  rw [loopTop]
  linarith

/-- The abscissa of a side of a loop at a height. -/
theorem abscissa_loop (j : Fin G) (e : Bool) {y : ℝ} (hy : y ∈ Icc (-(3 / 2)) (loopTop G j)) :
    abscissa hc (.loop j e : PairingBranch G n) y =
      (1 + loopProfile (loopParam G j e y)) / 2 * loopSide G n (fan G y) j false +
        (1 - loopProfile (loopParam G j e y)) / 2 * loopSide G n (fan G y) j true := by
  show (loop G n j (loopParam G j e y)).1 = _
  rw [loop_fst, loopOrdinate_loopParam hy e, fan_of_le G
    (by linarith [hy.2, loopTop_le j, four_le_upperLevel G])]

/-- The abscissa of a side of a hook at a height. -/
theorem abscissa_hook (j : Fin G) (e : Bool) {y : ℝ}
    (hy : y ∈ Icc (hookBottomHeight hc j) (upperLevel G)) :
    abscissa hc (.hook j e : PairingBranch G n) y =
      (1 + hookProfile G (hookParam hc j e y)) / 2 * hookSide G n (fan G y) j false +
        (1 - hookProfile G (hookParam hc j e y)) / 2 * hookSide G n (fan G y) j true := by
  show (hook G n j (hookParam hc j e y)).1 = _
  conv_rhs =>
    rw [← hookHeight_hookParam hc j e hy, fan_hookHeight hc j (hookParam_mem_Icc hc j e y)]
  rw [hookHeight_hookParam hc j e hy, hook_fst]

/-- The places that bound a branch at the weight `F` of the fans: its left one for `false`. -/
def branchSide (F : ℝ) : PairingBranch G n → Bool → ℝ
  | .leg i => fun _ => legSide G n F i
  | .loop j _ => loopSide G n F j
  | .hook j _ => hookSide G n F j

/-- A weighted mean is between its two values. -/
theorem combination_mem {p a b : ℝ} (hp : |p| ≤ 1) (hab : a ≤ b) :
    (1 + p) / 2 * a + (1 - p) / 2 * b ∈ Icc a b := by
  obtain ⟨h0, h1⟩ := abs_le.1 hp
  constructor <;> nlinarith

/-- A branch is between its bounding sides. -/
theorem abscissa_mem (x : PairingBranch G n) {y : ℝ} (hy : y ∈ Icc (x.lo hc) x.hi) :
    x.abscissa hc y ∈ Icc (branchSide (fan G y) x false) (branchSide (fan G y) x true) := by
  cases x with
  | leg i =>
    rw [abscissa_leg hc i hy]
    exact ⟨le_rfl, le_rfl⟩
  | loop j e =>
    rw [abscissa_loop hc j e hy]
    exact combination_mem (abs_loopProfile_le _)
      (loopSide_lt_loopSide (fan_mem G y) (Or.inr ⟨rfl, rfl, rfl⟩)).le
  | hook j e =>
    rw [abscissa_hook hc j e hy]
    exact combination_mem (abs_loopProfile_le _) (hookSide_false_le_true (fan_mem G y) j).le

/-- The bounding sides of different legs and holes keep their order. -/
theorem branchSide_lt {F : ℝ} (hF : F ∈ Icc (0 : ℝ) 1) {a b : PairingBranch G n}
    (h : a.group < b.group) : branchSide F a true < branchSide F b false := by
  have key : ∀ {j k : Fin G}, n + (j : ℕ) < n + k → j < k ∧ centre j + 3 ≤ centre k := by
    intro j k h
    have h' : (j : ℕ) < k := by omega
    have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h'
    exact ⟨h', by simp only [centre]; linarith⟩
  cases a with
  | leg i =>
    cases b with
    | leg i' => exact legSide_lt_legSide hF h
    | loop j e => exact legSide_lt_loopSide hF i j false
    | hook j e => exact legSide_lt_hookSide hF i j false
  | loop j e =>
    cases b with
    | leg i' => exact absurd h (by simp only [group]; omega)
    | loop k e' => exact loopSide_lt_loopSide hF (Or.inl (key h).1)
    | hook k e' =>
      refine combination_lt hF ?_ (strictMono_portPlace G _
        (footPort_lt_footPort G n (Or.inl (key h).1)))
      have := (key h).2
      simp only [Bool.false_eq_true, if_false, if_true]
      linarith
  | hook j e =>
    cases b with
    | leg i' => exact absurd h (by simp only [group]; omega)
    | hook k e' => exact hookSide_lt_hookSide hF (Or.inl (key h).1)
    | loop k e' =>
      refine combination_lt hF ?_ (strictMono_portPlace G _
        (footPort_lt_footPort G n (Or.inl (key h).1)))
      have := (key h).2
      simp only [Bool.false_eq_true, if_false, if_true]
      linarith

/-- **Branches at different legs and holes keep their order.** -/
theorem abscissa_lt_of_group_lt {a b : PairingBranch G n} (h : a.group < b.group) {y : ℝ}
    (ha : y ∈ Icc (a.lo hc) a.hi) (hb : y ∈ Icc (b.lo hc) b.hi) :
    a.abscissa hc y < b.abscissa hc y :=
  (abscissa_mem hc a ha).2.trans_lt ((branchSide_lt (fan_mem G y) h).trans_le
    (abscissa_mem hc b hb).1)

/-! ### At one hole -/

/-- A larger weight of the left value gives a smaller mean. -/
theorem combination_lt_combination {p q a b : ℝ} (hpq : q < p) (hab : a < b) :
    (1 + p) / 2 * a + (1 - p) / 2 * b < (1 + q) / 2 * a + (1 - q) / 2 * b := by
  nlinarith [mul_pos (sub_pos.2 hpq) (sub_pos.2 hab)]

/-- Below the top the two sides of a loop are apart. -/
theorem loopParam_lt_half (j : Fin G) {y : ℝ} (hy : y ∈ Ico (-(3 / 2)) (loopTop G j)) :
    loopParam G j false y < 1 / 2 ∧ 1 / 2 < loopParam G j true y := by
  have hR := loopRise_pos (G := G) (j : ℕ)
  have h1 : (y + 3 / 2) / loopRise G j < 1 := by
    rw [div_lt_one hR]
    have := hy.2
    simp only [loopTop] at this
    linarith
  have h : arcsin ((y + 3 / 2) / loopRise G j) / π < 1 / 2 := by
    rw [div_lt_iff₀ pi_pos]
    linarith [arcsin_lt_pi_div_two.2 h1]
  constructor <;> simp only [loopParam, if_true, Bool.false_eq_true, if_false] <;> linarith

/-- Below the top the left side of a loop is to the left. -/
theorem abscissa_loop_lt (j : Fin G) {y : ℝ} (hy : y ∈ Ico (-(3 / 2)) (loopTop G j)) :
    abscissa hc (.loop j false : PairingBranch G n) y <
      abscissa hc (.loop j true : PairingBranch G n) y := by
  have hy' := Ico_subset_Icc_self hy
  obtain ⟨hl, hr⟩ := loopParam_lt_half j hy
  rw [abscissa_loop hc j false hy', abscissa_loop hc j true hy']
  refine combination_lt_combination ?_
    (loopSide_lt_loopSide (fan_mem G y) (Or.inr ⟨rfl, rfl, rfl⟩))
  exact (loopProfile_neg hr (loopParam_mem_Icc hy' true).2).trans
    (loopProfile_pos (loopParam_mem_Icc hy' false).1 hl)

/-- The sides of a loop meet at its top. -/
theorem loop_top (j : Fin G) :
    (PairingBranch.loop j false : PairingBranch G n).path hc (loopTop G j) =
      (PairingBranch.loop j true : PairingBranch G n).path hc (loopTop G j) := by
  have h : (loopTop G j + 3 / 2) / loopRise G j = 1 := by
    rw [div_eq_one_iff_eq (loopRise_pos _).ne', loopTop]; ring
  simp only [path, loopParam, if_true, Bool.false_eq_true, if_false, h, arcsin_one]
  field_simp
  norm_num

/-- The place of the parameter in the bottom of a hook. -/
def bottomPlace (G : ℕ) (s : ℝ) : ℝ := (1 + (2 * s - 1) / hookWidth G) / 2

/-- The lowest point is in the middle part of the bottom of a hook. -/
theorem bottomPlace_hookBottom_mem (j : Fin G) :
    bottomPlace G (hookBottom hc j) ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by
  have h := abs_lt.1 (abs_hookBottom_lt hc j)
  have hw := hookWidth_pos G
  have h1 : -(1 / 4) < (2 * hookBottom hc j - 1) / hookWidth G := by
    rw [lt_div_iff₀ hw]; linarith
  have h2 : (2 * hookBottom hc j - 1) / hookWidth G < 1 / 4 := by
    rw [div_lt_iff₀ hw]; linarith
  constructor <;> simp only [bottomPlace] <;> linarith

/-- The place in the bottom increases with the parameter. -/
theorem bottomPlace_strictMono : StrictMono (bottomPlace G) := fun a b h => by
  have := div_lt_div_of_pos_right (show 2 * a - 1 < 2 * b - 1 by linarith) (hookWidth_pos G)
  simp only [bottomPlace]
  linarith

/-- The profile decreases through the lowest point of a hook. -/
theorem hookProfile_lt (j : Fin G) {s : ℝ} :
    (s < hookBottom hc j → hookProfile G (hookBottom hc j) < hookProfile G s) ∧
      (hookBottom hc j < s → hookProfile G s < hookProfile G (hookBottom hc j)) := by
  have hm := bottomPlace_hookBottom_mem hc j
  have he : hookProfile G (hookBottom hc j) = cos (π * bottomPlace G (hookBottom hc j)) :=
    loopProfile_mid (le_trans (by norm_num) hm.1.le) (hm.2.le.trans (by norm_num))
  refine ⟨fun hs => ?_, fun hs => ?_⟩ <;> rw [he] <;>
    have ha := bottomPlace_strictMono (G := G) hs
  · show _ < loopProfile (bottomPlace G s)
    rcases le_or_gt (bottomPlace G s) 0 with h0 | h0
    · rw [loopProfile_of_le (by linarith)]
      have := cos_lt_cos_of_nonneg_of_le_pi le_rfl
        (show π * bottomPlace G (hookBottom hc j) ≤ π by nlinarith [pi_pos, hm.2])
        (by nlinarith [pi_pos, hm.1])
      simpa using this
    · refine (cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos, hm.2])
        (mul_lt_mul_of_pos_left ha pi_pos)).trans_le ?_
      rcases le_or_gt (bottomPlace G s) (1 / 2) with h | h
      · exact cos_le_loopProfile h
      · rw [loopProfile_mid (by linarith) (by linarith [hm.2])]
  · show loopProfile (bottomPlace G s) < _
    rcases le_or_gt 1 (bottomPlace G s) with h0 | h0
    · rw [loopProfile_of_ge (by linarith)]
      have := cos_lt_cos_of_nonneg_of_le_pi
        (x := π * bottomPlace G (hookBottom hc j)) (y := π) (by nlinarith [pi_pos, hm.1]) le_rfl
        (by nlinarith [pi_pos, hm.2])
      simpa using this
    · refine lt_of_le_of_lt ?_ (cos_lt_cos_of_nonneg_of_le_pi (by nlinarith [pi_pos, hm.1])
        (by nlinarith [pi_pos]) (mul_lt_mul_of_pos_left ha pi_pos))
      rcases le_or_gt (1 / 2) (bottomPlace G s) with h | h
      · exact loopProfile_le_cos h
      · rw [loopProfile_mid (by linarith [hm.1]) (by linarith)]

/-- Above the lowest point the parameters are not that of it. -/
theorem hookParam_ne_hookBottom (j : Fin G) (e : Bool) {y : ℝ}
    (hy : y ∈ Ioc (hookBottomHeight hc j) (upperLevel G)) :
    hookParam hc j e y ≠ hookBottom hc j := fun h => by
  have := hookHeight_hookParam hc j e (Ioc_subset_Icc_self hy)
  rw [h] at this
  exact hy.1.ne this

/-- Above the lowest point the left side of a hook is to the left. -/
theorem abscissa_hook_lt (j : Fin G) {y : ℝ}
    (hy : y ∈ Ioc (hookBottomHeight hc j) (upperLevel G)) :
    abscissa hc (.hook j false : PairingBranch G n) y <
      abscissa hc (.hook j true : PairingBranch G n) y := by
  have hy' := Ioc_subset_Icc_self hy
  rw [abscissa_hook hc j false hy', abscissa_hook hc j true hy']
  refine combination_lt_combination ?_ (hookSide_false_le_true (fan_mem G y) j)
  have hl := hookParam_mem hc j false y
  have hr := hookParam_mem hc j true y
  simp only [if_true, Bool.false_eq_true, if_false] at hl hr
  exact ((hookProfile_lt hc j).2 (hr.1.lt_of_ne' (hookParam_ne_hookBottom hc j true hy))).trans
    ((hookProfile_lt hc j).1 (hl.2.lt_of_ne (hookParam_ne_hookBottom hc j false hy)))

/-- The sides of a hook meet at its lowest point. -/
theorem hook_bottom (j : Fin G) :
    (PairingBranch.hook j false : PairingBranch G n).path hc (hookBottomHeight hc j) =
      (PairingBranch.hook j true : PairingBranch G n).path hc (hookBottomHeight hc j) := by
  obtain ⟨h0, h1⟩ := hookBottom_mem hc j
  have hl := hookParam_hookHeight hc j false (s := hookBottom hc j) (by simpa using h0.le)
  have hr := hookParam_hookHeight hc j true (s := hookBottom hc j) (by simpa using h1.le)
  simp only [path]
  rw [show hookBottomHeight hc j = hookHeight G c j (hookBottom hc j) from rfl, hl, hr]

/-- How near to the middle of its hole a side of a loop comes at a height at least. -/
def loopReach (G : ℕ) (j : ℕ) (y : ℝ) : ℝ :=
  29 / 20 * √(1 - ((y + 3 / 2) / loopRise G j) ^ 2)

/-- At the heights of the events neither fan acts. -/
theorem fan_eq_zero_of_mem (j : Fin G) {y : ℝ}
    (hy : y ∈ Icc (hookBottomHeight hc j) (loopTop G j)) : fan G y = 0 :=
  fan_eq_zero G (by linarith [hy.1, (hookBottomHeight_mem hc j).1])
    (by linarith [hy.2, loopTop_le j, four_le_upperLevel G])

/-- The abscissa of a loop between the fans. -/
theorem abscissa_loop_middle (j : Fin G) (e : Bool) {y : ℝ}
    (hy : y ∈ Icc (hookBottomHeight hc j) (loopTop G j)) :
    abscissa hc (.loop j e : PairingBranch G n) y =
      centre j - 29 / 20 * loopProfile (loopParam G j e y) := by
  rw [abscissa_loop hc j e ⟨by linarith [hy.1, (hookBottomHeight_mem hc j).1], hy.2⟩,
    fan_eq_zero_of_mem hc j hy]
  simp only [loopSide, sub_zero, one_mul, zero_mul, add_zero, Bool.false_eq_true, if_false,
    if_true]
  ring

/-- A side of a loop is at its reach from the middle or further. -/
theorem abscissa_loop_false_le (j : Fin G) {y : ℝ}
    (hy : y ∈ Icc (hookBottomHeight hc j) (loopTop G j)) :
    abscissa hc (.loop j false : PairingBranch G n) y ≤ centre j - loopReach G j y ∧
      centre j + loopReach G j y ≤ abscissa hc (.loop j true : PairingBranch G n) y := by
  have hy' : y ∈ Icc (-(3 / 2)) (loopTop G j) :=
    ⟨by linarith [hy.1, (hookBottomHeight_mem hc j).1], hy.2⟩
  have hl := loopParam_mem hy' false
  have hr := loopParam_mem hy' true
  simp only [if_true, Bool.false_eq_true, if_false] at hl hr
  have el := cos_loopParam (G := G) (j := j) false y
  have er := cos_loopParam (G := G) (j := j) true y
  simp only [if_true, Bool.false_eq_true, if_false] at el er
  have al := cos_le_loopProfile hl.2
  have ar := loopProfile_le_cos hr.1
  rw [el] at al
  rw [er] at ar
  rw [abscissa_loop_middle hc j false hy, abscissa_loop_middle hc j true hy, loopReach]
  constructor <;> linarith

/-- High on a loop its sides are exactly at their reach. -/
theorem abscissa_loop_eq_reach (j : Fin G) {y : ℝ} (hy : y ∈ Icc 1 (loopTop G j)) :
    abscissa hc (.loop j false : PairingBranch G n) y = centre j - loopReach G j y ∧
      abscissa hc (.loop j true : PairingBranch G n) y = centre j + loopReach G j y := by
  obtain ⟨hR0, hR1⟩ := loopRise_mem G j
  have hy' : y ∈ Icc (hookBottomHeight hc j) (loopTop G j) :=
    ⟨by linarith [hy.1, (hookBottomHeight_mem hc j).2], hy.2⟩
  have hu : 3 / 4 ≤ (y + 3 / 2) / loopRise G j := by
    rw [le_div_iff₀ (loopRise_pos _)]
    linarith [hy.1]
  have hs : π / 4 ≤ arcsin ((y + 3 / 2) / loopRise G j) := by
    rw [le_arcsin_iff_sin_le' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, sin_pi_div_four]
    refine le_trans ?_ hu
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
  have hs1 : 1 / 4 ≤ arcsin ((y + 3 / 2) / loopRise G j) / π := by
    rw [le_div_iff₀ pi_pos]; linarith
  have hs2 : arcsin ((y + 3 / 2) / loopRise G j) / π ≤ 1 / 2 := by
    rw [div_le_iff₀ pi_pos]; linarith [arcsin_le_pi_div_two ((y + 3 / 2) / loopRise G j)]
  have el := cos_loopParam (G := G) (j := j) false y
  have er := cos_loopParam (G := G) (j := j) true y
  rw [abscissa_loop_middle hc j false hy', abscissa_loop_middle hc j true hy', loopReach,
    loopProfile_mid, loopProfile_mid, el, er]
  · simp only [if_true, Bool.false_eq_true, if_false]
    constructor <;> ring
  all_goals simp only [loopParam, if_true, Bool.false_eq_true, if_false]; linarith

/-- The reach passes the side of the hook at the height of the crossing. -/
theorem loopReach_cross (j : Fin G) (e : Bool) {y : ℝ} (hy : y ∈ Icc (-(3 / 2)) (loopTop G j)) :
    (y < crossHeight G e j → 29 / 20 * crossCos e < loopReach G j y) ∧
      (crossHeight G e j < y → loopReach G j y < 29 / 20 * crossCos e) ∧
      loopReach G j (crossHeight G e j) = 29 / 20 * crossCos e := by
  have hR := loopRise_pos (G := G) (j : ℕ)
  obtain ⟨h0, h1⟩ := loopRatio_mem hy
  set a := crossCos e with ha
  have hc0 : 0 < a ∧ a < 1 := by cases e <;> norm_num [ha, crossCos]
  set u := (y + 3 / 2) / loopRise G j with hu
  set v := √(1 - a ^ 2) with hv
  have hv2 : v ^ 2 = 1 - a ^ 2 := sq_sqrt (by nlinarith)
  have hv0 : 0 ≤ v := sqrt_nonneg _
  have hy' : y = -(3 / 2) + loopRise G j * u := by
    rw [hu, mul_div_cancel₀ _ hR.ne']; ring
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have huv : u < v := by
      rw [crossHeight, ← ha, ← hv, hy'] at h
      exact lt_of_mul_lt_mul_left (by linarith) hR.le
    rw [loopReach, ← hu]
    refine mul_lt_mul_of_pos_left ?_ (by norm_num)
    rw [Real.lt_sqrt hc0.1.le]
    nlinarith
  · have huv : v < u := by
      rw [crossHeight, ← ha, ← hv, hy'] at h
      exact lt_of_mul_lt_mul_left (by linarith) hR.le
    rw [loopReach, ← hu]
    refine mul_lt_mul_of_pos_left ?_ (by norm_num)
    rw [Real.sqrt_lt' hc0.1]
    nlinarith
  · rw [loopReach, crossHeight, ← ha, ← hv,
      show -(3 / 2 : ℝ) + loopRise G j * v + 3 / 2 = loopRise G j * v by ring,
      mul_div_cancel_left₀ _ hR.ne', hv2, sub_sub_cancel, sqrt_sq hc0.1.le]

/-- Between the fans a hook stays within `1/3` of the middle of its hole. -/
theorem abscissa_hook_middle (j : Fin G) (e : Bool) {y : ℝ}
    (hy : y ∈ Icc (hookBottomHeight hc j) (loopTop G j)) :
    abscissa hc (.hook j e : PairingBranch G n) y ∈
      Icc (centre j - 1 / 4) (centre j + 1 / 3) := by
  have h := abscissa_mem hc (PairingBranch.hook j e : PairingBranch G n) (y := y)
    ⟨hy.1, show y ≤ upperLevel G by linarith [hy.2, loopTop_le j, four_le_upperLevel G]⟩
  rw [fan_eq_zero_of_mem hc j hy] at h
  simpa [branchSide, hookSide, sub_eq_add_neg] using h

/-- Above its bottom a hook runs straight up, in front on the left and behind on the right. -/
theorem hook_straight (j : Fin G) (e : Bool) {y : ℝ} (hy : y ∈ Icc (1 / 4) (loopTop G j)) :
    abscissa hc (.hook j e : PairingBranch G n) y =
        (if e then centre j + 1 / 3 else centre j - 1 / 4) ∧
      if e then ((PairingBranch.hook j e : PairingBranch G n).path hc y).2.2 < 0
      else 0 < ((PairingBranch.hook j e : PairingBranch G n).path hc y).2.2 := by
  have hY := four_le_upperLevel G
  have htop := loopTop_le j
  have hy' : y ∈ Icc (hookBottomHeight hc j) (upperLevel G) :=
    ⟨by linarith [hy.1, (hookBottomHeight_mem hc j).2], by linarith [hy.2]⟩
  have hy'' : y ∈ Icc (hookBottomHeight hc j) (loopTop G j) := ⟨hy'.1, hy.2⟩
  set s := hookParam hc j e y with hs
  have hH : hookHeight G c j s = y := hookHeight_hookParam hc j e hy'
  obtain ⟨hs0, hs1⟩ := abs_le.1 (abs_hookHeight_sub_le hc (j : ℕ) s)
  rw [hH] at hs0 hs1
  have hc1 := hc.two_mul_lt
  have ho : 1 / 5 < hookOrdinate G j s := by linarith [hy.1]
  have hw := hookWidth_pos G
  have hfar : 3 / 4 * hookWidth G < |2 * s - 1| := by
    by_contra hh
    have h2 : (2 * s - 1) ^ 2 ≤ (3 / 4 * hookWidth G) ^ 2 := by
      rw [← sq_abs (2 * s - 1)]; exact pow_le_pow_left₀ (abs_nonneg _) (not_lt.1 hh) 2
    have hG : upperLevel G * hookWidth G ^ 2 ≤ 1 / 4 := by
      rw [upperLevel, hookWidth, div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) G]
    obtain ⟨a0, a1⟩ := stagger_mem G j
    simp only [hookOrdinate] at ho
    nlinarith [sq_nonneg (2 * s - 1)]
  have hsign :
      if e then 3 / 4 * hookWidth G < 2 * s - 1 else 2 * s - 1 < -(3 / 4 * hookWidth G) := by
    obtain ⟨hm0, hm1⟩ := abs_lt.1 (abs_hookBottom_lt hc j)
    have hmem := hookParam_mem hc j e y
    rw [← hs] at hmem
    rcases lt_abs.1 hfar with h | h <;> cases e <;>
      simp only [if_true, Bool.false_eq_true, if_false, Set.mem_Icc] at hmem ⊢ <;>
      linarith [hmem.1, hmem.2]
  have hd : hookDepth G j s = -(2 * ((2 * s - 1) / √((2 * s - 1) ^ 2 + hookWidth G ^ 2))) := by
    rw [hookDepth, smoothStep_of_le (by linarith) (show hookOrdinate G j s ≤ 3 / 4 * upperLevel G by
      linarith [hy.2]), sub_zero, mul_one]
  have hpos : 0 < √((2 * s - 1) ^ 2 + hookWidth G ^ 2) := by positivity
  rw [abscissa_hook hc j e hy', fan_eq_zero_of_mem hc j hy'', ← hs]
  simp only [path, ← hs, show (hook G n j s).2.2 = hookDepth G j s from rfl, hd]
  cases e <;> simp only [if_true, Bool.false_eq_true, if_false] at hsign ⊢ <;> refine ⟨?_, ?_⟩
  · rw [hookProfile, loopProfile_of_le]
    · simp [hookSide, sub_eq_add_neg]
    · have : (2 * s - 1) / hookWidth G ≤ -(3 / 4) := by rw [div_le_iff₀ hw]; linarith
      linarith
  · have : (2 * s - 1) / √((2 * s - 1) ^ 2 + hookWidth G ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hpos
    linarith
  · rw [hookProfile, loopProfile_of_ge]
    · simp [hookSide]
    · have : 3 / 4 ≤ (2 * s - 1) / hookWidth G := by rw [le_div_iff₀ hw]; linarith
      linarith
  · have : 0 < (2 * s - 1) / √((2 * s - 1) ^ 2 + hookWidth G ^ 2) := div_pos (by linarith) hpos
    linarith

/-- Below its left crossing the left side of a loop is left of the hook; its right side is there
up to the top. -/
theorem abscissa_loop_hook (j : Fin G) (e : Bool) {y : ℝ}
    (hy : y ∈ Icc (hookBottomHeight hc j) (loopTop G j))
    (h : y < crossHeight G false j ∨ e = true) :
    abscissa hc (.loop j false : PairingBranch G n) y <
      abscissa hc (.hook j e : PairingBranch G n) y := by
  have hl := (abscissa_loop_false_le (n := n) hc j hy).1
  have hh := (abscissa_hook_middle (n := n) hc j e hy).1
  by_cases hlt : y < crossHeight G false j
  · have := (loopReach_cross j false
      ⟨by linarith [hy.1, (hookBottomHeight_mem hc j).1], hy.2⟩).1 hlt
    norm_num [crossCos] at this
    linarith
  · obtain rfl : e = true := h.resolve_left hlt
    have h3 := (event_mem hc j).2.2.1.1
    simp only [event] at h3
    rw [(hook_straight (n := n) hc j true ⟨by linarith, hy.2⟩).1]
    simp only [if_true]
    have : 0 ≤ loopReach G j y := by unfold loopReach; positivity
    linarith

/-- Below its right crossing the right side of a loop is right of the hook; the left side of the
hook is left of it up to the top. -/
theorem abscissa_hook_loop (j : Fin G) (e : Bool) {y : ℝ}
    (hy : y ∈ Icc (hookBottomHeight hc j) (loopTop G j))
    (h : y < crossHeight G true j ∨ e = false) :
    abscissa hc (.hook j e : PairingBranch G n) y <
      abscissa hc (.loop j true : PairingBranch G n) y := by
  have hl := (abscissa_loop_false_le (n := n) hc j hy).2
  have hh := (abscissa_hook_middle (n := n) hc j e hy).2
  by_cases hlt : y < crossHeight G true j
  · have := (loopReach_cross j true ⟨by linarith [hy.1, (hookBottomHeight_mem hc j).1], hy.2⟩).1 hlt
    norm_num [crossCos] at this
    linarith
  · obtain rfl : e = false := h.resolve_left hlt
    have h2 := (event_mem hc j).2.1.1
    simp only [event] at h2
    rw [(hook_straight (n := n) hc j false ⟨by linarith, hy.2⟩).1]
    simp only [Bool.false_eq_true, if_false]
    have : 0 ≤ loopReach G j y := by unfold loopReach; positivity
    linarith

/-- Above the left crossing the loop is inside the hook on the left. -/
theorem abscissa_hook_lt_loop_of_gt (j : Fin G) {y : ℝ}
    (hy : y ∈ Ioc (crossHeight G false j) (loopTop G j)) :
    abscissa hc (.hook j false : PairingBranch G n) y <
      abscissa hc (.loop j false : PairingBranch G n) y := by
  have h3 := (event_mem hc j).2.2.1.1
  simp only [event] at h3
  have h1 : y ∈ Icc 1 (loopTop G j) := ⟨by linarith [hy.1], hy.2⟩
  rw [(abscissa_loop_eq_reach hc j h1).1, (hook_straight hc j false ⟨by linarith [h1.1], hy.2⟩).1]
  have := (loopReach_cross j false ⟨by linarith [h1.1], hy.2⟩).2.1 hy.1
  norm_num [crossCos] at this ⊢
  linarith

/-- Above the right crossing the loop is inside the hook on the right. -/
theorem abscissa_loop_lt_hook_of_gt (j : Fin G) {y : ℝ}
    (hy : y ∈ Ioc (crossHeight G true j) (loopTop G j)) :
    abscissa hc (.loop j true : PairingBranch G n) y <
      abscissa hc (.hook j true : PairingBranch G n) y := by
  have h2 := (event_mem hc j).2.1.1
  simp only [event] at h2
  have h1 : y ∈ Icc 1 (loopTop G j) := ⟨by linarith [hy.1], hy.2⟩
  rw [(abscissa_loop_eq_reach hc j h1).2, (hook_straight hc j true ⟨by linarith [h1.1], hy.2⟩).1]
  have := (loopReach_cross j true ⟨by linarith [h1.1], hy.2⟩).2.1 hy.1
  norm_num [crossCos] at this ⊢
  linarith

/-- At a crossing the hook is over or under the side of the loop. -/
theorem abscissa_cross (j : Fin G) (e : Bool) :
    abscissa hc (.loop j e : PairingBranch G n) (crossHeight G e j) =
      abscissa hc (.hook j e : PairingBranch G n) (crossHeight G e j) := by
  obtain ⟨-, h2, h3, h4⟩ := event_mem hc j
  simp only [event] at h2 h3 h4
  have hy : crossHeight G e j ∈ Icc 1 (loopTop G j) := by
    cases e <;> constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1]
  have hr := (loopReach_cross j e ⟨by linarith [hy.1], hy.2⟩).2.2
  rw [(hook_straight hc j e ⟨by linarith [hy.1], hy.2⟩).1]
  cases e
  · rw [(abscissa_loop_eq_reach hc j hy).1, hr]
    norm_num [crossCos]
  · rw [(abscissa_loop_eq_reach hc j hy).2, hr]
    norm_num [crossCos]

end SkeinStructure.GraphBasis.Pairing

end
