/-
A real replacement of a clasper with a node.
-/
import Canon.Lemmas.ComplementaryLemmas.Clasper.ArmCoordinates

/-!
# Replacing a clasper with one node and three leaves

The plane clasper made of a node and three leaves is replaced by three basic claspers, whose first
leaves form the Borromean rings near the node.

## Main definitions

* `ComplementaryLemmas.NodeReplacement.nodeClasper`: the clasper, in `ℂ × ℝ`.
* `ComplementaryLemmas.NodeReplacement.nodeReplacement`: its replacement by basic claspers.
-/

noncomputable section

open Set Clasper

namespace ComplementaryLemmas.NodeReplacement

open ThinClasper ThreeArms

/-- `ℂ × ℝ` has real dimension `3`, as an instance inside this namespace. -/
local instance fact_finrank : Fact (Module.finrank ℝ (ℂ × ℝ) = 3) := ⟨PlaneClasper.finrank_eq_three⟩

/-- The first arm goes to the right. -/
def rightArm : Arm where
  dir := 1
  norm_dir := norm_one
  shift := 0
  side := 0
  long := 2
  wide := 1
  ext := 0
  ext_nonneg := le_rfl
  long_pos := two_pos
  wide_pos := one_pos
  side_le := by norm_num
  far := by norm_num

/-- The second arm goes upwards. -/
def upArm : Arm where
  dir := Complex.I
  norm_dir := Complex.norm_I
  shift := 0
  side := 0
  long := 2
  wide := 1
  ext := 0
  ext_nonneg := le_rfl
  long_pos := two_pos
  wide_pos := one_pos
  side_le := by norm_num
  far := by norm_num

/-- The third arm goes downwards. -/
def downArm : Arm where
  dir := -Complex.I
  norm_dir := by rw [norm_neg, Complex.norm_I]
  shift := -5
  side := 0
  long := 2
  wide := 1
  ext := 5 / 2
  ext_nonneg := by norm_num
  long_pos := two_pos
  wide_pos := one_pos
  side_le := by norm_num
  far := by norm_num

/-- The coordinates of the first arm map: the surface lies in the plane. -/
def rightCoord : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ) := ⟨fun v => (2 * v.1, v.2.1, v.2.2), by fun_prop⟩

/-- The first coordinates, one by one. -/
theorem rightCoord_eq {f l n x y z : ℝ} :
    rightCoord (f, l, n) = (x, y, z) ↔ 2 * f = x ∧ l = y ∧ n = z := by
  rw [← Prod.mk.injEq, ← Prod.mk.injEq]
  rfl

/-- The first arm map. -/
def rightMap : ArmMap rightArm (borromeanLeaf 0) (borromeanEdge 0) :=
  .ofCoord rightCoord 0 0
    (by
      rintro ⟨f, l, n⟩ - ⟨f', l', n'⟩ - h
      obtain ⟨h1, rfl, rfl⟩ := rightCoord_eq.1 h
      rw [mul_left_cancel₀ two_ne_zero h1])
    (by norm_num [rightArm])
    (fun f l n _ => by
      rw [rightCoord_eq]
      simp [rightArm])
    (fun x y z => by
      constructor
      · rintro ⟨h1, h2, h3⟩
        have h1 : z = 0 := h1
        have h2 : 81 / 100 ≤ x ^ 2 / 4 + y ^ 2 := h2
        have h3 : x ^ 2 / 4 + y ^ 2 ≤ 1 := h3
        exact ⟨x / 2, y, by linarith, by linarith, rightCoord_eq.2 ⟨by ring, rfl, h1.symm⟩⟩
      · rintro ⟨f, l, h2, h3, h⟩
        obtain ⟨rfl, rfl, rfl⟩ := rightCoord_eq.1 h
        refine ⟨rfl, ?_, ?_⟩
        · show _ ≤ (2 * f) ^ 2 / 4 + l ^ 2
          linarith
        · show (2 * f) ^ 2 / 4 + l ^ 2 ≤ _
          linarith)
    (by
      rintro x y z ⟨h1, h2, h3⟩
      have h1 : z = 0 := h1
      have h3 : x ^ 2 / 4 + y ^ 2 ≤ 1 := h3
      exact ⟨by nlinarith [sq_nonneg y], by rw [h1]; norm_num⟩)
    (fun x y z => by
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        have h1 : z = 0 := h1
        have h2 : |y| ≤ 1 / 4 := h2
        have h3 : 0 ≤ x := h3
        have h4 : 1 ≤ x ^ 2 / 4 + y ^ 2 := h4
        have h5 : x ^ 2 + y ^ 2 ≤ 9 := norm_space_le_iff.1 h5
        have h6 := abs_le.1 h2
        have h7 : x ≤ 3 := by nlinarith [sq_nonneg y]
        have h8 : 1 ≤ x := by nlinarith
        refine ⟨⟨h5, by rw [h1]; norm_num⟩, x / 2, y, h2, by linarith, ?_, by linarith, ?_,
          rightCoord_eq.2 ⟨by ring, rfl, h1.symm⟩⟩ <;> simp only [rightArm]
        · linarith
        · nlinarith
      · rintro ⟨⟨h7, -⟩, f, l, h2, h3, -, h5, -, h⟩
        obtain ⟨rfl, rfl, rfl⟩ := rightCoord_eq.1 h
        refine ⟨rfl, h2, ?_, ?_, norm_space_le_iff.2 h7⟩
        · show 0 ≤ 2 * f
          linarith
        · show 1 ≤ (2 * f) ^ 2 / 4 + l ^ 2
          linarith)
    (fun f l x y z h2 h3 h4 h => by
      obtain ⟨rfl, rfl, rfl⟩ := rightCoord_eq.1 h
      have h4 : 0 + 2 * f ≤ 5 / 2 := h4
      have h5 := abs_le.1 h2
      exact ⟨by nlinarith, by norm_num⟩)

/-- How far the second surface has turned from the vertical plane into the plane of the disc. -/
def turned (f : ℝ) : ℝ := max 0 (min 1 (4 * f - 4))

/-- Near the leaf the second surface has not turned. -/
theorem turned_of_le {f : ℝ} (h : f ≤ 1) : turned f = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- In between the second surface turns evenly. -/
theorem turned_of_mem {f : ℝ} (h : 1 ≤ f) (h1 : f ≤ 5 / 4) : turned f = 4 * f - 4 := by
  rw [turned, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Outside the disc the second surface lies in its plane. -/
theorem turned_of_ge {f : ℝ} (h : 5 / 4 ≤ f) : turned f = 1 := by
  rw [turned, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The coordinates of the second arm map: the surface turns about the axis of the arm. -/
def upCoord : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ) :=
  ⟨fun v => (-(turned v.1 * v.2.1) + (1 - turned v.1) * v.2.2, 2 * v.1,
    (1 - turned v.1) * v.2.1 + turned v.1 * v.2.2), by unfold turned; fun_prop⟩

/-- The second coordinates, one by one. -/
theorem upCoord_eq {f l n x y z : ℝ} :
    upCoord (f, l, n) = (x, y, z) ↔ -(turned f * l) + (1 - turned f) * n = x ∧ 2 * f = y ∧
      (1 - turned f) * l + turned f * n = z := by
  rw [← Prod.mk.injEq, ← Prod.mk.injEq]
  rfl

/-- The second arm map. -/
def upMap : ArmMap upArm (borromeanLeaf 1) (borromeanEdge 1) :=
  .ofCoord upCoord 0 0
    (by
      rintro ⟨f, l, n⟩ - ⟨f', l', n'⟩ - h
      obtain ⟨h1, h2, h3⟩ := upCoord_eq.1 h
      obtain rfl := mul_left_cancel₀ two_ne_zero h2
      set t := turned f
      have h4 : (t ^ 2 + (1 - t) ^ 2) * (l - l') = 0 := by linear_combination -t * h1 + (1 - t) * h3
      have h5 : (t ^ 2 + (1 - t) ^ 2) * (n - n') = 0 := by linear_combination (1 - t) * h1 + t * h3
      have h6 : t ^ 2 + (1 - t) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (2 * t - 1)]
      rw [sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left h6),
        sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left h6)])
    (by norm_num [upArm])
    (fun f l n h => by
      have h : 5 / 2 ≤ 0 + 2 * f := h
      rw [upCoord_eq, turned_of_ge (by linarith)]
      simp [upArm])
    (fun x y z => by
      constructor
      · rintro ⟨h1, h2, h3⟩
        have h1 : x = 0 := h1
        have h2 : 81 / 100 ≤ y ^ 2 / 4 + z ^ 2 := h2
        have h3 : y ^ 2 / 4 + z ^ 2 ≤ 1 := h3
        refine ⟨y / 2, z, by linarith, by linarith, upCoord_eq.2 ?_⟩
        rw [turned_of_le (by nlinarith [sq_nonneg z]), h1]
        exact ⟨by ring, by ring, by ring⟩
      · rintro ⟨f, l, h2, h3, h⟩
        rw [upCoord_eq, turned_of_le (by nlinarith [sq_nonneg l])] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨?_, ?_, ?_⟩
        · show -(0 * l) + (1 - 0) * 0 = (0 : ℝ)
          ring
        · show _ ≤ (2 * f) ^ 2 / 4 + ((1 - 0) * l + 0 * 0) ^ 2
          linarith
        · show (2 * f) ^ 2 / 4 + ((1 - 0) * l + 0 * 0) ^ 2 ≤ _
          linarith)
    (by
      rintro x y z ⟨h1, h2, h3⟩
      have h1 : x = 0 := h1
      have h3 : y ^ 2 / 4 + z ^ 2 ≤ 1 := h3
      exact ⟨by rw [h1]; nlinarith [sq_nonneg z], abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩)
    (fun x y z => by
      constructor
      · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, t, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩)
        · have h1 : x = 0 := h1
          have h2 : |z| ≤ 1 / 4 := h2
          have h3 : 0 ≤ y := h3
          have h4 : y ≤ 2 := h4
          have h5 : 1 ≤ y ^ 2 / 4 + z ^ 2 := h5
          have h6 := abs_le.1 h2
          have h7 : 1 ≤ y := by nlinarith
          refine ⟨⟨by rw [h1]; nlinarith, h2.trans (by norm_num)⟩, y / 2, z, h2, by linarith, ?_,
            by linarith, ?_, upCoord_eq.2 ?_⟩
          · show y / 2 ≤ 7 / 2 + 0
            linarith
          · show 1 ≤ (y / 2 - (4 + 0)) ^ 2 + z ^ 2
            nlinarith
          · rw [turned_of_le (by linarith), h1]
            exact ⟨by ring, by ring, by ring⟩
        · have h1 : 2 ≤ y := h1
          have h2 : y ≤ 5 / 2 := h2
          have h4 : x = -(2 * (y - 2) * t) := h4
          have h5 : z = (1 - 2 * (y - 2)) * t := h5
          have h6 := abs_le.1 h3
          have h7 : t ^ 2 ≤ 1 / 16 := by nlinarith
          have h8 : (2 * (y - 2)) ^ 2 ≤ 1 := by nlinarith
          have h9 : (1 - 2 * (y - 2)) ^ 2 ≤ 1 := by nlinarith
          have h10 : x ^ 2 ≤ 1 / 16 := by
            rw [h4, neg_sq, mul_pow]
            nlinarith [sq_nonneg t]
          have h11 : z ^ 2 ≤ 1 / 16 := by
            rw [h5, mul_pow]
            nlinarith [sq_nonneg t]
          refine ⟨⟨by nlinarith, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩, y / 2, t, h3,
            by linarith, ?_, by nlinarith, ?_, upCoord_eq.2 ?_⟩
          · show y / 2 ≤ 7 / 2 + 0
            linarith
          · show 1 ≤ (y / 2 - (4 + 0)) ^ 2 + t ^ 2
            nlinarith
          · rw [turned_of_mem (by linarith) (by linarith), h4, h5]
            exact ⟨by ring, by ring, by ring⟩
        · have h1 : z = 0 := h1
          have h2 : |x| ≤ 1 / 4 := h2
          have h3 : 5 / 2 ≤ y := h3
          have h4 : x ^ 2 + y ^ 2 ≤ 9 := norm_space_le_iff.1 h4
          have h5 : y ≤ 3 := by nlinarith [sq_nonneg x]
          refine ⟨⟨h4, by rw [h1]; norm_num⟩, y / 2, -x, by rwa [abs_neg], by linarith, ?_,
            by nlinarith, ?_, upCoord_eq.2 ?_⟩
          · show y / 2 ≤ 7 / 2 + 0
            linarith
          · show 1 ≤ (y / 2 - (4 + 0)) ^ 2 + (-x) ^ 2
            nlinarith
          · rw [turned_of_ge (by linarith), h1]
            exact ⟨by ring, by ring, by ring⟩
      · rintro ⟨⟨h7, -⟩, f, l, h2, h3, -, h5, -, h⟩
        rw [upCoord_eq] at h
        rcases le_total f 1 with h8 | h8
        · rw [turned_of_le h8] at h
          obtain ⟨hx, hy, hz⟩ := h
          have hz : l = z := by linarith
          subst hz
          subst hy
          refine .inl ⟨?_, h2, ?_, ?_, ?_⟩
          · show x = 0
            linarith
          · show 0 ≤ 2 * f
            linarith
          · show 2 * f ≤ 2
            linarith
          · show 1 ≤ (2 * f) ^ 2 / 4 + l ^ 2
            linarith
        rcases le_total f (5 / 4) with h9 | h9
        · rw [turned_of_mem h8 h9] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine .inr (.inl ⟨?_, ?_, l, h2, ?_, ?_⟩)
          · show 2 ≤ 2 * f
            linarith
          · show 2 * f ≤ 5 / 2
            linarith
          · show -((4 * f - 4) * l) + (1 - (4 * f - 4)) * 0 = -(2 * (2 * f - 2) * l)
            ring
          · show (1 - (4 * f - 4)) * l + (4 * f - 4) * 0 = (1 - 2 * (2 * f - 2)) * l
            ring
        · rw [turned_of_ge h9] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine .inr (.inr ⟨?_, ?_, ?_, norm_space_le_iff.2 h7⟩)
          · show (1 - 1) * l + 1 * 0 = (0 : ℝ)
            ring
          · show |-(1 * l) + (1 - 1) * 0| ≤ 1 / 4
            rwa [one_mul, mul_zero, add_zero, abs_neg]
          · show 5 / 2 ≤ 2 * f
            linarith)
    (fun f l x y z h2 h3 h4 h => by
      obtain ⟨rfl, rfl, rfl⟩ := upCoord_eq.1 h
      have h4 : 0 + 2 * f ≤ 5 / 2 := h4
      have h5 := abs_le.1 h2
      have h6 : 0 ≤ turned f := le_max_left _ _
      have h7 : turned f ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have h8 : |turned f * l| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_nonneg h6]
        nlinarith [abs_nonneg l]
      have h9 := abs_le.1 h8
      exact ⟨by nlinarith, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩)

/-- Where the third surface runs behind the plane of its leaf: it goes down, under the other leaves,
and comes back to the plane of the disc. -/
def back (F n : ℝ) : ℝ :=
  -max 0 (min (5 / 2) (F - 5 / 2)) - max 0 (F - 15 / 2) +
    (1 - 4 / 5 * max 0 (min (5 / 2) (F - 5 / 2))) * n

/-- The height of the third surface. -/
def height (F n : ℝ) : ℝ := min F (5 / 2) - max 0 (min (5 / 2) (F - 5)) + n

/-- The first straight part of the third surface goes up. -/
theorem down_one {F : ℝ} (n : ℝ) (h1 : F ≤ 5 / 2) : back F n = n ∧ height F n = F + n := by
  unfold back height
  constructor
  · rw [max_eq_left ((min_le_right _ _).trans (by linarith)), max_eq_left (by linarith)]
    ring
  · rw [min_eq_left h1, max_eq_left ((min_le_right _ _).trans (by linarith))]
    ring

/-- The second straight part of the third surface passes over the node. -/
theorem down_two {F : ℝ} (n : ℝ) (h1 : 5 / 2 ≤ F) (h2 : F ≤ 5) :
    back F n = -(F - 5 / 2) + (1 - 4 / 5 * (F - 5 / 2)) * n ∧ height F n = 5 / 2 + n := by
  unfold back height
  constructor
  · rw [min_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h1, max_eq_left ((min_le_right _ _).trans (by linarith))]
    ring

/-- The third straight part of the third surface comes down to the plane of the disc. -/
theorem down_three {F : ℝ} (n : ℝ) (h2 : 5 ≤ F) (h3 : F ≤ 15 / 2) :
    back F n = -(5 / 2) - n ∧ height F n = 15 / 2 - F + n := by
  unfold back height
  constructor
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num), max_eq_left (by linarith)]
    ring
  · rw [min_eq_right (by linarith), min_eq_right (by linarith), max_eq_right (by linarith)]
    ring

/-- The last straight part of the third surface lies in the plane of the disc. -/
theorem down_four {F : ℝ} (n : ℝ) (h3 : 15 / 2 ≤ F) : back F n = 5 - F - n ∧ height F n = n := by
  unfold back height
  constructor
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num), max_eq_right (by linarith)]
    ring
  · rw [min_eq_right (by linarith), min_eq_left (by linarith), max_eq_right (by norm_num)]
    ring

/-- The four straight parts of the third surface. -/
theorem down_cases (F n : ℝ) : F ≤ 5 / 2 ∧ back F n = n ∧ height F n = F + n ∨
    (5 / 2 ≤ F ∧ F ≤ 5 ∧ back F n = -(F - 5 / 2) + (1 - 4 / 5 * (F - 5 / 2)) * n ∧
      height F n = 5 / 2 + n) ∨
    (5 ≤ F ∧ F ≤ 15 / 2 ∧ back F n = -(5 / 2) - n ∧ height F n = 15 / 2 - F + n) ∨
    (15 / 2 ≤ F ∧ back F n = 5 - F - n ∧ height F n = n) := by
  rcases le_total F (5 / 2) with h1 | h1
  · exact .inl ⟨h1, down_one n h1⟩
  rcases le_total F 5 with h2 | h2
  · exact .inr (.inl ⟨h1, h2, down_two n h1 h2⟩)
  rcases le_total F (15 / 2) with h3 | h3
  · exact .inr (.inr (.inl ⟨h2, h3, down_three n h2 h3⟩))
  · exact .inr (.inr (.inr ⟨h3, down_four n h3⟩))

/-- The thin strip about the path of the third surface does not meet itself. -/
theorem eq_of_back_height {F F' n n' : ℝ} (hn : |n| ≤ 1 / 100) (hn' : |n'| ≤ 1 / 100)
    (h1 : back F n = back F' n') (h2 : height F n = height F' n') : F = F' := by
  wlog hF : F ≤ F' generalizing F F' n n'
  · exact (this hn' hn h1.symm h2.symm (le_of_not_ge hF)).symm
  by_contra hne
  have hlt := lt_of_le_of_ne hF hne
  have a1 := abs_le.1 hn
  have a2 := abs_le.1 hn'
  rcases down_cases F n with ⟨b1, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b3, b4⟩ <;>
    rcases down_cases F' n' with ⟨c1, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ |
      ⟨c1, c3, c4⟩ <;>
    rw [b3, c3] at h1 <;> rw [b4, c4] at h2
  · linarith
  · nlinarith
  · linarith
  · linarith
  · linarith
  · nlinarith
  · nlinarith
  all_goals linarith

/-- The coordinates of the third arm map. -/
def downCoord : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ) :=
  ⟨fun v => (v.2.1, back (2 * v.1) v.2.2, height (2 * v.1) v.2.2), by unfold back height; fun_prop⟩

/-- The third coordinates, one by one. -/
theorem downCoord_eq {f l n x y z : ℝ} :
    downCoord (f, l, n) = (x, y, z) ↔ l = x ∧ back (2 * f) n = y ∧ height (2 * f) n = z := by
  rw [← Prod.mk.injEq, ← Prod.mk.injEq]
  rfl

/-- The point at the distance `F` along the third edge and `x` across belongs to its image. -/
theorem exists_down {F x y z : ℝ} (hx : |x| ≤ 1 / 4) (h1 : 1 ≤ F) (h2 : F ≤ 8)
    (h3 : 1 ≤ x ^ 2 + F ^ 2 / 4) (h : back F 0 = y ∧ height F 0 = z) :
    ∃ f l, |l| ≤ 1 / 4 ∧ 1 / 2 ≤ f ∧ f ≤ 7 / 2 + 5 / 2 ∧ 1 ≤ f ^ 2 + l ^ 2 ∧
      1 ≤ (f - (4 + 5 / 2)) ^ 2 + l ^ 2 ∧ downCoord (f, l, 0) = (x, y, z) := by
  refine ⟨F / 2, x, hx, by linarith, by linarith, by linarith, by nlinarith [sq_nonneg x],
    downCoord_eq.2 ⟨rfl, ?_⟩⟩
  rw [mul_div_cancel₀ _ two_ne_zero]
  exact h

/-- The picture of the third edge lies in its image. -/
theorem down_edge {x y z : ℝ} (h : space (x, y, z) ∈ borromeanEdge 2) :
    (x ^ 2 + y ^ 2 ≤ 9 ∧ |z| ≤ 3) ∧ ∃ f l, |l| ≤ 1 / 4 ∧ 1 / 2 ≤ f ∧ f ≤ 7 / 2 + 5 / 2 ∧
      1 ≤ f ^ 2 + l ^ 2 ∧ 1 ≤ (f - (4 + 5 / 2)) ^ 2 + l ^ 2 ∧ downCoord (f, l, 0) = (x, y, z) := by
  obtain ⟨h1, h⟩ := h
  have h1 : |x| ≤ 1 / 4 := h1
  have h6 := abs_le.1 h1
  have h7 : x ^ 2 ≤ 1 / 16 := by nlinarith
  rcases h with ⟨h2, h3, h4, h5⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
  · have h2 : y = 0 := h2
    have h3 : 0 ≤ z := h3
    have h4 : z ≤ 5 / 2 := h4
    have h5 : 1 ≤ x ^ 2 + z ^ 2 / 4 := h5
    refine ⟨⟨by rw [h2]; linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩,
      exists_down h1 (by nlinarith) (by linarith) h5 ?_⟩
    rw [(down_one 0 h4).1, (down_one 0 h4).2]
    exact ⟨h2.symm, add_zero z⟩
  · have h2 : z = 5 / 2 := h2
    have h3 : -5 / 2 ≤ y := h3
    have h4 : y ≤ 0 := h4
    refine ⟨⟨by nlinarith, by rw [h2]; norm_num⟩, exists_down (F := 5 / 2 - y) h1 (by linarith)
      (by linarith) (by nlinarith [sq_nonneg x]) ?_⟩
    obtain ⟨h8, h9⟩ := down_two (F := 5 / 2 - y) 0 (by linarith) (by linarith)
    rw [h8, h9]
    constructor <;> linarith
  · have h2 : y = -5 / 2 := h2
    have h3 : 0 ≤ z := h3
    have h4 : z ≤ 5 / 2 := h4
    refine ⟨⟨by rw [h2]; linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩, exists_down
      (F := 15 / 2 - z) h1 (by linarith) (by linarith) (by nlinarith [sq_nonneg x]) ?_⟩
    obtain ⟨h8, h9⟩ := down_three (F := 15 / 2 - z) 0 (by linarith) (by linarith)
    rw [h8, h9]
    constructor <;> linarith
  · have h2 : z = 0 := h2
    have h3 : y ≤ -5 / 2 := h3
    have h4 : x ^ 2 + y ^ 2 ≤ 9 := norm_space_le_iff.1 h4
    have h8 : -3 ≤ y := by nlinarith [sq_nonneg x]
    refine ⟨⟨h4, by rw [h2]; norm_num⟩, exists_down (F := 5 - y) h1 (by linarith) (by linarith)
      (by nlinarith [sq_nonneg x]) ?_⟩
    obtain ⟨h8, h9⟩ := down_four (F := 5 - y) 0 (by linarith)
    rw [h8, h9]
    constructor <;> linarith

/-- The image of the third edge lies in its picture. -/
theorem edge_down {f l x y z : ℝ} (h7 : x ^ 2 + y ^ 2 ≤ 9) (h2 : |l| ≤ 1 / 4) (h3 : 1 / 2 ≤ f)
    (h5 : 1 ≤ f ^ 2 + l ^ 2) (h : downCoord (f, l, 0) = (x, y, z)) :
    space (x, y, z) ∈ borromeanEdge 2 := by
  obtain ⟨rfl, hy, hz⟩ := downCoord_eq.1 h
  refine ⟨h2, ?_⟩
  rcases down_cases (2 * f) 0 with ⟨b1, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ |
    ⟨b1, b3, b4⟩ <;> rw [b3] at hy <;> rw [b4] at hz
  · refine .inl ⟨hy.symm, ?_, ?_, ?_⟩
    · show 0 ≤ z
      linarith
    · show z ≤ 5 / 2
      linarith
    · show 1 ≤ l ^ 2 + z ^ 2 / 4
      rw [← hz]
      linarith
  · refine .inr (.inl ⟨?_, ?_, ?_⟩)
    · show z = 5 / 2
      linarith
    · show -5 / 2 ≤ y
      linarith
    · show y ≤ 0
      linarith
  · refine .inr (.inr (.inl ⟨?_, ?_, ?_⟩))
    · show y = -5 / 2
      linarith
    · show 0 ≤ z
      linarith
    · show z ≤ 5 / 2
      linarith
  · refine .inr (.inr (.inr ⟨hz.symm, ?_, norm_space_le_iff.2 h7⟩))
    show y ≤ -5 / 2
    linarith

/-- The image of the third leaf is its picture. -/
theorem down_leaf {x y z : ℝ} : space (x, y, z) ∈ borromeanLeaf 2 ↔
    ∃ f l, 81 / 100 ≤ f ^ 2 + l ^ 2 ∧ f ^ 2 + l ^ 2 ≤ 1 ∧ downCoord (f, l, 0) = (x, y, z) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h1 : y = 0 := h1
    have h2 : 81 / 100 ≤ z ^ 2 / 4 + x ^ 2 := h2
    have h3 : z ^ 2 / 4 + x ^ 2 ≤ 1 := h3
    refine ⟨z / 2, x, by linarith, by linarith, downCoord_eq.2 ⟨rfl, ?_⟩⟩
    rw [mul_div_cancel₀ _ two_ne_zero]
    have h4 := down_one (F := z) 0 (by nlinarith [sq_nonneg x])
    exact ⟨h4.1.trans h1.symm, h4.2.trans (add_zero z)⟩
  · rintro ⟨f, l, h2, h3, h⟩
    obtain ⟨rfl, rfl, rfl⟩ := downCoord_eq.1 h
    have h4 := down_one (F := 2 * f) 0 (by nlinarith [sq_nonneg l])
    rw [h4.1, h4.2]
    refine ⟨rfl, ?_, ?_⟩
    · show _ ≤ (2 * f + 0) ^ 2 / 4 + l ^ 2
      linarith
    · show (2 * f + 0) ^ 2 / 4 + l ^ 2 ≤ _
      linarith

/-- The third arm map. -/
def downMap : ArmMap downArm (borromeanLeaf 2) (borromeanEdge 2) :=
  .ofCoord downCoord 0 (-1)
    (by
      rintro ⟨f, l, n⟩ ⟨hn, -⟩ ⟨f', l', n'⟩ ⟨hn', -⟩ h
      obtain ⟨rfl, h1, h2⟩ := downCoord_eq.1 h
      obtain rfl := mul_left_cancel₀ two_ne_zero (eq_of_back_height hn hn' h1 h2)
      rw [add_left_cancel h2])
    (by norm_num [downArm])
    (fun f l n h => by
      have h : 5 / 2 ≤ -5 + 2 * f := h
      obtain ⟨h8, h9⟩ := down_four (F := 2 * f) n (by linarith)
      rw [downCoord_eq, h8, h9]
      refine ⟨by simp [downArm], ?_, rfl⟩
      simp [downArm]
      ring)
    (fun _ _ _ => down_leaf)
    (by
      rintro x y z ⟨h1, h2, h3⟩
      have h1 : y = 0 := h1
      have h3 : z ^ 2 / 4 + x ^ 2 ≤ 1 := h3
      exact ⟨by rw [h1]; nlinarith [sq_nonneg z], abs_le.2 ⟨by nlinarith [sq_nonneg x], by
        nlinarith [sq_nonneg x]⟩⟩)
    (fun x y z => ⟨down_edge, fun ⟨⟨h7, _⟩, f, l, h2, h3, _, h5, _, h⟩ => edge_down h7 h2 h3 h5 h⟩)
    (fun f l x y z h2 h3 h4 h => by
      obtain ⟨rfl, hy, hz⟩ := downCoord_eq.1 h
      have h4 : -5 + 2 * f ≤ 5 / 2 := h4
      have h5 := abs_le.1 h2
      have h6 : l ^ 2 ≤ 1 / 16 := by nlinarith
      have h7 : -(5 / 2) ≤ y ∧ y ≤ 0 ∧ 0 ≤ z ∧ z ≤ 5 / 2 := by
        rcases down_cases (2 * f) 0 with ⟨b1, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ |
          ⟨b1, b3, b4⟩ <;> rw [b3] at hy <;> rw [b4] at hz <;>
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      exact ⟨by nlinarith, abs_le.2 ⟨by linarith, by linarith⟩⟩)

/-- The first two basic claspers are disjoint. -/
theorem rightCoord_ne_upCoord : ∀ v ∈ body 0, ∀ v' ∈ body 0, rightCoord v ≠ upCoord v' := by
  rintro ⟨f, l, n⟩ ⟨h1, h2, -, -, h3, -⟩ ⟨f', l', n'⟩ ⟨h1', h2', -⟩ h
  obtain ⟨hx, hy, hz⟩ := upCoord_eq.1 h.symm
  have h1 := abs_le.1 (show |n| ≤ 1 / 100 from h1)
  have h2 : (17 / 20) ^ 2 ≤ f ^ 2 + l ^ 2 := h2
  have h3 := abs_le.1 (show |l| ≤ 21 / 20 from h3)
  have h2' : (17 / 20) ^ 2 ≤ f' ^ 2 + l' ^ 2 := h2'
  have hy : 2 * f' = l := hy
  rw [turned_of_le (by linarith)] at hz
  have hz : (1 - 0) * l' + 0 * n' = n := hz
  have h4 : l' ^ 2 ≤ 1 / 100 := by
    rw [show l' = n by linarith]
    nlinarith
  nlinarith

/-- The first and the last basic clasper are disjoint. -/
theorem rightCoord_ne_downCoord :
    ∀ v ∈ body 0, ∀ v' ∈ body (5 / 2), rightCoord v ≠ downCoord v' := by
  rintro ⟨f, l, n⟩ ⟨h1, h2, -, -, h3, -⟩ ⟨f', l', n'⟩ ⟨h1', h2', -, -, h3', -⟩ h
  obtain ⟨hx, hy, hz⟩ := downCoord_eq.1 h.symm
  have h1 := abs_le.1 (show |n| ≤ 1 / 100 from h1)
  have h2 : (17 / 20) ^ 2 ≤ f ^ 2 + l ^ 2 := h2
  have h3 := abs_le.1 (show |l| ≤ 21 / 20 from h3)
  have h1' := abs_le.1 (show |n'| ≤ 1 / 100 from h1')
  have h3' := abs_le.1 (show |l'| ≤ 21 / 20 from h3')
  have hx : l' = 2 * f := hx
  have hy : back (2 * f') n' = l := hy
  have hz : height (2 * f') n' = n := hz
  rcases down_cases (2 * f') n' with ⟨b1, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ |
    ⟨b1, b3, b4⟩ <;> rw [b3] at hy <;> rw [b4] at hz
  · have h4 : l ^ 2 ≤ 1 / 100 := by
      rw [← hy]
      nlinarith
    nlinarith
  all_goals linarith

/-- The last two basic claspers are disjoint. -/
theorem upCoord_ne_downCoord :
    ∀ v ∈ body 0, ∀ v' ∈ body (5 / 2), upCoord v ≠ downCoord v' := by
  rintro ⟨f, l, n⟩ ⟨h1, h2, h0, -, h3, -⟩ ⟨f', l', n'⟩ ⟨h1', h2', -, -, h3', -⟩ h
  obtain ⟨hx, hy, hz⟩ := downCoord_eq.1 h.symm
  have h0 : -(21 / 20) ≤ f := h0
  have h1 := abs_le.1 (show |n| ≤ 1 / 100 from h1)
  have h2 : (17 / 20) ^ 2 ≤ f ^ 2 + l ^ 2 := h2
  have h3 := abs_le.1 (show |l| ≤ 21 / 20 from h3)
  have h1' := abs_le.1 (show |n'| ≤ 1 / 100 from h1')
  have h2' : (17 / 20) ^ 2 ≤ f' ^ 2 + l' ^ 2 := h2'
  have hx : l' = -(turned f * l) + (1 - turned f) * n := hx
  have hy : back (2 * f') n' = 2 * f := hy
  have hz : height (2 * f') n' = (1 - turned f) * l + turned f * n := hz
  rcases down_cases (2 * f') n' with ⟨b1, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ |
    ⟨b1, b3, b4⟩ <;> rw [b3] at hy <;> rw [b4] at hz
  · rw [turned_of_le (by linarith)] at hx hz
    have h4 : l' ^ 2 ≤ 1 / 100 := by
      rw [show l' = n by linarith]
      nlinarith
    nlinarith
  · rw [turned_of_le (by nlinarith)] at hz
    linarith
  all_goals linarith

/-- The three arms. -/
def arm : Fin 3 → Arm := ![rightArm, upArm, downArm]

/-- The maps of the three arms. -/
def map : ∀ e, ArmMap (arm e) (borromeanLeaf e) (borromeanEdge e)
  | 0 => rightMap
  | 1 => upMap
  | 2 => downMap

/-- A symmetric relation holds between any two of three things if it holds for the three pairs. -/
theorem pairwise_fin_three {r : Fin 3 → Fin 3 → Prop} (hs : ∀ i j, r i j → r j i)
    (h0 : r 0 1) (h1 : r 0 2) (h2 : r 1 2) : Pairwise r := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl h | assumption | exact hs _ _ h0 | exact hs _ _ h1 | exact hs _ _ h2

/-- The three arms are disjoint. -/
theorem pairwise_disjoint_region :
    Pairwise fun e e' => Disjoint (arm e).region (arm e').region := by
  refine pairwise_fin_three (fun _ _ h => h.symm) ?_ ?_ ?_ <;> refine disjoint_left.2 ?_ <;>
    rintro _ ⟨a, c, h1, h2, rfl⟩ ⟨a', c', h1', h2', h⟩ <;>
    have h3 := abs_le.1 h2 <;> have h3' := abs_le.1 h2' <;>
    have hr := congrArg (fun p : ℂ × ℝ => p.1.re) h <;>
    have hi := congrArg (fun p : ℂ × ℝ => p.1.im) h <;>
    simp [arm, rightArm, upArm, downArm, Arm.pt] at hr hi h3 h3' <;> linarith

/-- The basic claspers of the three arms are disjoint. -/
theorem pairwise_disjoint_basic : Pairwise fun e e' =>
    Disjoint ((map e).toFun '' (thin (arm e).ext '' BasicClasper.model))
      ((map e').toFun '' (thin (arm e').ext '' BasicClasper.model)) :=
  pairwise_fin_three (fun _ _ h => h.symm)
    (ArmMap.disjoint_ofCoord le_rfl le_rfl rightCoord_ne_upCoord)
    (ArmMap.disjoint_ofCoord le_rfl downArm.ext_nonneg rightCoord_ne_downCoord)
    (ArmMap.disjoint_ofCoord le_rfl downArm.ext_nonneg upCoord_ne_downCoord)

/-- The plane clasper made of a node and three leaves. -/
def nodeClasper : Clasper PlaneClasper.link := clasper pairwise_disjoint_region .node (.inl rfl)

/-- The replacement of the node and its three leaves by three basic claspers. -/
def nodeReplacement : nodeClasper.BasicReplacement PlaneClasper.orientation :=
  replacement map pairwise_disjoint_region (.inl rfl) pairwise_disjoint_basic (fun _ => ⟨rfl, rfl⟩)
    fun h => absurd h (by decide)

end ComplementaryLemmas.NodeReplacement
