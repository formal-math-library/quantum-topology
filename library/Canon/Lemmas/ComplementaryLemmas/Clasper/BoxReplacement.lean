/-
A real replacement of a clasper with a box.
-/
import Canon.Lemmas.ComplementaryLemmas.Clasper.NodeReplacement

/-!
# Replacing a clasper with one box and three leaves

The plane clasper made of a box and three leaves is replaced by three basic claspers, whose first
leaves are linked over the box as the picture of a box asks.

## Main definitions

* `ComplementaryLemmas.BoxReplacement.boxClasper`: the clasper, in `ℂ × ℝ`.
* `ComplementaryLemmas.BoxReplacement.boxReplacement`: its replacement by basic claspers.
-/

noncomputable section

open Set Clasper

namespace ComplementaryLemmas.BoxReplacement

open ThinClasper ThreeArms

/-- `ℂ × ℝ` has real dimension `3`, as an instance inside this namespace. -/
local instance fact_finrank : Fact (Module.finrank ℝ (ℂ × ℝ) = 3) := ⟨PlaneClasper.finrank_eq_three⟩

/-- The arm at the output end goes downwards. -/
def outputArm : Arm where
  dir := -Complex.I
  norm_dir := by rw [norm_neg, Complex.norm_I]
  shift := 0
  side := 0
  long := 1
  wide := 2
  ext := 1
  ext_nonneg := zero_le_one
  long_pos := one_pos
  wide_pos := two_pos
  side_le := by norm_num
  far := by norm_num

/-- The arm at an input end goes upwards, over the points with the first coordinate `c`. -/
def inputArm (c : ℝ) (hc : |c| ≤ 1) : Arm where
  dir := Complex.I
  norm_dir := Complex.norm_I
  shift := 1
  side := -c
  long := 1 / 2
  wide := 1 / 2
  ext := 3
  ext_nonneg := by norm_num
  long_pos := by norm_num
  wide_pos := by norm_num
  side_le := by
    rw [abs_neg]
    linarith
  far := by norm_num

/-- The coordinates of the arm map at the output end: the surface lies in the plane. -/
def outputCoord : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ) := ⟨fun v => (2 * v.2.1, -v.1, v.2.2), by fun_prop⟩

/-- The coordinates at the output end, one by one. -/
theorem outputCoord_eq {f l n x y z : ℝ} :
    outputCoord (f, l, n) = (x, y, z) ↔ 2 * l = x ∧ -f = y ∧ n = z := by
  rw [← Prod.mk.injEq, ← Prod.mk.injEq]
  rfl

/-- The arm map at the output end. -/
def outputMap : ArmMap outputArm (boxLeaf 2) (boxEdge 2) :=
  .ofCoord outputCoord 0 0
    (by
      rintro ⟨f, l, n⟩ - ⟨f', l', n'⟩ - h
      obtain ⟨h1, h2, rfl⟩ := outputCoord_eq.1 h
      rw [mul_left_cancel₀ two_ne_zero h1, neg_injective h2])
    (by norm_num [outputArm])
    (fun f l n _ => by
      rw [outputCoord_eq]
      simp [outputArm])
    (fun x y z => by
      constructor
      · rintro ⟨h1, h2, h3⟩
        have h1 : z = 0 := h1
        have h2 : 81 / 100 ≤ x ^ 2 / 4 + y ^ 2 := h2
        have h3 : x ^ 2 / 4 + y ^ 2 ≤ 1 := h3
        exact ⟨-y, x / 2, by linarith, by linarith, outputCoord_eq.2 ⟨by ring, neg_neg y, h1.symm⟩⟩
      · rintro ⟨f, l, h2, h3, h⟩
        obtain ⟨rfl, rfl, rfl⟩ := outputCoord_eq.1 h
        refine ⟨rfl, ?_, ?_⟩
        · show _ ≤ (2 * l) ^ 2 / 4 + (-f) ^ 2
          linarith
        · show (2 * l) ^ 2 / 4 + (-f) ^ 2 ≤ _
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
        have h2 := abs_le.1 (show |x| ≤ 1 / 2 from h2)
        have h3 : y ≤ 0 := h3
        have h4 : 1 ≤ x ^ 2 / 4 + y ^ 2 := h4
        have h5 : x ^ 2 + y ^ 2 ≤ 9 := norm_space_le_iff.1 h5
        have h7 : -3 ≤ y := by nlinarith [sq_nonneg x]
        have h8 : y ≤ -1 / 2 := by nlinarith
        refine ⟨⟨h5, by rw [h1]; norm_num⟩, -y, x / 2, abs_le.2 ⟨by linarith, by linarith⟩,
          by linarith, ?_, by linarith, ?_, outputCoord_eq.2 ⟨by ring, neg_neg y, h1.symm⟩⟩
        · show -y ≤ 7 / 2 + 1
          linarith
        · show 1 ≤ (-y - (4 + 1)) ^ 2 + (x / 2) ^ 2
          nlinarith [sq_nonneg x]
      · rintro ⟨⟨h7, -⟩, f, l, h2, h3, -, h5, -, h⟩
        obtain ⟨rfl, rfl, rfl⟩ := outputCoord_eq.1 h
        have h2 := abs_le.1 h2
        refine ⟨rfl, abs_le.2 ?_, ?_, ?_, norm_space_le_iff.2 h7⟩
        · show -(1 / 2) ≤ 2 * l ∧ 2 * l ≤ 1 / 2
          constructor <;> linarith
        · show -f ≤ 0
          linarith
        · show 1 ≤ (2 * l) ^ 2 / 4 + (-f) ^ 2
          linarith)
    (fun f l x y z h2 h3 h4 h => by
      obtain ⟨rfl, rfl, rfl⟩ := outputCoord_eq.1 h
      have h4 : 0 + 1 * f ≤ 5 / 2 := h4
      have h5 := abs_le.1 h2
      exact ⟨by nlinarith, by norm_num⟩)

/-- How steep the surface at an input end is, over the points with the second coordinate `y`. -/
def steep (y : ℝ) : ℝ := max 0 (min 1 (5 - 2 * y))

/-- Near the leaf the surface at an input end is steep. -/
theorem steep_of_le {y : ℝ} (h : y ≤ 2) : steep y = 1 := by
  rw [steep, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- In between the surface at an input end turns evenly. -/
theorem steep_of_mem {y : ℝ} (h : 2 ≤ y) (h1 : y ≤ 5 / 2) : steep y = 5 - 2 * y := by
  rw [steep, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Outside the disc the surface at an input end lies in the plane. -/
theorem steep_of_ge {y : ℝ} (h : 5 / 2 ≤ y) : steep y = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The coordinates of the arm map at an input end: the surface turns about the axis of the arm. -/
def inputCoord (c : ℝ) : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ) :=
  ⟨fun v => (c - v.2.1 / 2, 1 + v.1 / 2, -(steep (1 + v.1 / 2) * (v.2.1 / 2)) + v.2.2),
    by unfold steep; fun_prop⟩

/-- The coordinates at an input end, one by one. -/
theorem inputCoord_eq {c f l n x y z : ℝ} : inputCoord c (f, l, n) = (x, y, z) ↔
    c - l / 2 = x ∧ 1 + f / 2 = y ∧ -(steep (1 + f / 2) * (l / 2)) + n = z := by
  rw [← Prod.mk.injEq, ← Prod.mk.injEq]
  rfl

/-- The arm map at an input end, for a leaf and an edge which are given by their equations. -/
def inputMap {c : ℝ} (hc : |c| ≤ 1) {L E : Set (ℂ × ℝ)}
    (hL : ∀ x y z, space (x, y, z) ∈ L ↔ z = x - c ∧
      81 / 400 ≤ (x - c) ^ 2 + (y - 1) ^ 2 ∧ (x - c) ^ 2 + (y - 1) ^ 2 ≤ 1 / 4)
    (hE : ∀ x y z, space (x, y, z) ∈ E ↔ |x - c| ≤ 1 / 8 ∧
      ((z = x - c ∧ 1 ≤ y ∧ y ≤ 2 ∧ 1 / 4 ≤ (x - c) ^ 2 + (y - 1) ^ 2) ∨
        (2 ≤ y ∧ y ≤ 5 / 2 ∧ z = (5 - 2 * y) * (x - c)) ∨
        (z = 0 ∧ 5 / 2 ≤ y ∧ x ^ 2 + y ^ 2 ≤ 9))) : ArmMap (inputArm c hc) L E :=
  .ofCoord (inputCoord c) 0 0
    (by
      rintro ⟨f, l, n⟩ - ⟨f', l', n'⟩ - h
      obtain ⟨h1, h2, h3⟩ := inputCoord_eq.1 h
      obtain rfl : f = f' := by linarith
      obtain rfl : l = l' := by linarith
      rw [add_left_cancel h3])
    (by norm_num [inputArm])
    (fun f l n h => by
      have h : 5 / 2 ≤ 1 + 1 / 2 * f := h
      rw [inputCoord_eq, steep_of_ge (by linarith)]
      refine ⟨?_, ?_, by ring⟩ <;> simp [inputArm] <;> ring)
    (fun x y z => by
      rw [hL]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨2 * (y - 1), -(2 * (x - c)), by linarith, by linarith, inputCoord_eq.2 ?_⟩
        rw [steep_of_le (by nlinarith [sq_nonneg (x - c)]), h1]
        exact ⟨by ring, by ring, by ring⟩
      · rintro ⟨f, l, h2, h3, h⟩
        rw [inputCoord_eq, steep_of_le (by nlinarith [sq_nonneg l])] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨by ring, by linarith, by linarith⟩)
    (fun x y z h => by
      obtain ⟨h1, h2, h3⟩ := (hL x y z).1 h
      have h4 : |x - c| ≤ 1 / 2 := abs_le.2 ⟨by nlinarith [sq_nonneg (y - 1)], by
        nlinarith [sq_nonneg (y - 1)]⟩
      have h5 := abs_le.1 h4
      have h6 := abs_le.1 hc
      have h7 : y ≤ 3 / 2 := by nlinarith [sq_nonneg (x - c)]
      have h8 : 1 / 2 ≤ y := by nlinarith [sq_nonneg (x - c)]
      exact ⟨by nlinarith, by rw [h1]; linarith⟩)
    (fun x y z => by
      rw [hE]
      have h0 := abs_le.1 hc
      constructor
      · rintro ⟨h1, h⟩
        have h6 := abs_le.1 h1
        have h7 : x ^ 2 ≤ (9 / 8) ^ 2 := by nlinarith
        have key (k1 : 1 ≤ y) (k2 : y ≤ 3) (k3 : 1 / 4 ≤ (x - c) ^ 2 + (y - 1) ^ 2)
            (k4 : z = steep y * (x - c)) : ∃ f l, |l| ≤ 1 / 4 ∧ 1 / 2 ≤ f ∧ f ≤ 7 / 2 + 3 ∧
            1 ≤ f ^ 2 + l ^ 2 ∧ 1 ≤ (f - (4 + 3)) ^ 2 + l ^ 2 ∧
            inputCoord c (f, l, 0) = (x, y, z) := by
          refine ⟨2 * (y - 1), -(2 * (x - c)), abs_le.2 ⟨by linarith, by linarith⟩, by nlinarith,
            by linarith, by linarith, by nlinarith [sq_nonneg (2 * (x - c))], inputCoord_eq.2 ?_⟩
          rw [show 1 + 2 * (y - 1) / 2 = y by ring, k4]
          exact ⟨by ring, rfl, by ring⟩
        rcases h with ⟨h2, h3, h4, h5⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
        · exact ⟨⟨by nlinarith, abs_le.2 ⟨by linarith, by linarith⟩⟩,
            key h3 (by linarith) h5 (by rw [steep_of_le h4, one_mul, h2])⟩
        · refine ⟨⟨by nlinarith, ?_⟩, key (by linarith) (by linarith)
            (by nlinarith [sq_nonneg (x - c)]) (by rw [steep_of_mem h2 h3, h4])⟩
          rw [h4, abs_mul]
          have h8 : |5 - 2 * y| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
          nlinarith [abs_nonneg (5 - 2 * y), abs_nonneg (x - c)]
        · exact ⟨⟨h4, by rw [h2]; norm_num⟩, key (by linarith) (by nlinarith [sq_nonneg x])
            (by nlinarith [sq_nonneg (x - c)]) (by rw [steep_of_ge h3, zero_mul, h2])⟩
      · rintro ⟨⟨h7, -⟩, f, l, h2, h3, -, h5, -, h⟩
        have h2 := abs_le.1 h2
        obtain ⟨hx, hy, hz⟩ := inputCoord_eq.1 h
        have hxc : x - c = -(l / 2) := by linarith
        rw [hy, add_zero] at hz
        rw [hxc]
        refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
        rcases le_total y 2 with h8 | h8
        · rw [steep_of_le h8, one_mul] at hz
          exact .inl ⟨hz.symm, by linarith, h8, by rw [← hy]; linarith⟩
        rcases le_total y (5 / 2) with h9 | h9
        · rw [steep_of_mem h8 h9] at hz
          exact .inr (.inl ⟨h8, h9, by linarith⟩)
        · rw [steep_of_ge h9] at hz
          exact .inr (.inr ⟨by linarith, h9, h7⟩))
    (fun f l x y z h2 h3 h4 h => by
      obtain ⟨rfl, rfl, rfl⟩ := inputCoord_eq.1 h
      have h4 : 1 + 1 / 2 * f ≤ 5 / 2 := h4
      have h2 := abs_le.1 h2
      have h0 := abs_le.1 hc
      have h6 : 0 ≤ steep (1 + f / 2) := le_max_left _ _
      have h7 : steep (1 + f / 2) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have h8 : (c - l / 2) ^ 2 ≤ (9 / 8) ^ 2 := by nlinarith
      exact ⟨by nlinarith, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩)

/-- The basic clasper at an input end and the one at the output end are disjoint. -/
theorem inputCoord_ne_outputCoord {c : ℝ} (hc : |c| = 1) :
    ∀ v ∈ body 3, ∀ v' ∈ body 1, inputCoord c v ≠ outputCoord v' := by
  rintro ⟨f, l, n⟩ ⟨h1, h2, h0, -, h3, -⟩ ⟨f', l', n'⟩ ⟨h1', h2', h0', -⟩ h
  obtain ⟨hx, hy, hz⟩ := inputCoord_eq.1 h
  have h0 : -(21 / 20) ≤ f := h0
  have h1 := abs_le.1 (show |n| ≤ 1 / 100 from h1)
  have h2 : (17 / 20) ^ 2 ≤ f ^ 2 + l ^ 2 := h2
  have h0' : -(21 / 20) ≤ f' := h0'
  have h1' := abs_le.1 (show |n'| ≤ 1 / 100 from h1')
  have h2' : (17 / 20) ^ 2 ≤ f' ^ 2 + l' ^ 2 := h2'
  have hx : c - l / 2 = 2 * l' := hx
  have hy : 1 + f / 2 = -f' := hy
  have hz : -(steep (1 + f / 2) * (l / 2)) + n = n' := hz
  rw [steep_of_le (by linarith), one_mul] at hz
  have hc2 : c ^ 2 = 1 := by rw [← sq_abs, hc, one_pow]
  have h4 : |l| ≤ 1 / 25 := abs_le.2 ⟨by linarith, by linarith⟩
  have h5 := abs_le.1 h4
  have h6 : l ^ 2 ≤ 1 / 625 := by nlinarith
  have h7 : f ≤ -(4 / 5) := by
    by_contra h7
    nlinarith
  have h8 : f' ^ 2 ≤ (3 / 5) ^ 2 := by nlinarith
  have h9 : (2 * l') ^ 2 ≤ 11 / 10 := by
    rw [← hx]
    have h10 := abs_le.1 hc.le
    nlinarith
  nlinarith

/-- The basic claspers at the two input ends are disjoint. -/
theorem inputCoord_ne_inputCoord :
    ∀ v ∈ body 3, ∀ v' ∈ body 3, inputCoord (-1) v ≠ inputCoord 1 v' := by
  rintro ⟨f, l, n⟩ ⟨-, -, -, -, h3, -⟩ ⟨f', l', n'⟩ ⟨-, -, -, -, h3', -⟩ h
  obtain ⟨hx, -⟩ := inputCoord_eq.1 h
  have h3 := abs_le.1 (show |l| ≤ 21 / 20 from h3)
  have h3' := abs_le.1 (show |l'| ≤ 21 / 20 from h3')
  have hx : -1 - l / 2 = 1 - l' / 2 := hx
  linarith

/-- The three arms: two at the input ends, and one at the output end. -/
def arm : Fin 3 → Arm := ![inputArm (-1) (by norm_num), inputArm 1 (by norm_num), outputArm]

/-- The maps of the three arms. -/
def map : ∀ e, ArmMap (arm e) (boxLeaf e) (boxEdge e)
  | 0 => inputMap (by norm_num)
    (fun x y z => by
      rw [sub_neg_eq_add]
      rfl)
    fun x y z => by
      rw [sub_neg_eq_add, ← norm_space_le_iff (z := z)]
      rfl
  | 1 => inputMap (by norm_num) (fun _ _ _ => Iff.rfl) fun x y z => by
      rw [← norm_space_le_iff (z := z)]
      rfl
  | 2 => outputMap

/-- The three arms are disjoint. -/
theorem pairwise_disjoint_region :
    Pairwise fun e e' => Disjoint (arm e).region (arm e').region := by
  refine NodeReplacement.pairwise_fin_three (fun _ _ h => h.symm) ?_ ?_ ?_ <;>
    refine disjoint_left.2 ?_ <;>
    rintro _ ⟨a, c, h1, h2, rfl⟩ ⟨a', c', h1', h2', h⟩ <;>
    have h3 := abs_le.1 h2 <;> have h3' := abs_le.1 h2' <;>
    have hr := congrArg (fun p : ℂ × ℝ => p.1.re) h <;>
    have hi := congrArg (fun p : ℂ × ℝ => p.1.im) h <;>
    simp [arm, inputArm, outputArm, Arm.pt] at hr hi h3 h3' <;> linarith

/-- The basic claspers of the three arms are disjoint. -/
theorem pairwise_disjoint_basic : Pairwise fun e e' =>
    Disjoint ((map e).toFun '' (thin (arm e).ext '' BasicClasper.model))
      ((map e').toFun '' (thin (arm e').ext '' BasicClasper.model)) :=
  NodeReplacement.pairwise_fin_three (fun _ _ h => h.symm)
    (ArmMap.disjoint_ofCoord (arm 0).ext_nonneg (arm 1).ext_nonneg inputCoord_ne_inputCoord)
    (ArmMap.disjoint_ofCoord (arm 0).ext_nonneg (arm 2).ext_nonneg
      (inputCoord_ne_outputCoord (by norm_num)))
    (ArmMap.disjoint_ofCoord (arm 1).ext_nonneg (arm 2).ext_nonneg
      (inputCoord_ne_outputCoord (by norm_num)))

/-- The plane clasper made of a box and three leaves. -/
def boxClasper : Clasper PlaneClasper.link := clasper pairwise_disjoint_region .box (.inr rfl)

/-- The replacement of the box and its three leaves by three basic claspers. -/
def boxReplacement : boxClasper.BasicReplacement PlaneClasper.orientation :=
  replacement map pairwise_disjoint_region (.inr rfl) pairwise_disjoint_basic
    (fun h => absurd h (by decide)) fun _ => ⟨rfl, rfl⟩

end ComplementaryLemmas.BoxReplacement
