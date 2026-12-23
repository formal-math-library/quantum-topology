/-
The drawing of one coupon with loops round the holes of a planar handlebody.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.CouponFigure
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A coupon with a row and with loops round holes, drawn in the cube

The cube is read in the plane `y = 1/2` through the abscissa `xinv g q = (q + 3/2) / (3g + 6)` and
the ordinate `6 t - 3`, in which the disc of radius `3 (g + 1) + 2` has the `g + 1` holes of
radius one about `3, 6, …, 3 (g + 1)`.  One coupon lies below the holes; straight ribbons join
its top to a row on the top face, and one loop over each hole has both feet on it.  The loops
are vertical near the feet.

## Main definitions

* `DGGPR.StateSpace.Handlebody.xinv`, `DGGPR.StateSpace.Handlebody.rowBoundary`.
* `DGGPR.StateSpace.Handlebody.handleRow`: the ends on the coupon.
* `DGGPR.StateSpace.Handlebody.handleDiagram`: the drawing.

## Main results

* `DGGPR.StateSpace.Handlebody.handleDiagram_support`: the drawing is in the plane, over the
  disc with holes and off a margin of its boundary, or over the points of the row.
-/

open scoped ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Real

noncomputable section

universe v u

namespace DGGPR.StateSpace.Handlebody

open DGGPR.Spanning

variable {C : Type u} (g : ℕ)

/-- The coordinate in the cube of the abscissa `q` of the plane of the holes. -/
def xinv (q : ℝ) : ℝ := (q + 3 / 2) / (3 * g + 6)

/-- The abscissa of the point `i` of a row of `n`. -/
def rowPlace (n : ℕ) (i : Fin n) : ℝ := -(9 / 10) + 9 / 5 * legPlace n i

theorem rowPlace_mem (n : ℕ) (i : Fin n) : rowPlace n i ∈ Ioo (-(9 / 10) : ℝ) (9 / 10) := by
  obtain ⟨h1, h2⟩ := legPlace_mem_Ioo n i
  constructor <;> simp only [rowPlace] <;> linarith

theorem strictMono_rowPlace (n : ℕ) : StrictMono (rowPlace n) := fun i j h => by
  simp only [rowPlace]
  linarith [strictMono_legPlace n h]

theorem width_pos : (0 : ℝ) < 3 * g + 6 := by positivity

theorem strictMono_xinv : StrictMono (xinv g) := fun a b h =>
  div_lt_div_of_pos_right (by linarith) (width_pos g)

theorem xinv_mem {q : ℝ} (h : -(3 / 2) < q) (h' : q < 3 * g + 9 / 2) :
    xinv g q ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (by linarith) (width_pos g), (div_lt_one (width_pos g)).2 (by linarith)⟩

theorem rowPlace_mem_cube (n : ℕ) (i : Fin n) : xinv g (rowPlace n i) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := rowPlace_mem n i
  exact xinv_mem g (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) g])

/-- The points of a row on the top face, framed towards the front. -/
def rowBoundary (row : List (C × Bool)) : Boundary C where
  pts := range fun i : Fin row.length =>
    ((xinv g (rowPlace row.length i), 1 / 2), ((0, -1) : ℝ × ℝ), (row.get i).1, (row.get i).2)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨i, rfl⟩
    exact ⟨rowPlace_mem_cube g _ i, by norm_num, by norm_num⟩
  framing_ne_zero := by
    rintro _ ⟨i, rfl⟩ h
    exact neg_ne_zero.2 (one_ne_zero (α := ℝ)) (congrArg Prod.snd h)
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [(strictMono_rowPlace _).injective ((strictMono_xinv g).injective (congrArg Prod.fst h))]

/-- The ends on the coupon: the row and then two of each loop, left foot first. -/
def handleRow (row : List (C × Bool)) (loops : Fin (g + 1) → C × Bool) : List (C × Bool) :=
  row ++ (List.ofFn fun j => [((loops j).1, (loops j).2), ((loops j).1, !(loops j).2)]).flatten

/-- The bases on the top of the coupon. -/
def handleLegs (n : ℕ) : List (Fin (n + (g + 1)) × Bool) :=
  (List.ofFn fun i : Fin n => (Fin.castAdd (g + 1) i, false)) ++
    (List.ofFn fun j : Fin (g + 1) =>
      [(Fin.natAdd n j, false), (Fin.natAdd n j, true)]).flatten

theorem mem_handleLegs {n : ℕ} (b : Fin (n + (g + 1)) × Bool) :
    b ∈ handleLegs g n ↔ (∃ i, b = (Fin.castAdd (g + 1) i, false)) ∨
      ∃ j, b.1 = Fin.natAdd n j := by
  simp only [handleLegs, List.mem_append, List.mem_flatten, List.mem_ofFn]
  refine or_congr ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩ ⟨?_, ?_⟩
  · rintro ⟨_, ⟨j, rfl⟩, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact ⟨j, by rcases h with rfl | rfl <;> rfl⟩
  · rintro ⟨j, hj⟩
    refine ⟨_, ⟨j, rfl⟩, ?_⟩
    obtain ⟨r, e⟩ := b
    obtain rfl : r = Fin.natAdd n j := hj
    cases e <;> simp

theorem castAdd_ne_natAdd {n m : ℕ} (i : Fin n) (j : Fin m) : Fin.castAdd m i ≠ Fin.natAdd n j :=
  fun h => by
    have := congrArg Fin.val h
    simp at this
    omega

theorem nodup_handleLegs (n : ℕ) : (handleLegs g n).Nodup := by
  refine List.nodup_append.2 ⟨List.nodup_ofFn.2 fun i j h => ?_, List.nodup_flatten.2 ⟨?_, ?_⟩, ?_⟩
  · exact Fin.castAdd_injective _ _ (congrArg Prod.fst h)
  · intro l hl
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    simp
  · refine List.pairwise_ofFn.2 fun i j hij a ha hb => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    have e : (Fin.natAdd n i : Fin (n + (g + 1))) = Fin.natAdd n j := by
      rcases ha with rfl | rfl <;> rcases hb with h | h <;>
        exact congrArg Prod.fst h
    exact hij.ne (Fin.natAdd_injective _ _ e)
  · intro a ha b hb hab
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨_, hl, hb⟩ := List.mem_flatten.1 hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;>
      exact castAdd_ne_natAdd i j (congrArg Prod.fst hab)

/-- One coupon, a ribbon for each end of the row and one for each loop. -/
@[reducible] def handleGraph (row : List (C × Bool)) (loops : Fin (g + 1) → C × Bool) :
    RibbonGraphB where
  ribbons := row.length + (g + 1)
  coupons := 1
  dir := Fin.addCases (fun i => (row.get i).2) fun j => (loops j).2
  annular _ := false
  legs _ top := if top then handleLegs g row.length else []
  legs_nodup c top := by
    split_ifs
    · exact nodup_handleLegs g _
    · exact List.nodup_nil
  legs_disjoint c top c' top' h := by
    cases top <;> cases top' <;> simp
    exact (h (Prod.ext (Subsingleton.elim _ _) rfl)).elim
  annular_not_leg _ _ _ _ h := by simp at h

/-! ### The loops -/

/-- The sideways profile of a loop: `1` near `0`, `-1` near `1`, and beyond the cosine. -/
def loopProfile (s : ℝ) : ℝ :=
  cos (π * s) + (1 - smoothStep (1 / 8) (1 / 4) s) * (1 - cos (π * s)) -
    smoothStep (3 / 4) (7 / 8) s * (1 + cos (π * s))

theorem contDiff_loopProfile : ContDiff ℝ ∞ loopProfile := by
  have h1 := contDiff_smoothStep (1 / 8) (1 / 4)
  have h2 := contDiff_smoothStep (3 / 4) (7 / 8)
  unfold loopProfile
  fun_prop

theorem loopProfile_of_le {s : ℝ} (h : s ≤ 1 / 8) : loopProfile s = 1 := by
  rw [loopProfile, smoothStep_of_le (by norm_num) h,
    smoothStep_of_le (by norm_num) (by linarith)]
  ring

theorem loopProfile_of_ge {s : ℝ} (h : 7 / 8 ≤ s) : loopProfile s = -1 := by
  rw [loopProfile, smoothStep_of_ge (by norm_num) h,
    smoothStep_of_ge (by norm_num) (by linarith)]
  ring

theorem loopProfile_mid {s : ℝ} (h : 1 / 4 ≤ s) (h' : s ≤ 3 / 4) :
    loopProfile s = cos (π * s) := by
  rw [loopProfile, smoothStep_of_ge (by norm_num) h, smoothStep_of_le (by norm_num) h']
  ring

theorem abs_loopProfile_le (s : ℝ) : |loopProfile s| ≤ 1 := by
  have hc := neg_one_le_cos (π * s)
  have hc' := cos_le_one (π * s)
  have a0 := smoothStep_nonneg (1 / 8) (1 / 4) s
  have a1 := smoothStep_le_one (1 / 8) (1 / 4) s
  have b0 := smoothStep_nonneg (3 / 4) (7 / 8) s
  have b1 := smoothStep_le_one (3 / 4) (7 / 8) s
  rcases le_total s (3 / 4) with h | h
  · rw [loopProfile, smoothStep_of_le (by norm_num) h, abs_le]
    constructor <;> nlinarith
  · rw [loopProfile, smoothStep_of_ge (a := 1 / 8) (by norm_num) (by linarith), abs_le]
    constructor <;> nlinarith

theorem cos_le_loopProfile {s : ℝ} (h : s ≤ 1 / 2) : cos (π * s) ≤ loopProfile s := by
  rw [loopProfile, smoothStep_of_le (a := 3 / 4) (by norm_num) (by linarith)]
  nlinarith [cos_le_one (π * s), smoothStep_le_one (1 / 8) (1 / 4) s]

theorem loopProfile_le_cos {s : ℝ} (h : 1 / 2 ≤ s) : loopProfile s ≤ cos (π * s) := by
  rw [loopProfile, smoothStep_of_ge (a := 1 / 8) (by norm_num) (by linarith)]
  nlinarith [neg_one_le_cos (π * s), smoothStep_nonneg (3 / 4) (7 / 8) s]

/-- On the left half the profile is positive. -/
theorem loopProfile_pos {s : ℝ} (h0 : 0 ≤ s) (h : s < 1 / 2) : 0 < loopProfile s :=
  (cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩).trans_le
    (cos_le_loopProfile h.le)

/-- On the right half the profile is negative. -/
theorem loopProfile_neg {s : ℝ} (h : 1 / 2 < s) (h1 : s ≤ 1) : loopProfile s < 0 :=
  (loopProfile_le_cos h.le).trans_lt (cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [pi_pos])
    (by nlinarith [pi_pos]))

theorem cos_sq_le_loopProfile_sq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    cos (π * s) ^ 2 ≤ loopProfile s ^ 2 := by
  rcases le_total s (1 / 2) with h | h
  · refine pow_le_pow_left₀ (cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) (cos_le_loopProfile h) 2 <;>
      nlinarith [pi_pos, hs.1]
  · have h2 : cos (π * s) ≤ 0 :=
      cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos, hs.2])
    nlinarith [loopProfile_le_cos h]

/-- The height in the cube along a loop. -/
def loopHeight (s : ℝ) : ℝ := 1 / 6 + 69 / 100 * sin (π * s)

theorem hasDerivAt_loopHeight (s : ℝ) :
    HasDerivAt loopHeight (69 / 100 * (π * cos (π * s))) s := by
  have h := (hasDerivAt_sin (π * s)).comp s ((hasDerivAt_id s).const_mul π)
  have h2 := (h.const_mul (69 / 100 : ℝ)).const_add (1 / 6)
  simp only [mul_one, mul_comm (cos (π * s)) π] at h2
  exact h2

theorem sin_pi_mul_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : sin (π * s) ∈ Icc (0 : ℝ) 1 :=
  ⟨sin_nonneg_of_mem_Icc ⟨mul_nonneg pi_pos.le hs.1, by nlinarith [pi_pos, hs.2]⟩, sin_le_one _⟩

/-- The abscissa along the loop over the hole `j`. -/
def loopPlace (j : Fin (g + 1)) (s : ℝ) : ℝ := 3 * (j + 1) - 29 / 20 * loopProfile s

theorem loopPlace_mem (j : Fin (g + 1)) (s : ℝ) :
    loopPlace g j s ∈ Icc (3 * ((j : ℝ) + 1) - 29 / 20) (3 * ((j : ℝ) + 1) + 29 / 20) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_loopProfile_le s)
  constructor <;> simp only [loopPlace] <;> linarith

theorem loopPlace_mem_cube (j : Fin (g + 1)) (s : ℝ) :
    xinv g (loopPlace g j s) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := loopPlace_mem g j s
  have hj : (j : ℝ) + 1 ≤ g + 1 := by exact_mod_cast j.2
  exact xinv_mem g (by linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]) (by linarith)

/-- The loop over the hole `j`. -/
def loopStrand (j : Fin (g + 1)) (s : ℝ) : ℝ × ℝ × ℝ :=
  (xinv g (loopPlace g j s), 1 / 2, loopHeight s)

/-- The ribbon to the point `i` of a row. -/
def rowStrand (n : ℕ) (i : Fin n) (s : ℝ) : ℝ × ℝ × ℝ :=
  (xinv g (rowPlace n i), 1 / 2, 1 / 6 + 5 / 6 * s)

theorem hasDerivAt_rowStrand (n : ℕ) (i : Fin n) (s : ℝ) :
    HasDerivAt (rowStrand g n i) (0, 0, 5 / 6) s :=
  (hasDerivAt_const s _).prodMk ((hasDerivAt_const s _).prodMk
    (by simpa using ((hasDerivAt_id s).const_mul (5 / 6 : ℝ)).const_add (1 / 6)))

theorem contDiff_loopStrand (j : Fin (g + 1)) : ContDiff ℝ ∞ (loopStrand g j) := by
  have := contDiff_loopProfile
  show ContDiff ℝ ∞ fun s => ((3 * ((j : ℝ) + 1) - 29 / 20 * loopProfile s + 3 / 2) /
    (3 * g + 6), (1 / 2 : ℝ), 1 / 6 + 69 / 100 * sin (π * s))
  fun_prop

/-- The derivative along a loop. -/
theorem deriv_loopStrand (j : Fin (g + 1)) (s : ℝ) :
    deriv (loopStrand g j) s =
      (-(29 / 20 * deriv loopProfile s) / (3 * g + 6), 0, 69 / 100 * (π * cos (π * s))) := by
  have h := (contDiff_loopProfile.differentiable (by simp) s).hasDerivAt
  have hx : HasDerivAt (fun s => xinv g (loopPlace g j s))
      (-(29 / 20 * deriv loopProfile s) / (3 * g + 6)) s := by
    simpa [xinv, loopPlace] using
      ((((h.const_mul (29 / 20 : ℝ)).const_sub (3 * ((j : ℝ) + 1))).add_const (3 / 2)).div_const
        (3 * (g : ℝ) + 6))
  exact (hx.prodMk ((hasDerivAt_const s _).prodMk (hasDerivAt_loopHeight s))).deriv

theorem deriv_loopStrand_level (j : Fin (g + 1)) (e : Bool) :
    deriv (loopStrand g j) (level e) = (0, 0, -outward e * (69 / 100 * π)) := by
  have h0 : deriv loopProfile (level e) = 0 := by
    cases e
    · rw [(Filter.eventuallyEq_of_mem (Iio_mem_nhds (show level false < 1 / 8 by simp [level]))
        fun s hs => loopProfile_of_le (le_of_lt hs)).deriv_eq, deriv_const]
    · rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds (show 7 / 8 < level true by
          norm_num [level])) fun s hs => loopProfile_of_ge (le_of_lt hs)).deriv_eq, deriv_const]
  rw [deriv_loopStrand, h0]
  cases e <;> simp [level, outward]

theorem deriv_loopStrand_ne_zero (j : Fin (g + 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (deriv (loopStrand g j) s).1 ≠ 0 ∨ (deriv (loopStrand g j) s).2.2 ≠ 0 := by
  rw [deriv_loopStrand]
  by_cases h : cos (π * s) = 0
  · left
    have h2 : s = 1 / 2 := by
      rcases lt_trichotomy s (1 / 2) with hlt | heq | hgt
      · have := cos_pos_of_mem_Ioo (x := π * s)
          ⟨by nlinarith [pi_pos, hs.1], by nlinarith [pi_pos]⟩
        linarith
      · exact heq
      · have := cos_neg_of_pi_div_two_lt_of_lt (x := π * s)
          (by nlinarith [pi_pos]) (by nlinarith [pi_pos, hs.2])
        linarith
    subst h2
    have hd : deriv loopProfile (1 / 2) = -π := by
      rw [(Filter.eventuallyEq_of_mem (Ioo_mem_nhds (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) < 3 / 4 by norm_num)) fun t ht =>
          loopProfile_mid ht.1.le ht.2.le).deriv_eq]
      have := ((hasDerivAt_cos (π * (1 / 2))).comp (1 / 2 : ℝ)
        ((hasDerivAt_id (1 / 2 : ℝ)).const_mul π)).deriv
      rw [show π * (1 / 2) = π / 2 by ring, sin_pi_div_two] at this
      simpa [Function.comp_def] using this
    simp only [hd, ne_eq]
    exact div_ne_zero (by simp [pi_ne_zero]) (width_pos g).ne'
  · exact Or.inr (mul_ne_zero (by norm_num) (mul_ne_zero pi_ne_zero h))

theorem loopStrand_injective {j k : Fin (g + 1)} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : loopStrand g j s = loopStrand g k t) : j = k ∧ s = t := by
  simp only [loopStrand, Prod.mk.injEq, true_and] at h
  obtain ⟨hx, hh⟩ := h
  have hx' := (strictMono_xinv g).injective hx
  obtain rfl : j = k := by
    obtain ⟨h1, h2⟩ := loopPlace_mem g j s
    obtain ⟨h3, h4⟩ := loopPlace_mem g k t
    rw [hx'] at h1 h2
    refine Fin.ext ?_
    rcases lt_trichotomy (j : ℕ) k with hjk | hjk | hjk
    · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
      linarith
    · exact hjk
    · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hjk
      linarith
  refine ⟨rfl, ?_⟩
  simp only [loopPlace, sub_right_inj] at hx'
  have hp : loopProfile s = loopProfile t := by linarith
  have hh' : sin (π * s) = sin (π * t) := by simp only [loopHeight] at hh; linarith
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 / 2 → 0 ≤ b → b ≤ 1 / 2 →
      sin (π * a) = sin (π * b) → a = b := fun a b ha ha' hb hb' he => by
    have := injOn_sin (show π * a ∈ Icc (-(π / 2)) (π / 2) from
      ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩) (show π * b ∈ Icc (-(π / 2)) (π / 2) from
      ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩) he
    exact mul_left_cancel₀ pi_ne_zero this
  have hflip : ∀ a : ℝ, sin (π * a) = sin (π * (1 - a)) := fun a => by
    rw [mul_sub, mul_one, sin_pi_sub]
  rcases le_or_gt s (1 / 2) with a | a <;> rcases le_or_gt t (1 / 2) with b | b
  · exact key s t hs.1 a ht.1 b hh'
  · rcases eq_or_lt_of_le a with rfl | a'
    · rw [hflip t] at hh'
      linarith [key (1 / 2) (1 - t) (by norm_num) le_rfl (by linarith [ht.2]) (by linarith) hh']
    · linarith [loopProfile_pos hs.1 a', loopProfile_neg b ht.2]
  · rcases eq_or_lt_of_le b with rfl | b'
    · rw [hflip s] at hh'
      linarith [key (1 - s) (1 / 2) (by linarith [hs.2]) (by linarith) (by norm_num) le_rfl hh']
    · linarith [loopProfile_pos ht.1 b', loopProfile_neg a hs.2]
  · rw [hflip s, hflip t] at hh'
    linarith [key (1 - s) (1 - t) (by linarith [hs.2]) (by linarith) (by linarith [ht.2])
      (by linarith) hh']

/-! ### The coupon -/

/-- The square of the coupon. -/
def handleSquare (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (xinv g (-(6 / 5) + q.1 * (3 * g + 567 / 100)), 1 / 2, 3 / 20 + q.2 / 60)

theorem hasFDerivAt_handleSquare (q : ℝ × ℝ) :
    HasFDerivAt (handleSquare g)
      ((((3 * (g : ℝ) + 567 / 100) / (3 * g + 6)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod ((1 / 60 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))) q := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => xinv g (-(6 / 5) + q.1 * (3 * g + 567 / 100)))
      (((3 * (g : ℝ) + 567 / 100) / (3 * g + 6)) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).mul_const
      ((3 * (g : ℝ) + 567 / 100) / (3 * g + 6))).const_add
      ((-(6 / 5) + 3 / 2) / (3 * (g : ℝ) + 6)))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
    simp only [xinv]
    ring
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => 3 / 20 + q.2 / 60)
      ((1 / 60 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    simpa [div_eq_mul_inv] using
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).mul_const (1 / 60 : ℝ)).const_add (3 / 20 : ℝ)
  exact h1.prodMk ((hasFDerivAt_const _ _).prodMk h2)

theorem fderiv_handleSquare (q v : ℝ × ℝ) :
    fderiv ℝ (handleSquare g) q v =
      ((3 * g + 567 / 100) / (3 * g + 6) * v.1, 0, 1 / 60 * v.2) := by
  rw [(hasFDerivAt_handleSquare g q).fderiv]
  simp

/-- The parameter on the base of the coupon under the abscissa `q`. -/
def basePlace (q : ℝ) : ℝ := (q + 6 / 5) / (3 * g + 567 / 100)

theorem basePlace_mem {q : ℝ} (h : -(6 / 5) < q) (h' : q < 3 * g + 447 / 100) :
    basePlace g q ∈ Ioo (0 : ℝ) 1 := by
  have hw : (0 : ℝ) < 3 * g + 567 / 100 := by positivity
  exact ⟨div_pos (by linarith) hw, (div_lt_one hw).2 (by linarith)⟩

theorem strictMono_basePlace : StrictMono (basePlace g) := fun a b h =>
  div_lt_div_of_pos_right (by linarith) (by positivity)

theorem handleSquare_basePlace (q : ℝ) :
    handleSquare g (basePlace g q, 1) = (xinv g q, 1 / 2, 1 / 6) := by
  have hw : (3 * g + 567 / 100 : ℝ) ≠ 0 := by positivity
  simp only [handleSquare, basePlace, div_mul_cancel₀ _ hw, Prod.mk.injEq]
  exact ⟨by ring_nf, trivial, by norm_num⟩

theorem isLegAt_of_vertical {γ ν : ℝ → ℝ × ℝ × ℝ} {e : Bool} {q b : ℝ} (hb : 0 < b)
    (hγ : γ (level e) = (xinv g q, 1 / 2, 1 / 6))
    (hd : deriv γ (level e) = (0, 0, -outward e * b)) (hν : ν (level e) = (0, -1, 0)) :
    IsLegAt γ ν (handleSquare g) e true (basePlace g q) := by
  refine ⟨?_, ⟨0, 60 * b, by linarith, ?_⟩, ?_⟩
  · rw [hγ]
    simpa [level] using (handleSquare_basePlace g q).symm
  · rw [hd, fderiv_handleSquare, fderiv_handleSquare]
    have := outward_mul_self e
    ext <;> simp <;> cases e <;> simp [outward] <;> ring
  · rw [fderiv_handleSquare, fderiv_handleSquare, hν]
    simp [det3]
    positivity

/-- The parameters on the base of the coupon of the bases in their order. -/
def handleBasePlaces (n : ℕ) : List ℝ :=
  (List.ofFn fun i : Fin n => basePlace g (rowPlace n i)) ++
    (List.ofFn fun j : Fin (g + 1) =>
      [basePlace g (3 * ((j : ℝ) + 1) - 29 / 20),
        basePlace g (3 * ((j : ℝ) + 1) + 29 / 20)]).flatten

theorem sortedLT_handleBasePlaces (n : ℕ) : (handleBasePlaces g n).SortedLT := by
  rw [List.sortedLT_iff_pairwise]
  refine List.pairwise_append.2 ⟨List.pairwise_ofFn.2 fun i j hij =>
    strictMono_basePlace g (strictMono_rowPlace n hij), List.pairwise_flatten.2 ⟨?_, ?_⟩, ?_⟩
  · intro l hl
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    simp only [List.pairwise_pair]
    exact strictMono_basePlace g (by linarith)
  · refine List.pairwise_ofFn.2 fun i j hij a ha b hb => ?_
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      exact strictMono_basePlace g (by linarith)
  · intro a ha b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨_, hl, hb⟩ := List.mem_flatten.1 hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    have := (rowPlace_mem n i).2
    have := Nat.cast_nonneg (α := ℝ) (j : ℕ)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact strictMono_basePlace g (by linarith)

theorem mem_Ioo_of_mem_handleBasePlaces (n : ℕ) {x : ℝ} (hx : x ∈ handleBasePlaces g n) :
    x ∈ Ioo (0 : ℝ) 1 := by
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
    obtain ⟨h1, h2⟩ := rowPlace_mem n i
    exact basePlace_mem g (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) g])
  · obtain ⟨_, hl, h⟩ := List.mem_flatten.1 h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    have h0 := Nat.cast_nonneg (α := ℝ) (j : ℕ)
    have hj : (j : ℝ) + 1 ≤ g + 1 := by exact_mod_cast j.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact basePlace_mem g (by linarith) (by linarith)

/-! ### The drawing -/

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {row : List (C × Bool)} {loops : Fin (g + 1) → C × Bool}

/-- The colour of a ribbon. -/
def handleColour (row : List (C × Bool)) (loops : Fin (g + 1) → C × Bool) :
    Fin (row.length + (g + 1)) → C :=
  Fin.addCases (fun i => (row.get i).1) fun j => (loops j).1

/-- The top base of the coupon carries the row and the feet. -/
theorem baseColour_handleGraph (c : Fin (handleGraph g row loops).coupons) (top : Bool) :
    (handleGraph g row loops).baseColour (handleColour g row loops) c top =
      if top then rowObj (handleRow g row loops) else 𝟙_ C := by
  cases top
  · simp [baseColour, handleGraph]
    rfl
  · simp only [baseColour, rowObj, if_true]
    refine congrArg tensorList ?_
    simp only [handleLegs, handleRow, List.map_append, List.map_flatten, List.map_ofFn]
    congr 1
    · conv_rhs => rw [← List.ofFn_get row, List.map_ofFn]
      refine congrArg List.ofFn (funext fun i => ?_)
      simp only [Function.comp_apply, legColour, upward, endColour, handleColour,
        handleGraph, Fin.addCases_left]
      cases (row.get i).2 <;> simp
      exact congrArg (fun X : C => (Xᘁ : C)) (Fin.addCases_left i)
    · refine congrArg List.flatten (congrArg List.ofFn (funext fun j => ?_))
      simp only [Function.comp_apply, List.map_cons, List.map_nil, legColour, upward, endColour,
        handleColour, handleGraph, Fin.addCases_right]
      cases (loops j).2 <;> simp <;> exact congrArg (fun X : C => (Xᘁ : C)) (Fin.addCases_right j)

/-- The colouring with the coupon `φ`. -/
def handleColouring (φ : 𝟙_ C ⟶ rowObj (handleRow g row loops)) :
    (handleGraph g row loops).Colouring C where
  ribbon := handleColour g row loops
  coupon c := eqToHom (baseColour_handleGraph g c false) ≫ φ ≫
    eqToHom (baseColour_handleGraph g c true).symm

theorem arrow_handleColouring (φ : 𝟙_ C ⟶ rowObj (handleRow g row loops))
    (c : Fin (handleGraph g row loops).coupons) :
    Arrow.mk ((handleColouring g φ).coupon c) = Arrow.mk φ :=
  Arrow.ext (baseColour_handleGraph g c false) (baseColour_handleGraph g c true) (by
    simp [handleColouring])

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem isFree_handleGraph_iff (b : Fin (handleGraph g row loops).ribbons × Bool) :
    (handleGraph g row loops).IsFree b ↔ ∃ i, b = (Fin.castAdd (g + 1) i, true) := by
  constructor
  · intro h
    have hb : b ∉ handleLegs g row.length := h.2 (0 : Fin 1) true
    rw [mem_handleLegs] at hb
    obtain ⟨r, e⟩ := b
    induction r using Fin.addCases with
    | left i =>
      refine ⟨i, ?_⟩
      cases e
      · exact absurd (Or.inl ⟨i, rfl⟩) hb
      · rfl
    | right j => exact absurd (Or.inr ⟨j, rfl⟩) hb
  · rintro ⟨i, rfl⟩
    refine ⟨rfl, fun c top hb => ?_⟩
    cases top
    · simp at hb
    · rcases (mem_handleLegs g _).1 (show _ ∈ handleLegs g row.length from hb) with
        ⟨k, hk⟩ | ⟨j, hj⟩
      · simp at hk
      · exact castAdd_ne_natAdd i j hj

/-- The curve of a ribbon. -/
def handleStrand (n : ℕ) : Fin (n + (g + 1)) → ℝ → ℝ × ℝ × ℝ :=
  Fin.addCases (rowStrand g n) (loopStrand g)

/-- **The drawing of a coupon with straight ribbons to a row and one loop over each hole.** -/
def handleDiagram (row : List (C × Bool)) (loops : Fin (g + 1) → C × Bool)
    (φ : 𝟙_ C ⟶ rowObj (handleRow g row loops)) :
    Diagram Boundary.empty (rowBoundary g row) where
  graph := handleGraph g row loops
  colouring := handleColouring g φ
  strand := handleStrand g row.length
  framing _ _ := (0, -1, 0)
  plaque _ := handleSquare g
  boundary_covered top a ha := by
    cases top
    · exact ha.elim
    · obtain ⟨i, rfl⟩ := ha
      exact ⟨(Fin.castAdd (g + 1) i, true), (isFree_handleGraph_iff g _).2 ⟨i, rfl⟩, by
        norm_num [handleStrand, rowStrand, level]⟩
  plaque_upward c q _ := by rw [fderiv_handleSquare]; norm_num
  strand_contDiff r := by
    induction r using Fin.addCases with
    | left i =>
      simp only [handleStrand, Fin.addCases_left]
      show ContDiff ℝ _ fun s => (xinv g (rowPlace row.length i), (1 / 2 : ℝ),
        1 / 6 + 5 / 6 * s)
      fun_prop
    | right j => simpa [handleStrand] using contDiff_loopStrand g j
  framing_contDiff _ := contDiff_const
  plaque_contDiff _ := by
    show ContDiff ℝ _ fun q : ℝ × ℝ =>
      ((-(6 / 5) + q.1 * (3 * (g : ℝ) + 567 / 100) + 3 / 2) / (3 * g + 6), (1 / 2 : ℝ),
        3 / 20 + q.2 / 60)
    fun_prop
  framing_independent r s hs := by
    suffices h : (deriv (handleStrand g row.length r) s).1 ≠ 0 ∨
        (deriv (handleStrand g row.length r) s).2.2 ≠ 0 by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have h1 := congrArg Prod.fst hab
      have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hab
      have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hab
      simp at h1 h2 h3
      have ha : a = 0 := h.elim (fun hne => h1.resolve_right hne) fun hne => h3.resolve_right hne
      exact ⟨ha, by simpa [ha] using h2⟩
    induction r using Fin.addCases with
    | left i =>
      right
      simp [handleStrand, (hasDerivAt_rowStrand g row.length i s).deriv]
    | right j => simpa [handleStrand] using deriv_loopStrand_ne_zero g j hs
  plaque_immersion c q _ v w h := by
    rw [fderiv_handleSquare, fderiv_handleSquare] at h
    have hw : (3 * (g : ℝ) + 567 / 100) / (3 * g + 6) ≠ 0 := by positivity
    simp only [Prod.mk.injEq, mul_eq_mul_left_iff, hw, or_false, true_and] at h
    exact Prod.ext h.1 (by simpa using h.2)
  annular_periodic j h := by simp at h
  strand_injective r r' s t hs ht h := by
    have hne : ∀ (i : Fin row.length) (j : Fin (g + 1)) (s t : ℝ),
        rowStrand g row.length i s ≠ loopStrand g j t := fun i j s t h => by
      have := (strictMono_xinv g).injective (congrArg Prod.fst h)
      linarith [(rowPlace_mem row.length i).2, (loopPlace_mem g j t).1,
        Nat.cast_nonneg (α := ℝ) (j : ℕ)]
    induction r using Fin.addCases with
    | left i =>
      induction r' using Fin.addCases with
      | left i' =>
        simp only [handleStrand, Fin.addCases_left, rowStrand, Prod.mk.injEq, true_and,
          add_right_inj, mul_eq_mul_left_iff] at h
        obtain rfl := (strictMono_rowPlace _).injective ((strictMono_xinv g).injective h.1)
        exact ⟨rfl, Or.inl (h.2.resolve_right (by norm_num))⟩
      | right j => exact absurd (by simpa [handleStrand] using h) (hne i j s t)
    | right j =>
      induction r' using Fin.addCases with
      | left i' => exact absurd (by simpa [handleStrand] using h.symm) (hne i' j t s)
      | right j' =>
        obtain ⟨rfl, rfl⟩ := loopStrand_injective g hs ht (by simpa [handleStrand] using h)
        exact ⟨rfl, Or.inl rfl⟩
  plaque_injective c c' q q' _ _ h := by
    refine ⟨Subsingleton.elim (α := Fin 1) _ _, ?_⟩
    simp only [handleSquare, Prod.mk.injEq, add_right_inj, true_and] at h
    have hw : (3 * (g : ℝ) + 567 / 100) ≠ 0 := by positivity
    exact Prod.ext (mul_right_cancel₀ hw
      (add_left_cancel ((strictMono_xinv g).injective h.1))) (by linarith [h.2])
  strand_plaque r c s q hs hq h := by
    have hh : (handleStrand g row.length r s).2.2 ≤ 1 / 6 := by
      rw [h]
      simp only [handleSquare]
      linarith [hq.2.2]
    have hq2 : (handleStrand g row.length r s).2.2 = 3 / 20 + q.2 / 60 := by rw [h]; rfl
    induction r using Fin.addCases with
    | left i =>
      simp only [handleStrand, Fin.addCases_left, rowStrand] at hh hq2
      have hs0 : s = 0 := by linarith [hs.1]
      refine ⟨false, true, (mem_handleLegs g _).2 (Or.inl ⟨i, rfl⟩), by simp [level, hs0], ?_⟩
      simp only [level, if_true]
      linarith
    | right j =>
      simp only [handleStrand, Fin.addCases_right, loopStrand, loopHeight] at hh hq2
      have h0 : sin (π * s) = 0 := by linarith [(sin_pi_mul_mem hs).1]
      have he : s = 0 ∨ s = 1 := by
        by_contra hne
        push Not at hne
        have := sin_pos_of_pos_of_lt_pi (x := π * s)
          (mul_pos pi_pos (lt_of_le_of_ne hs.1 (Ne.symm hne.1)))
          (by nlinarith [pi_pos, lt_of_le_of_ne hs.2 hne.2])
        linarith
      have hq1 : q.2 = 1 := by rw [h0] at hq2; linarith
      rcases he with rfl | rfl
      · exact ⟨false, true, (mem_handleLegs g _).2 (Or.inr ⟨j, rfl⟩), by simp [level],
          by simp [level, hq1]⟩
      · exact ⟨true, true, (mem_handleLegs g _).2 (Or.inr ⟨j, rfl⟩), by simp [level],
          by simp [level, hq1]⟩
  legs_attached c top := by
    cases top
    · exact ⟨[], List.sortedLT_iff_pairwise.2 List.Pairwise.nil, by simp, by simp⟩
    · refine ⟨handleBasePlaces g row.length, sortedLT_handleBasePlaces g _,
        fun x hx => mem_Ioo_of_mem_handleBasePlaces g _ hx, ?_⟩
      simp only [if_true, handleLegs, handleBasePlaces]
      refine List.rel_append (List.forall₂_iff_get.2 ⟨by simp, fun i h₁ h₂ => ?_⟩)
        (List.rel_flatten (List.forall₂_iff_get.2 ⟨by simp, fun i h₁ h₂ => ?_⟩))
      · simp only [List.get_eq_getElem, List.getElem_ofFn, handleStrand, Fin.addCases_left]
        exact isLegAt_of_vertical g (b := 5 / 6) (by norm_num) (by simp [rowStrand, level])
          (by rw [(hasDerivAt_rowStrand g _ _ _).deriv]; simp [outward]) rfl
      · simp only [List.get_eq_getElem, List.getElem_ofFn, List.forall₂_cons,
          List.Forall₂.nil, and_true, handleStrand, Fin.addCases_right]
        refine ⟨?_, ?_⟩ <;>
          refine isLegAt_of_vertical g (b := 69 / 100 * π) (by positivity) ?_
            (deriv_loopStrand_level g _ _) rfl
        · simp [loopStrand, loopPlace, loopHeight, level, loopProfile_of_le]
        · norm_num [loopStrand, loopPlace, loopHeight, level, loopProfile_of_ge]
  strand_mem_openCube r s hs h := by
    induction r using Fin.addCases with
    | left i =>
      have hne : s ≠ level true :=
        h true ((isFree_handleGraph_iff g _).2 ⟨i, rfl⟩)
      have hlt : s < 1 := lt_of_le_of_ne hs.2 (by simpa [level] using hne)
      simp only [handleStrand, Fin.addCases_left, rowStrand]
      exact ⟨⟨rowPlace_mem_cube g _ i, by norm_num, by norm_num⟩, by linarith [hs.1],
        by linarith⟩
    | right j =>
      obtain ⟨h0, h1⟩ := sin_pi_mul_mem hs
      simp only [handleStrand, Fin.addCases_right, loopStrand, loopHeight]
      exact ⟨⟨loopPlace_mem_cube g j s, by norm_num, by norm_num⟩, by linarith, by linarith⟩
  plaque_mem_openCube c q hq := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    have hw : (0 : ℝ) ≤ 3 * g + 567 / 100 := by positivity
    refine ⟨⟨xinv_mem g ?_ ?_, by norm_num [handleSquare], by norm_num [handleSquare]⟩, ?_, ?_⟩
    · linarith [mul_nonneg h1 hw]
    · linarith [mul_le_of_le_one_left hw h2]
    · simp only [handleSquare]; linarith
    · simp only [handleSquare]; linarith
  free_end b hb := by
    obtain ⟨i, rfl⟩ := (isFree_handleGraph_iff g b).1 hb
    refine ⟨true, ((xinv g (rowPlace row.length i), 1 / 2), ((0, -1) : ℝ × ℝ), (row.get i).1,
      (row.get i).2), ⟨i, rfl⟩, ?_, ?_, ?_, rfl, ?_⟩
    · simp [handleColouring, handleColour]
    · simp [upward]
    · norm_num [handleStrand, rowStrand, level]
    · simp only [handleStrand, Fin.addCases_left]
      exact Filter.Eventually.of_forall fun s => ⟨rfl, rfl, trivial⟩

/-! ### Where the drawing is -/

/-- A point of the plane `y = 1/2` of the cube over the disc with holes, at a margin from the
boundary. -/
def InDiscWithHoles (p : ℝ × ℝ × ℝ) : Prop :=
  p.2.1 = 1 / 2 ∧ p.2.2 ≤ 9 / 10 ∧ ∃ q, p.1 = xinv g q ∧
    q ^ 2 + (6 * p.2.2 - 3) ^ 2 + 1 / 2 ≤ (3 * g + 5) ^ 2 ∧
      ∀ j : Fin (g + 1), 3 / 2 ≤ (q - 3 * (j + 1)) ^ 2 + (6 * p.2.2 - 3) ^ 2

theorem inDiscWithHoles_loopStrand (j : Fin (g + 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    InDiscWithHoles g (loopStrand g j s) := by
  obtain ⟨u0, u1⟩ := sin_pi_mul_mem hs
  refine ⟨rfl, by simp only [loopStrand, loopHeight]; linarith, _, rfl, ?_, fun k => ?_⟩
  · obtain ⟨h1, h2⟩ := loopPlace_mem g j s
    have h0 := Nat.cast_nonneg (α := ℝ) (j : ℕ)
    have hj : (j : ℝ) + 1 ≤ g + 1 := by exact_mod_cast j.2
    simp only [loopStrand, loopHeight]
    nlinarith [Nat.cast_nonneg (α := ℝ) g]
  · simp only [loopStrand, loopHeight]
    rcases eq_or_ne k j with rfl | hkj
    · have hc := cos_sq_le_loopProfile_sq hs
      rw [cos_sq'] at hc
      simp only [loopPlace]
      nlinarith [sq_nonneg (sin (π * s) - 11 / 20)]
    · have hd : 1 ≤ |(j : ℝ) - k| := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkj) with hlt | hlt
        · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hlt
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
          rw [abs_of_nonpos (by linarith)]
          linarith
      obtain ⟨h1, h2⟩ := loopPlace_mem g j s
      have h155 : 155 / 100 ≤ |loopPlace g j s - 3 * ((k : ℝ) + 1)| := by
        rcases le_abs'.1 hd with hd | hd
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      nlinarith [sq_abs (loopPlace g j s - 3 * ((k : ℝ) + 1))]

theorem inDiscWithHoles_handleSquare {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    InDiscWithHoles g (handleSquare g q) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  have hg := Nat.cast_nonneg (α := ℝ) g
  refine ⟨rfl, by simp only [handleSquare]; linarith, _, rfl, ?_, fun k => ?_⟩
  · simp only [handleSquare]
    nlinarith [mul_le_of_le_one_left (a := q.1) (b := 3 * (g : ℝ) + 567 / 100) (by positivity) h2,
      mul_nonneg h1 (show (0 : ℝ) ≤ 3 * g + 567 / 100 by positivity)]
  · simp only [handleSquare]
    nlinarith [sq_nonneg (-(6 / 5) + q.1 * (3 * (g : ℝ) + 567 / 100) - 3 * ((k : ℝ) + 1))]

theorem inDiscWithHoles_rowStrand {n : ℕ} (i : Fin n) {s : ℝ} (hs : 0 ≤ s)
    (hs' : 1 / 6 + 5 / 6 * s ≤ 9 / 10) : InDiscWithHoles g (rowStrand g n i s) := by
  obtain ⟨h1, h2⟩ := rowPlace_mem n i
  have hg := Nat.cast_nonneg (α := ℝ) g
  refine ⟨rfl, hs', _, rfl, ?_, fun k => ?_⟩
  · simp only [rowStrand]
    nlinarith
  · simp only [rowStrand]
    nlinarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)]

/-- **The drawing stays over the disc with holes, or over the points of the row.** -/
theorem handleDiagram_support {φ : 𝟙_ C ⟶ rowObj (handleRow g row loops)} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ (handleDiagram g row loops φ).support) :
    InDiscWithHoles g p ∨ ∃ (i : Fin row.length), ∃ t ∈ Icc (9 / 10 : ℝ) 1,
      p = (xinv g (rowPlace row.length i), 1 / 2, t) := by
  rcases hp with hp | hp
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
    induction r using Fin.addCases with
    | left i =>
      simp only [handleDiagram, handleStrand, Fin.addCases_left]
      rcases le_total (1 / 6 + 5 / 6 * s) (9 / 10) with h | h
      · exact Or.inl (inDiscWithHoles_rowStrand g i hs.1 h)
      · exact Or.inr ⟨i, _, ⟨h, by linarith [hs.2]⟩, rfl⟩
    | right j =>
      simp only [handleDiagram, handleStrand, Fin.addCases_right]
      exact Or.inl (inDiscWithHoles_loopStrand g j hs)
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact Or.inl (inDiscWithHoles_handleSquare g hq)

end DGGPR.StateSpace.Handlebody

end
