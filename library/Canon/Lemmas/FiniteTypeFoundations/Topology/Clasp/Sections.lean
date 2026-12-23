/-
The square tubes of both faces in the slabs, and the maps which widen them.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Slabs
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Straighten
import Canon.FiniteTypeFoundations.BottomTopTangle.Cube

/-!
# Square tubes around the hooks of the two faces

In the coordinates of a hook, in which it hangs from the ceiling, the square tube of half width
`r` consists of the points at distance less than `r` from the hook in the largest of the two
coordinates of a section.  Pinching the sections along their rays changes the width of all tubes
of one face at once, by a homeomorphism of space which keeps the cube and the nonnegative heights.

## Main definitions

* `FiniteTypeFoundations.Clasp.openSquares`, `closedSquares`: the tubes of one face.
* `FiniteTypeFoundations.Clasp.widenSlabs`: the change of width.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations

namespace Clasp

/-- The exchange which makes the hook of a face a top one. -/
def faceTurn : Bool → (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ)
  | true => Homeomorph.refl _
  | false => turnHalf

theorem faceTurn_faceTurn (top : Bool) (p : ℝ × ℝ × ℝ) : faceTurn top (faceTurn top p) = p := by
  cases top
  exacts [turnHalf_turnHalf p, rfl]

theorem faceTurn_not (top : Bool) (p : ℝ × ℝ × ℝ) :
    faceTurn (!top) p = turnHalf (faceTurn top p) := by
  cases top
  exacts [(turnHalf_turnHalf p).symm, rfl]

/-- The distance from a square top hook in its sections. -/
def hookDist (p : ℝ × ℝ × ℝ) : ℝ :=
  max |squareGauge p.2 - 60| |p.1|

theorem continuous_hookDist : Continuous hookDist := by
  unfold hookDist
  exact ((continuous_squareGauge.comp continuous_snd).sub continuous_const).abs.max (by fun_prop)

theorem mem_squareTop_iff {r : ℝ} {p : ℝ × ℝ × ℝ} : p ∈ squareTop r ↔ hookDist p < r := by
  rw [hookDist, max_lt_iff, squareTop, mem_ofPred_eq, and_comm]

/-- Near a hook both horizontal coordinates of a slab are small. -/
theorem abs_le_of_hookDist {top : Bool} {p : ℝ × ℝ × ℝ} (h : hookDist (faceTurn top p) ≤ 14) :
    |p.1| ≤ 74 ∧ |p.2.1| ≤ 74 := by
  obtain ⟨hu, hX⟩ := max_le_iff.1 h
  have hN := (abs_le.1 hu).2
  have hy : |(faceTurn top p).2.1| ≤ 74 :=
    le_trans (le_max_left _ (-(5 / 3) * (faceTurn top p).2.2)) (by
      simp only [squareGauge] at hN; linarith)
  cases top
  · exact ⟨hy, hX.trans (by norm_num)⟩
  · exact ⟨hX.trans (by norm_num), hy⟩

/-- The hooks of the two faces are far apart. -/
theorem lt_hookDist_turnHalf {p : ℝ × ℝ × ℝ} (h : hookDist p ≤ 14) :
    14 < hookDist (turnHalf p) := by
  by_contra hc
  obtain ⟨hu, hX⟩ := max_le_iff.1 h
  obtain ⟨hv, hy⟩ := max_le_iff.1 (not_lt.1 hc)
  simp only [turnHalf_apply] at hv hy
  have h1 := (abs_le.1 hu).1
  have h2 := (abs_le.1 hv).1
  rcases max_cases |p.2.1| (-(5 / 3) * p.2.2) with ⟨e, -⟩ | ⟨e, -⟩ <;>
    rcases max_cases |p.1| (-(5 / 3) * -p.2.2) with ⟨e', -⟩ | ⟨e', -⟩ <;>
    simp only [squareGauge, e, e'] at h1 h2 <;> linarith

/-- Above the middle the distance from a hook does not depend on the height. -/
theorem hookDist_congr {p p' : ℝ × ℝ × ℝ} (hX : p'.1 = p.1) (hy : p'.2.1 = p.2.1)
    (hz : p'.2.2 = p.2.2 ∨ 0 ≤ p.2.2 ∧ 0 ≤ p'.2.2) : hookDist p' = hookDist p := by
  rcases hz with h | ⟨h, h'⟩
  · rw [show p' = p from Prod.ext hX (Prod.ext hy h)]
  · simp only [hookDist, squareGauge_of_nonneg h, squareGauge_of_nonneg h', hX, hy]

/-! ### Changing the width of one tube -/

/-- The pinch of the sections from the half width `y.1` to `y.2`, both clamped to `[3, 11]`. -/
def widthPinch : RadialPinch (ℝ × ℝ) (ℝ × ℝ) where
  gauge v := max |v.1| |v.2|
  knot _ y := max 3 (min 11 y.1)
  image _ y := max 3 (min 11 y.2)
  start := 0
  stop := 14
  room := 3
  continuous_gauge := by fun_prop
  gauge_nonneg _ := le_max_of_le_left (abs_nonneg _)
  eq_zero_of_gauge v h := Prod.ext (abs_nonpos_iff.1 ((le_max_left _ _).trans h.le))
    (abs_nonpos_iff.1 ((le_max_right _ _).trans h.le))
  gauge_smul k v hk := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hk]
    exact (mul_max_of_nonneg _ _ hk.le).symm
  continuousOn_knot := (by fun_prop :
    Continuous fun q : (ℝ × ℝ) × ℝ × ℝ => max 3 (min 11 q.2.1)).continuousOn
  continuousOn_image := (by fun_prop :
    Continuous fun q : (ℝ × ℝ) × ℝ × ℝ => max 3 (min 11 q.2.2)).continuousOn
  knot_smul _ _ _ _ := rfl
  image_smul _ _ _ _ := rfl
  start_nonneg := le_rfl
  room_pos := by norm_num
  knot_mem _ _ := ⟨by simp, max_le (by norm_num) ((min_le_left _ _).trans (by norm_num))⟩
  image_mem _ _ := ⟨by simp, max_le (by norm_num) ((min_le_left _ _).trans (by norm_num))⟩

/-- The section map changing the half width `b` to `c`. -/
def widthSection (b c : ℝ) (q : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((widthPinch.toFun (q.1, (b, c))).1, q.2)

/-- The change of the half width `b` to `c` of one square tube. -/
def widenHook (b c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  hookMap (widthSection b c) p

theorem widthSection_of_le {b c : ℝ} {q : (ℝ × ℝ) × ℝ} (h : 14 ≤ max |q.1.1| |q.1.2|) :
    widthSection b c q = q := by
  rw [widthSection, widthPinch.toFun_of_le_gauge (q := (q.1, (b, c))) h]

theorem widthSection_widthSection (b c : ℝ) (q : (ℝ × ℝ) × ℝ) :
    widthSection c b (widthSection b c q) = q :=
  Prod.ext (congrArg Prod.fst (widthPinch.leftInverse (q.1, (b, c))) :) rfl

theorem widthSection_fix (b c : ℝ) :
    (∀ q : (ℝ × ℝ) × ℝ, 30 ≤ |q.1.1| → widthSection b c q = q) ∧
      ∀ q : (ℝ × ℝ) × ℝ, |q.1.1| < 30 → |(widthSection b c q).1.1| < 30 := by
  refine ⟨fun q hq => widthSection_of_le (le_max_of_le_left (by linarith)), fun q hq => ?_⟩
  rcases le_or_gt 14 (max |q.1.1| |q.1.2|) with h | h
  · rwa [widthSection_of_le h]
  · by_contra hc
    rw [not_lt] at hc
    have e := widthSection_of_le (b := c) (c := b) (q := widthSection b c q)
      (le_max_of_le_left (by linarith))
    rw [widthSection_widthSection] at e
    rw [← e] at hc
    linarith

theorem widenHook_widenHook (b c : ℝ) (p : ℝ × ℝ × ℝ) :
    widenHook c b (widenHook b c p) = p :=
  hookMap_hookMap (widthSection_widthSection b c) (fun _ => rfl) (widthSection_fix b c).1
    (widthSection_fix c b).1 (widthSection_fix b c).2 (widthSection_fix c b).2 p

theorem hookDist_widenHook {b c : ℝ} (hb : b ∈ Icc (3 : ℝ) 11) (hc : c ∈ Icc (3 : ℝ) 11)
    (p : ℝ × ℝ × ℝ) : hookDist (widenHook b c p) = pinch 0 b c 14 (hookDist p) := by
  obtain ⟨hN, -, -⟩ := hookMap_spec (widthSection_fix b c).1 (widthSection_fix b c).2 p
  rw [widenHook, hookDist, hN, add_sub_cancel_left]
  have h := widthPinch.gauge_toFun ((squareGauge p.2 - 60, p.1), (b, c))
  simp only [widthPinch, min_eq_right hb.2, max_eq_right hb.1, min_eq_right hc.2,
    max_eq_right hc.1] at h
  exact h

theorem widenHook_of_le {b c : ℝ} {p : ℝ × ℝ × ℝ} (h : 14 ≤ hookDist p) : widenHook b c p = p :=
  hookMap_of_eq (widthSection_of_le h)

theorem widenHook_self (b : ℝ) (p : ℝ × ℝ × ℝ) : widenHook b b p = p :=
  hookMap_of_eq (Prod.ext (congrArg Prod.fst (widthPinch.toFun_of_knot_eq
    (q := ((squareGauge p.2 - 60, p.1), (b, b))) rfl) :) rfl)

theorem widenHook_height (b c : ℝ) (p : ℝ × ℝ × ℝ) :
    (0 ≤ p.2.2 → (widenHook b c p).2.2 = p.2.2) ∧
      (p.2.2 < 0 → (widenHook b c p).2.2 < 0) := by
  obtain ⟨-, -, m, hm, -, hz, -⟩ :=
    hookMap_spec (widthSection_fix b c).1 (widthSection_fix b c).2 p
  simp only [widenHook, hz]
  refine ⟨fun h => by rw [max_eq_right h, min_eq_left h, zero_mul, add_zero], fun h => ?_⟩
  rw [max_eq_left h.le, min_eq_right h.le, zero_add]
  exact mul_neg_of_neg_of_pos h hm

theorem continuous_widenHook :
    Continuous fun x : (ℝ × ℝ) × ℝ × ℝ × ℝ => widenHook x.1.1 x.1.2 x.2 := by
  have hN : Continuous fun x : (ℝ × ℝ) × ℝ × ℝ × ℝ => squareGauge x.2.2 :=
    continuous_squareGauge.comp (by fun_prop)
  have hq : Continuous fun x : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
      (widthPinch.toFun ((squareGauge x.2.2 - 60, x.2.1), x.1)).1 :=
    continuous_fst.comp (widthPinch.continuous_toFun.comp (by fun_prop))
  have hm : Continuous fun x : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
      1 + ((widthPinch.toFun ((squareGauge x.2.2 - 60, x.2.1), x.1)).1.1 -
        (squareGauge x.2.2 - 60)) / max (squareGauge x.2.2) 30 :=
    continuous_const.add (((continuous_fst.comp hq).sub (hN.sub continuous_const)).div
      (hN.max continuous_const) fun x =>
        ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _)))
  exact (continuous_snd.comp hq).prodMk (((continuous_fst.comp (continuous_snd.comp
    continuous_snd)).mul hm).prodMk ((continuous_const.max (continuous_snd.comp (continuous_snd.comp
      continuous_snd))).add ((continuous_const.min (continuous_snd.comp (continuous_snd.comp
      continuous_snd))).mul hm)))

/-! ### The tubes of a face -/

variable {g : ℕ}

/-- The coordinates of the slab of handle `i` in which its hook of the face is a top one. -/
def hookView (top : Bool) (i : Fin g) : Space ≃ₜ ℝ × ℝ × ℝ :=
  (chart i).trans (faceTurn top)

theorem hookView_apply (top : Bool) (i : Fin g) (q : Space) :
    hookView top i q = faceTurn top (chart i q) := rfl

theorem hookView_height (top : Bool) (i : Fin g) (q : Space) :
    (hookView top i q).2.2 = 240 * (faceHeight top * q 2) := by
  cases top <;> simp [hookView_apply, faceTurn, turnHalf_apply, chart_apply, faceHeight]

/-- The open square tubes of half width `r` of a face. -/
def openSquares (g : ℕ) (top : Bool) (r : ℝ) : Set Space :=
  {q | ∃ i : Fin g, hookDist (hookView top i q) < r}

/-- The closed square tubes of half width `r` of a face. -/
def closedSquares (g : ℕ) (top : Bool) (r : ℝ) : Set Space :=
  {q | ∃ i : Fin g, hookDist (hookView top i q) ≤ r}

variable {top : Bool} {i j : Fin g} {q : Space} {r r' : ℝ}

theorem isOpen_openSquares : IsOpen (openSquares g top r) := by
  rw [openSquares, ofPred_exists]
  exact isOpen_iUnion fun i =>
    isOpen_lt (continuous_hookDist.comp (hookView top i).continuous) continuous_const

theorem isClosed_closedSquares : IsClosed (closedSquares g top r) := by
  rw [closedSquares, ofPred_exists]
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_le (continuous_hookDist.comp (hookView top i).continuous) continuous_const

theorem openSquares_subset_closedSquares : openSquares g top r ⊆ closedSquares g top r :=
  fun _ ⟨i, h⟩ => ⟨i, h.le⟩

theorem openSquares_mono (h : r ≤ r') : openSquares g top r ⊆ openSquares g top r' :=
  fun _ ⟨i, hi⟩ => ⟨i, hi.trans_le h⟩

theorem closedSquares_mono (h : r ≤ r') : closedSquares g top r ⊆ closedSquares g top r' :=
  fun _ ⟨i, hi⟩ => ⟨i, hi.trans h⟩

theorem closedSquares_subset_openSquares (h : r < r') :
    closedSquares g top r ⊆ openSquares g top r' :=
  fun _ ⟨i, hi⟩ => ⟨i, hi.trans_lt h⟩

/-- The slab of a point near a hook. -/
theorem abs_chart_le_of_hookDist (h : hookDist (hookView top i q) ≤ 14) :
    |(chart i q).1| ≤ 74 ∧ |(chart i q).2.1| ≤ 74 :=
  abs_le_of_hookDist h

theorem eq_of_hookDist {top' : Bool} (h : hookDist (hookView top i q) ≤ 14)
    (h' : hookDist (hookView top' j q) ≤ 14) : i = j := by
  by_contra hne
  linarith [le_abs_chart_of_ne hne ((abs_chart_le_of_hookDist h).1.trans (by norm_num)),
    (abs_chart_le_of_hookDist h').1]

/-- Near a hook a point is inside the walls of the cube. -/
theorem abs_lt_one_of_hookDist (h : hookDist (hookView top i q) ≤ 14) : |q 0| < 1 ∧ |q 1| < 1 := by
  obtain ⟨hX, hy⟩ := abs_chart_le_of_hookDist h
  simp only [chart_apply, abs_mul, abs_of_pos (show (0 : ℝ) < 240 by norm_num)] at hX hy
  exact ⟨abs_zero_lt_one (i := i) (by linarith), by linarith⟩

/-- A point near a hook is neither near one of the other face nor, far from the middle on the side
of the hook's face, near any such. -/
theorem notMem_closedSquares_not
    (h : 1 / 5 ≤ faceHeight top * q 2 ∨ q ∈ closedSquares g top 14) :
    q ∉ closedSquares g (!top) 14 := by
  rintro ⟨j, hj⟩
  rcases h with h | ⟨i, hi⟩
  · have hz := hookView_height (!top) j q
    have e : faceHeight (!top) = -faceHeight top := by cases top <;> simp [faceHeight]
    rw [e] at hz
    have hu := (abs_le.1 (max_le_iff.1 hj).1).2
    have := le_max_right |(hookView (!top) j q).2.1| (-(5 / 3) * (hookView (!top) j q).2.2)
    simp only [squareGauge] at hu
    linarith
  · obtain rfl := eq_of_hookDist hi hj
    have := lt_hookDist_turnHalf hi
    rw [hookView_apply, ← faceTurn_not, ← hookView_apply] at this
    linarith

/-- The width of all the tubes of a face changed from `b` to `c`. -/
def widenSlabs (g : ℕ) (top : Bool) (b c : ℝ) : Space → Space :=
  slabMap (fun p => faceTurn top (widenHook b c (faceTurn top p))) g

theorem widenFace_of_far {b c : ℝ} {p : ℝ × ℝ × ℝ} (h : 120 ≤ |p.1|) :
    faceTurn top (widenHook b c (faceTurn top p)) = p := by
  rw [widenHook_of_le, faceTurn_faceTurn]
  by_contra hc
  linarith [(abs_le_of_hookDist (not_le.1 hc).le).1]

theorem widenSlabs_widenSlabs (b c : ℝ) (q : Space) :
    widenSlabs g top c b (widenSlabs g top b c q) = q :=
  slabMap_slabMap (fun _ => widenFace_of_far) (fun _ => widenFace_of_far)
    (fun p => by rw [faceTurn_faceTurn, widenHook_widenHook, faceTurn_faceTurn]) q

theorem hookView_widenSlabs {b c : ℝ} (h : |(chart i q).1| ≤ 120) :
    hookView top i (widenSlabs g top b c q) = widenHook b c (hookView top i q) := by
  rw [hookView_apply, widenSlabs, slabMap_eq (fun _ => widenFace_of_far) h,
    Homeomorph.apply_symm_apply, faceTurn_faceTurn, hookView_apply]

theorem abs_chart_widenSlabs {b c : ℝ} (h : |(chart i q).1| ≤ 120) :
    |(chart i (widenSlabs g top b c q)).1| ≤ 120 := by
  rw [widenSlabs, slabMap_eq (fun _ => widenFace_of_far) h, Homeomorph.apply_symm_apply]
  by_contra hc
  have e := widenFace_of_far (top := top) (b := c) (c := b) (not_le.1 hc).le
  rw [faceTurn_faceTurn, widenHook_widenHook, faceTurn_faceTurn] at e
  rw [← e] at hc
  exact hc h

theorem widenSlabs_of_far {b c : ℝ} (h : ∀ i : Fin g, 14 ≤ hookDist (hookView top i q)) :
    widenSlabs g top b c q = q :=
  slabMap_of_far fun i => by
    rw [← hookView_apply, widenHook_of_le (h i), hookView_apply, faceTurn_faceTurn]

theorem widenSlabs_self (b : ℝ) (q : Space) : widenSlabs g top b b q = q :=
  slabMap_of_far fun i => by rw [widenHook_self, faceTurn_faceTurn]

/-- The distance from each hook is pinched, or it stays large. -/
theorem hookDist_widenSlabs {b c : ℝ} (hb : b ∈ Icc (3 : ℝ) 11) (hc : c ∈ Icc (3 : ℝ) 11)
    (i : Fin g) (q : Space) :
    hookDist (hookView top i (widenSlabs g top b c q)) =
        pinch 0 b c 14 (hookDist (hookView top i q)) ∨
      14 < hookDist (hookView top i q) ∧
        14 < hookDist (hookView top i (widenSlabs g top b c q)) := by
  rcases le_or_gt |(chart i q).1| 120 with h | h
  · exact Or.inl (by rw [hookView_widenSlabs h, hookDist_widenHook hb hc])
  refine Or.inr ⟨?_, ?_⟩ <;> by_contra hd <;> rw [not_lt] at hd
  · linarith [(abs_chart_le_of_hookDist hd).1]
  · have := abs_chart_widenSlabs (top := top) (b := c) (c := b)
      ((abs_chart_le_of_hookDist hd).1.trans (by norm_num : (74 : ℝ) ≤ 120))
    rw [widenSlabs_widenSlabs] at this
    linarith

theorem widenSlabs_mem_squares {b c : ℝ} (hb : b ∈ Icc (3 : ℝ) 11) (hc : c ∈ Icc (3 : ℝ) 11) :
    (widenSlabs g top b c q ∈ openSquares g top c ↔ q ∈ openSquares g top b) ∧
      (widenSlabs g top b c q ∈ closedSquares g top c ↔ q ∈ closedSquares g top b) := by
  have hab : (0 : ℝ) < b := by linarith [hb.1]
  have hbd : b < 14 := by linarith [hb.2]
  have hm := strictMono_pinch hab hbd (show (0 : ℝ) < c by linarith [hc.1])
    (show c < 14 by linarith [hc.2])
  have hk : pinch 0 b c 14 b = c := pinch_apply_knot hab hbd
  constructor <;> refine exists_congr fun i => ?_ <;>
    rcases hookDist_widenSlabs hb hc i q with e | ⟨e, e'⟩
  · have := hm.lt_iff_lt (a := hookDist (hookView top i q)) (b := b)
    rwa [hk, ← e] at this
  · exact iff_of_false (by linarith [hc.2]) (by linarith [hb.2])
  · have := hm.le_iff_le (a := hookDist (hookView top i q)) (b := b)
    rwa [hk, ← e] at this
  · exact iff_of_false (by linarith [hc.2]) (by linarith [hb.2])

/-- Widening keeps the heights on the side of the face. -/
theorem widenSlabs_height (b c : ℝ) (q : Space) :
    (0 ≤ faceHeight top * q 2 →
      faceHeight top * widenSlabs g top b c q 2 = faceHeight top * q 2) ∧
    (faceHeight top * q 2 < 0 → faceHeight top * widenSlabs g top b c q 2 < 0) := by
  by_cases h : ∃ i : Fin g, |(chart i q).1| ≤ 120
  · obtain ⟨i, hi⟩ := h
    have hz := hookView_height top i q
    have hz' := hookView_height top i (widenSlabs g top b c q)
    rw [hookView_widenSlabs hi] at hz'
    obtain ⟨h1, h2⟩ := widenHook_height b c (hookView top i q)
    rw [hz, hz'] at h1 h2
    exact ⟨fun h => by linarith [h1 (by linarith)], fun h => by linarith [h2 (by linarith)]⟩
  · rw [not_exists] at h
    rw [widenSlabs_of_far fun i => le_of_not_gt fun hd =>
      h i ((abs_chart_le_of_hookDist hd.le).1.trans (by norm_num))]
    exact ⟨fun _ => rfl, id⟩

theorem abs_faceHeight_mul {z : ℝ} : |faceHeight top * z| = |z| := by
  cases top <;> simp [faceHeight]

/-- Widening keeps the cube. -/
theorem widenSlabs_mem_cube (b c : ℝ) (hq : q ∈ standardCube) :
    widenSlabs g top b c q ∈ standardCube := by
  by_cases h : ∀ i : Fin g, 14 ≤ hookDist (hookView top i q)
  · rwa [widenSlabs_of_far h]
  rw [not_forall] at h
  obtain ⟨i, hi⟩ := h
  rw [not_le] at hi
  have hi' : hookDist (hookView top i (widenSlabs g top b c q)) < 14 := by
    rw [hookView_widenSlabs ((abs_chart_le_of_hookDist hi.le).1.trans (by norm_num))]
    by_contra hc
    have e := widenHook_of_le (b := c) (c := b) (not_lt.1 hc)
    rw [widenHook_widenHook] at e
    rw [← e] at hc
    exact hc hi
  obtain ⟨h0, h1⟩ := abs_lt_one_of_hookDist hi'.le
  refine ⟨h0.le, h1.le, ?_⟩
  rw [← abs_faceHeight_mul (top := top)]
  obtain ⟨hp, hn⟩ := widenSlabs_height (g := g) (top := top) b c q
  rcases le_or_gt 0 (faceHeight top * q 2) with h | h
  · rw [hp h, abs_faceHeight_mul]; exact hq.2.2
  · rw [abs_of_neg (hn h)]
    have hu := (abs_lt.1 (max_lt_iff.1 hi').1).2
    simp only [squareGauge, hookView_height] at hu
    linarith [le_max_right |(hookView top i (widenSlabs g top b c q)).2.1|
      (-(5 / 3) * (240 * (faceHeight top * widenSlabs g top b c q 2)))]

theorem continuous_widenSlabs :
    Continuous fun x : (ℝ × ℝ) × Space => widenSlabs g top x.1.1 x.1.2 x.2 := by
  unfold widenSlabs slabMap
  exact continuous_snd.add (continuous_finsetSum _ fun i _ =>
    ((chart i).symm.continuous.comp ((faceTurn top).continuous.comp (continuous_widenHook.comp
      (continuous_fst.prodMk ((faceTurn top).continuous.comp
        ((chart i).continuous.comp continuous_snd)))))).sub continuous_snd)

end Clasp

end FiniteTypeFoundations

end
