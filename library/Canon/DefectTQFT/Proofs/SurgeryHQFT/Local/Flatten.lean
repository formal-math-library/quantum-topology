/-
Flattening a tetrahedron from one of its vertices onto the opposite face.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Order.IntermediateValue

/-!
# A tetrahedron flattened over a triangle

The tetrahedron is sent over the triangle of its first three barycentric coordinates so that the
three faces through the last vertex cover the triangle at height `0` and the last face lies above.
Along a fibre the smallest of these coordinates `m` increases.  The height is `m` for small `m` and
`(b 0 + b 2) / 2` once `m` is at least `1 / 100`, and near the barycentre of a lower face the
fibres are lines towards the centroid.  The inverse is explicit along the fibres.

## Main definitions

* `DefectTQFT.Flatten.height`, `DefectTQFT.Flatten.ground`: the height and the place.
* `DefectTQFT.Flatten.fibrePoint`: the points of a fibre.

## Main results

* `DefectTQFT.Flatten.eq_of_height_eq_of_ground_eq`: the map is injective.
* `DefectTQFT.Flatten.exists_height_eq`: each fibre runs from height `0` to the top face.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.Flatten

/-! ### Three numbers -/

/-- The least of three numbers. -/
def least (c : Fin 3 → ℝ) : ℝ :=
  min (c 0) (min (c 1) (c 2))

/-- The middle of three numbers. -/
def mid (c : Fin 3 → ℝ) : ℝ :=
  max (min (c 0) (c 1)) (max (min (c 1) (c 2)) (min (c 0) (c 2)))

/-- The excesses of three numbers over the least. -/
def excess (c : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  c i - least c

theorem least_le (c : Fin 3 → ℝ) (i : Fin 3) : least c ≤ c i := by
  fin_cases i <;> simp [least]

theorem exists_eq_least (c : Fin 3 → ℝ) : ∃ i, c i = least c := by
  rcases min_choice (c 1) (c 2) with h | h <;> rcases min_choice (c 0) (min (c 1) (c 2)) with k | k
  · exact ⟨0, k.symm⟩
  · exact ⟨1, (k.trans h).symm⟩
  · exact ⟨0, k.symm⟩
  · exact ⟨2, (k.trans h).symm⟩

theorem least_le_mid (c : Fin 3 → ℝ) : least c ≤ mid c :=
  le_max_of_le_left (le_min (least_le c 0) (least_le c 1))

theorem eq_least_or_mid_le (c : Fin 3 → ℝ) (i : Fin 3) : c i = least c ∨ mid c ≤ c i := by
  rcases le_total (c 0) (c 1) with h01 | h01 <;> rcases le_total (c 1) (c 2) with h12 | h12 <;>
    rcases le_total (c 0) (c 2) with h02 | h02 <;>
      fin_cases i <;>
        simp only [least, mid, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, min_eq_left,
          min_eq_right, max_eq_left, max_eq_right, h01, h12, h02, le_refl, true_or, or_true] <;>
        grind

theorem Monotone.least_comp {g : ℝ → ℝ} (hg : Monotone g) (c : Fin 3 → ℝ) :
    least (g ∘ c) = g (least c) := by
  simp [least, hg.map_min]

theorem Monotone.mid_comp {g : ℝ → ℝ} (hg : Monotone g) (c : Fin 3 → ℝ) :
    mid (g ∘ c) = g (mid c) := by
  simp [mid, hg.map_min, hg.map_max]

theorem least_excess (c : Fin 3 → ℝ) : least (excess c) = 0 :=
  (Monotone.least_comp (g := fun t => t - least c) (fun _ _ h => by simpa using h) c).trans
    (sub_self _)

theorem continuous_least : Continuous least := by
  unfold least
  fun_prop

theorem continuous_mid : Continuous mid := by
  unfold mid
  fun_prop

/-! ### Spreading and gathering -/

/-- The two larger of three excesses moved up by `x`, at most by the middle one. -/
def spread (x : ℝ) (c : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  c i + min (c i) (min x (mid c))

/-- The two larger of three excesses moved down by `x`, at most by half the middle one. -/
def gather (x : ℝ) (n : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  n i - min (n i) (min x (mid n / 2))

theorem spread_eq (x : ℝ) (c : Fin 3 → ℝ) :
    spread x c = (fun t => t + min t (min x (mid c))) ∘ c :=
  rfl

theorem gather_eq (x : ℝ) (n : Fin 3 → ℝ) :
    gather x n = (fun t => t - min t (min x (mid n / 2))) ∘ n :=
  rfl

theorem monotone_add_min (X : ℝ) : Monotone fun t => t + min t X := fun _ _ h => by
  show _ + min _ X ≤ _ + min _ X
  gcongr

theorem monotone_sub_min (X : ℝ) : Monotone fun t : ℝ => t - min t X := fun a b h => by
  show a - min a X ≤ b - min b X
  grind

theorem least_spread {x : ℝ} (hx : 0 ≤ x) {c : Fin 3 → ℝ} (hc : least c = 0) :
    least (spread x c) = 0 := by
  rw [spread_eq, Monotone.least_comp (monotone_add_min _), hc]
  simp [le_min hx (hc ▸ least_le_mid c)]

theorem least_gather {x : ℝ} (hx : 0 ≤ x) {n : Fin 3 → ℝ} (hn : least n = 0) :
    least (gather x n) = 0 := by
  rw [gather_eq, Monotone.least_comp (monotone_sub_min _), hn]
  simp [le_min hx (half_pos_or (hn ▸ least_le_mid n))]
where
  half_pos_or {a : ℝ} (h : 0 ≤ a) : 0 ≤ a / 2 := by linarith

theorem gather_spread {x : ℝ} (hx : 0 ≤ x) {c : Fin 3 → ℝ} (hc : least c = 0) :
    gather x (spread x c) = c := by
  have hm : 0 ≤ mid c := hc ▸ least_le_mid c
  have e : mid (spread x c) = mid c + min x (mid c) := by
    rw [spread_eq, Monotone.mid_comp (monotone_add_min _)]
    simp [min_le_right]
  funext i
  simp only [gather, e]
  rcases eq_least_or_mid_le c i with h | h
  · simp only [spread, h, hc]
    grind
  · simp only [spread]
    grind

theorem spread_gather {x : ℝ} (hx : 0 ≤ x) {n : Fin 3 → ℝ} (hn : least n = 0) :
    spread x (gather x n) = n := by
  have hm : 0 ≤ mid n := hn ▸ least_le_mid n
  have e : mid (gather x n) = mid n - min (mid n) (min x (mid n / 2)) := by
    rw [gather_eq, Monotone.mid_comp (monotone_sub_min _)]
  funext i
  simp only [spread, e]
  set X := min x (mid n / 2) with hX
  have hX0 : 0 ≤ X := le_min hx (by linarith)
  have hXm : X ≤ mid n / 2 := min_le_right _ _
  have hY : min x (mid n - min (mid n) X) = X := by
    rw [min_eq_right (by linarith : X ≤ mid n)]
    refine le_antisymm ?_ (le_min (min_le_left _ _) (by linarith))
    rcases min_choice x (mid n / 2) with k | k <;> rw [← hX] at k
    · exact k.symm ▸ min_le_left _ _
    · exact (min_le_right _ _).trans (by linarith)
  rw [hY]
  rcases eq_least_or_mid_le n i with h | h
  · simp [gather, h, hn, ← hX, hX0]
  · have : X ≤ n i - X := by linarith
    simp [gather, ← hX, min_eq_right (by linarith : X ≤ n i), min_eq_right this]

theorem spread_zero {c : Fin 3 → ℝ} (hc : least c = 0) : spread 0 c = c := by
  funext i
  simp [spread, min_eq_left (hc ▸ least_le_mid c), hc ▸ least_le c i]

theorem gather_zero {n : Fin 3 → ℝ} (hn : least n = 0) : gather 0 n = n := by
  funext i
  have hm : 0 ≤ mid n := hn ▸ least_le_mid n
  simp [gather, min_eq_left (by linarith : (0 : ℝ) ≤ mid n / 2), hn ▸ least_le n i]

theorem gather_sub_le {x x' d : ℝ} (hd : 0 ≤ d) (h : x' - x ≤ d) (n : Fin 3 → ℝ) (i : Fin 3) :
    gather x n i - gather x' n i ≤ d := by
  simp only [gather]
  grind

theorem gather_of_eq_zero {x : ℝ} (hx : 0 ≤ x) {n : Fin 3 → ℝ} (hn : least n = 0) {i : Fin 3}
    (h : n i = 0) : gather x n i = 0 := by
  have hm : 0 ≤ mid n := hn ▸ least_le_mid n
  simp [gather, h, le_min hx (by linarith : (0 : ℝ) ≤ mid n / 2)]

/-- Where the middle excess is at least the step, only the least keeps its place. -/
theorem spread_apply {x : ℝ} (hx : 0 ≤ x) {c : Fin 3 → ℝ} (h : x ≤ mid c) (i : Fin 3)
    (hi : x ≤ c i) : spread x c i = c i + x := by
  simp [spread, h, hi]

/-! ### The fibres -/

/-- The weight of the linear height: `0` up to `1 / 200`, `1` from `1 / 100` on. -/
def footWeight (m : ℝ) : ℝ :=
  Real.smoothTransition (200 * m - 1)

/-- The step that stands the fibres upright at the barycentres of the lower faces. -/
def footShift (m : ℝ) : ℝ :=
  4 / 3 * m * (1 - footWeight m)

theorem monotone_footWeight : Monotone footWeight := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

theorem contDiff_footWeight : ContDiff ℝ ∞ footWeight :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem footWeight_mem (m : ℝ) : footWeight m ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem footWeight_eq_zero {m : ℝ} (h : m ≤ 1 / 200) : footWeight m = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem footWeight_eq_one {m : ℝ} (h : 1 / 100 ≤ m) : footWeight m = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem contDiff_footShift : ContDiff ℝ ∞ footShift :=
  (contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_footWeight)

theorem footShift_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ footShift m :=
  mul_nonneg (by positivity) (by linarith [(footWeight_mem m).2])

theorem footShift_eq {m : ℝ} (h : m ≤ 1 / 200) : footShift m = 4 / 3 * m := by
  simp [footShift, footWeight_eq_zero h]

theorem footShift_eq_zero {m : ℝ} (h : 1 / 100 ≤ m) : footShift m = 0 := by
  simp [footShift, footWeight_eq_one h]

theorem footShift_sub_le {m m' : ℝ} (hm : 0 ≤ m) (h : m ≤ m') :
    footShift m' - footShift m ≤ 4 / 3 * (m' - m) * (1 - footWeight m') := by
  have := mul_nonneg hm (sub_nonneg.2 (monotone_footWeight h))
  simp only [footShift]
  linarith

/-- The height over the excesses `c` at the least coordinate `m`. -/
def level (c : Fin 3 → ℝ) (m : ℝ) : ℝ :=
  m + footWeight m * ((c 0 + c 2) / 2)

/-- The sum of the first three coordinates along the fibre of `n`. -/
def fibreMass (n : Fin 3 → ℝ) (m : ℝ) : ℝ :=
  3 * m + ∑ i, gather (footShift m) n i

/-- The height along the fibre of `n`. -/
def fibreLevel (n : Fin 3 → ℝ) (m : ℝ) : ℝ :=
  level (gather (footShift m) n) m

variable {n : Fin 3 → ℝ}

theorem continuous_gather : Continuous fun p : ℝ × (Fin 3 → ℝ) => gather p.1 p.2 := by
  unfold gather
  have := continuous_mid
  fun_prop

theorem continuous_fibreMass (n : Fin 3 → ℝ) : Continuous (fibreMass n) := by
  have h : Continuous fun m => gather (footShift m) n :=
    continuous_gather.comp (contDiff_footShift.continuous.prodMk continuous_const)
  unfold fibreMass
  fun_prop

theorem continuous_fibreLevel (n : Fin 3 → ℝ) : Continuous (fibreLevel n) := by
  have h : Continuous fun m => gather (footShift m) n :=
    continuous_gather.comp (contDiff_footShift.continuous.prodMk continuous_const)
  have := contDiff_footWeight.continuous
  unfold fibreLevel level
  fun_prop

theorem strictMonoOn_fibreMass (hn : least n = 0) : StrictMonoOn (fibreMass n) (Ici 0) := by
  intro m hm m' hm' h
  have hd : 0 ≤ 4 / 3 * (m' - m) := by linarith
  have hs : footShift m' - footShift m ≤ 4 / 3 * (m' - m) :=
    (footShift_sub_le hm h.le).trans
      (mul_le_of_le_one_right hd (by linarith [(footWeight_mem m').1]))
  obtain ⟨j, hj⟩ := exists_eq_least n
  rw [hn] at hj
  have h0 := gather_of_eq_zero (footShift_nonneg hm) hn hj
  have h1 := gather_of_eq_zero (footShift_nonneg hm') hn hj
  have := fun i => gather_sub_le hd hs n i
  simp only [fibreMass, Fin.sum_univ_three]
  fin_cases j <;> simp_all <;> linarith [this 0, this 1, this 2]

theorem strictMonoOn_fibreLevel (hn : least n = 0) : StrictMonoOn (fibreLevel n) (Ici 0) := by
  intro m hm m' hm' h
  obtain ⟨hw0, hw1⟩ := footWeight_mem m'
  have hd : 0 ≤ 4 / 3 * (m' - m) * (1 - footWeight m') :=
    mul_nonneg (by linarith) (by linarith)
  have hg := fun i => gather_sub_le hd (footShift_sub_le hm h.le) n i
  have hc : ∀ i, 0 ≤ gather (footShift m) n i := fun i =>
    (least_gather (footShift_nonneg hm) hn).ge.trans (least_le _ i)
  have hmono := monotone_footWeight h.le
  have h1 := mul_nonneg (sub_nonneg.2 hmono) (add_nonneg (hc 0) (hc 2))
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (hg 0) (hg 2)) hw0
  have h3 : footWeight m' * (1 - footWeight m') ≤ 1 / 4 := by
    nlinarith [sq_nonneg (footWeight m' - 1 / 2)]
  have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h.le)
  simp only [fibreLevel, level]
  nlinarith

theorem fibreMass_zero (hn : least n = 0) : fibreMass n 0 = ∑ i, n i := by
  simp [fibreMass, footShift, gather_zero hn]

theorem fibreLevel_zero (n : Fin 3 → ℝ) : fibreLevel n 0 = 0 := by
  simp [fibreLevel, level, footWeight_eq_zero]

/-- A fibre reaches the top face once. -/
theorem exists_fibreMass_eq (hn : least n = 0) (hs : ∑ i, n i ≤ 1) :
    ∃ m ∈ Icc (0 : ℝ) (1 / 3), fibreMass n m = 1 := by
  refine intermediate_value_Icc (by norm_num) (continuous_fibreMass n).continuousOn
    ⟨(fibreMass_zero hn).trans_le hs, ?_⟩
  have h : ∀ i, 0 ≤ gather (footShift (1 / 3)) n i := fun i =>
    (least_gather (footShift_nonneg (by norm_num)) hn).ge.trans (least_le _ i)
  have : 0 ≤ ∑ i, gather (footShift (1 / 3)) n i := Finset.sum_nonneg fun i _ => h i
  simp only [fibreMass]
  linarith

/-! ### The map -/

/-- The point of the plane at the affine coordinates `c`; it depends on their differences only. -/
def planePoint (c : Fin 3 → ℝ) : ℝ × ℝ :=
  (c 0 - c 2, 2 * c 1 - c 0 - c 2)

/-- The excesses of the affine coordinates of a point of the plane. -/
def planeExcess (p : ℝ × ℝ) : Fin 3 → ℝ :=
  excess ![(p.1 - p.2) / 2, 0, -(p.1 + p.2) / 2]

theorem planeExcess_planePoint (c : Fin 3 → ℝ) : planeExcess (planePoint c) = excess c := by
  have e : ![((planePoint c).1 - (planePoint c).2) / 2, 0,
      -((planePoint c).1 + (planePoint c).2) / 2] = (fun t => t - c 1) ∘ c := by
    funext i
    fin_cases i <;> simp [planePoint] <;> ring
  funext i
  rw [planeExcess, e, excess, Monotone.least_comp fun _ _ h => by simpa using h]
  simp [excess]

theorem planePoint_planeExcess (p : ℝ × ℝ) : planePoint (planeExcess p) = p := by
  refine Prod.ext ?_ ?_ <;> simp [planePoint, planeExcess, excess] <;> ring

theorem continuous_planePoint : Continuous planePoint := by
  unfold planePoint
  fun_prop

theorem continuous_excess : Continuous excess := by
  unfold excess
  have := continuous_least
  fun_prop

theorem continuous_planeExcess : Continuous planeExcess :=
  continuous_excess.comp (by fun_prop)

/-- The first three coordinates of a point. -/
def face (b : Fin 4 → ℝ) : Fin 3 → ℝ :=
  b ∘ Fin.castSucc

/-- The height of a point of the flattened tetrahedron. -/
def height (b : Fin 4 → ℝ) : ℝ :=
  level (excess (face b)) (least (face b))

/-- The place of a point of the flattened tetrahedron in the plane. -/
def ground (b : Fin 4 → ℝ) : ℝ × ℝ :=
  planePoint (spread (footShift (least (face b))) (excess (face b)))

theorem continuous_height : Continuous height := by
  have := contDiff_footWeight.continuous
  have := continuous_excess
  have := continuous_least
  unfold height level face
  fun_prop

theorem continuous_ground : Continuous ground := by
  have hf : Continuous face := by
    unfold face
    fun_prop
  have h1 := contDiff_footShift.continuous.comp (continuous_least.comp hf)
  have h2 := continuous_excess.comp hf
  have h3 := continuous_mid.comp h2
  refine continuous_planePoint.comp (continuous_pi fun i => ?_)
  exact ((continuous_apply i).comp h2).add
    (((continuous_apply i).comp h2).min (h1.min h3))

/-- The point of the fibre of `n` at the least coordinate `m`. -/
def fibrePoint (n : Fin 3 → ℝ) (m : ℝ) : Fin 4 → ℝ :=
  Fin.snoc (fun i => m + gather (footShift m) n i) (1 - fibreMass n m)

theorem fibrePoint_mem (hn : least n = 0) {m : ℝ} (hm : 0 ≤ m) (h : fibreMass n m ≤ 1) :
    fibrePoint n m ∈ stdSimplex ℝ (Fin 4) := by
  constructor
  · intro i
    induction i using Fin.lastCases with
    | last => simpa [fibrePoint, -Fin.reduceLast] using h
    | cast i =>
      have := (least_gather (footShift_nonneg hm) hn).ge.trans (least_le _ i)
      simpa [fibrePoint] using by linarith
  · simp [fibrePoint, Fin.sum_univ_castSucc, fibreMass, Finset.sum_add_distrib, -Fin.reduceLast]

theorem least_face_fibrePoint (hn : least n = 0) {m : ℝ} (hm : 0 ≤ m) :
    least (face (fibrePoint n m)) = m ∧
      excess (face (fibrePoint n m)) = gather (footShift m) n := by
  have e : face (fibrePoint n m) = (fun t => m + t) ∘ gather (footShift m) n := by
    funext i
    simp [face, fibrePoint]
  have h : least (face (fibrePoint n m)) = m := by
    rw [e, Monotone.least_comp fun _ _ h => by simpa using h,
      least_gather (footShift_nonneg hm) hn, add_zero]
  refine ⟨h, funext fun i => ?_⟩
  rw [excess, h, e]
  simp

theorem height_fibrePoint (hn : least n = 0) {m : ℝ} (hm : 0 ≤ m) :
    height (fibrePoint n m) = fibreLevel n m := by
  obtain ⟨h, h'⟩ := least_face_fibrePoint hn hm
  rw [height, h, h', fibreLevel]

theorem ground_fibrePoint (hn : least n = 0) {m : ℝ} (hm : 0 ≤ m) :
    ground (fibrePoint n m) = planePoint n := by
  obtain ⟨h, h'⟩ := least_face_fibrePoint hn hm
  rw [ground, h, h', spread_gather (footShift_nonneg hm) hn]

variable {b : Fin 4 → ℝ}

theorem least_face_nonneg (hb : b ∈ stdSimplex ℝ (Fin 4)) : 0 ≤ least (face b) :=
  le_min (hb.1 _) (le_min (hb.1 _) (hb.1 _))

/-- A point lies on the fibre of its place. -/
theorem fibrePoint_ground (hb : b ∈ stdSimplex ℝ (Fin 4)) :
    fibrePoint (planeExcess (ground b)) (least (face b)) = b := by
  have hm := least_face_nonneg hb
  have hx := footShift_nonneg hm
  have hn : planeExcess (ground b) = spread (footShift (least (face b))) (excess (face b)) := by
    rw [ground, planeExcess_planePoint]
    funext i
    rw [excess, least_spread hx (least_excess _), sub_zero]
  have hg := gather_spread hx (least_excess (face b))
  funext i
  induction i using Fin.lastCases with
  | last =>
    have hs := hb.2
    rw [Fin.sum_univ_castSucc] at hs
    rw [fibrePoint, Fin.snoc_last, fibreMass, hn, hg]
    simp only [excess, Fin.sum_univ_three, face, Function.comp_apply] at hs ⊢
    linarith
  | cast i =>
    rw [fibrePoint, Fin.snoc_castSucc, hn, hg]
    simp [excess, face]

theorem least_planeExcess (p : ℝ × ℝ) : least (planeExcess p) = 0 :=
  least_excess _

theorem fibreLevel_ground (hb : b ∈ stdSimplex ℝ (Fin 4)) :
    fibreLevel (planeExcess (ground b)) (least (face b)) = height b := by
  conv_rhs => rw [← fibrePoint_ground hb]
  rw [height_fibrePoint (least_planeExcess _) (least_face_nonneg hb)]

theorem fibreMass_ground (hb : b ∈ stdSimplex ℝ (Fin 4)) :
    fibreMass (planeExcess (ground b)) (least (face b)) = 1 - b (Fin.last 3) := by
  have h := congrFun (fibrePoint_ground hb) (Fin.last 3)
  rw [fibrePoint, Fin.snoc_last] at h
  linarith

/-- **The flattened tetrahedron is embedded.** -/
theorem eq_of_height_eq_of_ground_eq {b' : Fin 4 → ℝ} (hb : b ∈ stdSimplex ℝ (Fin 4))
    (hb' : b' ∈ stdSimplex ℝ (Fin 4)) (hh : height b = height b') (hg : ground b = ground b') :
    b = b' := by
  have e : least (face b) = least (face b') := by
    refine (strictMonoOn_fibreLevel (least_planeExcess (ground b))).injOn (least_face_nonneg hb)
      (least_face_nonneg hb') ?_
    rw [fibreLevel_ground hb, hg, fibreLevel_ground hb', hh]
  rw [← fibrePoint_ground hb, ← fibrePoint_ground hb', e, hg]

/-- **Over each point of the triangle the fibre runs from height `0` to the top face.** -/
theorem exists_height_eq {p : ℝ × ℝ} {t : Fin 4 → ℝ} (ht : t ∈ stdSimplex ℝ (Fin 4))
    (ht3 : t (Fin.last 3) = 0) (hp : ground t = p) {h : ℝ} (hh : h ∈ Icc 0 (height t)) :
    ∃ b ∈ stdSimplex ℝ (Fin 4), ground b = p ∧ height b = h := by
  subst hp
  set n := planeExcess (ground t)
  have hn : least n = 0 := least_planeExcess _
  have hmt := least_face_nonneg ht
  obtain ⟨m, hm, he⟩ := intermediate_value_Icc hmt (continuous_fibreLevel n).continuousOn
    (show h ∈ Icc (fibreLevel n 0) (fibreLevel n (least (face t))) by
      rwa [fibreLevel_zero, fibreLevel_ground ht])
  have hle := (strictMonoOn_fibreMass hn).monotoneOn hm.1 hmt hm.2
  rw [fibreMass_ground ht, ht3, sub_zero] at hle
  exact ⟨fibrePoint n m, fibrePoint_mem hn hm.1 hle,
    (ground_fibrePoint hn hm.1).trans (planePoint_planeExcess _),
    (height_fibrePoint hn hm.1).trans he⟩

/-- Exactly one point of the top face lies over each point of the triangle. -/
theorem exists_ground_eq {p : ℝ × ℝ} (hp : ∑ i, planeExcess p i ≤ 1) :
    ∃ t ∈ stdSimplex ℝ (Fin 4), t (Fin.last 3) = 0 ∧ ground t = p := by
  obtain ⟨m, hm, he⟩ := exists_fibreMass_eq (least_planeExcess p) hp
  exact ⟨fibrePoint _ m, fibrePoint_mem (least_planeExcess p) hm.1 he.le,
    by simp [fibrePoint, he, -Fin.reduceLast],
    (ground_fibrePoint (least_planeExcess p) hm.1).trans (planePoint_planeExcess p)⟩

theorem eq_of_ground_eq_of_last_eq_zero {b' : Fin 4 → ℝ} (hb : b ∈ stdSimplex ℝ (Fin 4))
    (hb' : b' ∈ stdSimplex ℝ (Fin 4)) (h0 : b (Fin.last 3) = 0) (h0' : b' (Fin.last 3) = 0)
    (hg : ground b = ground b') : b = b' := by
  have e : least (face b) = least (face b') := by
    refine (strictMonoOn_fibreMass (least_planeExcess (ground b))).injOn (least_face_nonneg hb)
      (least_face_nonneg hb') ?_
    rw [fibreMass_ground hb, hg, fibreMass_ground hb', h0, h0']
  rw [← fibrePoint_ground hb, ← fibrePoint_ground hb', e, hg]

end DefectTQFT.Flatten

end
