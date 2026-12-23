import Canon.Topology.Homotopy.Excision
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.CWComplex.Classical.Finite

namespace HT.Witnesses.Topology.Homotopy.Excision

open Set Metric Real

/-- `arg (exp (θ i)) = θ` for `θ ∈ (-π, π)`. -/
theorem arg_exp_mul_I_of_mem {θ : ℝ} (h₁ : -π < θ) (h₂ : θ < π) :
    Complex.arg (Complex.exp (θ * Complex.I)) = θ := by
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨h₁, by linarith⟩

/-- On the unit circle, `exp (arg y · i) = y`. -/
theorem exp_arg_mul_I_circle (y : Circle) :
    Complex.exp (Complex.arg (y : ℂ) * Complex.I) = y := by
  simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (y : ℂ)

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the open unit ball iff `|x 0| < 1`. -/
theorem mem_ball_fin_one {x : Fin 1 → ℝ} : x ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_one, Real.norm_eq_abs]

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the closed unit ball iff `|x 0| ≤ 1`. -/
theorem mem_closedBall_fin_one {x : Fin 1 → ℝ} :
    x ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs]

/-- The unique point of `ℝ⁰` lies in the open unit ball. -/
theorem mem_zero_ball : ![] ∈ ball (0 : Fin 0 → ℝ) 1 := by
  rw [Subsingleton.elim ![] 0]
  exact mem_ball_self zero_lt_one

/-- The unique point of `ℝ⁰` lies in the closed unit ball. -/
theorem mem_zero_closedBall : ![] ∈ closedBall (0 : Fin 0 → ℝ) 1 :=
  ball_subset_closedBall mem_zero_ball

/-- The two vertices of the circle: `1` (index `0`) and `-1` (index `1`). -/
noncomputable def vert (i : Fin 2) : Circle := if i = 0 then 1 else -1

/-- The vertices lie on the real axis. -/
theorem im_vert (i : Fin 2) : ((vert i : Circle) : ℂ).im = 0 := by
  unfold vert
  split_ifs <;> simp

/-- The two vertices are distinct. -/
theorem vert_injective : Function.Injective vert := by
  intro i j h
  have h' := congrArg (fun y : Circle ↦ (y : ℂ).re) h
  fin_cases i <;> fin_cases j <;> simp [vert] at h' ⊢ <;> norm_num at h'

/-- A point of the circle on the real axis is a vertex. -/
theorem exists_vert_eq {y : Circle} (h : (y : ℂ).im = 0) : ∃ i, vert i = y := by
  have hn := Circle.normSq_coe y
  rw [Complex.normSq_apply, h, mul_zero, add_zero, mul_self_eq_one_iff] at hn
  rcases hn with hr | hr
  · exact ⟨0, Circle.ext (Complex.ext (by simp [vert, hr]) (by simp [vert, h]))⟩
  · exact ⟨1, Circle.ext (Complex.ext (by simp [vert, hr]) (by simp [vert, h]))⟩

/-- The sign of the 1-cell of index `j`: `1` for the upper semicircle, `-1` for the lower. -/
def sgn (j : Fin 2) : ℝ := if j = 0 then 1 else -1

/-- The sign is `±1`. -/
theorem sgn_cases (j : Fin 2) : sgn j = 1 ∨ sgn j = -1 := by
  unfold sgn
  split_ifs <;> simp

/-- The sign determines the 1-cell: if `sgn j * a` and `sgn j' * a` are both positive, `j = j'`. -/
theorem eq_of_sgn_pos {j j' : Fin 2} {a : ℝ} (h : 0 < sgn j * a) (h' : 0 < sgn j' * a) :
    j = j' := by
  fin_cases j <;> fin_cases j' <;> simp [sgn] at h h' ⊢ <;> linarith

/-- A nonzero real number is made positive by one of the two signs. -/
theorem exists_sgn_pos {a : ℝ} (h : a ≠ 0) : ∃ j, 0 < sgn j * a := by
  rcases h.lt_or_gt with h | h
  · exact ⟨1, by simp [sgn]; linarith⟩
  · exact ⟨0, by simp [sgn]; linarith⟩

/-- The angle `π (1 - x₀) / 2 ∈ [0, π]` along a semicircle of a point `x₀ ∈ [-1, 1]`. -/
noncomputable def angle (x : Fin 1 → ℝ) : ℝ := π * (1 - x 0) / 2

/-- `s · Im (exp (s θ i)) = sin θ` for `s = ±1`. -/
theorem sgn_mul_im_exp (s θ : ℝ) (hs : s = 1 ∨ s = -1) :
    s * ((Circle.exp (s * θ) : Circle) : ℂ).im = Real.sin θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rcases hs with rfl | rfl <;> simp [Real.sin_neg]

/-- The characteristic map of the 1-cell of sign `s = ±1`: `x ↦ exp (s π (1 - x₀) / 2 · i)`, the
open upper (`s = 1`) or lower (`s = -1`) semicircle. -/
noncomputable def edgeMap (s : ℝ) (hs : s = 1 ∨ s = -1) : PartialEquiv (Fin 1 → ℝ) Circle where
  toFun x := Circle.exp (s * angle x)
  invFun y := fun _ ↦ 1 - 2 * (s * Complex.arg (y : ℂ)) / π
  source := ball 0 1
  target := {y | 0 < s * (y : ℂ).im}
  map_source' x hx := by
    rw [mem_ball_fin_one, abs_lt] at hx
    show 0 < s * ((Circle.exp (s * angle x) : Circle) : ℂ).im
    rw [sgn_mul_im_exp s _ hs]
    apply Real.sin_pos_of_pos_of_lt_pi <;> unfold angle <;> nlinarith [pi_pos]
  map_target' y hy := by
    have hy : 0 < s * (y : ℂ).im := hy
    have h : 0 < s * Complex.arg (y : ℂ) ∧ s * Complex.arg (y : ℂ) < π := by
      rcases hs with rfl | rfl
      · have h1 : 0 < (y : ℂ).im := by linarith
        rw [one_mul]
        refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le) fun h ↦ ?_,
          Complex.arg_lt_pi_iff.2 (Or.inr h1.ne')⟩
        have := (Complex.arg_eq_zero_iff.1 h.symm).2
        linarith
      · have h1 : (y : ℂ).im < 0 := by linarith
        have h2 := Complex.arg_neg_iff.2 h1
        have h3 := Complex.neg_pi_lt_arg (y : ℂ)
        constructor <;> linarith
    have h2 : 2 * (s * Complex.arg (y : ℂ)) / π < 2 := by
      rw [div_lt_iff₀ pi_pos]
      linarith
    have h3 : 0 < 2 * (s * Complex.arg (y : ℂ)) / π := div_pos (by linarith) pi_pos
    rw [mem_ball_fin_one, abs_lt]
    constructor <;> linarith
  left_inv' x hx := by
    rw [mem_ball_fin_one, abs_lt] at hx
    funext i
    rw [Fin.fin_one_eq_zero i]
    show 1 - 2 * (s * Complex.arg ((Circle.exp (s * angle x) : Circle) : ℂ)) / π = x 0
    rw [Circle.coe_exp, arg_exp_mul_I_of_mem] <;> unfold angle
    · rcases hs with rfl | rfl <;> field_simp <;> ring
    all_goals rcases hs with rfl | rfl <;> nlinarith [pi_pos]
  right_inv' y hy := by
    apply Circle.ext
    show ((Circle.exp (s * angle fun _ ↦ 1 - 2 * (s * Complex.arg (y : ℂ)) / π) : Circle) : ℂ) =
      y
    have : s * angle (fun _ : Fin 1 ↦ 1 - 2 * (s * Complex.arg (y : ℂ)) / π) =
        Complex.arg (y : ℂ) := by
      unfold angle
      rcases hs with rfl | rfl <;> field_simp <;> ring
    rw [this, Circle.coe_exp]
    exact exp_arg_mul_I_circle y

/-- On the closed disk `D¹` the 1-cell of sign `s` stays in the closed semicircle of sign `s`. -/
theorem sgn_mul_im_edgeMap_nonneg (s : ℝ) (hs : s = 1 ∨ s = -1) {x : Fin 1 → ℝ}
    (hx : x ∈ closedBall (0 : Fin 1 → ℝ) 1) : 0 ≤ s * ((edgeMap s hs x : Circle) : ℂ).im := by
  rw [mem_closedBall_fin_one, abs_le] at hx
  show 0 ≤ s * ((Circle.exp (s * angle x) : Circle) : ℂ).im
  rw [sgn_mul_im_exp s _ hs]
  apply Real.sin_nonneg_of_nonneg_of_le_pi <;> unfold angle <;> nlinarith [pi_pos]

/-- The end `x₀ = 1` of a 1-cell goes to the vertex `1`. -/
theorem edgeMap_of_eq_one (s : ℝ) (hs : s = 1 ∨ s = -1) {x : Fin 1 → ℝ} (hx : x 0 = 1) :
    edgeMap s hs x = vert 0 := by
  show Circle.exp (s * angle x) = vert 0
  simp [angle, hx, vert]

/-- The end `x₀ = -1` of a 1-cell goes to the vertex `-1`. -/
theorem edgeMap_of_eq_neg_one (s : ℝ) (hs : s = 1 ∨ s = -1) {x : Fin 1 → ℝ} (hx : x 0 = -1) :
    edgeMap s hs x = vert 1 := by
  show Circle.exp (s * angle x) = vert 1
  have : angle x = π := by
    unfold angle
    rw [hx]
    ring
  rw [this]
  apply Circle.ext
  rw [Circle.coe_exp, vert, if_neg (by decide), Circle.coe_neg, Circle.coe_one]
  rcases hs with rfl | rfl
  · simp [Complex.exp_pi_mul_I]
  · rw [show ((-1 * π : ℝ) : ℂ) * Complex.I = -(π * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- The cells of `S¹ = e⁰ ∪ e⁰ ∪ e¹ ∪ e¹`: two in dimension `0`, two in dimension `1`. -/
def cell : ℕ → Type
  | 0 => Fin 2
  | 1 => Fin 2
  | _ + 2 => PEmpty

/-- The characteristic maps: the vertices `1`, `-1`, and the two semicircles. -/
noncomputable def cellMap : (n : ℕ) → cell n → PartialEquiv (Fin n → ℝ) Circle
  | 0, i => PartialEquiv.single ![] (vert i)
  | 1, j => edgeMap (sgn j) (sgn_cases j)
  | _ + 2, i => PEmpty.elim i

/-- The CW structure on the unit circle with 0-cells `±1` and 1-cells the two open semicircles
(Mathlib's class, without Hausdorff). -/
@[instance_reducible]
noncomputable def circleCWComplex : _root_.Topology.CWComplex (univ : Set Circle) :=
  _root_.Topology.CWComplex.mkFinite univ cell cellMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 0 => (inferInstance : Finite (Fin 2))
      | 1 => (inferInstance : Finite (Fin 2))
      | _ + 2 => (inferInstance : Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => by simp [cellMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, j => by
        show ContinuousOn (fun x : Fin 1 → ℝ ↦ Circle.exp (sgn j * angle x)) _
        refine (Circle.exp.continuous.comp ?_).continuousOn
        unfold angle
        fun_prop
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, j => by
        intro y hy
        have hy : 0 < sgn j * (y : ℂ).im := hy
        have him : (y : ℂ).im ≠ 0 := fun h ↦ by rw [h, mul_zero] at hy; exact lt_irrefl _ hy
        refine ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun _ ↦ ?_)
        show ContinuousAt (fun y : Circle ↦ 1 - 2 * (sgn j * Complex.arg (y : ℂ)) / π) y
        refine continuousAt_const.sub ((continuousAt_const.mul
          (continuousAt_const.mul ?_)).div_const _)
        exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr him))).comp
          continuous_subtype_val.continuousAt
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · obtain rfl : j = i := vert_injective hba
        exact hne rfl
      · have h : 0 < sgn j * ((cellMap 1 j b : Circle) : ℂ).im :=
          (edgeMap (sgn j) (sgn_cases j)).map_source hb
        rw [hba] at h
        have h0 : ((cellMap 0 i a : Circle) : ℂ).im = 0 := im_vert i
        rw [h0, mul_zero] at h
        exact lt_irrefl _ h
      · exact PEmpty.elim j
      · have h : 0 < sgn i * ((cellMap 1 i a : Circle) : ℂ).im :=
          (edgeMap (sgn i) (sgn_cases i)).map_source ha
        rw [← hba] at h
        have h0 : ((cellMap 0 j b : Circle) : ℂ).im = 0 := im_vert j
        rw [h0, mul_zero] at h
        exact lt_irrefl _ h
      · have h : 0 < sgn i * ((cellMap 1 i a : Circle) : ℂ).im :=
          (edgeMap (sgn i) (sgn_cases i)).map_source ha
        have h' : 0 < sgn j * ((cellMap 1 j b : Circle) : ℂ).im :=
          (edgeMap (sgn j) (sgn_cases j)).map_source hb
        rw [hba] at h'
        obtain rfl : i = j := eq_of_sgn_pos h h'
        exact hne rfl
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, j => by
        intro x hx
        have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
        have h1 : |x 0| = 1 := le_antisymm
          (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
          (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')
        simp only [mem_iUnion, mem_image]
        rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h | h
        · exact ⟨0, zero_lt_one, (show cell 0 from (0 : Fin 2)), ![], mem_zero_closedBall,
            (edgeMap_of_eq_one (sgn j) (sgn_cases j) h).symm⟩
        · exact ⟨0, zero_lt_one, (show cell 0 from (1 : Fin 2)), ![], mem_zero_closedBall,
            (edgeMap_of_eq_neg_one (sgn j) (sgn_cases j) h).symm⟩
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      refine eq_univ_of_forall fun y ↦ ?_
      simp only [mem_iUnion, mem_image]
      by_cases hy : (y : ℂ).im = 0
      · obtain ⟨i, hi⟩ := exists_vert_eq hy
        exact ⟨0, (show cell 0 from i), ![], mem_zero_closedBall, hi⟩
      · obtain ⟨j, hj⟩ := exists_sgn_pos hy
        exact ⟨1, (show cell 1 from j), (edgeMap _ (sgn_cases j)).symm y,
          ball_subset_closedBall ((edgeMap _ _).map_target hj), (edgeMap _ _).right_inv hj⟩)

/-- The circle with 0-cells `±1` and 1-cells the open upper and lower semicircles is a CW
complex (the CW structure on `Sⁿ` with two cells in each dimension, here `n = 1`). -/
@[instance_reducible]
noncomputable def circleCWSpace : _root_.Topology.CWSpace Circle where
  toT2Space := inferInstance
  toCWComplex := circleCWComplex

attribute [local instance] circleCWSpace

/-- The closed semicircle of sign `sgn j`: the upper one `D₊` for `j = 0`, the lower one `D₋` for
`j = 1`. -/
def halfCircle (j : Fin 2) : Set Circle := {y | 0 ≤ sgn j * (y : ℂ).im}

/-- The cells of the closed semicircle of index `j`: both vertices and the 1-cell `j`. -/
def halfCells (j : Fin 2) : (n : ℕ) → Set (cell n)
  | 0 => univ
  | 1 => {j}
  | _ + 2 => ∅

/-- The closed cells of `halfCells j` lie in the closed semicircle `halfCircle j`. -/
theorem closedCell_subset_halfCircle (j : Fin 2) (n : ℕ) (i : cell n) (hi : i ∈ halfCells j n) :
    cellMap n i '' closedBall 0 1 ⊆ halfCircle j := by
  rcases n with _ | _ | n
  · rintro _ ⟨z, -, rfl⟩
    exact (mul_eq_zero_of_right (sgn j) (im_vert i)).ge
  · obtain rfl : i = j := hi
    rintro _ ⟨z, hz, rfl⟩
    exact sgn_mul_im_edgeMap_nonneg (sgn i) (sgn_cases i) hz
  · exact hi.elim

/-- The closed semicircle `halfCircle j` is the union of the open cells of `halfCells j`. -/
theorem iUnion_openCell_eq_halfCircle (j : Fin 2) :
    ⋃ (n : ℕ) (i : halfCells j n), cellMap n i '' ball 0 1 = halfCircle j := by
  ext y
  simp only [mem_iUnion, mem_image]
  constructor
  · rintro ⟨n, ⟨i, hi⟩, z, hz, rfl⟩
    rcases n with _ | _ | n
    · exact (mul_eq_zero_of_right (sgn j) (im_vert i)).ge
    · obtain rfl : i = j := hi
      have h : 0 < sgn i * ((edgeMap (sgn i) (sgn_cases i) z : Circle) : ℂ).im :=
        (edgeMap (sgn i) (sgn_cases i)).map_source hz
      exact h.le
    · exact hi.elim
  · intro hy
    have hy : 0 ≤ sgn j * (y : ℂ).im := hy
    by_cases h0 : (y : ℂ).im = 0
    · obtain ⟨i, rfl⟩ := exists_vert_eq h0
      exact ⟨0, ⟨(show cell 0 from i), mem_univ _⟩, ![], mem_zero_ball, rfl⟩
    · have hj : 0 < sgn j * (y : ℂ).im := lt_of_le_of_ne hy fun h ↦ h0 (by
        rcases sgn_cases j with h' | h' <;> rw [h'] at h <;> linarith)
      exact ⟨1, ⟨(show cell 1 from j), mem_singleton j⟩, (edgeMap _ (sgn_cases j)).symm y,
        (edgeMap _ _).map_target hj, (edgeMap _ _).right_inv hj⟩

/-- The closed semicircle of index `j` as a subcomplex of `S¹`. -/
noncomputable def halfSubcomplex (j : Fin 2) :
    _root_.Topology.RelCWComplex.Subcomplex (univ : Set Circle) :=
  _root_.Topology.CWComplex.Subcomplex.mk' univ (halfCircle j) (halfCells j)
    (fun n i ↦ closedCell_subset_halfCircle j n i i.2) (iUnion_openCell_eq_halfCircle j)

/-- The two closed semicircles cover the circle. -/
theorem halfCircle_union : halfCircle 0 ∪ halfCircle 1 = univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  rcases le_total 0 (y : ℂ).im with h | h
  · exact Or.inl (show 0 ≤ sgn 0 * (y : ℂ).im by simp [sgn, h])
  · exact Or.inr (show 0 ≤ sgn 1 * (y : ℂ).im by simp [sgn, h])

/-- The triad `(S¹; D₊, D₋)` of the closed upper and lower semicircles, which meet in
`S⁰ = {1, -1}`: the triad of hemispheres of `Sⁿ`, `n = 1`, the one that cuts the suspension
`S¹ = ΣS⁰` into its two cones. Neither semicircle contains the other (`circleTriad_not_triple`).
See more: May, A Concise Course in Algebraic Topology, §7, unnumbered, prose (p. 79). -/
def circleTriad : _root_.Topology.Triad Circle := ⟨halfCircle 0, halfCircle 1⟩

/-- The CW triad `(S¹; D₊, D₋)`: the circle with 0-cells `±1` and 1-cells the open semicircles,
and the closed upper and lower semicircles as subcomplexes, which cover `S¹` and meet in the
0-skeleton `S⁰ = {1, -1}`. See more: May, A Concise Course in Algebraic Topology, §7, unnumbered,
prose (p. 79). -/
noncomputable def circleCWTriad : _root_.Topology.CWTriad Circle where
  left := halfSubcomplex 0
  right := halfSubcomplex 1
  union_eq := halfCircle_union

/-- The triad of semicircles is not a triple: `-i ∈ D₋ ∖ D₊` and `i ∈ D₊ ∖ D₋`. -/
theorem circleTriad_not_triple :
    ¬ circleTriad.left ⊆ circleTriad.right ∧ ¬ circleTriad.right ⊆ circleTriad.left := by
  have hp : ((Circle.exp (π / 2) : Circle) : ℂ).im = 1 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]
  have hm : ((Circle.exp (-(π / 2)) : Circle) : ℂ).im = -1 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_two]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : 0 ≤ sgn 1 * ((Circle.exp (π / 2) : Circle) : ℂ).im :=
      h (show 0 ≤ sgn 0 * ((Circle.exp (π / 2) : Circle) : ℂ).im by rw [hp]; norm_num [sgn])
    rw [hp] at h1
    norm_num [sgn] at h1
  · have h1 : 0 ≤ sgn 0 * ((Circle.exp (-(π / 2)) : Circle) : ℂ).im :=
      h (show 0 ≤ sgn 1 * ((Circle.exp (-(π / 2)) : Circle) : ℂ).im by rw [hm]; norm_num [sgn])
    rw [hm] at h1
    norm_num [sgn] at h1

/-- The subcomplexes of the CW triad of semicircles are the closed semicircles `D₊`, `D₋`; in
particular neither is `∅` or all of `S¹`. -/
theorem circleCWTriad_coe :
    (circleCWTriad.left : Set Circle) = circleTriad.left ∧
      (circleCWTriad.right : Set Circle) = circleTriad.right :=
  ⟨rfl, rfl⟩

end HT.Witnesses.Topology.Homotopy.Excision
