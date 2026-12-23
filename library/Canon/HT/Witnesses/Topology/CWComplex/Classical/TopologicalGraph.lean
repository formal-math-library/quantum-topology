import Canon.Topology.CWComplex.Classical.TopologicalGraph
import Canon.Topology.CWComplex.Classical.TopologicalGraph.Sanity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.CWComplex.Classical.Finite

namespace HT.Witnesses.Topology.CWComplex.Classical.TopologicalGraph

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

/-- For `y ≠ 1` on the circle, `arg (-y) ≠ π`: `-y` avoids the branch cut of `arg`. -/
theorem arg_neg_ne_pi {y : Circle} (hy : y ≠ 1) : Complex.arg (-(y : ℂ)) ≠ π := fun h ↦ hy <| by
  have := exp_arg_mul_I_circle (-y)
  rw [Circle.coe_neg, h, Complex.exp_pi_mul_I] at this
  exact Circle.ext (by simpa using this.symm)

/-- The characteristic map of the 1-cell of `S¹ = e⁰ ∪ e¹`: `x ↦ -exp (π x₀ i)`. -/
noncomputable def circleCellMap : PartialEquiv (Fin 1 → ℝ) Circle where
  toFun x := -Circle.exp (π * x 0)
  invFun y := fun _ ↦ Complex.arg (-(y : ℂ)) / π
  source := ball 0 1
  target := {y | y ≠ 1}
  map_source' x hx := by
    rw [mem_ball_fin_one, abs_lt] at hx
    intro h
    have h' : ((-Circle.exp (π * x 0) : Circle) : ℂ) = 1 := by rw [h]; rfl
    rw [Circle.coe_neg, Circle.coe_exp, neg_eq_iff_eq_neg] at h'
    have := congrArg Complex.arg h'
    rw [arg_exp_mul_I_of_mem (by nlinarith [pi_pos]) (by nlinarith [pi_pos]),
      Complex.arg_neg_one] at this
    nlinarith [pi_pos]
  map_target' y hy := by
    rw [mem_ball_fin_one, abs_div, abs_of_pos pi_pos, div_lt_one pi_pos, abs_lt]
    exact ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) (arg_neg_ne_pi hy)⟩
  left_inv' x hx := by
    rw [mem_ball_fin_one, abs_lt] at hx
    funext i
    rw [Fin.fin_one_eq_zero i, Circle.coe_neg, neg_neg, Circle.coe_exp,
      arg_exp_mul_I_of_mem (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
    field_simp [pi_ne_zero]
  right_inv' y hy := by
    apply Circle.ext
    rw [Circle.coe_neg, Circle.coe_exp, mul_div_cancel₀ _ pi_ne_zero, neg_eq_iff_eq_neg]
    simpa using exp_arg_mul_I_circle (-y)

/-- The endpoints `±1` of `D¹` go to the 0-cell `1`. -/
theorem circleCellMap_of_abs_eq_one {x : Fin 1 → ℝ} (hx : |x 0| = 1) : circleCellMap x = 1 := by
  apply Circle.ext
  show -Complex.exp (↑(π * x 0) * Complex.I) = 1
  rcases abs_eq (zero_le_one' ℝ) |>.1 hx with h | h <;> rw [h]
  · push_cast
    rw [mul_one, Complex.exp_pi_mul_I, neg_neg]
  · rw [show (↑(π * -1) : ℂ) * Complex.I = -(π * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- The unique point of `ℝ⁰` lies in the open unit ball. -/
theorem mem_zero_ball : ![] ∈ ball (0 : Fin 0 → ℝ) 1 := by
  rw [Subsingleton.elim ![] 0]
  exact mem_ball_self zero_lt_one

/-- The unique point of `ℝ⁰` lies in the closed unit ball. -/
theorem mem_zero_closedBall : ![] ∈ closedBall (0 : Fin 0 → ℝ) 1 :=
  ball_subset_closedBall mem_zero_ball

/-- The cells of `S¹ = e⁰ ∪ e¹`: one in dimension `0`, one in dimension `1`, none above. -/
def circleCell : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The characteristic maps of `S¹ = e⁰ ∪ e¹`: the point `1`, and `circleCellMap`. -/
noncomputable def circleMap : (n : ℕ) → circleCell n → PartialEquiv (Fin n → ℝ) Circle
  | 0, _ => PartialEquiv.single ![] 1
  | 1, _ => circleCellMap
  | _ + 2, i => PEmpty.elim i

/-- The CW structure `S¹ = e⁰ ∪ e¹` on the unit circle (Mathlib's class, without Hausdorff). -/
@[instance_reducible]
noncomputable def circleCWComplex : _root_.Topology.CWComplex (univ : Set Circle) :=
  _root_.Topology.CWComplex.mkFinite univ circleCell circleMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 0 => (inferInstance : Finite Unit)
      | 1 => (inferInstance : Finite Unit)
      | _ + 2 => (inferInstance : Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => by simp [circleMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => by
        refine Continuous.continuousOn (continuous_induced_rng.2 ?_)
        show Continuous fun x : Fin 1 → ℝ ↦ -Complex.exp (↑(π * x 0) * Complex.I)
        fun_prop
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => by
        intro y hy
        have hy : y ≠ 1 := hy
        refine ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun _ ↦ ?_)
        show ContinuousAt (fun y : Circle ↦ Complex.arg (-(y : ℂ)) / π) y
        refine ContinuousAt.div_const ?_ _
        refine (Complex.continuousAt_arg ?_).comp continuous_subtype_val.neg.continuousAt
        rw [Complex.mem_slitPlane_iff_arg]
        exact ⟨arg_neg_ne_pi hy, neg_ne_zero.2 (Circle.coe_ne_zero y)⟩
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨a, -, rfl⟩ ⟨b, hb, hba⟩
        have h : circleCellMap b ≠ 1 := circleCellMap.map_source hb
        exact h hba
      · exact PEmpty.elim j
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨b, hb, rfl⟩ ⟨a, -, hab⟩
        have h : circleCellMap b ≠ 1 := circleCellMap.map_source hb
        exact h hab.symm
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, _ => by
        intro x hx
        have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
        have h1 : |x 0| = 1 := le_antisymm
          (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
          (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')
        simp only [mem_iUnion, mem_image]
        refine ⟨0, zero_lt_one, (show circleCell 0 from ()), ![], mem_zero_closedBall, ?_⟩
        exact (circleCellMap_of_abs_eq_one h1).symm
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      refine eq_univ_of_forall fun y ↦ ?_
      simp only [mem_iUnion, mem_image]
      by_cases hy : y = 1
      · exact ⟨0, (show circleCell 0 from ()), ![], mem_zero_closedBall, hy.symm⟩
      · exact ⟨1, (show circleCell 1 from ()), circleCellMap.symm y,
          ball_subset_closedBall (circleCellMap.map_target hy), circleCellMap.right_inv hy⟩)

/-- The characteristic map of the edge of the interval: `x ↦ x₀` on `D¹ = [-1, 1]`. -/
def intervalCellMap : PartialEquiv (Fin 1 → ℝ) ℝ where
  toFun x := x 0
  invFun y := fun _ ↦ y
  source := ball 0 1
  target := Ioo (-1) 1
  map_source' x hx := abs_lt.1 (mem_ball_fin_one.1 hx)
  map_target' y hy := mem_ball_fin_one.2 (abs_lt.2 hy)
  left_inv' x _ := by funext i; rw [Fin.fin_one_eq_zero i]
  right_inv' _ _ := rfl

/-- The cells of the interval: two vertices (`true ↦ 1`, `false ↦ -1`), one edge. -/
def intervalCell : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The vertex `±1` of the interval indexed by `b`. -/
def intervalVertex (b : Bool) : ℝ := if b then 1 else -1

/-- The characteristic maps of the interval: the points `±1`, and `intervalCellMap`. -/
noncomputable def intervalMap : (n : ℕ) → intervalCell n → PartialEquiv (Fin n → ℝ) ℝ
  | 0, b => PartialEquiv.single ![] (intervalVertex b)
  | 1, _ => intervalCellMap
  | _ + 2, i => PEmpty.elim i

/-- The image of the open ball under the characteristic map of a vertex is that vertex. -/
theorem intervalMap_zero_image (b : intervalCell 0) :
    intervalMap 0 b '' ball 0 1 = {intervalVertex b} :=
  Set.Nonempty.image_const ⟨_, mem_zero_ball⟩ _

/-- The image of the open ball under the characteristic map of the edge is `(-1, 1)`. -/
theorem intervalMap_one_image (i : intervalCell 1) :
    intervalMap 1 i '' ball 0 1 = Ioo (-1) 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact intervalCellMap.map_source hx
  · intro hy
    exact ⟨fun _ ↦ y, intervalCellMap.map_target hy, rfl⟩

/-- The CW structure on the interval `[-1, 1] ⊆ ℝ`: vertices `±1`, one edge. -/
@[instance_reducible]
noncomputable def intervalCWComplex : _root_.Topology.CWComplex (Icc (-1 : ℝ) 1) :=
  _root_.Topology.CWComplex.mkFinite (Icc (-1 : ℝ) 1) intervalCell intervalMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 0 => (inferInstance : Finite Bool)
      | 1 => (inferInstance : Finite Unit)
      | _ + 2 => (inferInstance : Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => by simp [intervalMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_apply 0).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_pi fun _ ↦ continuous_id).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rw [Function.onFun]
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · rw [intervalMap_zero_image, intervalMap_zero_image, disjoint_singleton]
        intro h
        refine hne ?_
        cases i <;> cases j <;> first | rfl | norm_num [intervalVertex] at h
      · rw [intervalMap_zero_image, intervalMap_one_image, disjoint_singleton_left]
        cases i <;> norm_num [intervalVertex]
      · exact PEmpty.elim j
      · rw [intervalMap_zero_image, intervalMap_one_image, disjoint_singleton_right]
        cases j <;> norm_num [intervalVertex]
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, _ => by
        intro x hx
        have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
        have h1 : |x 0| = 1 := le_antisymm
          (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
          (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')
        simp only [mem_iUnion, mem_image]
        refine ⟨0, zero_lt_one, (show intervalCell 0 from decide (0 < x 0)), ![],
          mem_zero_closedBall, ?_⟩
        change intervalVertex _ = x 0
        rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h | h <;> rw [h] <;>
          norm_num [intervalVertex]
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      ext y
      simp only [mem_iUnion, mem_image]
      constructor
      · rintro ⟨n, i, x, hx, rfl⟩
        match n, i with
        | 0, b =>
          change intervalVertex b ∈ Icc (-1 : ℝ) 1
          cases b <;> norm_num [intervalVertex]
        | 1, _ => exact abs_le.1 (mem_closedBall_fin_one.1 hx)
        | _ + 2, i => exact PEmpty.elim i
      · intro hy
        exact ⟨1, (show intervalCell 1 from ()), fun _ ↦ y,
          mem_closedBall_fin_one.2 (abs_le.2 hy), rfl⟩)

section

attribute [local instance] circleCWComplex intervalCWComplex

/-- The circle `S¹ = e⁰ ∪ e¹` is a graph: one vertex `1`, one edge attached at both endpoints to
it, no cells of dimension `≥ 2`. Hatcher, Algebraic Topology, §1.A, p. 83, where the circle is
given as an example of a graph. -/
theorem circle_isGraph : _root_.Topology.CWComplex.IsGraph (univ : Set Circle) :=
  ⟨fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact (inferInstance : IsEmpty PEmpty.{1})⟩

attribute [local instance] circle_isGraph

/-- The interval `[-1, 1]` is a graph: two vertices `±1` and one edge. Hatcher, Algebraic
Topology, §1.A, p. 83. -/
theorem interval_isGraph : _root_.Topology.CWComplex.IsGraph (Icc (-1 : ℝ) 1) :=
  ⟨fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact (inferInstance : IsEmpty PEmpty.{1})⟩

/-- The interval `[-1, 1] ⊆ ℝ`, a single edge joining the two distinct vertices `±1`, is a tree:
a contractible graph. Hatcher, Algebraic Topology, §1.A, p. 84. -/
theorem interval_isTree : _root_.Topology.CWComplex.IsTree (Icc (-1 : ℝ) 1) :=
  ⟨interval_isGraph, (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩⟩

/-- In the circle `S¹ = e⁰ ∪ e¹` (a graph with a single cycle, formed by its one edge), the
vertex alone, i.e. the 0-skeleton `skeletonLT 1`, is a maximal tree: the cycle with its edge
deleted. Hatcher, Algebraic Topology, §1.A, p. 84. -/
theorem circle_isMaximalTree :
    (_root_.Topology.RelCWComplex.skeletonLT (univ : Set Circle) 1).IsMaximalTree :=
  _root_.Topology.CWComplex.Sanity.isMaximalTree_skeletonLT_one
    (show Nat.card (_root_.Topology.RelCWComplex.cell (univ : Set Circle) 0) = 1 from
      Nat.card_unique (α := Unit))

end

end HT.Witnesses.Topology.CWComplex.Classical.TopologicalGraph
