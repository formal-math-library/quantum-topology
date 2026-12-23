import Canon.AlgebraicTopology.SimpleHomotopy.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace HT.Witnesses.AlgebraicTopology.SimpleHomotopy.Basic

open Set Metric Real

noncomputable section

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
def circleCellMap : PartialEquiv (Fin 1 → ℝ) Circle where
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
def circleMap : (n : ℕ) → circleCell n → PartialEquiv (Fin n → ℝ) Circle
  | 0, _ => PartialEquiv.single ![] 1
  | 1, _ => circleCellMap
  | _ + 2, i => PEmpty.elim i

/-- The cells of `S¹` vanish from dimension `2` on. -/
theorem circleCell_eventually_isEmpty : ∀ᶠ n in Filter.atTop, IsEmpty (circleCell n) :=
  Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact (inferInstance : IsEmpty PEmpty.{1})⟩

/-- `S¹` has finitely many cells in each dimension. -/
theorem circleCell_finite (n : ℕ) : _root_.Finite (circleCell n) :=
  match n with
  | 0 => (inferInstance : _root_.Finite Unit)
  | 1 => (inferInstance : _root_.Finite Unit)
  | _ + 2 => (inferInstance : _root_.Finite PEmpty.{1})

/-- The CW structure `S¹ = e⁰ ∪ e¹` on the unit circle (Mathlib's class, without Hausdorff),
built with `CWComplex.mkFinite`. -/
@[instance_reducible]
def circleCWComplex : _root_.Topology.CWComplex (univ : Set Circle) :=
  _root_.Topology.CWComplex.mkFinite univ circleCell circleMap
    (eventually_isEmpty_cell := circleCell_eventually_isEmpty)
    (finite_cell := circleCell_finite)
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

/-- The CW structure `S¹ = e⁰ ∪ e¹` has finitely many cells. -/
theorem circleCWComplex_finite :
    letI := circleCWComplex; _root_.Topology.RelCWComplex.Finite (univ : Set Circle) := by
  let := circleCWComplex
  have : _root_.Topology.RelCWComplex.FiniteDimensional (univ : Set Circle) :=
    ⟨circleCell_eventually_isEmpty⟩
  have : _root_.Topology.RelCWComplex.FiniteType (univ : Set Circle) := ⟨circleCell_finite⟩
  exact _root_.Topology.RelCWComplex.finite_of_finiteDimensional_finiteType _

/-- The circle `S¹ = e⁰ ∪ e¹` is a finite CW complex: one `0`-cell `1` and one `1`-cell attached
along the constant map `S⁰ → {1}` (the sphere with one `0`-cell and one `n`-cell, `n = 1`; Hatcher,
Algebraic Topology, Appendix, p. 520; node ht-def-finite-cw-complex). -/
@[instance_reducible]
def circleFiniteCWSpace : _root_.Topology.FiniteCWSpace Circle :=
  let := circleCWComplex
  { toT2Space := inferInstance
    toCWComplex := circleCWComplex
    finite := circleCWComplex_finite }

attribute [local instance] circleFiniteCWSpace

/-- The `0`-skeleton `{1}` of `S¹ = e⁰ ∪ e¹`, a subcomplex. -/
abbrev circleBase : _root_.Topology.RelCWComplex.Subcomplex (univ : Set Circle) :=
  _root_.Topology.RelCWComplex.skeletonLT (univ : Set Circle) 1

/-- The infinite CW pair `(ℝ, 2πℤ)`: the universal cover `exp : ℝ → S¹`, `t ↦ exp (t i)`, of the
finite CW pair `(S¹, {1})`. Here `ℝ` carries the lifted structure (`0`-cells `2πℤ`, `1`-cells the
open intervals between them) and `L̃ = exp⁻¹{1} = 2πℤ`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §11.1.
See more: Mnev, Lecture notes on torsions, arXiv:1406.3705, §4.2. -/
def realCoverCircle : _root_.Topology.CoveringCWPair.{0, 0} Circle circleBase where
  total := ℝ
  proj := Circle.exp
  isCoveringMap := Circle.isCoveringMap_exp

/-- The base point `1` of `S¹` is the `0`-cell, so it lies in the `0`-skeleton. -/
theorem one_mem_circleBase : (1 : Circle) ∈ (circleBase : Set Circle) := by
  apply _root_.Topology.RelCWComplex.closedCell_subset_skeletonLT 0 (show circleCell 0 from ())
  rw [_root_.Topology.RelCWComplex.closedCell_zero_eq_singleton]
  rfl

/-- `L̃` is nonempty: `0 ∈ exp⁻¹{1}`. -/
theorem zero_mem_realCoverCircle_sub : (0 : ℝ) ∈ realCoverCircle.sub := by
  change Circle.exp 0 ∈ (circleBase : Set Circle)
  rw [Circle.exp_zero]
  exact one_mem_circleBase

/-- `L̃` is a proper subset of `K̃ = ℝ`: `π ∉ exp⁻¹{1}`, since `exp (π i) = -1` is in the open
`1`-cell. -/
theorem pi_not_mem_realCoverCircle_sub : π ∉ realCoverCircle.sub := by
  intro h
  have hcell : Circle.exp π ∈
      _root_.Topology.RelCWComplex.openCell (C := (univ : Set Circle)) 1
        (show circleCell 1 from ()) := by
    refine ⟨fun _ ↦ 0, mem_ball_self zero_lt_one, Circle.ext ?_⟩
    show -Complex.exp (↑(π * 0) * Complex.I) = Complex.exp (↑π * Complex.I)
    rw [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.exp_pi_mul_I]
  exact Set.disjoint_left.1
    (_root_.Topology.RelCWComplex.disjoint_skeletonLT_openCell (le_refl _)) h hcell

end

end HT.Witnesses.AlgebraicTopology.SimpleHomotopy.Basic
