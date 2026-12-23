import Canon.Topology.CWComplex.Classical.Relative
import Canon.Topology.CWComplex.Classical.Relative.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.CWComplex.Classical.Finite

namespace HT.Witnesses.Topology.CWComplex.Classical.Relative

open Set Metric Real

noncomputable section

/-- The open `n`-cell of `(Dⁿ, Sⁿ⁻¹)`: the identity of the open cube. -/
def diskChart (n : ℕ) : PartialEquiv (Fin n → ℝ) (Fin n → ℝ) where
  toFun := id
  invFun := id
  source := ball 0 1
  target := ball 0 1
  map_source' _ h := h
  map_target' _ h := h
  left_inv' _ _ := rfl
  right_inv' _ _ := rfl

/-- The characteristic maps of `(Dⁿ, Sⁿ⁻¹)`: one cell, in dimension `n`. -/
def diskPairMap (n : ℕ) : (m : ℕ) → PLift (m = n) → PartialEquiv (Fin m → ℝ) (Fin n → ℝ)
  | _, ⟨rfl⟩ => diskChart n

/-- The relative CW complex `(Dⁿ, Sⁿ⁻¹)`: the cube `Dⁿ = closedBall 0 1 ⊆ ℝⁿ` (sup norm) over its
boundary sphere, with one `n`-cell, the identity. -/
@[instance_reducible]
def diskPairRelCW (n : ℕ) :
    _root_.Topology.RelCWComplex (closedBall (0 : Fin n → ℝ) 1) (sphere 0 1) :=
  _root_.Topology.RelCWComplex.mkFinite _ _ (fun m ↦ PLift (m = n)) (diskPairMap n)
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨n + 1, fun m hm ↦
      ⟨fun h ↦ by have := h.down; omega⟩⟩)
    (finite_cell := fun m ↦ Finite.of_subsingleton)
    (source_eq := fun m i ↦ by obtain ⟨rfl⟩ := i; rfl)
    (continuousOn := fun m i ↦ by obtain ⟨rfl⟩ := i; exact continuous_id.continuousOn)
    (continuousOn_symm := fun m i ↦ by obtain ⟨rfl⟩ := i; exact continuous_id.continuousOn)
    (pairwiseDisjoint' := by
      rintro ⟨m, ⟨hm⟩⟩ - ⟨k, ⟨hk⟩⟩ - hne
      subst hm hk
      exact absurd rfl hne)
    (disjointBase' := fun m i ↦ by
      obtain ⟨rfl⟩ := i
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hs
      exact (mem_ball.1 hx).ne (mem_sphere.1 hs))
    (mapsTo := fun m i ↦ by
      obtain ⟨rfl⟩ := i
      exact fun x hx ↦ Or.inl hx)
    (isClosedBase := isClosed_sphere)
    (union' := by
      refine subset_antisymm (union_subset sphere_subset_closedBall ?_) fun x hx ↦ Or.inr ?_
      · refine iUnion₂_subset fun m i ↦ ?_
        obtain ⟨rfl⟩ := i
        rintro _ ⟨x, hx, rfl⟩
        exact hx
      · exact mem_iUnion₂.2 ⟨n, ⟨rfl⟩, x, hx, rfl⟩)

/-- The pair `(D², S¹)`, with one `2`-cell attached along the identity of `S¹`, is a relative CW
complex in the sense of the sources: its Mathlib structure has the colimit topology.

Standard example: `(Dⁿ, Sⁿ⁻¹)`, `n = 2`, the relative CW complex with one cell (Davis–Kirk,
Definition 1.3; May, §1(ii)). Catalogue: ht-def-relative-cw-complex. -/
theorem colimitTopology_diskPair_two :
    @_root_.Topology.RelCWComplex.ColimitTopology (Fin 2 → ℝ) _ (closedBall 0 1) (sphere 0 1)
      (diskPairRelCW 2) :=
  letI := diskPairRelCW 2
  RelativeSanity.colimitTopology_of_t2Space _

/-- The closed interval `D¹ = [-1, 1]`. -/
abbrev Interval : Type := Icc (-1 : ℝ) 1

theorem neg_one_le_one' : (-1 : ℝ) ≤ 1 := by norm_num

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the open unit ball iff `|x 0| < 1`. -/
theorem mem_ball_fin_one {x : Fin 1 → ℝ} : x ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_one, Real.norm_eq_abs]

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the closed unit ball iff `|x 0| ≤ 1`. -/
theorem mem_closedBall_fin_one {x : Fin 1 → ℝ} :
    x ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs]

/-- A point of the unit sphere of `ℝ¹` has `|x 0| = 1`. -/
theorem abs_eq_one_of_mem_sphere {x : Fin 1 → ℝ} (hx : x ∈ sphere (0 : Fin 1 → ℝ) 1) :
    |x 0| = 1 := by
  have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  exact le_antisymm (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
    (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')

/-- The unique point of `ℝ⁰` lies in the closed unit ball. -/
theorem mem_zero_closedBall : ![] ∈ closedBall (0 : Fin 0 → ℝ) 1 := by
  rw [Subsingleton.elim ![] 0]
  exact mem_closedBall_self zero_le_one

/-- The source of a `0`-dimensional point map is the ball of `ℝ⁰`. -/
theorem single_source_eq {Y : Type*} (y : Y) :
    (PartialEquiv.single (![] : Fin 0 → ℝ) y).source = ball 0 1 := by
  ext x
  simp [Subsingleton.elim x ![], Subsingleton.elim (0 : Fin 0 → ℝ) ![]]

/-- The endpoint `1` (for `true`) or `-1` (for `false`) of `D¹`. -/
def intervalEnd (b : Bool) : Interval := projIcc (-1) 1 neg_one_le_one' (if b then 1 else -1)

theorem abs_intervalEnd (b : Bool) : |(intervalEnd b : ℝ)| = 1 := by
  cases b <;> simp [intervalEnd, projIcc]

/-- The open `1`-cell of `D¹`: `x ↦ x₀`, clamped to `[-1, 1]` off the closed cube. -/
def intervalCellMap : PartialEquiv (Fin 1 → ℝ) Interval where
  toFun x := projIcc (-1) 1 neg_one_le_one' (x 0)
  invFun y := fun _ ↦ y.1
  source := ball 0 1
  target := {y | |y.1| < 1}
  map_source' x hx := by
    have h := mem_ball_fin_one.1 hx
    change |(projIcc (-1) 1 neg_one_le_one' (x 0) : ℝ)| < 1
    rw [projIcc_of_mem _ (abs_le.1 h.le)]
    exact h
  map_target' y hy := mem_ball_fin_one.2 hy
  left_inv' x hx := by
    funext i
    rw [Fin.fin_one_eq_zero i, projIcc_of_mem _ (abs_le.1 (mem_ball_fin_one.1 hx).le)]
  right_inv' y _ := projIcc_val _ y

theorem intervalCellMap_val {x : Fin 1 → ℝ} (hx : x ∈ closedBall (0 : Fin 1 → ℝ) 1) :
    (intervalCellMap x : ℝ) = x 0 := by
  change (projIcc (-1) 1 neg_one_le_one' (x 0) : ℝ) = x 0
  rw [projIcc_of_mem _ (abs_le.1 (mem_closedBall_fin_one.1 hx))]

theorem continuous_intervalCellMap : Continuous intervalCellMap :=
  show Continuous fun x : Fin 1 → ℝ ↦ projIcc (-1) 1 neg_one_le_one' (x 0) from
    (continuous_projIcc (h := neg_one_le_one')).comp (continuous_apply 0)

/-- The cells of `D¹`: two `0`-cells `±1`, one `1`-cell. -/
def intervalCell : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The characteristic maps of `D¹ = e⁰ ∪ e⁰ ∪ e¹`. -/
def intervalMap : (n : ℕ) → intervalCell n → PartialEquiv (Fin n → ℝ) Interval
  | 0, b => PartialEquiv.single ![] (intervalEnd b)
  | 1, _ => intervalCellMap
  | _ + 2, i => PEmpty.elim i

/-- The CW structure `D¹ = e⁰ ∪ e⁰ ∪ e¹` on `[-1, 1]`. -/
@[instance_reducible]
def intervalCWComplex : _root_.Topology.CWComplex (univ : Set Interval) :=
  _root_.Topology.CWComplex.mkFinite univ intervalCell intervalMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 0 => (inferInstance : Finite Bool)
      | 1 => (inferInstance : Finite Unit)
      | _ + 2 => (inferInstance : Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => single_source_eq _
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => continuous_intervalCellMap.continuousOn
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_pi fun _ ↦ continuous_subtype_val).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨a, -, rfl⟩ ⟨b, -, hba⟩
        refine hne ?_
        change Bool at i j
        have h : intervalEnd j = intervalEnd i := hba
        cases i <;> cases j <;> first | rfl | (simp [intervalEnd, projIcc] at h; linarith)
      · change Bool at i
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨a, -, rfl⟩ ⟨b, hb, hba⟩
        have h : |(intervalCellMap b : ℝ)| < 1 := intervalCellMap.map_source hb
        change intervalCellMap b = intervalEnd i at hba
        rw [hba, abs_intervalEnd] at h
        exact lt_irrefl _ h
      · exact PEmpty.elim j
      · change Bool at j
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨b, hb, rfl⟩ ⟨a, -, hab⟩
        have h : |(intervalCellMap b : ℝ)| < 1 := intervalCellMap.map_source hb
        change intervalEnd j = intervalCellMap b at hab
        rw [← hab, abs_intervalEnd] at h
        exact lt_irrefl _ h
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, _ => by
        intro x hx
        have h1 := abs_eq_one_of_mem_sphere hx
        simp only [mem_iUnion, mem_image]
        refine ⟨0, zero_lt_one, (show intervalCell 0 from decide (0 < x 0)), ![],
          mem_zero_closedBall, ?_⟩
        change intervalEnd _ = intervalCellMap x
        apply Subtype.ext
        rw [intervalCellMap_val (mem_closedBall_fin_one.2 h1.le)]
        rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h | h <;> norm_num [intervalEnd, projIcc, h]
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      refine eq_univ_of_forall fun y ↦ ?_
      simp only [mem_iUnion, mem_image]
      exact ⟨1, (show intervalCell 1 from ()), fun _ ↦ y.1,
        mem_closedBall_fin_one.2 (abs_le.2 ⟨y.2.1, y.2.2⟩), projIcc_val neg_one_le_one' y⟩)

/-- `D¹ = e⁰ ∪ e⁰ ∪ e¹` as a CW complex. -/
instance intervalCWSpace : _root_.Topology.CWSpace Interval where
  toT2Space := inferInstance
  toCWComplex := intervalCWComplex

/-- The subcomplex `S⁰ = {±1}` of `D¹`: its `0`-skeleton. -/
abbrev intervalEnds : _root_.Topology.RelCWComplex.Subcomplex (univ : Set Interval) :=
  _root_.Topology.RelCWComplex.skeleton (univ : Set Interval) 0

/-- Every `0`-cell of `D¹` lies in `S⁰`. -/
theorem mem_intervalEnds_I_zero (i : _root_.Topology.RelCWComplex.cell (univ : Set Interval) 0) :
    i ∈ intervalEnds.I 0 := by
  simp [_root_.Topology.RelCWComplex.skeletonLT_I]

/-- `S⁰ ⊆ D¹` is `{±1}`. -/
theorem mem_intervalEnds {y : Interval} : y ∈ (intervalEnds : Set Interval) ↔ |y.1| = 1 := by
  simp only [_root_.Topology.RelCWComplex.coe_skeletonLT, empty_union, mem_iUnion]
  constructor
  · rintro ⟨m, hm, j, hj⟩
    obtain rfl : m = 0 := by
      have : (m : ℕ∞) < 1 := by simpa using hm
      exact_mod_cast Order.lt_one_iff.1 this
    obtain ⟨x, -, rfl⟩ := hj
    exact abs_intervalEnd (j : Bool)
  · intro h
    refine ⟨0, by simp, (show intervalCell 0 from decide (0 < y.1)), ![], mem_zero_closedBall,
      Subtype.ext ?_⟩
    change (intervalEnd _ : ℝ) = y.1
    rcases abs_eq (zero_le_one' ℝ) |>.1 h with h | h <;> norm_num [intervalEnd, projIcc, h]

/-- The quotient `D¹/S⁰` (the cofiber of `S⁰ ↪ D¹`). -/
abbrev IntervalQuot : Type := (intervalEnds : Set Interval).Cofiber

/-- `D¹ → S¹`, `x ↦ -exp (π x i)`; it sends `±1` to `1`. -/
def toCircle (y : Interval) : Circle := -Circle.exp (π * y.1)

theorem toCircle_of_abs_eq_one {y : Interval} (hy : |y.1| = 1) : toCircle y = 1 := by
  apply Circle.ext
  show -Complex.exp (↑(π * y.1) * Complex.I) = 1
  rcases abs_eq (zero_le_one' ℝ) |>.1 hy with h | h <;> rw [h]
  · push_cast
    rw [mul_one, Complex.exp_pi_mul_I, neg_neg]
  · rw [show (↑(π * -1) : ℂ) * Complex.I = -(π * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- `arg (exp (θ i)) = θ` for `θ ∈ (-π, π)`. -/
theorem arg_exp_mul_I_of_mem {θ : ℝ} (h₁ : -π < θ) (h₂ : θ < π) :
    Complex.arg (Complex.exp (θ * Complex.I)) = θ := by
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨h₁, by linarith⟩

/-- On the unit circle, `exp (arg y · i) = y`. -/
theorem exp_arg_mul_I_circle (y : Circle) :
    Complex.exp (Complex.arg (y : ℂ) * Complex.I) = y := by
  simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (y : ℂ)

/-- For `y ≠ 1` on the circle, `arg (-y) ≠ π`. -/
theorem arg_neg_ne_pi {y : Circle} (hy : y ≠ 1) : Complex.arg (-(y : ℂ)) ≠ π := fun h ↦ hy <| by
  have := exp_arg_mul_I_circle (-y)
  rw [Circle.coe_neg, h, Complex.exp_pi_mul_I] at this
  exact Circle.ext (by simpa using this.symm)

/-- The inverse of `toCircle` off `1`: `y ↦ arg (-y) / π`. -/
def circleInv (y : Circle) : Fin 1 → ℝ := fun _ ↦ Complex.arg (-(y : ℂ)) / π

theorem circleInv_mem_ball {y : Circle} (hy : y ≠ 1) : circleInv y ∈ ball (0 : Fin 1 → ℝ) 1 := by
  rw [mem_ball_fin_one, circleInv, abs_div, abs_of_pos pi_pos, div_lt_one pi_pos, abs_lt]
  exact ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) (arg_neg_ne_pi hy)⟩

theorem toCircle_ne_one {y : Interval} (hy : |y.1| < 1) : toCircle y ≠ 1 := by
  rw [abs_lt] at hy
  intro h
  have h' : ((toCircle y : Circle) : ℂ) = 1 := by rw [h]; rfl
  rw [toCircle, Circle.coe_neg, Circle.coe_exp, neg_eq_iff_eq_neg] at h'
  have := congrArg Complex.arg h'
  rw [arg_exp_mul_I_of_mem (by nlinarith [pi_pos]) (by nlinarith [pi_pos]),
    Complex.arg_neg_one] at this
  nlinarith [pi_pos]

theorem circleInv_toCircle {y : Interval} (hy : |y.1| < 1) : circleInv (toCircle y) 0 = y.1 := by
  rw [abs_lt] at hy
  rw [circleInv, toCircle, Circle.coe_neg, neg_neg, Circle.coe_exp,
    arg_exp_mul_I_of_mem (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
  field_simp [pi_ne_zero]

theorem circleInv_mem_closedBall (y : Circle) :
    circleInv y ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
  rw [mem_closedBall_fin_one, circleInv, abs_div, abs_of_pos pi_pos, div_le_one pi_pos, abs_le]
  exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩

theorem toCircle_circleInv (y : Circle) :
    toCircle (intervalCellMap (circleInv y)) = y := by
  apply Circle.ext
  rw [toCircle, intervalCellMap_val (circleInv_mem_closedBall y), circleInv, Circle.coe_neg,
    Circle.coe_exp, mul_div_cancel₀ _ pi_ne_zero, neg_eq_iff_eq_neg]
  simpa using exp_arg_mul_I_circle (-y)

theorem continuous_toCircle : Continuous toCircle :=
  continuous_induced_rng.2
    (show Continuous fun y : Interval ↦ -Complex.exp (↑(π * y.1) * Complex.I) by fun_prop)

/-- `D¹/S⁰ → S¹`, induced by `toCircle`, which is `1` on `S⁰`. -/
def quotToCircle : IntervalQuot → Circle :=
  Quot.lift (Sum.elim toCircle fun _ ↦ 1) fun _ _ ⟨_, ha, hp, hq⟩ ↦ by
    subst hp hq
    exact toCircle_of_abs_eq_one (mem_intervalEnds.1 ha)

theorem continuous_quotToCircle : Continuous quotToCircle :=
  continuous_quot_lift _ (continuous_toCircle.sumElim continuous_const)

/-- `S⁰` goes to the basepoint of `D¹/S⁰`. -/
theorem proj_eq_pt {y : Interval} (hy : |y.1| = 1) :
    Set.Cofiber.proj (intervalEnds : Set Interval) y = Set.Cofiber.pt _ :=
  Quot.sound ⟨y, mem_intervalEnds.2 hy, rfl, rfl⟩

/-- Every point of `D¹/S⁰` is the basepoint or the image of a point of the open interval. -/
theorem eq_pt_or_eq_proj (q : IntervalQuot) : q = Set.Cofiber.pt _ ∨
    ∃ y : Interval, |y.1| < 1 ∧ q = Set.Cofiber.proj (intervalEnds : Set Interval) y := by
  induction q using Quot.ind with
  | mk a =>
    rcases a with y | ⟨⟩
    · rcases (abs_le.2 ⟨y.2.1, y.2.2⟩).lt_or_eq with h | h
      · exact Or.inr ⟨y, h, rfl⟩
      · exact Or.inl (proj_eq_pt h)
    · exact Or.inl rfl

theorem quotToCircle_injective : Function.Injective quotToCircle := by
  have hinj : ∀ {y y' : Interval}, |y.1| < 1 → |y'.1| < 1 → toCircle y = toCircle y' → y = y' :=
    fun {y y'} hy hy' h ↦ Subtype.ext <| by
      rw [← circleInv_toCircle hy, ← circleInv_toCircle hy', h]
  intro q q' h
  rcases eq_pt_or_eq_proj q with rfl | ⟨y, hy, rfl⟩ <;>
    rcases eq_pt_or_eq_proj q' with rfl | ⟨y', hy', rfl⟩
  · rfl
  · exact absurd h.symm (toCircle_ne_one hy')
  · exact absurd h (toCircle_ne_one hy)
  · exact congrArg _ (hinj hy hy' h)

/-- `D¹/S⁰` is Hausdorff: it injects continuously into `S¹`. -/
theorem t2Space_intervalQuot : T2Space IntervalQuot :=
  T2Space.of_injective_continuous quotToCircle_injective continuous_quotToCircle

theorem quotToCircle_proj_intervalCellMap {x : Fin 1 → ℝ}
    (hx : x ∈ closedBall (0 : Fin 1 → ℝ) 1) :
    quotToCircle (Set.Cofiber.proj _ (intervalCellMap x)) = -Circle.exp (π * x 0) := by
  change -Circle.exp (π * (intervalCellMap x : ℝ)) = _
  rw [intervalCellMap_val hx]

/-- The open `1`-cell of `D¹/S⁰`: the `1`-cell of `D¹` followed by `D¹ → D¹/S⁰`. -/
def quotCellMap : PartialEquiv (Fin 1 → ℝ) IntervalQuot where
  toFun x := Set.Cofiber.proj _ (intervalCellMap x)
  invFun q := circleInv (quotToCircle q)
  source := ball 0 1
  target := {q | quotToCircle q ≠ 1}
  map_source' x hx := by
    have h := intervalCellMap.map_source hx
    exact toCircle_ne_one h
  map_target' _ hq := circleInv_mem_ball hq
  left_inv' x hx := by
    have h := intervalCellMap.map_source hx
    change circleInv (toCircle (intervalCellMap x)) = x
    funext i
    rw [Fin.fin_one_eq_zero i, circleInv_toCircle h,
      intervalCellMap_val (ball_subset_closedBall hx)]
  right_inv' q _ := quotToCircle_injective <| by
    change toCircle (intervalCellMap (circleInv (quotToCircle q))) = _
    exact toCircle_circleInv _

/-- The cells of `D¹/S⁰`: those of `D¹ − S⁰` and, in dimension `0`, the new cell `S⁰/S⁰`. -/
abbrev quotCell (n : ℕ) : Type :=
  {i : _root_.Topology.RelCWComplex.cell (univ : Set Interval) n // i ∉ intervalEnds.I n} ⊕
    PLift (n = 0)

/-- The characteristic maps of `D¹/S⁰ = e⁰ ∪ e¹`. -/
def quotMap : (n : ℕ) → quotCell n → PartialEquiv (Fin n → ℝ) IntervalQuot
  | 0, _ => PartialEquiv.single ![] (Set.Cofiber.pt _)
  | 1, _ => quotCellMap
  | _ + 2, c => c.elim (fun i ↦ (i.1 : PEmpty).elim) fun h ↦ absurd h.down (by omega)

theorem isEmpty_quotCell_zero_inl
    (i : {i : _root_.Topology.RelCWComplex.cell (univ : Set Interval) 0 // i ∉ intervalEnds.I 0}) :
    False :=
  i.2 (mem_intervalEnds_I_zero i.1)

/-- The CW structure `S¹ = e⁰ ∪ e¹` on `D¹/S⁰`. -/
@[instance_reducible]
def quotCWComplex : _root_.Topology.CWComplex (univ : Set IntervalQuot) :=
  _root_.Topology.CWComplex.mkFinite univ quotCell quotMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact ⟨fun c ↦ c.elim (fun i ↦ (i.1 : PEmpty).elim) fun h ↦ absurd h.down (by omega)⟩⟩)
    (finite_cell := fun n ↦ by
      have : Finite (_root_.Topology.RelCWComplex.cell (univ : Set Interval) n) :=
        match n with
        | 0 => (inferInstance : Finite Bool)
        | 1 => (inferInstance : Finite Unit)
        | _ + 2 => (inferInstance : Finite PEmpty.{1})
      have : Finite (PLift (n = 0)) := Finite.of_subsingleton
      infer_instance)
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => single_source_eq _
      | 1, _ => rfl
      | _ + 2, c => c.elim (fun i ↦ (i.1 : PEmpty).elim) fun h ↦ absurd h.down (by omega))
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => ((Set.Cofiber.proj _).continuous.comp continuous_intervalCellMap).continuousOn
      | _ + 2, c => c.elim (fun i ↦ (i.1 : PEmpty).elim) fun h ↦ absurd h.down (by omega))
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => by
        intro q hq
        have hq : quotToCircle q ≠ 1 := hq
        refine ContinuousAt.continuousWithinAt ?_
        refine ContinuousAt.comp (g := circleInv) ?_ continuous_quotToCircle.continuousAt
        refine continuousAt_pi.2 fun _ ↦ ?_
        show ContinuousAt (fun y : Circle ↦ Complex.arg (-(y : ℂ)) / π) _
        refine ContinuousAt.div_const ?_ _
        refine (Complex.continuousAt_arg ?_).comp continuous_subtype_val.neg.continuousAt
        rw [Complex.mem_slitPlane_iff_arg]
        exact ⟨arg_neg_ne_pi hq, neg_ne_zero.2 (Circle.coe_ne_zero _)⟩
      | _ + 2, c => c.elim (fun i ↦ (i.1 : PEmpty).elim) fun h ↦ absurd h.down (by omega))
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · rcases i with i | ⟨⟨⟩⟩
        · exact (isEmpty_quotCell_zero_inl i).elim
        rcases j with j | ⟨⟨⟩⟩
        · exact (isEmpty_quotCell_zero_inl j).elim
        exact (hne rfl).elim
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨a, -, rfl⟩ ⟨b, hb, hba⟩
        have h : quotCellMap b = Set.Cofiber.pt _ := hba
        exact quotCellMap.map_source hb (by rw [h]; rfl)
      · exact j.elim (fun i ↦ (i.1 : PEmpty).elim) fun h ↦ absurd h.down (by omega)
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨b, hb, rfl⟩ ⟨a, -, hab⟩
        have h : quotCellMap b = Set.Cofiber.pt _ := hab.symm
        exact quotCellMap.map_source hb (by rw [h]; rfl)
      · rcases i with ⟨i, hi⟩ | ⟨h⟩
        · rcases j with ⟨j, hj⟩ | ⟨h⟩
          · change Unit at i j
            cases i; cases j
            exact (hne rfl).elim
          · exact absurd h.down (by omega)
        · exact absurd h.down (by omega)
      · exact j.elim (fun i ↦ (i.1 : PEmpty).elim) fun h ↦ absurd h.down (by omega)
      all_goals exact i.elim (fun i ↦ (i.1 : PEmpty).elim) fun h ↦ absurd h.down (by omega))
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, _ => by
        intro x hx
        have h1 := abs_eq_one_of_mem_sphere hx
        simp only [mem_iUnion, mem_image]
        refine ⟨0, zero_lt_one, .inr ⟨rfl⟩, ![], mem_zero_closedBall, ?_⟩
        change Set.Cofiber.pt _ = Set.Cofiber.proj _ (intervalCellMap x)
        rw [proj_eq_pt]
        rw [intervalCellMap_val (mem_closedBall_fin_one.2 h1.le)]
        exact h1
      | _ + 2, c => c.elim (fun i ↦ (i.1 : PEmpty).elim) fun h ↦ absurd h.down (by omega))
    (union' := by
      refine eq_univ_of_forall fun q ↦ ?_
      simp only [mem_iUnion, mem_image]
      induction q using Quot.ind with
      | mk a =>
        rcases a with y | ⟨⟩
        · refine ⟨1, .inl ⟨(), ?_⟩, fun _ ↦ y.1,
            mem_closedBall_fin_one.2 (abs_le.2 ⟨y.2.1, y.2.2⟩), ?_⟩
          · show () ∉ intervalEnds.I 1
            simp [_root_.Topology.RelCWComplex.skeletonLT_I]
            exact id
          · change Set.Cofiber.proj _ (projIcc (-1) 1 neg_one_le_one' y.1) = _
            rw [projIcc_val neg_one_le_one' y]
            rfl
        · exact ⟨0, .inr ⟨rfl⟩, ![], mem_zero_closedBall, rfl⟩)

/-- `D¹/S⁰ = S¹ = e⁰ ∪ e¹` as a CW complex. -/
@[instance_reducible]
def quotCWSpace : _root_.Topology.CWSpace IntervalQuot where
  toT2Space := t2Space_intervalQuot
  toCWComplex := quotCWComplex

/-- The quotient CW structure on `D¹/S⁰` for the CW pair `(D¹, S⁰)`, `D¹ = e⁰ ∪ e⁰ ∪ e¹`: its cells
are the `1`-cell of `D¹ − S⁰` and the new `0`-cell `S⁰/S⁰`, giving `S¹ = e⁰ ∪ e¹`; the
characteristic map of the `1`-cell is that of `D¹` followed by `D¹ → D¹/S⁰`.

Standard example: `Dⁿ/Sⁿ⁻¹ = Sⁿ`, usual CW structure, `n = 1` (Hatcher, p. 8, Operations on Spaces:
Quotients). Catalogue: ht-con-cw-structure-on-a-cw-quotient-x-a. -/
def quotientCWStructure_interval :
    _root_.Topology.QuotientCWStructure Interval intervalEnds where
  cwSpace := quotCWSpace
  cellEquiv _ := Equiv.refl _
  map_inl
    | 0, i, _, _ => (isEmpty_quotCell_zero_inl i).elim
    | 1, _, _, _ => rfl
    | _ + 2, i, _, _ => (i.1 : PEmpty).elim
  map_inr := rfl

end

end HT.Witnesses.Topology.CWComplex.Classical.Relative
