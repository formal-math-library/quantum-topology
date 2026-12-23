import Canon.AlgebraicTopology.CellularHomology.Collapse
import Mathlib.Topology.CWComplex.Classical.Finite

open Set Metric Topology

noncomputable section

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

namespace HT.Witnesses.AlgebraicTopology.CellularHomology.Collapse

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

/-- The endpoints of `D¹ = [-1, 1]`: `true ↦ 1`, `false ↦ -1`. -/
def intervalVertex (b : Bool) : Icc (-1 : ℝ) 1 :=
  if b then ⟨1, by norm_num, le_rfl⟩ else ⟨-1, le_rfl, by norm_num⟩

/-- The endpoints are the points of absolute value `1`. -/
theorem abs_intervalVertex (b : Bool) : |((intervalVertex b : Icc (-1 : ℝ) 1) : ℝ)| = 1 := by
  cases b <;> simp [intervalVertex]

/-- The two endpoints are distinct. -/
theorem intervalVertex_injective : Function.Injective intervalVertex := by
  intro a b h
  cases a <;> cases b
  all_goals first
    | rfl
    | (simp only [intervalVertex, Subtype.ext_iff] at h; norm_num at h)

/-- A point of absolute value `1` is an endpoint. -/
theorem intervalVertex_of_abs_eq_one {x : Icc (-1 : ℝ) 1} (hx : |(x : ℝ)| = 1) :
    intervalVertex (decide (0 < (x : ℝ))) = x := by
  rcases abs_eq (zero_le_one' ℝ) |>.1 hx with h | h
  · rw [show decide (0 < (x : ℝ)) = true by simp [h]]
    exact Subtype.ext (by simp [intervalVertex, h])
  · rw [show decide (0 < (x : ℝ)) = false by simp [h]]
    exact Subtype.ext (by simp [intervalVertex, h])

/-- The characteristic map of the 1-cell of `D¹`: `y ↦ y₀`, clamped to `[-1, 1]`. -/
def intervalCellMap : PartialEquiv (Fin 1 → ℝ) (Icc (-1 : ℝ) 1) where
  toFun y := projIcc (-1) 1 (by norm_num) (y 0)
  invFun x := fun _ ↦ (x : ℝ)
  source := ball 0 1
  target := {x | |(x : ℝ)| < 1}
  map_source' y hy := by
    have h := mem_ball_fin_one.1 hy
    have h' := abs_lt.1 h
    show |((projIcc (-1) 1 _ (y 0) : Icc (-1 : ℝ) 1) : ℝ)| < 1
    rw [projIcc_of_mem _ ⟨h'.1.le, h'.2.le⟩]
    exact h
  map_target' x hx := mem_ball_fin_one.2 hx
  left_inv' y hy := by
    have h' := abs_lt.1 (mem_ball_fin_one.1 hy)
    funext i
    rw [Fin.fin_one_eq_zero i]
    show ((projIcc (-1) 1 _ (y 0) : Icc (-1 : ℝ) 1) : ℝ) = y 0
    rw [projIcc_of_mem _ ⟨h'.1.le, h'.2.le⟩]
  right_inv' x _ := projIcc_val _ x

/-- The endpoints `±1` of the cube `[-1, 1]` go to the 0-cells. -/
theorem intervalCellMap_of_abs_eq_one {y : Fin 1 → ℝ} (hy : |y 0| = 1) :
    intervalCellMap y = intervalVertex (decide (0 < y 0)) := by
  rcases abs_eq (zero_le_one' ℝ) |>.1 hy with h | h
  · rw [show decide (0 < y 0) = true by simp [h]]
    exact Subtype.ext (by simp [intervalCellMap, intervalVertex, h])
  · rw [show decide (0 < y 0) = false by simp [h]]
    exact Subtype.ext (by simp [intervalCellMap, intervalVertex, h])

/-- The cells of `D¹ = e⁰₋ ∪ e⁰₊ ∪ e¹`: two in dimension `0`, one in dimension `1`. -/
def intervalCell : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The characteristic maps of `D¹`: the endpoints, and `intervalCellMap`. -/
def intervalMap : (n : ℕ) → intervalCell n → PartialEquiv (Fin n → ℝ) (Icc (-1 : ℝ) 1)
  | 0, b => PartialEquiv.single ![] (intervalVertex b)
  | 1, _ => intervalCellMap
  | _ + 2, i => PEmpty.elim i

/-- The CW structure `D¹ = e⁰₋ ∪ e⁰₊ ∪ e¹` on `[-1, 1]` (Mathlib's class, without Hausdorff). -/
@[instance_reducible]
def intervalCWComplex : _root_.Topology.CWComplex (univ : Set (Icc (-1 : ℝ) 1)) :=
  _root_.Topology.CWComplex.mkFinite univ intervalCell intervalMap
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
      | 1, _ => ((continuous_projIcc (h := by norm_num)).comp
          (continuous_apply 0)).continuousOn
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
        have hij : (i : Bool) ≠ j := fun h ↦ hne (by subst h; rfl)
        have h : intervalVertex j = intervalVertex i := hba
        exact hij (intervalVertex_injective h).symm
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨a, -, rfl⟩ ⟨b, hb, hba⟩
        have h : |((intervalCellMap b : Icc (-1 : ℝ) 1) : ℝ)| < 1 := intervalCellMap.map_source hb
        have hba : intervalCellMap b = intervalVertex i := hba
        rw [hba] at h
        linarith [abs_intervalVertex i]
      · exact PEmpty.elim j
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨b, hb, rfl⟩ ⟨a, -, hab⟩
        have h : |((intervalCellMap b : Icc (-1 : ℝ) 1) : ℝ)| < 1 := intervalCellMap.map_source hb
        have hab : intervalVertex j = intervalCellMap b := hab
        rw [← hab] at h
        linarith [abs_intervalVertex j]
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
        exact (intervalCellMap_of_abs_eq_one h1).symm
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      refine eq_univ_of_forall fun x ↦ ?_
      simp only [mem_iUnion, mem_image]
      by_cases hx : |(x : ℝ)| < 1
      · exact ⟨1, (show intervalCell 1 from ()), intervalCellMap.symm x,
          ball_subset_closedBall (intervalCellMap.map_target hx), intervalCellMap.right_inv hx⟩
      · have h1 : |(x : ℝ)| = 1 := le_antisymm (abs_le.2 ⟨x.2.1, x.2.2⟩) (not_lt.1 hx)
        exact ⟨0, (show intervalCell 0 from decide (0 < (x : ℝ))), ![], mem_zero_closedBall,
          intervalVertex_of_abs_eq_one h1⟩)

/-- The interval `D¹ = [-1, 1] = e⁰₋ ∪ e⁰₊ ∪ e¹` is a CW complex: the endpoints are the 0-cells and
the 1-cell is attached along the identity of `S⁰ = {±1}`. -/
@[instance_reducible]
def intervalCWSpace : _root_.Topology.CWSpace (Icc (-1 : ℝ) 1) where
  toT2Space := inferInstance
  toCWComplex := intervalCWComplex

attribute [local instance] intervalCWSpace

/-- The 1-cell `j` of `D¹`. -/
def intervalOneCell : RelCWComplex.cell (univ : Set (Icc (-1 : ℝ) 1)) 1 :=
  (() : intervalCell 1)

/-- A point of `D¹` off the open 1-cell is an endpoint: its absolute value is `1`. -/
theorem abs_eq_one_of_notMem_openCell {x : Icc (-1 : ℝ) 1}
    (hx : x ∉ RelCWComplex.openCell 1 intervalOneCell) : |(x : ℝ)| = 1 := by
  refine le_antisymm (abs_le.2 ⟨x.2.1, x.2.2⟩) (not_lt.1 fun h ↦ hx ?_)
  exact ⟨intervalCellMap.symm x, intervalCellMap.map_target h, intervalCellMap.right_inv h⟩

/-- `cubeToBall` is continuous. -/
theorem continuous_cubeToBall (q : ℕ) : Continuous (EuclideanSpace.cubeToBall q) := by
  refine Continuous.subtype_mk ?_ _
  have hN : Continuous fun y : Fin q → ℝ ↦ ‖(WithLp.toLp 2 y : 𝔼 q)‖ :=
    continuous_norm.comp (PiLp.continuous_toLp 2 _)
  refine Continuous.smul (Continuous.inv₀ ((hN.pow 2).add
    ((continuous_const.sub continuous_norm).pow 2)).sqrt fun y ↦ ?_) (PiLp.continuous_toLp 2 _)
  refine (Real.sqrt_pos.2 ?_).ne'
  show 0 < ‖(WithLp.toLp 2 y : 𝔼 q)‖ ^ 2 + (1 - ‖y‖) ^ 2
  by_cases hy : y = 0
  · simp [hy]
  · have : 0 < ‖WithLp.toLp 2 y‖ := norm_pos_iff.2 (by simpa using hy)
    nlinarith [sq_nonneg (1 - ‖y‖)]

/-- `cubeToBall` carries the endpoints `±1` of the cube `[-1, 1]` to `S⁰`. -/
theorem norm_cubeToBall_const {t : ℝ} (ht : |t| = 1) :
    ‖((EuclideanSpace.cubeToBall 1 fun _ ↦ t : closedBall (0 : 𝔼 1) 1) : 𝔼 1)‖ = 1 := by
  have h1 : ‖(fun _ ↦ t : Fin 1 → ℝ)‖ = 1 := by rw [pi_norm_const, Real.norm_eq_abs, ht]
  have h2 : ‖(WithLp.toLp 2 fun _ ↦ t : 𝔼 1)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [ht]
  show ‖(√(‖(WithLp.toLp 2 fun _ ↦ t : 𝔼 1)‖ ^ 2 + (1 - ‖(fun _ ↦ t : Fin 1 → ℝ)‖) ^ 2))⁻¹ •
    (WithLp.toLp 2 fun _ ↦ t : 𝔼 1)‖ = 1
  rw [h1, h2, norm_smul, h2]
  norm_num

/-- The 1-cell coordinate `X¹ → D¹`, `x ↦ r(x)` (`r = cubeToBall`); it sends `X⁰ = {±1}` to `S⁰`. -/
def cellCoordinate :
    C(RelCWComplex.skeletonLT (univ : Set (Icc (-1 : ℝ) 1)) (1 + 1), closedBall (0 : 𝔼 1) 1) :=
  ⟨fun x ↦ EuclideanSpace.cubeToBall 1 fun _ ↦ ((x : Icc (-1 : ℝ) 1) : ℝ),
    (continuous_cubeToBall 1).comp (continuous_pi fun _ ↦
      continuous_subtype_val.comp continuous_subtype_val)⟩

/-- `cellCoordinate` sends the 0-skeleton `X⁰` into `S⁰`. -/
theorem mapsTo_cellCoordinate : MapsTo cellCoordinate
    {x | (x : Icc (-1 : ℝ) 1) ∈ RelCWComplex.skeletonLT (univ : Set (Icc (-1 : ℝ) 1)) 1}
    {y | ‖(y : 𝔼 1)‖ = 1} := fun _ hx ↦
  norm_cubeToBall_const (abs_eq_one_of_notMem_openCell fun h ↦ Set.disjoint_left.1
    (RelCWComplex.disjoint_skeletonLT_openCell (n := 1) (m := 1) le_rfl) hx h)

/-- The collapse map `πⱼ : X¹/X⁰ = D¹/S⁰ → S¹` of the 1-cell `j` of `D¹ = e⁰₋ ∪ e⁰₊ ∪ e¹` (May,
A Concise Course, §15.2, p. 98, for the CW complex `D¹`): `νₙ ∘ r₊`, where `r = cubeToBall`
reparametrises the characteristic map of `j`. It wraps the open cell once around `S¹`, its centre
going to the south pole, and sends both endpoints and the basepoint to the north pole. -/
def intervalCollapse : CWSpace.CellCollapse (Icc (-1 : ℝ) 1) 1 intervalOneCell where
  toContinuousMap :=
    (EuclideanSpace.diskToSphere 1).comp (PointedQuotient.map cellCoordinate mapsTo_cellCoordinate)
  map_cell y hy := by
    have h' := abs_le.1 (mem_closedBall_fin_one.1 hy)
    show EuclideanSpace.diskToSphere 1 (PointedQuotient.mk _
      (EuclideanSpace.cubeToBall 1 fun _ ↦ ((projIcc (-1) 1 (by norm_num) (y 0) : Icc (-1 : ℝ) 1) :
        ℝ))) = _
    rw [projIcc_of_mem _ h']
    congr 3
    funext i
    rw [Fin.fin_one_eq_zero i]
  map_of_notMem x hx := by
    show EuclideanSpace.diskToSphere 1 (Quot.mk _ (.inl (cellCoordinate x))) =
      EuclideanSpace.diskToSphere 1 (Quot.mk _ (.inr ()))
    exact congrArg _
      (Quot.sound ⟨norm_cubeToBall_const (abs_eq_one_of_notMem_openCell hx), trivial⟩)
  map_base := rfl

end HT.Witnesses.AlgebraicTopology.CellularHomology.Collapse
