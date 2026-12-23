import Canon.AlgebraicTopology.ObstructionTheory.Postnikov
import Canon.AlgebraicTopology.ObstructionTheory.Postnikov.Sanity
import Mathlib.Topology.CWComplex.Classical.Finite

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.ObstructionTheory.Postnikov

open Set Metric Real unitInterval Topology Topology.RelCWComplex ObstructionTheory.PostnikovSanity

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

attribute [local instance] intervalCWComplex

/-- The `0`-skeleton of the interval is contained in its two vertices `{-1, 1}`. -/
theorem skeletonLT_one_subset :
    (skeletonLT (Icc (-1 : ℝ) 1) (1 : ℕ) : Set ℝ) ⊆ {-1, 1} := by
  intro x hx
  simp only [coe_skeletonLT, empty_union, mem_iUnion] at hx
  obtain ⟨m, hm, b, hb⟩ := hx
  obtain rfl : m = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast hm)
  obtain ⟨y, -, rfl⟩ := hb
  change intervalVertex b ∈ ({-1, 1} : Set ℝ)
  cases b <;> simp [intervalVertex]

instance : Finite (skeletonLT (Icc (-1 : ℝ) 1) (0 + 1 : ℕ)) :=
  ((toFinite {-1, 1}).subset skeletonLT_one_subset).to_subtype

/-- The sign of the vertices `±1` of the interval, a continuous map on the (finite, hence
discrete) `0`-skeleton. -/
def vertexSign : C(skeletonLT (Icc (-1 : ℝ) 1) (0 + 1 : ℕ), Bool) :=
  ⟨fun x ↦ decide (0 < (x : ℝ)), continuous_of_discreteTopology⟩

/-- The edge of the interval. -/
def intervalEdge : cell (Icc (-1 : ℝ) 1) (0 + 1) := (show intervalCell 1 from ())

/-- The inclusion `f : [-1, 1] ↪ ℝ` of the interval, the map to be lifted. -/
def intervalIncl : C(Icc (-1 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

/-- Davis–Kirk's lift (§7.10) of the radial nullhomotopy `(t, x) ↦ f(Φ((1 - t)x))` on the edge of
`[-1, 1]`, for the trivial double cover `ℝ × Bool → ℝ`, the inclusion `f`, and the lift
`±1 ↦ (±1, decide (0 < ±1))` of `f` over the `0`-skeleton: the base point runs from `±1` to `0`,
the fibre coordinate is `false` over `-1`, `true` over `1`. The lift is built with `graphLift`
from the vertex lift `vertexSign`.

 -/
def intervalSignLift :
    LiftingObstructionLift (Icc (-1 : ℝ) 1) ContinuousMap.fst intervalIncl
      (pairLift (Icc (-1 : ℝ) 1) intervalIncl vertexSign) intervalEdge :=
  graphLift _ intervalIncl vertexSign intervalEdge

/-- The obstruction cochain of `intervalSignLift` is not the class of any constant map into the
fibre over `f(Φ 0) = 0`: the fibre coordinate is `true` at `1` and `false` at `-1`, so the lift
`±1 ↦ (±1, decide (0 < ±1))` does not extend over the edge. -/
theorem liftingObstructionCochain_intervalSignLift_ne (y : Bool) :
    liftingObstructionCochain (Icc (-1 : ℝ) 1) ContinuousMap.fst intervalIncl
        (graphLift _ intervalIncl vertexSign) intervalEdge ≠
      Quot.mk _ (ContinuousMap.const _ ⟨(intervalIncl ⟨map (0 + 1) intervalEdge 0,
        closedCell_subset_complex (0 + 1) intervalEdge
          ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩, y), rfl⟩) := by
  intro h'
  have h := (liftingObstructionCochain_prod_bool _ intervalIncl
    (graphLift _ intervalIncl vertexSign) intervalEdge y).1 h'
  have h1 := h (fun _ ↦ 1) (by simp)
  have h2 := h (fun _ ↦ -1) (by simp)
  change decide (0 < (1 : ℝ)) = y at h1
  change decide (0 < (-1 : ℝ)) = y at h2
  norm_num at h1 h2
  exact absurd (h1.symm.trans h2) (by decide)

end HT.Witnesses.AlgebraicTopology.ObstructionTheory.Postnikov

end
