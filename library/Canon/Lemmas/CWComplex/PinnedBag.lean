import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# A finite CW complex whose `2`-cell is pinned to the middle of an edge

The space `CWPinnedBag.space` is an edge in `ℝ³` together with a sphere that meets it in the
middle point only. Its CW structure `CWPinnedBag.cw` has two vertices, one edge and one `2`-cell,
attached by the constant map at the middle of the edge; the lemmas give its skeleta.
-/

open Topology Set Metric

noncomputable section

namespace CWPinnedBag

/-- The end points `1` (for `true`) and `-1` (for `false`) of the interval in `ℝ¹`. -/
def endpoint (b : Bool) : Fin 1 → ℝ := fun _ ↦ if b then 1 else -1

/-- A point of `ℝ¹` is determined by its coordinate. -/
theorem ext_fin_one {x y : Fin 1 → ℝ} (h : x 0 = y 0) : x = y :=
  funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h

theorem mem_closedBall_self_zero : ![] ∈ closedBall (0 : Fin 0 → ℝ) 1 := by
  rw [Subsingleton.elim ![] 0]
  exact mem_closedBall_self zero_le_one

theorem mem_sphere_iff {x : Fin 1 → ℝ} :
    x ∈ sphere (0 : Fin 1 → ℝ) 1 ↔ ∃ b, endpoint b = x := by
  rw [mem_sphere_zero_iff_norm]
  have hx : ‖x‖ = |x 0| := by
    conv_lhs => rw [show x = fun _ => x 0 from ext_fin_one rfl]
    rw [pi_norm_const, Real.norm_eq_abs]
  rw [hx, abs_eq zero_le_one]
  constructor
  · rintro (h | h)
    · exact ⟨true, ext_fin_one (by simp [endpoint, h])⟩
    · exact ⟨false, ext_fin_one (by simp [endpoint, h])⟩
  · rintro ⟨b, rfl⟩
    cases b <;> simp [endpoint]

theorem endpoint_mem_sphere (b : Bool) : endpoint b ∈ sphere (0 : Fin 1 → ℝ) 1 :=
  mem_sphere_iff.2 ⟨b, rfl⟩

theorem endpoint_injective : Function.Injective endpoint := by
  intro a b h
  have h0 := congrFun h 0
  cases a <;> cases b <;> first | rfl | norm_num [endpoint] at h0

theorem endpoint_not_mem_ball (b : Bool) : endpoint b ∉ ball (0 : Fin 1 → ℝ) 1 := fun h ↦
  (mem_ball_zero_iff.1 h).ne (mem_sphere_zero_iff_norm.1 (endpoint_mem_sphere b))

/-- The middle of the edge, at which the bag is pinned. -/
def pin : Fin 3 → ℝ := ![0, 0, 1]

/-- The edge: the segment of half length `1` through the pin along the first axis. -/
def edgeMap (x : Fin 1 → ℝ) : Fin 3 → ℝ := ![x 0, 0, 1]

/-- The bag: the third coordinate is the norm, and the first two shrink to `0` at norm `1`, so the
whole boundary of the square goes to the pin. -/
def bagMap (x : Fin 2 → ℝ) : Fin 3 → ℝ := ![(1 - ‖x‖) * x 0, (1 - ‖x‖) * x 1, ‖x‖]

/-- The inverse of `bagMap` on the open square. -/
def bagInv (p : Fin 3 → ℝ) : Fin 2 → ℝ := ![p 0 / (1 - p 2), p 1 / (1 - p 2)]

/-- The underlying space: the edge and the bag. -/
def space : Set (Fin 3 → ℝ) := edgeMap '' closedBall 0 1 ∪ bagMap '' closedBall 0 1

theorem continuous_edgeMap : Continuous edgeMap := by
  unfold edgeMap
  fun_prop

theorem continuous_bagMap : Continuous bagMap := by
  unfold bagMap
  fun_prop

theorem bagMap_of_norm_eq_one {x : Fin 2 → ℝ} (h : ‖x‖ = 1) : bagMap x = pin := by
  funext i
  fin_cases i <;> simp [bagMap, pin, h]

theorem edgeMap_zero : edgeMap 0 = pin := by
  funext i
  fin_cases i <;> simp [edgeMap, pin]

theorem bagInv_bagMap {x : Fin 2 → ℝ} (h : ‖x‖ ≠ 1) : bagInv (bagMap x) = x := by
  have h' : (1 : ℝ) - ‖x‖ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  funext i
  fin_cases i <;> simp [bagInv, bagMap, h']

/-- The bag without its neck lies below the level of the edge. -/
theorem bagMap_two_lt {x : Fin 2 → ℝ} (h : x ∈ ball (0 : Fin 2 → ℝ) 1) : bagMap x 2 < 1 :=
  mem_ball_zero_iff.1 h

/-- The inverse pair of `bagMap` on the open square. -/
def bagEquiv : PartialEquiv (Fin 2 → ℝ) (Fin 3 → ℝ) where
  toFun := bagMap
  invFun := bagInv
  source := ball 0 1
  target := bagMap '' ball 0 1
  map_source' _ hx := mem_image_of_mem _ hx
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [bagInv_bagMap (mem_ball_zero_iff.1 hx).ne]
  left_inv' x hx := bagInv_bagMap (mem_ball_zero_iff.1 hx).ne
  right_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [bagInv_bagMap (mem_ball_zero_iff.1 hx).ne]

/-- The inverse pair of `edgeMap` on the open interval. -/
def edgeEquiv : PartialEquiv (Fin 1 → ℝ) (Fin 3 → ℝ) where
  toFun := edgeMap
  invFun p := fun _ => p 0
  source := ball 0 1
  target := edgeMap '' ball 0 1
  map_source' _ hx := mem_image_of_mem _ hx
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    exact (ext_fin_one (x := x) (y := fun _ => edgeMap x 0) rfl) ▸ hx
  left_inv' _ _ := ext_fin_one rfl
  right_inv' := by
    rintro _ ⟨x, -, rfl⟩
    exact congrArg edgeMap (ext_fin_one rfl)

/-- The cells: two vertices, the edge and the bag. -/
def bagCell : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | 2 => Unit
  | _ + 3 => PEmpty

/-- The characteristic maps. -/
def bagCellMap : (n : ℕ) → bagCell n → PartialEquiv (Fin n → ℝ) (Fin 3 → ℝ)
  | 0, b => PartialEquiv.single ![] (edgeMap (endpoint b))
  | 1, _ => edgeEquiv
  | 2, _ => bagEquiv
  | _ + 3, i => PEmpty.elim i

/-- There are no cells from dimension `3` on. -/
theorem bagCell_eventually_isEmpty : ∀ᶠ n in Filter.atTop, IsEmpty (bagCell n) :=
  Filter.eventually_atTop.2 ⟨3, fun n hn ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    exact (inferInstance : IsEmpty PEmpty.{1})⟩

/-- There are finitely many cells in each dimension. -/
theorem bagCell_finite (n : ℕ) : _root_.Finite (bagCell n) :=
  match n with
  | 0 => (inferInstance : _root_.Finite Bool)
  | 1 => (inferInstance : _root_.Finite Unit)
  | 2 => (inferInstance : _root_.Finite Unit)
  | _ + 3 => (inferInstance : _root_.Finite PEmpty.{1})

theorem edgeMap_injective : Function.Injective edgeMap := fun _ _ h =>
  ext_fin_one (congrFun h 0)

/-- A point of the bag without its neck is no point of the edge. -/
theorem bagMap_ne_edgeMap {x : Fin 2 → ℝ} (hx : x ∈ ball (0 : Fin 2 → ℝ) 1) (y : Fin 1 → ℝ) :
    bagMap x ≠ edgeMap y := fun h =>
  (bagMap_two_lt hx).ne (congrFun h 2)

/-- The CW structure on the edge with the bag pinned to its middle: two vertices, one edge and
one `2`-cell attached by the constant map at the middle of the edge. -/
@[instance_reducible]
def cw : CWComplex space :=
  CWComplex.mkFinite _ bagCell bagCellMap
    (eventually_isEmpty_cell := bagCell_eventually_isEmpty)
    (finite_cell := bagCell_finite)
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => by simp [bagCellMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | 2, _ => rfl
      | _ + 3, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => continuous_edgeMap.continuousOn
      | 2, _ => continuous_bagMap.continuousOn
      | _ + 3, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => Continuous.continuousOn (continuous_pi fun _ => continuous_apply 0)
      | 2, _ => by
        show ContinuousOn bagInv (bagMap '' ball 0 1)
        have hne : ∀ p ∈ bagMap '' ball 0 1, 1 - p 2 ≠ (0 : ℝ) := by
          rintro _ ⟨x, hx, rfl⟩
          exact (sub_pos.2 (bagMap_two_lt hx)).ne'
        refine continuousOn_pi.2 fun i => ?_
        fin_cases i
        · exact (continuous_apply 0).continuousOn.div
            (continuousOn_const.sub (continuous_apply 2).continuousOn) hne
        · exact (continuous_apply 1).continuousOn.div
            (continuousOn_const.sub (continuous_apply 2).continuousOn) hne
      | _ + 3, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rw [Function.onFun, Set.disjoint_left]
      rcases n with _ | _ | _ | n <;> rcases m with _ | _ | _ | m
      · rintro _ ⟨a, -, rfl⟩ ⟨c, -, hc⟩
        refine hne ?_
        have : (i : Bool) = j := endpoint_injective (edgeMap_injective hc.symm)
        subst this
        rfl
      · rintro _ ⟨a, -, rfl⟩ ⟨c, hc, hca⟩
        exact endpoint_not_mem_ball i (edgeMap_injective hca ▸ hc)
      · rintro _ ⟨a, -, rfl⟩ ⟨c, hc, hca⟩
        exact bagMap_ne_edgeMap hc _ hca
      · exact PEmpty.elim j
      · rintro _ ⟨c, hc, rfl⟩ ⟨a, -, hac⟩
        exact endpoint_not_mem_ball j (edgeMap_injective hac.symm ▸ hc)
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · rintro _ ⟨c, -, rfl⟩ ⟨a, ha, hac⟩
        exact bagMap_ne_edgeMap ha _ hac
      · exact PEmpty.elim j
      · rintro _ ⟨c, hc, rfl⟩ ⟨a, -, hac⟩
        exact bagMap_ne_edgeMap hc _ hac.symm
      · rintro _ ⟨c, hc, rfl⟩ ⟨a, -, hac⟩
        exact bagMap_ne_edgeMap hc _ hac.symm
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, _ => by
        intro x hx
        obtain ⟨b, rfl⟩ := mem_sphere_iff.1 hx
        simp only [mem_iUnion, mem_image]
        exact ⟨0, zero_lt_one, (show bagCell 0 from b), ![],
          (mem_closedBall_self_zero), rfl⟩
      | 2, _ => by
        intro x hx
        simp only [mem_iUnion, mem_image]
        exact ⟨1, one_lt_two, (show bagCell 1 from ()), 0, mem_closedBall_self zero_le_one,
          edgeMap_zero.trans (bagMap_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hx)).symm⟩
      | _ + 3, i => PEmpty.elim i)
    (union' := by
      refine subset_antisymm (iUnion_subset fun n ↦ iUnion_subset fun i ↦ ?_) ?_
      · match n, i with
        | 0, b =>
          rintro _ ⟨a, -, rfl⟩
          exact Or.inl ⟨_, sphere_subset_closedBall (endpoint_mem_sphere b), rfl⟩
        | 1, _ =>
          rintro _ ⟨a, ha, rfl⟩
          exact Or.inl ⟨a, ha, rfl⟩
        | 2, _ =>
          rintro _ ⟨a, ha, rfl⟩
          exact Or.inr ⟨a, ha, rfl⟩
        | _ + 3, i => exact PEmpty.elim i
      · rintro x (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨(show bagCell 1 from ()), a, ha, rfl⟩⟩
        · exact mem_iUnion.2 ⟨2, mem_iUnion.2 ⟨(show bagCell 2 from ()), a, ha, rfl⟩⟩)

/-- It is a finite CW complex. -/
theorem cw_finite : letI := cw; RelCWComplex.Finite space := by
  let := cw
  have : RelCWComplex.FiniteDimensional space := ⟨bagCell_eventually_isEmpty⟩
  have : RelCWComplex.FiniteType space := ⟨bagCell_finite⟩
  exact RelCWComplex.finite_of_finiteDimensional_finiteType _

/-- The skeleton of cells of dimension `< 1` consists of the two ends of the edge. -/
theorem skeletonLT_one :
    letI := cw
    (RelCWComplex.skeletonLT space ((1 : ℕ) : ℕ∞) : Set (Fin 3 → ℝ)) =
      edgeMap '' range endpoint := by
  let := cw
  ext p
  rw [SetLike.mem_coe, CWComplex.mem_skeletonLT_iff]
  constructor
  · rintro ⟨m, hm, j, hj⟩
    obtain rfl : m = 0 := Nat.lt_one_iff.1 (by exact_mod_cast hm)
    rw [RelCWComplex.openCell_zero_eq_singleton] at hj
    exact ⟨_, mem_range_self (show Bool from j), (mem_singleton_iff.1 hj).symm⟩
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    refine ⟨0, by exact_mod_cast zero_lt_one, (show bagCell 0 from b), ?_⟩
    exact (RelCWComplex.openCell_zero_eq_singleton (C := space) (j := (show bagCell 0 from b))).symm ▸ mem_singleton _

/-- The skeleton of cells of dimension `< 2` is the edge. -/
theorem skeletonLT_two :
    letI := cw
    (RelCWComplex.skeletonLT space ((2 : ℕ) : ℕ∞) : Set (Fin 3 → ℝ)) =
      edgeMap '' closedBall 0 1 := by
  let := cw
  ext p
  rw [SetLike.mem_coe, CWComplex.mem_skeletonLT_iff]
  constructor
  · rintro ⟨m, hm, j, a, ha, rfl⟩
    have hm : m < 2 := by exact_mod_cast hm
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · exact ⟨_, sphere_subset_closedBall (endpoint_mem_sphere j), rfl⟩
    · exact ⟨a, ball_subset_closedBall ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact CWComplex.mem_skeletonLT_iff.1 (RelCWComplex.closedCell_subset_skeletonLT (C := space) 1
      (show bagCell 1 from ()) ⟨a, ha, rfl⟩)

/-- The skeleton of cells of dimension `< 3` is the whole space. -/
theorem skeletonLT_three :
    letI := cw
    (RelCWComplex.skeletonLT space ((3 : ℕ) : ℕ∞) : Set (Fin 3 → ℝ)) = space := by
  let := cw
  refine subset_antisymm (RelCWComplex.skeletonLT space _).subset_complex fun p hp => ?_
  rcases hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · exact RelCWComplex.skeletonLT_mono (C := space) (by exact_mod_cast (by omega : 2 ≤ 3))
      (RelCWComplex.closedCell_subset_skeletonLT (C := space) 1 (show bagCell 1 from ())
        ⟨a, ha, rfl⟩)
  · exact RelCWComplex.closedCell_subset_skeletonLT (C := space) 2 (show bagCell 2 from ())
      ⟨a, ha, rfl⟩

end CWPinnedBag
