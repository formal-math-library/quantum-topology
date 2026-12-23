/-
The circle as a CW complex with one vertex and one edge.
-/
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-!
# The circle as a CW complex

The circle `ℝ / ℤ` (Mathlib's `UnitAddCircle`) carries a CW structure, in the sense of Mathlib's
`Topology.CWComplex`, with one cell of dimension `0`, the point `0`, and one cell of dimension
`1`, whose characteristic map sends `x` in `[-1, 1]` to the class of `(x + 1) / 2`.

The structure is a definition and not an instance: declare
`attribute [local instance] UnitAddCircle.cwComplex` where it is used.

## Main definitions

* `UnitAddCircle.edgeMap`: the characteristic map of the edge.
* `UnitAddCircle.cwComplex`: the CW structure; `UnitAddCircle.finite_cwComplex`: it is finite.
* `UnitAddCircle.vertex`, `UnitAddCircle.edge`: the two cells.
* `UnitAddCircle.skeletonLT_one`, `UnitAddCircle.skeletonLT_of_two_le`: the skeleta.
-/

open Metric Set

namespace UnitAddCircle

/-- The homeomorphism `x ↦ (x 0 + 1) / 2` from `Fin 1 → ℝ` to `ℝ`; it takes the closed unit
ball onto the interval `[0, 1]`. -/
noncomputable def edgeParam : (Fin 1 → ℝ) ≃ₜ ℝ :=
  (Homeomorph.funUnique (Fin 1) ℝ).trans
    ((Homeomorph.addRight (1 : ℝ)).trans (Homeomorph.mulRight₀ (2⁻¹ : ℝ) (by norm_num)))

/-- The value of `edgeParam`. -/
theorem edgeParam_apply (x : Fin 1 → ℝ) : edgeParam x = (x 0 + 1) * 2⁻¹ := rfl

/-- The characteristic map of the edge of the circle: `x ↦ (x 0 + 1) / 2` modulo `1`, a
bijection from the open unit ball of `Fin 1 → ℝ` onto the complement of the point `0`. -/
noncomputable def edgeMap : PartialEquiv (Fin 1 → ℝ) UnitAddCircle :=
  edgeParam.toEquiv.toPartialEquiv.trans
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0).toPartialEquiv

/-- The value of the characteristic map of the edge. -/
theorem edgeMap_apply (x : Fin 1 → ℝ) :
    edgeMap x = (((x 0 + 1) * 2⁻¹ : ℝ) : UnitAddCircle) := rfl

/-- The open unit ball of `Fin 1 → ℝ` consists of the `x` with `|x 0| < 1`. -/
theorem mem_ball_iff (x : Fin 1 → ℝ) : x ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball, dist_pi_lt_iff one_pos]
  simp [Fin.forall_fin_one]

/-- The closed unit ball of `Fin 1 → ℝ` consists of the `x` with `|x 0| ≤ 1`. -/
theorem mem_closedBall_iff (x : Fin 1 → ℝ) : x ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [mem_closedBall, dist_pi_le_iff zero_le_one]
  simp [Fin.forall_fin_one]

/-- The source of the characteristic map of the edge is the open unit ball. -/
theorem edgeMap_source : edgeMap.source = ball 0 1 := by
  ext x
  rw [mem_ball_iff, abs_lt]
  simp only [edgeMap, PartialEquiv.trans_source, Equiv.toPartialEquiv_source, univ_inter,
    mem_preimage, AddCircle.openPartialHomeomorphCoe_source, mem_Ioo, Equiv.toPartialEquiv_apply,
    Homeomorph.coe_toEquiv, edgeParam_apply]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- The target of the characteristic map of the edge is the complement of the point `0`. -/
theorem edgeMap_target : edgeMap.target = {(0 : UnitAddCircle)}ᶜ := by
  ext x
  simp [edgeMap]

/-- The characteristic map of the edge is continuous. -/
theorem continuous_edgeMap : Continuous edgeMap :=
  (AddCircle.continuous_mk' (1 : ℝ)).comp edgeParam.continuous

/-- The inverse of the characteristic map of the edge is continuous on the open edge. -/
theorem continuousOn_edgeMap_symm : ContinuousOn edgeMap.symm edgeMap.target := by
  have h : ContinuousOn (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0).symm
      edgeMap.target := by
    refine (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0).continuousOn_symm.mono ?_
    rw [edgeMap_target]
    simp
  exact edgeParam.symm.continuous.comp_continuousOn h

/-- The index types of the cells of the circle: one cell in dimension `0`, one in dimension
`1`, none above. -/
def Cell : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => Empty

/-- The characteristic maps of the cells of the circle: the constant map to the point `0`, and
`edgeMap`. -/
noncomputable def cellMap : (n : ℕ) → Cell n → PartialEquiv (Fin n → ℝ) UnitAddCircle
  | 0, _ => PartialEquiv.single ![] 0
  | 1, _ => edgeMap
  | _ + 2, i => i.elim

/-- The closed edge is the whole circle. -/
theorem image_edgeMap_closedBall : edgeMap '' closedBall 0 1 = univ := by
  rw [eq_univ_iff_forall]
  intro y
  have h := AddCircle.coe_image_Icc_eq (1 : ℝ) 0
  have hy : y ∈ ((↑) : ℝ → UnitAddCircle) '' Icc 0 (0 + 1) := by
    rw [h]
    exact mem_univ y
  obtain ⟨t, ht, rfl⟩ := hy
  rw [zero_add] at ht
  refine ⟨fun _ => 2 * t - 1, ?_, ?_⟩
  · rw [mem_closedBall_iff, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · rw [edgeMap_apply]
    congr 1
    ring

/-- The open edge is the complement of the point `0`. -/
theorem image_edgeMap_ball : edgeMap '' ball 0 1 = {(0 : UnitAddCircle)}ᶜ := by
  rw [← edgeMap_source, PartialEquiv.image_source_eq_target, edgeMap_target]

/-- The characteristic map of the edge sends the two points of the unit sphere of `Fin 1 → ℝ`
to the point `0`. -/
theorem edgeMap_of_mem_sphere {x : Fin 1 → ℝ} (hx : x ∈ sphere (0 : Fin 1 → ℝ) 1) :
    edgeMap x = 0 := by
  have h1 : x ∈ closedBall (0 : Fin 1 → ℝ) 1 := sphere_subset_closedBall hx
  have h2 : x ∉ ball (0 : Fin 1 → ℝ) 1 := fun h => by
    rw [mem_sphere] at hx
    rw [mem_ball] at h
    exact absurd hx h.ne
  rw [mem_closedBall_iff] at h1
  rw [mem_ball_iff, not_lt] at h2
  have h3 : |x 0| = 1 := le_antisymm h1 h2
  rw [edgeMap_apply]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 h3 with h | h
  · rw [h]
    norm_num
  · rw [h]
    norm_num

/-- The constant characteristic map of the vertex has image inside `{0}`. -/
theorem image_single_subset (s : Set (Fin 0 → ℝ)) :
    PartialEquiv.single ![] (0 : UnitAddCircle) '' s ⊆ {0} := by
  rintro _ ⟨x, -, rfl⟩
  rfl

/-- The CW structure on the circle `ℝ / ℤ` with one vertex, the point `0`, and one edge, with
characteristic map `x ↦ (x + 1) / 2` modulo `1` on `[-1, 1]`. -/
@[reducible] noncomputable def cwComplex : Topology.CWComplex (univ : Set UnitAddCircle) :=
  Topology.CWComplex.mkFinite (univ : Set UnitAddCircle) Cell cellMap
    (Filter.eventually_atTop.2 ⟨2, fun n hn => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [add_comm]
      exact (inferInstance : IsEmpty Empty)⟩)
    (fun n => match n with
      | 0 => (inferInstance : Finite Unit)
      | 1 => (inferInstance : Finite Unit)
      | _ + 2 => (inferInstance : Finite Empty))
    (fun n i => match n with
      | 0 => by simp [cellMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1 => edgeMap_source
      | _ + 2 => i.elim)
    (fun n i => match n with
      | 0 => continuousOn_const
      | 1 => continuous_edgeMap.continuousOn
      | _ + 2 => i.elim)
    (fun n i => match n with
      | 0 => continuousOn_const
      | 1 => continuousOn_edgeMap_symm
      | _ + 2 => i.elim)
    (by
      rintro ⟨_ | _ | n, i⟩ _ ⟨_ | _ | m, j⟩ _ hne
      · exact absurd rfl hne
      · change Disjoint (PartialEquiv.single ![] (0 : UnitAddCircle) '' ball 0 1)
          (edgeMap '' ball 0 1)
        rw [image_edgeMap_ball]
        exact disjoint_compl_right_iff_subset.2 (image_single_subset _)
      · exact j.elim
      · change Disjoint (edgeMap '' ball 0 1)
          (PartialEquiv.single ![] (0 : UnitAddCircle) '' ball 0 1)
        rw [image_edgeMap_ball]
        exact disjoint_compl_left_iff_subset.2 (image_single_subset _)
      · exact absurd rfl hne
      · exact j.elim
      · exact i.elim
      · exact i.elim
      · exact i.elim)
    (fun n i => match n with
      | 0 => by simp [Matrix.zero_empty, sphere_eq_empty_of_subsingleton]
      | 1 => by
        intro x hx
        refine mem_iUnion₂.2 ⟨0, one_pos, mem_iUnion.2 ⟨(), ?_⟩⟩
        refine ⟨![], ?_, ?_⟩
        · simp
        · change (0 : UnitAddCircle) = edgeMap x
          rw [edgeMap_of_mem_sphere hx]
      | _ + 2 => i.elim)
    (by
      rw [eq_univ_iff_forall]
      intro y
      refine mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨(), ?_⟩⟩
      change y ∈ edgeMap '' closedBall 0 1
      rw [image_edgeMap_closedBall]
      exact mem_univ y)

/-- The CW structure `cwComplex` of the circle is finite. -/
theorem finite_cwComplex :
    @Topology.RelCWComplex.Finite _ _ (univ : Set UnitAddCircle) ∅
      (@Topology.CWComplex.instRelCWComplex _ _ _ cwComplex) :=
  Topology.CWComplex.finite_mkFinite (univ : Set UnitAddCircle) Cell cellMap _ _ _ _ _ _ _ _

section Skeleton

attribute [local instance] cwComplex

open Topology.RelCWComplex

/-- The vertex of the circle, its only cell of dimension `0`. -/
def vertex : cell (univ : Set UnitAddCircle) 0 := ()

/-- The edge of the circle, its only cell of dimension `1`. -/
def edge : cell (univ : Set UnitAddCircle) 1 := ()

/-- Every cell of dimension `0` of the circle is the vertex. -/
theorem eq_vertex (i : cell (univ : Set UnitAddCircle) 0) : i = vertex := rfl

/-- Every cell of dimension `1` of the circle is the edge. -/
theorem eq_edge (i : cell (univ : Set UnitAddCircle) 1) : i = edge := rfl

/-- The circle has no cells of dimension at least `2`. -/
theorem isEmpty_cell_add_two (n : ℕ) : IsEmpty (cell (univ : Set UnitAddCircle) (n + 2)) :=
  (inferInstance : IsEmpty Empty)

/-- The characteristic map of the vertex is constant with value `0`. -/
theorem map_vertex (i : cell (univ : Set UnitAddCircle) 0) (x : Fin 0 → ℝ) :
    map (C := (univ : Set UnitAddCircle)) 0 i x = 0 := rfl

/-- The characteristic map of the edge is `x ↦ (x 0 + 1) / 2` modulo `1`. -/
theorem map_edge (i : cell (univ : Set UnitAddCircle) 1) (x : Fin 1 → ℝ) :
    map (C := (univ : Set UnitAddCircle)) 1 i x = (((x 0 + 1) * 2⁻¹ : ℝ) : UnitAddCircle) := rfl

/-- The cells of dimension less than `1` of the circle make up the point `0`. -/
theorem skeletonLT_one : (skeletonLT (univ : Set UnitAddCircle) 1 : Set UnitAddCircle) = {0} := by
  ext x
  rw [SetLike.mem_coe, Topology.CWComplex.mem_skeletonLT_iff]
  constructor
  · rintro ⟨m, hm, j, hx⟩
    have hm0 : m = 0 := by
      have : (m : ℕ∞) < ((1 : ℕ) : ℕ∞) := hm
      rw [Nat.cast_lt] at this
      omega
    subst hm0
    rw [openCell_zero_eq_singleton] at hx
    exact hx
  · intro hx
    refine ⟨0, by norm_num, vertex, ?_⟩
    rw [openCell_zero_eq_singleton]
    exact hx

/-- The cells of dimension less than `n` of the circle make up the whole circle, for
`n ≥ 2`. -/
theorem skeletonLT_of_two_le {n : ℕ∞} (hn : 2 ≤ n) :
    (skeletonLT (univ : Set UnitAddCircle) n : Set UnitAddCircle) = univ := by
  rw [eq_univ_iff_forall]
  intro x
  have h1 : x ∈ closedCell (C := (univ : Set UnitAddCircle)) 1 edge := by
    change x ∈ edgeMap '' closedBall 0 1
    rw [image_edgeMap_closedBall]
    exact mem_univ x
  have h2 := closedCell_subset_skeletonLT (C := (univ : Set UnitAddCircle)) 1 edge h1
  exact skeletonLT_mono (C := (univ : Set UnitAddCircle)) (by exact_mod_cast hn) h2

end Skeleton

end UnitAddCircle
