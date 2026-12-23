/-
The circle with one vertex at an arbitrary point.
-/
import Canon.EulerStructure.Combinatorial
import Canon.Lemmas.CWComplex.Circle

/-!
# The circle with one vertex at an arbitrary point

The circle `ℝ / ℤ` carries, for every real number `a`, the finite CW structure with one vertex at
the class of `a` and one edge, the image of the interval from `a` to `a + 1`.  For `a = 0` these
are the cells of `UnitAddCircle.cwComplex`.

## Main definitions

* `UnitAddCircle.pointCW a`: the CW structure, with `UnitAddCircle.finite_pointCW`.
* `UnitAddCircle.pointVertex`, `UnitAddCircle.pointEdge`: its two cells, with their open cells
  `UnitAddCircle.image_map_pointVertex_ball` and `UnitAddCircle.image_map_pointEdge_ball`.
* `UnitAddCircle.finsum_pointCell`, `UnitAddCircle.signedCellSum_pointCW`: a sum over its cells
  has two terms.
-/

open Set Metric

namespace UnitAddCircle

open Topology.CWComplex

/-- The homeomorphism `x ↦ a + (x 0 + 1) / 2` from `Fin 1 → ℝ` to `ℝ`; it takes the open unit
ball onto the interval from `a` to `a + 1`. -/
noncomputable def pointParam (a : ℝ) : (Fin 1 → ℝ) ≃ₜ ℝ :=
  edgeParam.trans (Homeomorph.addLeft a)

/-- The value of `pointParam`. -/
theorem pointParam_apply (a : ℝ) (x : Fin 1 → ℝ) : pointParam a x = a + (x 0 + 1) * 2⁻¹ := rfl

/-- The characteristic map of the edge of the circle with one vertex at the class of `a`:
`x ↦ a + (x 0 + 1) / 2` modulo `1`, a bijection from the open unit ball of `Fin 1 → ℝ` onto the
complement of the class of `a`. -/
noncomputable def pointEdgeMap (a : ℝ) : PartialEquiv (Fin 1 → ℝ) UnitAddCircle :=
  (pointParam a).toEquiv.toPartialEquiv.trans
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).toPartialEquiv

/-- The value of the characteristic map `pointEdgeMap`. -/
theorem pointEdgeMap_apply (a : ℝ) (x : Fin 1 → ℝ) :
    pointEdgeMap a x = ((a + (x 0 + 1) * 2⁻¹ : ℝ) : UnitAddCircle) := rfl

/-- The source of the characteristic map `pointEdgeMap` is the open unit ball. -/
theorem pointEdgeMap_source (a : ℝ) : (pointEdgeMap a).source = ball 0 1 := by
  ext x
  rw [mem_ball_iff, abs_lt]
  simp only [pointEdgeMap, PartialEquiv.trans_source, Equiv.toPartialEquiv_source, univ_inter,
    mem_preimage, AddCircle.openPartialHomeomorphCoe_source, mem_Ioo, Equiv.toPartialEquiv_apply,
    Homeomorph.coe_toEquiv, pointParam_apply]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- The target of the characteristic map `pointEdgeMap` is the complement of the class of `a`. -/
theorem pointEdgeMap_target (a : ℝ) :
    (pointEdgeMap a).target = {((a : ℝ) : UnitAddCircle)}ᶜ := by
  ext x
  simp [pointEdgeMap]

/-- The characteristic map `pointEdgeMap` is continuous. -/
theorem continuous_pointEdgeMap (a : ℝ) : Continuous (pointEdgeMap a) :=
  (AddCircle.continuous_mk' (1 : ℝ)).comp (pointParam a).continuous

/-- The inverse of the characteristic map `pointEdgeMap` is continuous on the open edge. -/
theorem continuousOn_pointEdgeMap_symm (a : ℝ) :
    ContinuousOn (pointEdgeMap a).symm (pointEdgeMap a).target := by
  have h : ContinuousOn (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm
      (pointEdgeMap a).target := by
    refine (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).continuousOn_symm.mono ?_
    rw [pointEdgeMap_target]
    simp
  exact (pointParam a).symm.continuous.comp_continuousOn h

/-- The characteristic maps of the cells of the circle with one vertex at the class of `a`: the
constant map to the class of `a`, and `pointEdgeMap a`. -/
noncomputable def pointCellMap (a : ℝ) :
    (n : ℕ) → Cell n → PartialEquiv (Fin n → ℝ) UnitAddCircle
  | 0, _ => PartialEquiv.single ![] (a : UnitAddCircle)
  | 1, _ => pointEdgeMap a
  | _ + 2, i => i.elim

/-- The closed edge of the circle with one vertex at the class of `a` is the whole circle. -/
theorem image_pointEdgeMap_closedBall (a : ℝ) : pointEdgeMap a '' closedBall 0 1 = univ := by
  rw [eq_univ_iff_forall]
  intro y
  have hy : y ∈ ((↑) : ℝ → UnitAddCircle) '' Icc a (a + 1) := by
    rw [AddCircle.coe_image_Icc_eq (1 : ℝ) a]
    exact mem_univ y
  obtain ⟨t, ht, rfl⟩ := hy
  refine ⟨fun _ => 2 * (t - a) - 1, ?_, ?_⟩
  · rw [mem_closedBall_iff, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · rw [pointEdgeMap_apply]
    congr 1
    ring

/-- The open edge of the circle with one vertex at the class of `a` is the complement of the
class of `a`. -/
theorem image_pointEdgeMap_ball_eq_compl (a : ℝ) :
    pointEdgeMap a '' ball 0 1 = {((a : ℝ) : UnitAddCircle)}ᶜ := by
  rw [← pointEdgeMap_source, PartialEquiv.image_source_eq_target, pointEdgeMap_target]

/-- The open edge of the circle with one vertex at the class of `a` is the image of the open
interval from `a` to `a + 1`. -/
theorem image_pointEdgeMap_ball (a : ℝ) :
    pointEdgeMap a '' ball 0 1 = ((↑) : ℝ → UnitAddCircle) '' Ioo a (a + 1) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ball_iff, abs_lt] at hx
    exact ⟨a + (x 0 + 1) * 2⁻¹, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun _ => 2 * (t - a) - 1, ?_, ?_⟩
    · rw [mem_ball_iff, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    · rw [pointEdgeMap_apply]
      congr 1
      ring

/-- The characteristic map `pointEdgeMap a` sends the two points of the unit sphere of
`Fin 1 → ℝ` to the class of `a`. -/
theorem pointEdgeMap_of_mem_sphere (a : ℝ) {x : Fin 1 → ℝ}
    (hx : x ∈ sphere (0 : Fin 1 → ℝ) 1) : pointEdgeMap a x = ((a : ℝ) : UnitAddCircle) := by
  have h1 : x ∈ closedBall (0 : Fin 1 → ℝ) 1 := sphere_subset_closedBall hx
  have h2 : x ∉ ball (0 : Fin 1 → ℝ) 1 := fun h => by
    rw [mem_sphere] at hx
    rw [mem_ball] at h
    exact absurd hx h.ne
  rw [mem_closedBall_iff] at h1
  rw [mem_ball_iff, not_lt] at h2
  have h3 : |x 0| = 1 := le_antisymm h1 h2
  rw [pointEdgeMap_apply]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 h3 with h | h
  · have e : a + (x 0 + 1) * 2⁻¹ = a + 1 := by
      rw [h]
      norm_num
    rw [e, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  · have e : a + (x 0 + 1) * 2⁻¹ = a := by
      rw [h]
      norm_num
    rw [e]

/-- The constant characteristic map of the vertex at the class of `a` has image inside the
singleton of that class. -/
theorem image_single_coe_subset (a : ℝ) (s : Set (Fin 0 → ℝ)) :
    PartialEquiv.single ![] ((a : ℝ) : UnitAddCircle) '' s ⊆ {((a : ℝ) : UnitAddCircle)} := by
  rintro _ ⟨x, -, rfl⟩
  rfl

/-- The CW structure on the circle `ℝ / ℤ` with one vertex, the class of `a`, and one edge, the
image of the interval from `a` to `a + 1`. -/
@[reducible] noncomputable def pointCW (a : ℝ) : Topology.CWComplex (univ : Set UnitAddCircle) :=
  Topology.CWComplex.mkFinite (univ : Set UnitAddCircle) Cell (pointCellMap a)
    (Filter.eventually_atTop.2 ⟨2, fun n hn => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [add_comm]
      exact (inferInstance : IsEmpty Empty)⟩)
    (fun n => match n with
      | 0 => (inferInstance : Finite Unit)
      | 1 => (inferInstance : Finite Unit)
      | _ + 2 => (inferInstance : Finite Empty))
    (fun n i => match n with
      | 0 => by simp [pointCellMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1 => pointEdgeMap_source a
      | _ + 2 => i.elim)
    (fun n i => match n with
      | 0 => continuousOn_const
      | 1 => (continuous_pointEdgeMap a).continuousOn
      | _ + 2 => i.elim)
    (fun n i => match n with
      | 0 => continuousOn_const
      | 1 => continuousOn_pointEdgeMap_symm a
      | _ + 2 => i.elim)
    (by
      rintro ⟨_ | _ | n, i⟩ _ ⟨_ | _ | m, j⟩ _ hne
      · exact absurd rfl hne
      · change Disjoint (PartialEquiv.single ![] ((a : ℝ) : UnitAddCircle) '' ball 0 1)
          (pointEdgeMap a '' ball 0 1)
        rw [image_pointEdgeMap_ball_eq_compl]
        exact disjoint_compl_right_iff_subset.2 (image_single_coe_subset a _)
      · exact j.elim
      · change Disjoint (pointEdgeMap a '' ball 0 1)
          (PartialEquiv.single ![] ((a : ℝ) : UnitAddCircle) '' ball 0 1)
        rw [image_pointEdgeMap_ball_eq_compl]
        exact disjoint_compl_left_iff_subset.2 (image_single_coe_subset a _)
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
        · change ((a : ℝ) : UnitAddCircle) = pointEdgeMap a x
          rw [pointEdgeMap_of_mem_sphere a hx]
      | _ + 2 => i.elim)
    (by
      rw [eq_univ_iff_forall]
      intro y
      refine mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨(), ?_⟩⟩
      change y ∈ pointEdgeMap a '' closedBall 0 1
      rw [image_pointEdgeMap_closedBall]
      exact mem_univ y)

/-- The CW structure `pointCW a` is finite. -/
theorem finite_pointCW (a : ℝ) :
    @Topology.RelCWComplex.Finite _ _ (univ : Set UnitAddCircle) ∅
      (@Topology.CWComplex.instRelCWComplex _ _ _ (pointCW a)) :=
  Topology.CWComplex.finite_mkFinite (univ : Set UnitAddCircle) Cell (pointCellMap a)
    _ _ _ _ _ _ _ _

/-- The vertex of `pointCW a`. -/
noncomputable def pointVertex (a : ℝ) : (pointCW a).cell 0 :=
  ()

/-- The edge of `pointCW a`. -/
noncomputable def pointEdge (a : ℝ) : (pointCW a).cell 1 :=
  ()

/-- Every cell of `pointCW a` is its vertex or its edge. -/
theorem pointCW_cell_cases (a : ℝ) (c : Σ n, (pointCW a).cell n) :
    c = ⟨0, pointVertex a⟩ ∨ c = ⟨1, pointEdge a⟩ := by
  rcases c with ⟨_ | _ | n, i⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (i : Empty).elim

/-- The open cell of the vertex of `pointCW a` is the class of `a`. -/
theorem image_map_pointVertex_ball (a : ℝ) :
    (pointCW a).map 0 (pointVertex a) '' ball 0 1 = {((a : ℝ) : UnitAddCircle)} := by
  refine Subset.antisymm (image_single_coe_subset a _) ?_
  rintro _ rfl
  exact ⟨![], by simp, rfl⟩

/-- The open cell of the edge of `pointCW a` is the image of the open interval from `a` to
`a + 1`. -/
theorem image_map_pointEdge_ball (a : ℝ) :
    (pointCW a).map 1 (pointEdge a) '' ball 0 1 = ((↑) : ℝ → UnitAddCircle) '' Ioo a (a + 1) :=
  image_pointEdgeMap_ball a

/-- A sum over the cells of `pointCW a` has two terms. -/
theorem finsum_pointCell (a : ℝ) {M : Type*} [AddCommMonoid M]
    (f : (Σ n, (pointCW a).cell n) → M) :
    ∑ᶠ c, f c = f ⟨0, pointVertex a⟩ + f ⟨1, pointEdge a⟩ := by
  classical
  have hd : (⟨0, pointVertex a⟩ : Σ n, (pointCW a).cell n) ≠ ⟨1, pointEdge a⟩ := fun h => by
    have := congrArg Sigma.fst h
    exact absurd this (by norm_num)
  rw [finsum_eq_sum_of_support_subset f (s := {⟨0, pointVertex a⟩, ⟨1, pointEdge a⟩}),
    Finset.sum_pair hd]
  intro c _
  rcases pointCW_cell_cases a c with rfl | rfl <;> simp

/-- An alternating sum over the cells of `pointCW a`: the vertex minus the edge. -/
theorem signedCellSum_pointCW (a : ℝ) {M : Type*} [AddCommGroup M]
    (f : (Σ n, (pointCW a).cell n) → M) :
    @signedCellSum _ _ (pointCW a) _ _ f = f ⟨0, pointVertex a⟩ - f ⟨1, pointEdge a⟩ := by
  refine (finsum_pointCell a fun c => ((-1) ^ c.1 : ℤ) • f c).trans ?_
  simp [sub_eq_add_neg]

end UnitAddCircle
