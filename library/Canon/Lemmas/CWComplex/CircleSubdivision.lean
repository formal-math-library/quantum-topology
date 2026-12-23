/-
The circle with two vertices and two edges.
-/
import Canon.Lemmas.CWComplex.Circle
import Canon.Lemmas.EulerStructure.CellPath

/-!
# The circle with two vertices and two edges

The circle `ℝ / ℤ` carries, besides the CW structure `UnitAddCircle.cwComplex` with one vertex
and one edge, the finite CW structure with the two vertices `0` and `1 / 2` and the two edges
from `0` to `1 / 2` and from `1 / 2` to `1`.  Its open cells are the images of the subsets
`{0}`, `{1 / 2}`, `(0, 1 / 2)` and `(1 / 2, 1)` of the interval `[0, 1)`, on which the projection
of the line is injective.

## Main definitions

* `UnitAddCircle.subdividedCWComplex`: the CW structure, with
  `UnitAddCircle.finite_subdividedCWComplex`.
* `UnitAddCircle.subdividedVertex`, `UnitAddCircle.subdividedEdge`: its cells.
* `UnitAddCircle.finsum_subdividedCell`: a sum over its cells has four terms.
* `UnitAddCircle.subdividedPoint`, `UnitAddCircle.subdividedPath`: a point in each of its open
  cells, and a path to it from the point `0` or `1 / 2` of the cell of the circle with one vertex
  and one edge that contains it.
-/

open Set Metric

namespace UnitAddCircle

/-- The homeomorphism `x ↦ (x 0 + c) / 4` from `Fin 1 → ℝ` to `ℝ`; it takes the closed unit
ball onto the interval `[(c - 1) / 4, (c + 1) / 4]`. -/
noncomputable def arcParam (c : ℝ) : (Fin 1 → ℝ) ≃ₜ ℝ :=
  (Homeomorph.funUnique (Fin 1) ℝ).trans
    ((Homeomorph.addRight c).trans (Homeomorph.mulRight₀ (4⁻¹ : ℝ) (by norm_num)))

/-- The value of `arcParam`. -/
theorem arcParam_apply (c : ℝ) (x : Fin 1 → ℝ) : arcParam c x = (x 0 + c) * 4⁻¹ := rfl

/-- The characteristic map of an arc of the circle: `x ↦ (x 0 + c) / 4` modulo `1`, restricted
to the open unit ball of `Fin 1 → ℝ`. For `c = 1` its image is the open arc from `0` to `1 / 2`,
for `c = 3` the open arc from `1 / 2` to `1`. -/
noncomputable def arcMap (c : ℝ) : PartialEquiv (Fin 1 → ℝ) UnitAddCircle :=
  ((arcParam c).toEquiv.toPartialEquiv.trans
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0).toPartialEquiv).restr (ball 0 1)

/-- The value of the characteristic map of an arc. -/
theorem arcMap_apply (c : ℝ) (x : Fin 1 → ℝ) :
    arcMap c x = (((x 0 + c) * 4⁻¹ : ℝ) : UnitAddCircle) := rfl

/-- The source of the characteristic map of an arc is the open unit ball. -/
theorem arcMap_source {c : ℝ} (h1 : 1 ≤ c) (h3 : c ≤ 3) : (arcMap c).source = ball 0 1 := by
  ext x
  simp only [arcMap, PartialEquiv.restr_source, PartialEquiv.trans_source,
    Equiv.toPartialEquiv_source, univ_inter, mem_inter_iff, mem_preimage,
    AddCircle.openPartialHomeomorphCoe_source, mem_Ioo, Equiv.toPartialEquiv_apply,
    Homeomorph.coe_toEquiv, arcParam_apply, mem_ball_iff, abs_lt]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · rintro ⟨h, h'⟩
    exact ⟨⟨by linarith, by linarith⟩, h, h'⟩

/-- The characteristic map of an arc is continuous. -/
theorem continuous_arcMap (c : ℝ) : Continuous (arcMap c) :=
  (AddCircle.continuous_mk' (1 : ℝ)).comp (arcParam c).continuous

/-- The inverse of the characteristic map of an arc is continuous on the open arc. -/
theorem continuousOn_arcMap_symm (c : ℝ) : ContinuousOn (arcMap c).symm (arcMap c).target := by
  have h : ContinuousOn (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0).symm
      (arcMap c).target := by
    refine (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0).continuousOn_symm.mono ?_
    intro y hy
    exact hy.1.1
  exact (arcParam c).symm.continuous.comp_continuousOn h

/-- The open arc: the image of the open unit ball under the characteristic map of an arc. -/
theorem image_arcMap_ball (c : ℝ) :
    arcMap c '' ball 0 1 = ((↑) : ℝ → UnitAddCircle) '' Ioo ((c - 1) * 4⁻¹) ((c + 1) * 4⁻¹) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ball_iff, abs_lt] at hx
    exact ⟨(x 0 + c) * 4⁻¹, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun _ => 4 * t - c, ?_, ?_⟩
    · rw [mem_ball_iff, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    · rw [arcMap_apply]
      congr 1
      ring

/-- The closed arc: the image of the closed unit ball under the characteristic map of an arc. -/
theorem image_arcMap_closedBall (c : ℝ) :
    arcMap c '' closedBall 0 1 =
      ((↑) : ℝ → UnitAddCircle) '' Icc ((c - 1) * 4⁻¹) ((c + 1) * 4⁻¹) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedBall_iff, abs_le] at hx
    exact ⟨(x 0 + c) * 4⁻¹, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun _ => 4 * t - c, ?_, ?_⟩
    · rw [mem_closedBall_iff, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    · rw [arcMap_apply]
      congr 1
      ring

/-- The characteristic map of an arc sends the two points of the unit sphere of `Fin 1 → ℝ` to
the end points of the arc. -/
theorem arcMap_of_mem_sphere (c : ℝ) {x : Fin 1 → ℝ} (hx : x ∈ sphere (0 : Fin 1 → ℝ) 1) :
    arcMap c x = (((c - 1) * 4⁻¹ : ℝ) : UnitAddCircle) ∨
      arcMap c x = (((c + 1) * 4⁻¹ : ℝ) : UnitAddCircle) := by
  have h1 : x ∈ closedBall (0 : Fin 1 → ℝ) 1 := sphere_subset_closedBall hx
  have h2 : x ∉ ball (0 : Fin 1 → ℝ) 1 := fun h => by
    rw [mem_sphere] at hx
    rw [mem_ball] at h
    exact absurd hx h.ne
  rw [mem_closedBall_iff] at h1
  rw [mem_ball_iff, not_lt] at h2
  have h3 : |x 0| = 1 := le_antisymm h1 h2
  rw [arcMap_apply]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 h3 with h | h
  · right
    rw [h, add_comm]
  · left
    rw [h]
    congr 1
    ring

/-- The index types of the cells of the circle with two vertices and two edges: two cells in
dimension `0`, two in dimension `1`, none above. -/
def SubdividedCell : ℕ → Type
  | 0 => Bool
  | 1 => Bool
  | _ + 2 => Empty

/-- The characteristic maps of the cells of the circle with two vertices and two edges: the
constant maps to the points `0` and `1 / 2`, and the characteristic maps of the arc from `0` to
`1 / 2` and of the arc from `1 / 2` to `1`. -/
noncomputable def subdividedCellMap :
    (n : ℕ) → SubdividedCell n → PartialEquiv (Fin n → ℝ) UnitAddCircle
  | 0, b => PartialEquiv.single ![] (((cond b 2⁻¹ 0 : ℝ)) : UnitAddCircle)
  | 1, b => arcMap (cond b 3 1)
  | _ + 2, i => i.elim

/-- The subset of the interval `[0, 1)` that the projection of the line maps bijectively onto
the open cell: a point for a vertex, an open interval for an edge. -/
def subdividedCellSet : (Σ n, SubdividedCell n) → Set ℝ
  | ⟨0, b⟩ => {cond b 2⁻¹ 0}
  | ⟨1, b⟩ => Ioo ((cond b 3 1 - 1) * 4⁻¹) ((cond b 3 1 + 1) * 4⁻¹)
  | ⟨_ + 2, i⟩ => i.elim

/-- The open cells of the circle with two vertices and two edges are the images of the sets
`subdividedCellSet`. -/
theorem image_subdividedCellMap_ball : ∀ c : Σ n, SubdividedCell n,
    subdividedCellMap c.1 c.2 '' ball 0 1 = ((↑) : ℝ → UnitAddCircle) '' subdividedCellSet c
  | ⟨0, b⟩ => by
    show PartialEquiv.single ![] (((cond b 2⁻¹ 0 : ℝ)) : UnitAddCircle) '' ball 0 1 =
      ((↑) : ℝ → UnitAddCircle) '' {cond b 2⁻¹ 0}
    rw [image_singleton]
    ext y
    constructor
    · rintro ⟨x, -, rfl⟩
      rfl
    · rintro rfl
      exact ⟨![], by simp, rfl⟩
  | ⟨1, b⟩ => image_arcMap_ball _
  | ⟨_ + 2, i⟩ => i.elim

/-- The sets `subdividedCellSet` lie in the interval `[0, 1)`. -/
theorem subdividedCellSet_subset : ∀ c : Σ n, SubdividedCell n, subdividedCellSet c ⊆ Ico 0 1
  | ⟨0, b⟩ => by
    rintro t rfl
    cases b <;> norm_num
  | ⟨1, b⟩ => by
    intro t ht
    cases b
    · exact ⟨by have := ht.1; norm_num at this; linarith, by have := ht.2; norm_num at this; linarith⟩
    · exact ⟨by have := ht.1; norm_num at this; linarith, by have := ht.2; norm_num at this; linarith⟩
  | ⟨_ + 2, i⟩ => i.elim

/-- The sets `subdividedCellSet` of two different cells are disjoint. -/
theorem disjoint_subdividedCellSet : ∀ {c c' : Σ n, SubdividedCell n}, c ≠ c' →
    Disjoint (subdividedCellSet c) (subdividedCellSet c') := by
  rintro ⟨_ | _ | n, i⟩ ⟨_ | _ | m, j⟩ h
  · cases i <;> cases j <;> first | exact absurd rfl h | simp [subdividedCellSet]
  · cases i <;> cases j <;> simp [subdividedCellSet] <;> norm_num
  · exact j.elim
  · cases i <;> cases j <;> simp [subdividedCellSet] <;> norm_num
  · cases i <;> cases j <;> first | exact absurd rfl h | skip
    all_goals
      rw [Set.disjoint_left]
      intro t ht ht'
      have h1 := ht.1
      have h2 := ht.2
      have h3 := ht'.1
      have h4 := ht'.2
      norm_num at h1 h2 h3 h4
      linarith
  · exact j.elim
  · exact i.elim
  · exact i.elim
  · exact i.elim

/-- The projection of the line onto the circle is injective on the interval `[0, 1)`. -/
theorem coe_injOn_Ico : Set.InjOn ((↑) : ℝ → UnitAddCircle) (Ico 0 1) := by
  intro t ht t' ht' h
  have e : Ico (0 : ℝ) 1 = Ico 0 (0 + 1) := by rw [zero_add]
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (e ▸ ht) (e ▸ ht')).1 h

/-- The open cells of two different cells of the circle with two vertices and two edges are
disjoint. -/
theorem disjoint_image_subdividedCellMap_ball {c c' : Σ n, SubdividedCell n} (h : c ≠ c') :
    Disjoint (subdividedCellMap c.1 c.2 '' ball 0 1) (subdividedCellMap c'.1 c'.2 '' ball 0 1) := by
  rw [image_subdividedCellMap_ball, image_subdividedCellMap_ball]
  refine Set.disjoint_image_image fun t ht t' ht' heq => ?_
  have := coe_injOn_Ico (subdividedCellSet_subset c ht) (subdividedCellSet_subset c' ht') heq
  subst this
  exact Set.disjoint_left.1 (disjoint_subdividedCellSet h) ht ht'

/-- The CW structure on the circle `ℝ / ℤ` with two vertices, the points `0` and `1 / 2`, and
two edges, the arcs from `0` to `1 / 2` and from `1 / 2` to `1`. -/
@[reducible] noncomputable def subdividedCWComplex :
    Topology.CWComplex (univ : Set UnitAddCircle) :=
  Topology.CWComplex.mkFinite (univ : Set UnitAddCircle) SubdividedCell subdividedCellMap
    (Filter.eventually_atTop.2 ⟨2, fun n hn => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [add_comm]
      exact (inferInstance : IsEmpty Empty)⟩)
    (fun n => match n with
      | 0 => (inferInstance : Finite Bool)
      | 1 => (inferInstance : Finite Bool)
      | _ + 2 => (inferInstance : Finite Empty))
    (fun n i => match n with
      | 0 => by simp [subdividedCellMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1 => arcMap_source (by cases i <;> norm_num) (by cases i <;> norm_num)
      | _ + 2 => i.elim)
    (fun n i => match n with
      | 0 => continuousOn_const
      | 1 => (continuous_arcMap _).continuousOn
      | _ + 2 => i.elim)
    (fun n i => match n with
      | 0 => continuousOn_const
      | 1 => continuousOn_arcMap_symm _
      | _ + 2 => i.elim)
    (fun c _ c' _ hne => disjoint_image_subdividedCellMap_ball hne)
    (fun n i => match n with
      | 0 => by simp [Matrix.zero_empty, sphere_eq_empty_of_subsingleton]
      | 1 => by
        intro x hx
        have key : ∀ b : Bool, ((((cond b 2⁻¹ 0 : ℝ)) : UnitAddCircle)) ∈
            ⋃ (m < 1) (j : SubdividedCell m), subdividedCellMap m j '' closedBall 0 1 := fun b =>
          mem_iUnion₂.2 ⟨0, one_pos, mem_iUnion.2 ⟨b, ![], by simp, rfl⟩⟩
        rcases arcMap_of_mem_sphere (cond i 3 1) hx with h | h
        · show arcMap (cond i 3 1) x ∈ _
          rw [h]
          cases i
          · convert key false using 2
            norm_num
          · convert key true using 2
            norm_num
        · show arcMap (cond i 3 1) x ∈ _
          rw [h]
          cases i
          · convert key true using 2
            norm_num
          · convert key false using 1
            have : (((3 : ℝ) + 1) * 4⁻¹ : ℝ) = 1 := by norm_num
            simp only [cond_true, cond_false, this]
            exact AddCircle.coe_period 1
      | _ + 2 => i.elim)
    (by
      rw [eq_univ_iff_forall]
      intro y
      have h := AddCircle.coe_image_Icc_eq (1 : ℝ) 0
      have hy : y ∈ ((↑) : ℝ → UnitAddCircle) '' Icc 0 (0 + 1) := by
        rw [h]
        exact mem_univ y
      obtain ⟨t, ht, rfl⟩ := hy
      rw [zero_add] at ht
      rcases le_total t 2⁻¹ with h2 | h2
      · refine mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨false, ?_⟩⟩
        change _ ∈ arcMap 1 '' closedBall 0 1
        rw [image_arcMap_closedBall]
        exact ⟨t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
      · refine mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨true, ?_⟩⟩
        change _ ∈ arcMap 3 '' closedBall 0 1
        rw [image_arcMap_closedBall]
        exact ⟨t, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩)

/-- The CW structure `subdividedCWComplex` of the circle is finite. -/
theorem finite_subdividedCWComplex :
    @Topology.RelCWComplex.Finite _ _ (univ : Set UnitAddCircle) ∅
      (@Topology.CWComplex.instRelCWComplex _ _ _ subdividedCWComplex) :=
  Topology.CWComplex.finite_mkFinite (univ : Set UnitAddCircle) SubdividedCell subdividedCellMap
    _ _ _ _ _ _ _ _

/-- A point of the open interval `(0, 1)` does not project to the point `0` of the circle. -/
theorem coe_ne_zero_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : (t : UnitAddCircle) ≠ 0 := by
  intro h
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  exact ht.1.ne' (coe_injOn_Ico ⟨ht.1.le, ht.2⟩ h0 h)

/-- A point of the interval `[0, 1)` whose projection lies in an open cell of the circle with
two vertices and two edges lies in the set `subdividedCellSet` of the cell. -/
theorem mem_subdividedCellSet_of_coe_mem {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    {c : Σ n, SubdividedCell n}
    (h : (t : UnitAddCircle) ∈ ((↑) : ℝ → UnitAddCircle) '' subdividedCellSet c) :
    t ∈ subdividedCellSet c := by
  obtain ⟨t', ht', h'⟩ := h
  rwa [← coe_injOn_Ico (subdividedCellSet_subset c ht') ht h']

section Cells

/-- The vertex of the circle with two vertices and two edges at the point `0` (for `false`) or
at the point `1 / 2` (for `true`). -/
def subdividedVertex (b : Bool) : subdividedCWComplex.cell 0 := b

/-- The edge of the circle with two vertices and two edges from `0` to `1 / 2` (for `false`) or
from `1 / 2` to `1` (for `true`). -/
def subdividedEdge (b : Bool) : subdividedCWComplex.cell 1 := b

/-- The open cells of the circle with two vertices and two edges are the images of the sets
`subdividedCellSet`. -/
theorem image_map_subdividedCWComplex_ball (n : ℕ) (i : subdividedCWComplex.cell n) :
    subdividedCWComplex.map n i '' ball 0 1 =
      ((↑) : ℝ → UnitAddCircle) '' subdividedCellSet ⟨n, i⟩ :=
  image_subdividedCellMap_ball ⟨n, i⟩

/-- The open cell of a vertex is a point: `0` or `1 / 2`. -/
theorem image_map_subdividedVertex_ball (b : Bool) :
    subdividedCWComplex.map 0 (subdividedVertex b) '' ball 0 1 =
      {(((cond b 2⁻¹ 0 : ℝ)) : UnitAddCircle)} := by
  rw [image_map_subdividedCWComplex_ball]
  exact image_singleton

/-- The open cell of an edge is an open arc: from `0` to `1 / 2`, or from `1 / 2` to `1`. -/
theorem image_map_subdividedEdge_ball (b : Bool) :
    subdividedCWComplex.map 1 (subdividedEdge b) '' ball 0 1 =
      ((↑) : ℝ → UnitAddCircle) '' Ioo (cond b 2⁻¹ 0) (cond b 1 2⁻¹) := by
  rw [image_map_subdividedCWComplex_ball]
  cases b
  · show ((↑) : ℝ → UnitAddCircle) '' Ioo ((1 - 1) * 4⁻¹) ((1 + 1) * 4⁻¹) = _
    norm_num
  · show ((↑) : ℝ → UnitAddCircle) '' Ioo ((3 - 1) * 4⁻¹) ((3 + 1) * 4⁻¹) = _
    norm_num

/-- A sum over the cells of the circle with two vertices and two edges has four terms. -/
theorem finsum_subdividedCell {M : Type*} [AddCommMonoid M]
    (f : (Σ n, subdividedCWComplex.cell n) → M) :
    ∑ᶠ c, f c = f ⟨0, subdividedVertex false⟩ + f ⟨0, subdividedVertex true⟩ +
      f ⟨1, subdividedEdge false⟩ + f ⟨1, subdividedEdge true⟩ := by
  classical
  have h01 : (⟨0, subdividedVertex false⟩ : Σ n, subdividedCWComplex.cell n) ≠
      ⟨0, subdividedVertex true⟩ := fun h => by
    have := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    exact Bool.false_ne_true this
  have h23 : (⟨1, subdividedEdge false⟩ : Σ n, subdividedCWComplex.cell n) ≠
      ⟨1, subdividedEdge true⟩ := fun h => by
    have := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    exact Bool.false_ne_true this
  have hd : ∀ (b b' : Bool), (⟨0, subdividedVertex b⟩ : Σ n, subdividedCWComplex.cell n) ≠
      ⟨1, subdividedEdge b'⟩ := fun b b' h => by
    have := congrArg Sigma.fst h
    exact absurd this (by norm_num)
  rw [finsum_eq_sum_of_support_subset f (s := {⟨0, subdividedVertex false⟩,
    ⟨0, subdividedVertex true⟩, ⟨1, subdividedEdge false⟩, ⟨1, subdividedEdge true⟩})]
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_pair h23, add_assoc, add_assoc]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hd _ _, hd _ _⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h01, hd _ _, hd _ _⟩
  · rintro ⟨_ | _ | n, i⟩ -
    · cases i <;> simp [subdividedVertex]
    · cases i <;> simp [subdividedEdge]
    · exact (i : Empty).elim

end Cells

section Paths

/-- A point in each open cell of the circle with two vertices and two edges: the vertices `0`
and `1 / 2`, and the midpoints `1 / 4` and `3 / 4` of the edges. -/
noncomputable def subdividedPoint : (Σ n, SubdividedCell n) → UnitAddCircle
  | ⟨0, b⟩ => ((cond b 2⁻¹ 0 : ℝ) : UnitAddCircle)
  | ⟨1, b⟩ => ((cond b (3 * 4⁻¹) 4⁻¹ : ℝ) : UnitAddCircle)
  | ⟨_ + 2, i⟩ => i.elim

/-- The point `subdividedPoint` of a cell lies in its open cell. -/
theorem subdividedPoint_mem : ∀ c : Σ n, SubdividedCell n,
    subdividedPoint c ∈ subdividedCellMap c.1 c.2 '' ball 0 1
  | ⟨0, b⟩ => by
    rw [image_subdividedCellMap_ball]
    exact ⟨_, rfl, rfl⟩
  | ⟨1, b⟩ => by
    rw [image_subdividedCellMap_ball]
    refine ⟨cond b (3 * 4⁻¹) 4⁻¹, ?_, rfl⟩
    cases b
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num⟩
  | ⟨_ + 2, i⟩ => i.elim

/-- For each cell of the circle with two vertices and two edges, a path to its point
`subdividedPoint` from the point of the cell that contains it of the circle with one vertex and
one edge (the point `0` of the vertex, the point `1 / 2` of the edge), inside that cell: the
constant paths for the two vertices, and the projections of the segments from `1 / 2` to `1 / 4`
and from `1 / 2` to `3 / 4` for the two edges. -/
noncomputable def subdividedPath :
    (Σ n, SubdividedCell n) → C(stdSimplex ℝ (Fin 2), UnitAddCircle)
  | ⟨0, b⟩ => ContinuousMap.const _ ((cond b 2⁻¹ 0 : ℝ) : UnitAddCircle)
  | ⟨1, b⟩ => coeMap.comp (segment 2⁻¹ (cond b (3 * 4⁻¹) 4⁻¹))
  | ⟨_ + 2, i⟩ => i.elim

/-- The path `subdividedPath` of a cell ends at its point `subdividedPoint`. -/
theorem subdividedPath_vertex_one : ∀ c : Σ n, SubdividedCell n,
    subdividedPath c (stdSimplex.vertex 1) = subdividedPoint c
  | ⟨0, b⟩ => rfl
  | ⟨1, b⟩ => by
    show coeMap (segment 2⁻¹ (cond b (3 * 4⁻¹) 4⁻¹) (stdSimplex.vertex 1)) = _
    rw [segment_vertex_one]
    rfl
  | ⟨_ + 2, i⟩ => i.elim

/-- The path `subdividedPath` of a vertex starts at the vertex. -/
theorem subdividedPath_zero_vertex_zero (b : Bool) :
    subdividedPath ⟨0, b⟩ (stdSimplex.vertex 0) = ((cond b 2⁻¹ 0 : ℝ) : UnitAddCircle) := rfl

/-- The path `subdividedPath` of an edge starts at the point `1 / 2`. -/
theorem subdividedPath_one_vertex_zero (b : Bool) :
    subdividedPath ⟨1, b⟩ (stdSimplex.vertex 0) = ((2⁻¹ : ℝ) : UnitAddCircle) := by
  show coeMap (segment 2⁻¹ (cond b (3 * 4⁻¹) 4⁻¹) (stdSimplex.vertex 0)) = _
  rw [segment_vertex_zero]
  rfl

/-- The path `subdividedPath` of an edge avoids the point `0`. -/
theorem subdividedPath_one_ne_zero (b : Bool) (s : stdSimplex ℝ (Fin 2)) :
    subdividedPath ⟨1, b⟩ s ≠ 0 := by
  show ((2⁻¹ + (stdSimplexHomeomorphUnitInterval s : ℝ) * (cond b (3 * 4⁻¹) 4⁻¹ - 2⁻¹) : ℝ) :
    UnitAddCircle) ≠ 0
  have h0 := unitInterval.nonneg (stdSimplexHomeomorphUnitInterval s)
  have h1 := unitInterval.le_one (stdSimplexHomeomorphUnitInterval s)
  refine coe_ne_zero_of_mem_Ioo ?_
  cases b
  · exact ⟨by simp only [cond_false]; nlinarith, by simp only [cond_false]; nlinarith⟩
  · exact ⟨by simp only [cond_true]; nlinarith, by simp only [cond_true]; nlinarith⟩

end Paths

end UnitAddCircle
