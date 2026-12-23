/-
The circle with two vertices at arbitrary points.
-/
import Canon.EulerStructure.Combinatorial
import Canon.Lemmas.CWComplex.CircleSubdivision

/-!
# The circle with two vertices at arbitrary points

The circle `ℝ / ℤ` carries, for real numbers `a < b < a + 1`, the finite CW structure with the
two vertices at the classes of `a` and `b` and the two edges that are the images of the
intervals from `a` to `b` and from `b` to `a + 1`.  It subdivides the circle with one vertex at
the class of `a`, and the circle with one vertex at the class of `b`.

## Main definitions

* `UnitAddCircle.arcCW a b hab hb`: the CW structure, with `UnitAddCircle.finite_arcCW`.
* `UnitAddCircle.arcVertex`, `UnitAddCircle.arcEdge`: its four cells, with their open cells
  `UnitAddCircle.image_map_arcVertex_ball` and `UnitAddCircle.image_map_arcEdge_ball`.
* `UnitAddCircle.finsum_arcCell`, `UnitAddCircle.signedCellSum_arcCW`: a sum over its cells has
  four terms.
-/

open Set Metric

namespace UnitAddCircle

open Topology.CWComplex

/-- The homeomorphism `x ↦ x 0 * ((hi - lo) / 2) + (lo + hi) / 2` from `Fin 1 → ℝ` to `ℝ`; for
`lo < hi` it takes the closed unit ball onto the interval `[lo, hi]`. -/
noncomputable def arcCWParam (lo hi : ℝ) (h : lo < hi) : (Fin 1 → ℝ) ≃ₜ ℝ :=
  (Homeomorph.funUnique (Fin 1) ℝ).trans
    ((Homeomorph.mulRight₀ ((hi - lo) / 2) (half_pos (sub_pos.2 h)).ne').trans
      (Homeomorph.addRight ((lo + hi) / 2)))

/-- The value of `arcCWParam`. -/
theorem arcCWParam_apply (lo hi : ℝ) (h : lo < hi) (x : Fin 1 → ℝ) :
    arcCWParam lo hi h x = x 0 * ((hi - lo) / 2) + (lo + hi) / 2 := rfl

/-- The characteristic map of the arc of the circle from the class of `lo` to the class of `hi`,
for `a ≤ lo < hi ≤ a + 1`: `x ↦ x 0 * ((hi - lo) / 2) + (lo + hi) / 2` modulo `1`, restricted to
the open unit ball of `Fin 1 → ℝ`. -/
noncomputable def arcCWMap (a lo hi : ℝ) (h : lo < hi) :
    PartialEquiv (Fin 1 → ℝ) UnitAddCircle :=
  ((arcCWParam lo hi h).toEquiv.toPartialEquiv.trans
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).toPartialEquiv).restr (ball 0 1)

/-- The value of the characteristic map of an arc. -/
theorem arcCWMap_apply (a lo hi : ℝ) (h : lo < hi) (x : Fin 1 → ℝ) :
    arcCWMap a lo hi h x = ((x 0 * ((hi - lo) / 2) + (lo + hi) / 2 : ℝ) : UnitAddCircle) := rfl

/-- The source of the characteristic map of an arc is the open unit ball. -/
theorem arcCWMap_source {a lo hi : ℝ} (h : lo < hi) (h1 : a ≤ lo) (h2 : hi ≤ a + 1) :
    (arcCWMap a lo hi h).source = ball 0 1 := by
  ext x
  simp only [arcCWMap, PartialEquiv.restr_source, PartialEquiv.trans_source,
    Equiv.toPartialEquiv_source, univ_inter, mem_inter_iff, mem_preimage,
    AddCircle.openPartialHomeomorphCoe_source, mem_Ioo, Equiv.toPartialEquiv_apply,
    Homeomorph.coe_toEquiv, arcCWParam_apply, mem_ball_iff, abs_lt]
  constructor
  · rintro ⟨-, h3⟩
    exact h3
  · rintro ⟨h3, h4⟩
    exact ⟨⟨by nlinarith, by nlinarith⟩, h3, h4⟩

/-- The characteristic map of an arc is continuous. -/
theorem continuous_arcCWMap (a lo hi : ℝ) (h : lo < hi) : Continuous (arcCWMap a lo hi h) :=
  (AddCircle.continuous_mk' (1 : ℝ)).comp (arcCWParam lo hi h).continuous

/-- The inverse of the characteristic map of an arc is continuous on the open arc. -/
theorem continuousOn_arcCWMap_symm (a lo hi : ℝ) (h : lo < hi) :
    ContinuousOn (arcCWMap a lo hi h).symm (arcCWMap a lo hi h).target := by
  have h' : ContinuousOn (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm
      (arcCWMap a lo hi h).target := by
    refine (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).continuousOn_symm.mono ?_
    intro y hy
    exact hy.1.1
  exact (arcCWParam lo hi h).symm.continuous.comp_continuousOn h'

/-- The open arc: the image of the open unit ball under the characteristic map of an arc. -/
theorem image_arcCWMap_ball (a lo hi : ℝ) (h : lo < hi) :
    arcCWMap a lo hi h '' ball 0 1 = ((↑) : ℝ → UnitAddCircle) '' Ioo lo hi := by
  have hpos : 0 < hi - lo := sub_pos.2 h
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ball_iff, abs_lt] at hx
    exact ⟨x 0 * ((hi - lo) / 2) + (lo + hi) / 2, ⟨by nlinarith, by nlinarith⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun _ => (2 * t - lo - hi) / (hi - lo), ?_, ?_⟩
    · rw [mem_ball_iff, abs_lt]
      constructor
      · rw [lt_div_iff₀ hpos]
        linarith [ht.1]
      · rw [div_lt_iff₀ hpos]
        linarith [ht.2]
    · rw [arcCWMap_apply]
      congr 1
      field_simp
      ring

/-- The closed arc: the image of the closed unit ball under the characteristic map of an
arc. -/
theorem image_arcCWMap_closedBall (a lo hi : ℝ) (h : lo < hi) :
    arcCWMap a lo hi h '' closedBall 0 1 = ((↑) : ℝ → UnitAddCircle) '' Icc lo hi := by
  have hpos : 0 < hi - lo := sub_pos.2 h
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedBall_iff, abs_le] at hx
    exact ⟨x 0 * ((hi - lo) / 2) + (lo + hi) / 2, ⟨by nlinarith, by nlinarith⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun _ => (2 * t - lo - hi) / (hi - lo), ?_, ?_⟩
    · rw [mem_closedBall_iff, abs_le]
      constructor
      · rw [le_div_iff₀ hpos]
        linarith [ht.1]
      · rw [div_le_iff₀ hpos]
        linarith [ht.2]
    · rw [arcCWMap_apply]
      congr 1
      field_simp
      ring

/-- The characteristic map of an arc sends the two points of the unit sphere of `Fin 1 → ℝ` to
the end points of the arc. -/
theorem arcCWMap_of_mem_sphere (a lo hi : ℝ) (h : lo < hi) {x : Fin 1 → ℝ}
    (hx : x ∈ sphere (0 : Fin 1 → ℝ) 1) :
    arcCWMap a lo hi h x = ((lo : ℝ) : UnitAddCircle) ∨
      arcCWMap a lo hi h x = ((hi : ℝ) : UnitAddCircle) := by
  have h1 : x ∈ closedBall (0 : Fin 1 → ℝ) 1 := sphere_subset_closedBall hx
  have h2 : x ∉ ball (0 : Fin 1 → ℝ) 1 := fun h' => by
    rw [mem_sphere] at hx
    rw [mem_ball] at h'
    exact absurd hx h'.ne
  rw [mem_closedBall_iff] at h1
  rw [mem_ball_iff, not_lt] at h2
  have h3 : |x 0| = 1 := le_antisymm h1 h2
  rw [arcCWMap_apply]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 h3 with h4 | h4
  · right
    rw [h4]
    congr 1
    ring
  · left
    rw [h4]
    congr 1
    ring

/-- The characteristic maps of the cells of the circle with the two vertices at the classes of
`a` and `b`: the constant maps to these two points, and the characteristic maps of the arc from
`a` to `b` and of the arc from `b` to `a + 1`. -/
noncomputable def arcCWCellMap (a b : ℝ) (hab : a < b) (hb : b < a + 1) :
    (n : ℕ) → SubdividedCell n → PartialEquiv (Fin n → ℝ) UnitAddCircle
  | 0, i => PartialEquiv.single ![] ((cond i b a : ℝ) : UnitAddCircle)
  | 1, i => arcCWMap a (cond i b a) (cond i (a + 1) b) (by cases i <;> assumption)
  | _ + 2, i => i.elim

/-- The subset of the interval `[a, a + 1)` that the projection of the line maps bijectively
onto an open cell of the circle with the two vertices at the classes of `a` and `b`: a point for
a vertex, an open interval for an edge. -/
def arcCWCellSet (a b : ℝ) : (Σ n, SubdividedCell n) → Set ℝ
  | ⟨0, i⟩ => {cond i b a}
  | ⟨1, i⟩ => Ioo (cond i b a) (cond i (a + 1) b)
  | ⟨_ + 2, i⟩ => i.elim

/-- The open cells of the circle with the two vertices at the classes of `a` and `b` are the
images of the sets `arcCWCellSet`. -/
theorem image_arcCWCellMap_ball (a b : ℝ) (hab : a < b) (hb : b < a + 1) :
    ∀ c : Σ n, SubdividedCell n, arcCWCellMap a b hab hb c.1 c.2 '' ball 0 1 =
      ((↑) : ℝ → UnitAddCircle) '' arcCWCellSet a b c
  | ⟨0, i⟩ => by
    show PartialEquiv.single ![] ((cond i b a : ℝ) : UnitAddCircle) '' ball 0 1 =
      ((↑) : ℝ → UnitAddCircle) '' {cond i b a}
    rw [image_singleton]
    ext y
    constructor
    · rintro ⟨x, -, rfl⟩
      rfl
    · rintro rfl
      exact ⟨![], by simp, rfl⟩
  | ⟨1, _⟩ => image_arcCWMap_ball _ _ _ _
  | ⟨_ + 2, i⟩ => i.elim

/-- The sets `arcCWCellSet` lie in the interval `[a, a + 1)`. -/
theorem arcCWCellSet_subset (a b : ℝ) (hab : a < b) (hb : b < a + 1) :
    ∀ c : Σ n, SubdividedCell n, arcCWCellSet a b c ⊆ Ico a (a + 1)
  | ⟨0, i⟩ => by
    rintro t rfl
    cases i
    · exact ⟨le_rfl, lt_add_one a⟩
    · exact ⟨hab.le, hb⟩
  | ⟨1, i⟩ => by
    intro t ht
    cases i
    · exact ⟨ht.1.le, ht.2.trans hb⟩
    · exact ⟨hab.le.trans ht.1.le, ht.2⟩
  | ⟨_ + 2, i⟩ => i.elim

/-- The sets `arcCWCellSet` of two different cells are disjoint. -/
theorem disjoint_arcCWCellSet (a b : ℝ) (hab : a < b) :
    ∀ {c c' : Σ n, SubdividedCell n}, c ≠ c' →
      Disjoint (arcCWCellSet a b c) (arcCWCellSet a b c') := by
  rintro ⟨_ | _ | n, i⟩ ⟨_ | _ | m, j⟩ h
  · cases i <;> cases j <;> first | exact absurd rfl h | skip
    all_goals
      rw [Set.disjoint_left]
      intro t ht ht'
      have e1 : t = _ := ht
      have e2 : t = _ := ht'
      simp only [cond_true, cond_false] at e1 e2
      linarith
  · cases i <;> cases j
    all_goals
      rw [Set.disjoint_left]
      intro t ht ht'
      have e1 : t = _ := ht
      have e2 := ht'.1
      have e3 := ht'.2
      simp only [cond_true, cond_false] at e1 e2 e3
      linarith
  · exact j.elim
  · cases i <;> cases j
    all_goals
      rw [Set.disjoint_left]
      intro t ht ht'
      have e1 : t = _ := ht'
      have e2 := ht.1
      have e3 := ht.2
      simp only [cond_true, cond_false] at e1 e2 e3
      linarith
  · cases i <;> cases j <;> first | exact absurd rfl h | skip
    all_goals
      rw [Set.disjoint_left]
      intro t ht ht'
      have e1 := ht.1
      have e2 := ht.2
      have e3 := ht'.1
      have e4 := ht'.2
      simp only [cond_true, cond_false] at e1 e2 e3 e4
      linarith
  · exact j.elim
  · exact i.elim
  · exact i.elim
  · exact i.elim

/-- The open cells of two different cells of the circle with the two vertices at the classes of
`a` and `b` are disjoint. -/
theorem disjoint_image_arcCWCellMap_ball (a b : ℝ) (hab : a < b) (hb : b < a + 1)
    {c c' : Σ n, SubdividedCell n} (h : c ≠ c') :
    Disjoint (arcCWCellMap a b hab hb c.1 c.2 '' ball 0 1)
      (arcCWCellMap a b hab hb c'.1 c'.2 '' ball 0 1) := by
  rw [image_arcCWCellMap_ball, image_arcCWCellMap_ball]
  refine Set.disjoint_image_image fun t ht t' ht' heq => ?_
  have e := (AddCircle.coe_eq_coe_iff_of_mem_Ico (arcCWCellSet_subset a b hab hb c ht)
    (arcCWCellSet_subset a b hab hb c' ht')).1 heq
  subst e
  exact Set.disjoint_left.1 (disjoint_arcCWCellSet a b hab h) ht ht'

/-- The CW structure on the circle `ℝ / ℤ` with two vertices, the classes of `a` and `b`, and two
edges, the images of the intervals from `a` to `b` and from `b` to `a + 1`. -/
@[reducible] noncomputable def arcCW (a b : ℝ) (hab : a < b) (hb : b < a + 1) :
    Topology.CWComplex (univ : Set UnitAddCircle) :=
  Topology.CWComplex.mkFinite (univ : Set UnitAddCircle) SubdividedCell
    (arcCWCellMap a b hab hb)
    (Filter.eventually_atTop.2 ⟨2, fun n hn => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [add_comm]
      exact (inferInstance : IsEmpty Empty)⟩)
    (fun n => match n with
      | 0 => (inferInstance : Finite Bool)
      | 1 => (inferInstance : Finite Bool)
      | _ + 2 => (inferInstance : Finite Empty))
    (fun n i => match n with
      | 0 => by simp [arcCWCellMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1 => arcCWMap_source _ (by cases i <;> first | exact le_rfl | exact hab.le)
          (by cases i <;> first | exact le_rfl | exact hb.le)
      | _ + 2 => i.elim)
    (fun n i => match n with
      | 0 => continuousOn_const
      | 1 => (continuous_arcCWMap _ _ _ _).continuousOn
      | _ + 2 => i.elim)
    (fun n i => match n with
      | 0 => continuousOn_const
      | 1 => continuousOn_arcCWMap_symm _ _ _ _
      | _ + 2 => i.elim)
    (fun c _ c' _ hne => disjoint_image_arcCWCellMap_ball a b hab hb hne)
    (fun n i => match n with
      | 0 => by simp [Matrix.zero_empty, sphere_eq_empty_of_subsingleton]
      | 1 => by
        intro x hx
        have key : ∀ j : Bool, ((cond j b a : ℝ) : UnitAddCircle) ∈
            ⋃ (m < 1) (k : SubdividedCell m),
              arcCWCellMap a b hab hb m k '' closedBall 0 1 := fun j =>
          mem_iUnion₂.2 ⟨0, one_pos, mem_iUnion.2 ⟨j, ![], by simp, rfl⟩⟩
        rcases arcCWMap_of_mem_sphere a (cond i b a) (cond i (a + 1) b)
          (by cases i <;> assumption) hx with h | h
        · show arcCWMap a (cond i b a) (cond i (a + 1) b) _ x ∈ _
          rw [h]
          exact key i
        · show arcCWMap a (cond i b a) (cond i (a + 1) b) _ x ∈ _
          rw [h]
          cases i
          · exact key true
          · have e : ((a + 1 : ℝ) : UnitAddCircle) = ((a : ℝ) : UnitAddCircle) := by
              rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
            show ((a + 1 : ℝ) : UnitAddCircle) ∈ _
            rw [e]
            exact key false
      | _ + 2 => i.elim)
    (by
      rw [eq_univ_iff_forall]
      intro y
      have h := AddCircle.coe_image_Icc_eq (1 : ℝ) a
      have hy : y ∈ ((↑) : ℝ → UnitAddCircle) '' Icc a (a + 1) := by
        rw [h]
        exact mem_univ y
      obtain ⟨t, ht, rfl⟩ := hy
      rcases le_total t b with h2 | h2
      · refine mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨false, ?_⟩⟩
        change _ ∈ arcCWMap a a b hab '' closedBall 0 1
        rw [image_arcCWMap_closedBall]
        exact ⟨t, ⟨ht.1, h2⟩, rfl⟩
      · refine mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨true, ?_⟩⟩
        change _ ∈ arcCWMap a b (a + 1) hb '' closedBall 0 1
        rw [image_arcCWMap_closedBall]
        exact ⟨t, ⟨h2, ht.2⟩, rfl⟩)

/-- The CW structure `arcCW a b` is finite. -/
theorem finite_arcCW (a b : ℝ) (hab : a < b) (hb : b < a + 1) :
    @Topology.RelCWComplex.Finite _ _ (univ : Set UnitAddCircle) ∅
      (@Topology.CWComplex.instRelCWComplex _ _ _ (arcCW a b hab hb)) :=
  Topology.CWComplex.finite_mkFinite (univ : Set UnitAddCircle) SubdividedCell
    (arcCWCellMap a b hab hb) _ _ _ _ _ _ _ _

/-- The vertices of `arcCW a b`: the class of `a` for `false`, of `b` for `true`. -/
noncomputable def arcVertex (a b : ℝ) (hab : a < b) (hb : b < a + 1) (i : Bool) :
    (arcCW a b hab hb).cell 0 :=
  i

/-- The edges of `arcCW a b`: from `a` to `b` for `false`, from `b` to `a + 1` for `true`. -/
noncomputable def arcEdge (a b : ℝ) (hab : a < b) (hb : b < a + 1) (i : Bool) :
    (arcCW a b hab hb).cell 1 :=
  i

/-- Every cell of `arcCW a b` is one of its two vertices or one of its two edges. -/
theorem arcCW_cell_cases (a b : ℝ) (hab : a < b) (hb : b < a + 1)
    (c : Σ n, (arcCW a b hab hb).cell n) :
    ∃ i : Bool, c = ⟨0, arcVertex a b hab hb i⟩ ∨ c = ⟨1, arcEdge a b hab hb i⟩ := by
  obtain ⟨_ | _ | n, i⟩ := c
  · exact ⟨i, Or.inl rfl⟩
  · exact ⟨i, Or.inr rfl⟩
  · exact (i : Empty).elim

/-- The open cells of the vertices of `arcCW a b` are the classes of `a` and of `b`. -/
theorem image_map_arcVertex_ball (a b : ℝ) (hab : a < b) (hb : b < a + 1) (i : Bool) :
    (arcCW a b hab hb).map 0 (arcVertex a b hab hb i) '' ball 0 1 =
      {((cond i b a : ℝ) : UnitAddCircle)} :=
  (image_arcCWCellMap_ball a b hab hb ⟨0, i⟩).trans image_singleton

/-- The open cells of the edges of `arcCW a b` are the images of the open intervals from `a` to
`b` and from `b` to `a + 1`. -/
theorem image_map_arcEdge_ball (a b : ℝ) (hab : a < b) (hb : b < a + 1) (i : Bool) :
    (arcCW a b hab hb).map 1 (arcEdge a b hab hb i) '' ball 0 1 =
      ((↑) : ℝ → UnitAddCircle) '' Ioo (cond i b a) (cond i (a + 1) b) :=
  image_arcCWCellMap_ball a b hab hb ⟨1, i⟩

/-- A sum over the cells of `arcCW a b` has four terms. -/
theorem finsum_arcCell (a b : ℝ) (hab : a < b) (hb : b < a + 1) {M : Type*} [AddCommMonoid M]
    (f : (Σ n, (arcCW a b hab hb).cell n) → M) :
    ∑ᶠ c, f c = f ⟨0, arcVertex a b hab hb false⟩ + f ⟨0, arcVertex a b hab hb true⟩ +
      f ⟨1, arcEdge a b hab hb false⟩ + f ⟨1, arcEdge a b hab hb true⟩ := by
  classical
  have h01 : (⟨0, arcVertex a b hab hb false⟩ : Σ n, (arcCW a b hab hb).cell n) ≠
      ⟨0, arcVertex a b hab hb true⟩ := fun h => by
    have := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    exact Bool.false_ne_true this
  have h23 : (⟨1, arcEdge a b hab hb false⟩ : Σ n, (arcCW a b hab hb).cell n) ≠
      ⟨1, arcEdge a b hab hb true⟩ := fun h => by
    have := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    exact Bool.false_ne_true this
  have hd : ∀ (i j : Bool), (⟨0, arcVertex a b hab hb i⟩ : Σ n, (arcCW a b hab hb).cell n) ≠
      ⟨1, arcEdge a b hab hb j⟩ := fun i j h => by
    have := congrArg Sigma.fst h
    exact absurd this (by norm_num)
  rw [finsum_eq_sum_of_support_subset f (s := {⟨0, arcVertex a b hab hb false⟩,
    ⟨0, arcVertex a b hab hb true⟩, ⟨1, arcEdge a b hab hb false⟩,
    ⟨1, arcEdge a b hab hb true⟩})]
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_pair h23, add_assoc, add_assoc]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hd _ _, hd _ _⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h01, hd _ _, hd _ _⟩
  · rintro ⟨_ | _ | n, i⟩ -
    · cases i <;> simp [arcVertex]
    · cases i <;> simp [arcEdge]
    · exact (i : Empty).elim

/-- An alternating sum over the cells of `arcCW a b`: the vertices minus the edges. -/
theorem signedCellSum_arcCW (a b : ℝ) (hab : a < b) (hb : b < a + 1) {M : Type*}
    [AddCommGroup M] (f : (Σ n, (arcCW a b hab hb).cell n) → M) :
    @signedCellSum _ _ (arcCW a b hab hb) _ _ f =
      f ⟨0, arcVertex a b hab hb false⟩ + f ⟨0, arcVertex a b hab hb true⟩ -
        f ⟨1, arcEdge a b hab hb false⟩ - f ⟨1, arcEdge a b hab hb true⟩ := by
  refine (finsum_arcCell a b hab hb (fun c => ((-1) ^ c.1 : ℤ) • f c)).trans ?_
  simp [sub_eq_add_neg]

end UnitAddCircle
