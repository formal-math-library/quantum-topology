/-
The torsion of the circle with one vertex at an arbitrary point.
-/
import Canon.Lemmas.CWComplex.CircleArc
import Canon.Lemmas.CWComplex.CirclePoint
import Canon.Lemmas.EulerStructure.CircleLift
import Canon.Lemmas.EulerStructure.TorsionSubdivision

/-!
# The torsion of the circle with one vertex at an arbitrary point

The circle `ℝ / ℤ` with one vertex at the class of `v` and one edge has, for the Euler structure
of a lift `v + 1` of the vertex and a lift between `v` and `v + 1` of the edge, the torsions of
the circle with one vertex at `0` for the Euler structure of `UnitAddCircle.spiderEulerChain`:
both are subdivided by the circle with the two vertices at the classes of `0` and `v`, and the
torsion is invariant under subdivision (`UnitAddCircle.isEulerTorsion_pointCW_iff`).
-/

open Set Topology Metric

namespace UnitAddCircle

open Topology.CWComplex Topology.RelCWComplex AlgebraicTopology

/-- The open cell of the vertex of the circle with one vertex at `0` is the point `0`. -/
theorem image_map_cwComplex_zero_ball (i : cwComplex.cell 0) :
    cwComplex.map 0 i '' ball 0 1 = {(0 : UnitAddCircle)} :=
  openCell_vertex i

/-- The open cell of the edge of the circle with one vertex at `0` is the complement of the
point `0`. -/
theorem image_map_cwComplex_one_ball (i : cwComplex.cell 1) :
    cwComplex.map 1 i '' ball 0 1 = {(0 : UnitAddCircle)}ᶜ :=
  openCell_edge i

/-- The image on the circle of a set of real numbers strictly between `0` and `1` misses the
point `0`. -/
theorem image_coe_subset_compl_zero {s : Set ℝ} (hs : s ⊆ Ioo 0 1) :
    ((↑) : ℝ → UnitAddCircle) '' s ⊆ {(0 : UnitAddCircle)}ᶜ := by
  rintro _ ⟨t, ht, rfl⟩
  exact coe_ne_zero_of_mem_Ioo (hs ht)

/-- The two vertices of `arcCW a b` are different cells. -/
theorem arcVertex_injective (a b : ℝ) (hab : a < b) (hb : b < a + 1) :
    Function.Injective (arcVertex a b hab hb) := by
  intro i j hij
  have h := image_map_arcVertex_ball a b hab hb i
  rw [hij, image_map_arcVertex_ball a b hab hb j] at h
  have h' : ((cond j b a : ℝ) : UnitAddCircle) = ((cond i b a : ℝ) : UnitAddCircle) :=
    singleton_eq_singleton_iff.1 h
  cases i <;> cases j
  · rfl
  · exact absurd h' (coe_ne_coe_of_mem_Ioo ⟨hab, hb⟩)
  · exact absurd h'.symm (coe_ne_coe_of_mem_Ioo ⟨hab, hb⟩)
  · rfl

/-- The two edges of `arcCW a b` are different cells. -/
theorem arcEdge_injective (a b : ℝ) (hab : a < b) (hb : b < a + 1) :
    Function.Injective (arcEdge a b hab hb) := by
  have key : arcEdge a b hab hb false ≠ arcEdge a b hab hb true := by
    intro hij
    have h := image_map_arcEdge_ball a b hab hb false
    rw [hij, image_map_arcEdge_ball a b hab hb true] at h
    have hm : (((a + b) / 2 : ℝ) : UnitAddCircle) ∈
        ((↑) : ℝ → UnitAddCircle) '' Ioo (cond false b a) (cond false (a + 1) b) :=
      mem_image_of_mem _ ⟨by show a < (a + b) / 2; linarith, by show (a + b) / 2 < b; linarith⟩
    rw [← h] at hm
    obtain ⟨t, ht, hte⟩ := hm
    have ht1 : b < t := ht.1
    have ht2 : t < a + 1 := ht.2
    exact coe_ne_coe_of_mem_Ioo (p := (a + b) / 2) (t := t) ⟨by linarith, by linarith⟩ hte
  intro i j hij
  cases i <;> cases j
  · rfl
  · exact absurd hij key
  · exact absurd hij.symm key
  · rfl

open Classical in
/-- The function on the cells of `arcCW a b` with the values `y₀`, `y₁` at the vertices and
`z₀`, `z₁` at the edges. -/
noncomputable def arcFun {M : Type*} (a b : ℝ) (hab : a < b) (hb : b < a + 1)
    (y₀ y₁ z₀ z₁ : M) (c : Σ n, (arcCW a b hab hb).cell n) : M :=
  if c = ⟨0, arcVertex a b hab hb false⟩ then y₀
  else if c = ⟨0, arcVertex a b hab hb true⟩ then y₁
  else if c = ⟨1, arcEdge a b hab hb false⟩ then z₀ else z₁

/-- The value of `arcFun` at the first vertex. -/
theorem arcFun_vertex_false {M : Type*} (a b : ℝ) (hab : a < b) (hb : b < a + 1)
    (y₀ y₁ z₀ z₁ : M) :
    arcFun a b hab hb y₀ y₁ z₀ z₁ ⟨0, arcVertex a b hab hb false⟩ = y₀ := by
  unfold arcFun
  rw [if_pos rfl]

/-- The value of `arcFun` at the second vertex. -/
theorem arcFun_vertex_true {M : Type*} (a b : ℝ) (hab : a < b) (hb : b < a + 1)
    (y₀ y₁ z₀ z₁ : M) :
    arcFun a b hab hb y₀ y₁ z₀ z₁ ⟨0, arcVertex a b hab hb true⟩ = y₁ := by
  have h : (⟨0, arcVertex a b hab hb true⟩ : Σ n, (arcCW a b hab hb).cell n) ≠
      ⟨0, arcVertex a b hab hb false⟩ := fun h =>
    Bool.noConfusion (arcVertex_injective a b hab hb (eq_of_heq (Sigma.mk.inj_iff.1 h).2))
  unfold arcFun
  rw [if_neg h, if_pos rfl]

/-- The value of `arcFun` at the first edge. -/
theorem arcFun_edge_false {M : Type*} (a b : ℝ) (hab : a < b) (hb : b < a + 1)
    (y₀ y₁ z₀ z₁ : M) :
    arcFun a b hab hb y₀ y₁ z₀ z₁ ⟨1, arcEdge a b hab hb false⟩ = z₀ := by
  have h : ∀ i, (⟨1, arcEdge a b hab hb false⟩ : Σ n, (arcCW a b hab hb).cell n) ≠
      ⟨0, arcVertex a b hab hb i⟩ := fun i h =>
    absurd (Sigma.mk.inj_iff.1 h).1 one_ne_zero
  unfold arcFun
  rw [if_neg (h false), if_neg (h true), if_pos rfl]

/-- The value of `arcFun` at the second edge. -/
theorem arcFun_edge_true {M : Type*} (a b : ℝ) (hab : a < b) (hb : b < a + 1)
    (y₀ y₁ z₀ z₁ : M) :
    arcFun a b hab hb y₀ y₁ z₀ z₁ ⟨1, arcEdge a b hab hb true⟩ = z₁ := by
  have h : ∀ i, (⟨1, arcEdge a b hab hb true⟩ : Σ n, (arcCW a b hab hb).cell n) ≠
      ⟨0, arcVertex a b hab hb i⟩ := fun i h =>
    absurd (Sigma.mk.inj_iff.1 h).1 one_ne_zero
  have h' : (⟨1, arcEdge a b hab hb true⟩ : Σ n, (arcCW a b hab hb).cell n) ≠
      ⟨1, arcEdge a b hab hb false⟩ := fun h =>
    Bool.noConfusion (arcEdge_injective a b hab hb (eq_of_heq (Sigma.mk.inj_iff.1 h).2))
  unfold arcFun
  rw [if_neg (h false), if_neg (h true), if_neg h']

/-- The circle with two vertices, at the classes of `0` and of `v`, is a cellular subdivision of
the circle with one vertex at `0`. -/
theorem isSubdivision_arcCW_cwComplex (v : ℝ) (hv0 : 0 < v) (hv1 : v < 0 + 1) :
    IsSubdivision (arcCW 0 v hv0 hv1) cwComplex := by
  intro n' i'
  obtain ⟨i, h | h⟩ := arcCW_cell_cases 0 v hv0 hv1 ⟨n', i'⟩
  · cases h
    cases i
    · refine ⟨0, vertex, ?_⟩
      rw [image_map_arcVertex_ball, image_map_cwComplex_zero_ball]
      simp
    · refine ⟨1, edge, ?_⟩
      rw [image_map_arcVertex_ball, image_map_cwComplex_one_ball, ← image_singleton]
      exact image_coe_subset_compl_zero
        (singleton_subset_iff.2 ⟨hv0, by show v < 1; linarith⟩)
  · cases h
    refine ⟨1, edge, ?_⟩
    rw [image_map_arcEdge_ball, image_map_cwComplex_one_ball]
    refine image_coe_subset_compl_zero ?_
    cases i
    · exact fun t ht => ⟨ht.1, by have := ht.2; simp only [cond_false] at this; linarith⟩
    · exact fun t ht => ⟨by have := ht.1; simp only [cond_true] at this; linarith,
        by have := ht.2; simp only [cond_true] at this; linarith⟩

/-- The image on the circle of a set of real numbers strictly between `v` and `v + 1` lies in
the open edge of the circle with one vertex at the class of `v`. -/
theorem image_coe_subset_pointEdge (v : ℝ) {s : Set ℝ} (hs : s ⊆ Ioo v (v + 1)) :
    ((↑) : ℝ → UnitAddCircle) '' s ⊆ (pointCW v).map 1 (pointEdge v) '' ball 0 1 := by
  rw [image_map_pointEdge_ball]
  exact image_mono hs

/-- The circle with two vertices, at the classes of `0` and of `v`, is a cellular subdivision of
the circle with one vertex at the class of `v`. -/
theorem isSubdivision_arcCW_pointCW (v : ℝ) (hv0 : 0 < v) (hv1 : v < 0 + 1) :
    IsSubdivision (arcCW 0 v hv0 hv1) (pointCW v) := by
  intro n' i'
  obtain ⟨i, h | h⟩ := arcCW_cell_cases 0 v hv0 hv1 ⟨n', i'⟩
  · cases h
    cases i
    · refine ⟨1, pointEdge v, ?_⟩
      rw [image_map_arcVertex_ball, image_map_pointEdge_ball]
      rintro _ rfl
      exact ⟨1, ⟨by linarith, by linarith⟩, by simp [coe_one]⟩
    · refine ⟨0, pointVertex v, ?_⟩
      rw [image_map_arcVertex_ball, image_map_pointVertex_ball]
      rfl
  · cases h
    refine ⟨1, pointEdge v, ?_⟩
    rw [image_map_arcEdge_ball, image_map_pointEdge_ball]
    cases i
    · rintro _ ⟨t, ht, rfl⟩
      have h1 : (0 : ℝ) < t := ht.1
      have h2 : t < v := ht.2
      exact ⟨t + 1, ⟨by linarith, by linarith⟩, AddCircle.coe_add_period 1 t⟩
    · rintro _ ⟨t, ht, rfl⟩
      have h1 : v < t := ht.1
      have h2 : t < 0 + 1 := ht.2
      exact ⟨t, ⟨h1, by linarith⟩, rfl⟩

/-- Two Euler structures of two finite CW structures on the circle which have the same image in
a common cellular subdivision have the same torsions. -/
theorem isEulerTorsion_iff_of_common_subdivision
    {cw' cw₁ cw₂ : Topology.CWComplex (univ : Set UnitAddCircle)}
    {fin' : @Topology.RelCWComplex.Finite _ _ (univ : Set UnitAddCircle) ∅
      (@Topology.CWComplex.instRelCWComplex _ _ _ cw')}
    {fin₁ : @Topology.RelCWComplex.Finite _ _ (univ : Set UnitAddCircle) ∅
      (@Topology.CWComplex.instRelCWComplex _ _ _ cw₁)}
    {fin₂ : @Topology.RelCWComplex.Finite _ _ (univ : Set UnitAddCircle) ∅
      (@Topology.CWComplex.instRelCWComplex _ _ _ cw₂)}
    {F : Type*} [Field F]
    {φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle))) →+* F}
    {e₁ : EulerStructure UnitAddCircle (cw := cw₁) (fin := fin₁)}
    {e₂ : EulerStructure UnitAddCircle (cw := cw₂) (fin := fin₂)}
    {e₁' e₂' : EulerStructure UnitAddCircle (cw := cw') (fin := fin')}
    {ω : HomologyOrientation UnitAddCircle}
    (h₁ : EulerStructure.IsSubdivisionImage e₁ e₁')
    (h₂ : EulerStructure.IsSubdivisionImage e₂ e₂') (h : e₁' = e₂') (t : F) :
    IsEulerTorsion (cw := cw₂) (fin := fin₂) φ e₂ ω t ↔
      IsEulerTorsion (cw := cw₁) (fin := fin₁) φ e₁ ω t := by
  subst h
  exact (IsEulerTorsion.iff_of_isSubdivisionImage h₂ t).symm.trans
    (IsEulerTorsion.iff_of_isSubdivisionImage h₁ t)

/-- On the circle with one vertex at the class of `v` and one edge, the Euler structure of the
lifts `v + 1` of the vertex and `m`, between `v` and `v + 1`, of the edge has the torsions of the
Euler structure of `spiderEulerChain` on the circle with one vertex at `0`. -/
theorem isEulerTorsion_pointCW_iff (v m : ℝ) (hv0 : 0 ≤ v) (hv1 : v < 1) (hvm : v < m)
    (hmv : m < v + 1) (b : ℝ)
    (hx : ∀ c : Σ n, (pointCW v).cell n,
      (((if c.1 = 0 then v + 1 else m : ℝ) : ℝ) : UnitAddCircle) ∈
        (pointCW v).map c.1 c.2 '' ball 0 1)
    (hχ : @signedCellSum _ _ (pointCW v) _ _ (fun _ : Σ n, (pointCW v).cell n => (1 : ℤ)) = 0)
    {F : Type*} [Field F]
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle))) →+* F)
    (ω : HomologyOrientation UnitAddCircle) (t : F) :
    IsEulerTorsion (cw := pointCW v) (fin := finite_pointCW v) φ
        (EulerStructure.mk (cw := pointCW v) (fin := finite_pointCW v)
          (liftEulerChain (cw := pointCW v) (fin := finite_pointCW v) b
            (fun c => if c.1 = 0 then v + 1 else m) hx hχ)) ω t ↔
      IsEulerTorsion (cw := cwComplex) (fin := finite_cwComplex) φ
        (EulerStructure.mk (cw := cwComplex) (fin := finite_cwComplex) spiderEulerChain) ω t := by
  -- the lifts `1` of the vertex and `1 / 2` of the edge of the circle with one vertex at `0`
  have hx₀ : ∀ c : Σ n, cwComplex.cell n,
      (((if c.1 = 0 then 1 else 2⁻¹ : ℝ) : ℝ) : UnitAddCircle) ∈
        cwComplex.map c.1 c.2 '' ball 0 1 := by
    rintro ⟨_ | _ | n, i⟩
    · rw [image_map_cwComplex_zero_ball]
      simp [coe_one]
    · rw [image_map_cwComplex_one_ball]
      simpa using half_ne_zero
    · exact (i : Empty).elim
  have hχ₀ : @signedCellSum _ _ cwComplex _ _ (fun _ : Σ n, cwComplex.cell n => (1 : ℤ)) = 0 := by
    rw [signedCellSum_eq, sub_self]
  rw [mk_spiderEulerChain_eq b hx₀ hχ₀]
  rcases hv0.eq_or_lt with rfl | hv0'
  · -- the vertex is at `0`: the circle with one vertex at `0` is its own subdivision
    have hsub : IsSubdivision (pointCW 0) cwComplex := by
      intro n' i'
      rcases pointCW_cell_cases 0 ⟨n', i'⟩ with h | h
      · cases h
        refine ⟨0, vertex, ?_⟩
        rw [image_map_pointVertex_ball, image_map_cwComplex_zero_ball]
        simp
      · cases h
        refine ⟨1, edge, ?_⟩
        rw [image_map_pointEdge_ball, image_map_cwComplex_one_ball]
        exact image_coe_subset_compl_zero (fun t ht => ⟨ht.1, by have := ht.2; linarith⟩)
    refine IsEulerTorsion.iff_of_isSubdivisionImage
      (isSubdivisionImage_liftEulerChain (fin' := finite_pointCW 0) (fin := finite_cwComplex)
        hsub b b _ _ hx₀ hχ₀ hx hχ ?_) t
    intro c'
    rcases pointCW_cell_cases 0 c' with rfl | rfl
    · refine ⟨⟨0, vertex⟩, ?_⟩
      rw [image_map_cwComplex_zero_ball]
      simp [coe_one]
    · refine ⟨⟨1, edge⟩, ?_⟩
      rw [image_map_cwComplex_one_ball]
      refine image_coe_subset_compl_zero ?_
      simp only [one_ne_zero, if_false]
      exact ordConnected_Ioo.uIcc_subset ⟨by norm_num, by norm_num⟩ ⟨hvm, by linarith⟩
  · -- the vertex is at `v > 0`: compare both circles with the circle with vertices `0`, `v`
    have hv1' : v < 0 + 1 := by linarith
    have hχa : @signedCellSum _ _ (arcCW 0 v hv0' hv1') _ _
        (fun _ : Σ n, (arcCW 0 v hv0' hv1').cell n => (1 : ℤ)) = 0 := by
      rw [signedCellSum_arcCW]
      norm_num
    -- the lifts `A` of the points of the cells, in the interval from `0` to `1`
    have hxA : ∀ c : Σ n, (arcCW 0 v hv0' hv1').cell n,
        ((arcFun 0 v hv0' hv1' 1 v (v / 2) ((v + 1) / 2) c : ℝ) : UnitAddCircle) ∈
          (arcCW 0 v hv0' hv1').map c.1 c.2 '' ball 0 1 := by
      intro c
      obtain ⟨i, rfl | rfl⟩ := arcCW_cell_cases 0 v hv0' hv1' c
      · cases i
        · rw [arcFun_vertex_false, image_map_arcVertex_ball]
          simp [coe_one]
        · rw [arcFun_vertex_true, image_map_arcVertex_ball]
          rfl
      · cases i
        · rw [arcFun_edge_false, image_map_arcEdge_ball]
          exact mem_image_of_mem _ ⟨by show 0 < v / 2; linarith, by show v / 2 < v; linarith⟩
        · rw [arcFun_edge_true, image_map_arcEdge_ball]
          exact mem_image_of_mem _
            ⟨by show v < (v + 1) / 2; linarith, by show (v + 1) / 2 < 0 + 1; linarith⟩
    -- the lifts `B` of the points of the cells, in the interval from `v` to `v + 1`
    have hxB : ∀ c : Σ n, (arcCW 0 v hv0' hv1').cell n,
        ((arcFun 0 v hv0' hv1' 1 (v + 1) (v / 2 + 1) ((v + 1) / 2) c : ℝ) : UnitAddCircle) ∈
          (arcCW 0 v hv0' hv1').map c.1 c.2 '' ball 0 1 := by
      intro c
      obtain ⟨i, rfl | rfl⟩ := arcCW_cell_cases 0 v hv0' hv1' c
      · cases i
        · rw [arcFun_vertex_false, image_map_arcVertex_ball]
          simp [coe_one]
        · rw [arcFun_vertex_true, image_map_arcVertex_ball]
          exact AddCircle.coe_add_period 1 v
      · cases i
        · rw [arcFun_edge_false, image_map_arcEdge_ball]
          exact ⟨v / 2, ⟨by show 0 < v / 2; linarith, by show v / 2 < v; linarith⟩,
            (AddCircle.coe_add_period 1 (v / 2)).symm⟩
        · rw [arcFun_edge_true, image_map_arcEdge_ball]
          exact mem_image_of_mem _
            ⟨by show v < (v + 1) / 2; linarith, by show (v + 1) / 2 < 0 + 1; linarith⟩
    -- the two systems of lifts differ by integers with alternating sum zero
    have hAB : EulerStructure.mk (cw := arcCW 0 v hv0' hv1') (fin := finite_arcCW 0 v hv0' hv1')
          (liftEulerChain (cw := arcCW 0 v hv0' hv1') (fin := finite_arcCW 0 v hv0' hv1') b
            (arcFun 0 v hv0' hv1' 1 v (v / 2) ((v + 1) / 2)) hxA hχa) =
        EulerStructure.mk (cw := arcCW 0 v hv0' hv1') (fin := finite_arcCW 0 v hv0' hv1')
          (liftEulerChain (cw := arcCW 0 v hv0' hv1') (fin := finite_arcCW 0 v hv0' hv1') b
            (arcFun 0 v hv0' hv1' 1 (v + 1) (v / 2 + 1) ((v + 1) / 2)) hxB hχa) := by
      refine mk_liftEulerChain_eq_of_shift (cw := arcCW 0 v hv0' hv1')
        (fin := finite_arcCW 0 v hv0' hv1') b b _ _ hxA hxB hχa
        (arcFun 0 v hv0' hv1' 0 1 1 0) ?_ ?_
      · rw [signedCellSum_arcCW, arcFun_vertex_false, arcFun_vertex_true, arcFun_edge_false,
          arcFun_edge_true]
        norm_num
      · intro c
        have hc : arcFun 0 v hv0' hv1' 1 (v + 1) (v / 2 + 1) ((v + 1) / 2) c -
            ((arcFun 0 v hv0' hv1' (0 : ℤ) 1 1 0 c : ℤ) : ℝ) =
              arcFun 0 v hv0' hv1' 1 v (v / 2) ((v + 1) / 2) c := by
          obtain ⟨i, rfl | rfl⟩ := arcCW_cell_cases 0 v hv0' hv1' c
          · cases i
            · rw [arcFun_vertex_false, arcFun_vertex_false, arcFun_vertex_false]
              norm_num
            · rw [arcFun_vertex_true, arcFun_vertex_true, arcFun_vertex_true]
              norm_num
          · cases i
            · rw [arcFun_edge_false, arcFun_edge_false, arcFun_edge_false]
              norm_num
            · rw [arcFun_edge_true, arcFun_edge_true, arcFun_edge_true]
              norm_num
        rw [hc, uIcc_self, image_singleton, singleton_subset_iff]
        exact hxA c
    -- the Euler structure of the lifts `A` is the image of that of the circle with vertex `0`
    have he₁ := isSubdivisionImage_liftEulerChain (fin' := finite_arcCW 0 v hv0' hv1')
      (fin := finite_cwComplex) (isSubdivision_arcCW_cwComplex v hv0' hv1') b b
      (fun c => if c.1 = 0 then 1 else 2⁻¹) (arcFun 0 v hv0' hv1' 1 v (v / 2) ((v + 1) / 2))
      hx₀ hχ₀ hxA hχa (by
        intro c'
        obtain ⟨i, rfl | rfl⟩ := arcCW_cell_cases 0 v hv0' hv1' c'
        · cases i
          · refine ⟨⟨0, vertex⟩, ?_⟩
            rw [arcFun_vertex_false, image_map_cwComplex_zero_ball]
            simp [coe_one]
          · refine ⟨⟨1, edge⟩, ?_⟩
            rw [arcFun_vertex_true, image_map_cwComplex_one_ball]
            refine image_coe_subset_compl_zero ?_
            simp only [one_ne_zero, if_false]
            exact ordConnected_Ioo.uIcc_subset ⟨by norm_num, by norm_num⟩ ⟨hv0', hv1⟩
        · refine ⟨⟨1, edge⟩, ?_⟩
          rw [image_map_cwComplex_one_ball]
          refine image_coe_subset_compl_zero ?_
          simp only [one_ne_zero, if_false]
          cases i
          · rw [arcFun_edge_false]
            exact ordConnected_Ioo.uIcc_subset ⟨by norm_num, by norm_num⟩
              ⟨by linarith, by linarith⟩
          · rw [arcFun_edge_true]
            exact ordConnected_Ioo.uIcc_subset ⟨by norm_num, by norm_num⟩
              ⟨by linarith, by linarith⟩)
    -- the Euler structure of the lifts `B` is the image of that of the circle with vertex `v`
    have he₂ := isSubdivisionImage_liftEulerChain (fin' := finite_arcCW 0 v hv0' hv1')
      (fin := finite_pointCW v) (isSubdivision_arcCW_pointCW v hv0' hv1') b b
      (fun c => if c.1 = 0 then v + 1 else m)
      (arcFun 0 v hv0' hv1' 1 (v + 1) (v / 2 + 1) ((v + 1) / 2)) hx hχ hxB hχa (by
        intro c'
        obtain ⟨i, rfl | rfl⟩ := arcCW_cell_cases 0 v hv0' hv1' c'
        · cases i
          · refine ⟨⟨1, pointEdge v⟩, ?_⟩
            rw [arcFun_vertex_false]
            refine image_coe_subset_pointEdge v ?_
            simp only [one_ne_zero, if_false]
            exact ordConnected_Ioo.uIcc_subset ⟨hvm, hmv⟩ ⟨hv1, by linarith⟩
          · refine ⟨⟨0, pointVertex v⟩, ?_⟩
            rw [arcFun_vertex_true, image_map_pointVertex_ball]
            simp only [if_true, uIcc_self, image_singleton, singleton_subset_iff,
              mem_singleton_iff]
            exact AddCircle.coe_add_period 1 v
        · refine ⟨⟨1, pointEdge v⟩, ?_⟩
          refine image_coe_subset_pointEdge v ?_
          simp only [one_ne_zero, if_false]
          cases i
          · rw [arcFun_edge_false]
            exact ordConnected_Ioo.uIcc_subset ⟨hvm, hmv⟩ ⟨by linarith, by linarith⟩
          · rw [arcFun_edge_true]
            exact ordConnected_Ioo.uIcc_subset ⟨hvm, hmv⟩ ⟨by linarith, by linarith⟩)
    exact isEulerTorsion_iff_of_common_subdivision he₁ he₂ hAB t

end UnitAddCircle
