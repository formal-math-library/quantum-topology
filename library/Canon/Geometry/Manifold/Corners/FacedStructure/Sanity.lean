import Canon.Geometry.Manifold.Corners.FacedStructure
import Canon.Geometry.Manifold.Bordism.TwoBordism.Core.Sanity
import Canon.Geometry.Manifold.Corners.Face.Sanity
import Canon.Lemmas.Manifold.CornerWall
import Mathlib.Analysis.Real.Cardinality

noncomputable section

namespace ChartedSpace

open Set Topology Manifold
open scoped ContDiff

section General

variable {m n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]

/-- The empty set is a face of every face: the intersection of two faces of the list of an
⟨n⟩-manifold may be empty. -/
theorem isFaceOfFace_empty (S : Set X) : IsFaceOfFace (m := m) X S ∅ :=
  ⟨∅, empty_subset _, pairwiseDisjoint_empty, sUnion_empty.symm⟩

/-- A connected face of a face is a face of that face. -/
theorem isFaceOfFace_of_mem_connectedFacesOfFace {S G : Set X}
    (hG : G ∈ connectedFacesOfFace (m := m) X S) : IsFaceOfFace (m := m) X S G :=
  ⟨{G}, singleton_subset_iff.2 hG, pairwiseDisjoint_singleton _ _, (sUnion_singleton _).symm⟩

/-- **The depth is upper semicontinuous**: near a point `x` of a manifold with corners no point
has a depth larger than that of `x`. -/
theorem eventually_cornerIndex_le [IsManifold (modelWithCornersEuclideanQuadrant m) ∞ X]
    (x : X) : ∀ᶠ y in 𝓝 x, cornerIndex (m := m) y ≤ cornerIndex (m := m) x := by
  set e := chartAt (EuclideanQuadrant m) x with he
  have hsrc : e.source ∈ 𝓝 x := e.open_source.mem_nhds (mem_chart_source _ x)
  have hall : ∀ᶠ y in 𝓝 x, ∀ i : Fin m, (e x).1 i ≠ 0 → (e y).1 i ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : (e x).1 i = 0
    · exact Filter.Eventually.of_forall fun y h => absurd hi h
    · have hc : ContinuousAt (fun y => (e y).1 i) x :=
        ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).continuousAt.comp
          (e.continuousAt (mem_chart_source _ x))
      exact (hc.eventually_ne hi).mono fun y hy _ => hy
  filter_upwards [hsrc, hall] with y hy hy'
  rw [cornerIndex_eq_card_of_mem_maximalAtlas (n := ∞) (by simp)
    (IsManifold.chart_mem_maximalAtlas x) hy]
  change _ ≤ (Finset.univ.filter fun i : Fin m => (e x).1 i = 0).card
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  by_contra h
  exact hy' i h hi

/-- The points of depth at least `k` of a manifold with corners form a closed set. -/
theorem isClosed_setOf_le_cornerIndex [IsManifold (modelWithCornersEuclideanQuadrant m) ∞ X]
    (k : ℕ) : IsClosed {y : X | k ≤ cornerIndex (m := m) y} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hx' : cornerIndex (m := m) x < k := not_le.1 hx
  exact (eventually_cornerIndex_le x).mono fun y hy => not_le.2 (lt_of_le_of_lt hy hx')

/-- A face of a face of a manifold with corners consists of points of depth at least `2`. -/
theorem IsFaceOfFace.two_le_cornerIndex [IsManifold (modelWithCornersEuclideanQuadrant m) ∞ X]
    {S G : Set X} (h : IsFaceOfFace (m := m) X S G) {x : X} (hx : x ∈ G) :
    2 ≤ cornerIndex (m := m) x := by
  obtain ⟨𝓖, h𝓖, -, rfl⟩ := h
  obtain ⟨G, hG, hxG⟩ := hx
  obtain ⟨z, -, -, rfl⟩ := h𝓖 hG
  exact closure_minimal (fun y hy => (connectedComponentIn_subset _ _ hy).2.ge)
    (isClosed_setOf_le_cornerIndex 2) hxG

/-- Two different faces of the list of an ⟨n⟩-manifold meet in corner points only. -/
theorem FacedStructure.two_le_cornerIndex (J : FacedStructure (m := m) X n) {i j : Fin n}
    (hij : i ≠ j) {x : X} (hx : x ∈ J.face i ∩ J.face j) : 2 ≤ cornerIndex (m := m) x :=
  haveI := J.isManifoldWithFaces.2.2.1
  (J.isFaceOfFace_inter i j hij).1.two_le_cornerIndex hx

/-- A face that occurs twice in the list of an ⟨n⟩-manifold is empty. -/
theorem FacedStructure.face_eq_empty_of_eq (J : FacedStructure (m := m) X n) {i j : Fin n}
    (hij : i ≠ j) (h : J.face i = J.face j) : J.face i = ∅ := by
  obtain ⟨𝓕, h𝓕, -, hF⟩ := J.isFace i
  rw [hF, sUnion_eq_empty]
  intro F hFmem
  obtain ⟨x, hx, rfl⟩ := h𝓕 hFmem
  have hxF : x ∈ closure (connectedComponentIn {y : X | cornerIndex (m := m) y = 1} x) :=
    subset_closure (mem_connectedComponentIn hx)
  have hxi : x ∈ J.face i := hF ▸ mem_sUnion_of_mem hxF hFmem
  have h2 := J.two_le_cornerIndex hij ⟨hxi, h ▸ hxi⟩
  rw [hx] at h2
  exact absurd h2 (by decide)

/-- The ⟨n⟩-manifolds are Jänich structures in the sense of
`ChartedSpace.JanichStructure`, with the same faces and the same two requirements; that `X` is
Hausdorff and second countable is forgotten. -/
def FacedStructure.toJanichStructure (J : FacedStructure (m := m) X n) :
    JanichStructure (m := m) X n where
  face := J.face
  encard_connectedFaces := J.isManifoldWithFaces.2.2.2
  isFace := J.isFace
  iUnion_face := J.iUnion_face
  isFaceOfFace_inter := J.isFaceOfFace_inter
  isManifold := J.isManifoldWithFaces.2.2.1

/-- **The ⟨n⟩-manifolds and the Jänich structures are the same.** On a Hausdorff second
countable space, a list of subsets is the list of faces of a structure of ⟨n⟩-manifold if and
only if it is the list of faces of a Jänich structure `ChartedSpace.JanichStructure`. -/
theorem FacedStructure.exists_face_eq_iff_janichStructure [T2Space X]
    [SecondCountableTopology X] (face : Fin n → Set X) :
    (∃ K : FacedStructure (m := m) X n, K.face = face) ↔
      ∃ J : JanichStructure (m := m) X n, J.face = face := by
  constructor
  · rintro ⟨K, rfl⟩
    exact ⟨K.toJanichStructure, rfl⟩
  · rintro ⟨J, rfl⟩
    exact ⟨{ face := J.face
             isManifoldWithFaces :=
               ⟨inferInstance, inferInstance, J.isManifold, J.encard_connectedFaces⟩
             isFace := J.isFace
             iUnion_face := J.iUnion_face
             isFaceOfFace_inter := J.isFaceOfFace_inter }, rfl⟩

/-- The ⟨0⟩-manifolds are the manifolds with faces without boundary. -/
theorem nonempty_facedStructure_zero_iff :
    Nonempty (FacedStructure (m := m) X 0) ↔
      IsManifoldWithFaces (m := m) X ∧
        (modelWithCornersEuclideanQuadrant m).boundary X = ∅ := by
  constructor
  · rintro ⟨J⟩
    exact ⟨J.isManifoldWithFaces, by rw [← J.iUnion_face, iUnion_of_empty]⟩
  · rintro ⟨h, hb⟩
    exact ⟨⟨fun i => i.elim0, h, fun i => i.elim0, by rw [iUnion_of_empty, hb],
      fun i => i.elim0⟩⟩

end General

/-! ### The half-line -/

/-- The half-line has no point of depth `2`: its faces have no connected faces. -/
theorem connectedFacesOfFace_quadrantOne (S : Set (EuclideanQuadrant 1)) :
    connectedFacesOfFace (m := 1) (EuclideanQuadrant 1) S = ∅ := by
  ext G
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨x, -, hx, -⟩
  have h := cornerIndex_le (m := 1) x
  rw [hx] at h
  exact absurd h (by decide)

/-- The only face of a face of the half-line is the empty set: the end point is a manifold of
dimension `0`. -/
theorem isFaceOfFace_quadrantOne_iff (S G : Set (EuclideanQuadrant 1)) :
    IsFaceOfFace (m := 1) (EuclideanQuadrant 1) S G ↔ G = ∅ := by
  constructor
  · rintro ⟨𝓖, h𝓖, -, rfl⟩
    rw [connectedFacesOfFace_quadrantOne, subset_empty_iff] at h𝓖
    rw [h𝓖, sUnion_empty]
  · rintro rfl
    exact isFaceOfFace_empty S

/-- The half-line `[0, ∞)` with its end point as only face of the list is a ⟨1⟩-manifold. -/
def facedStructureQuadrantOne : FacedStructure (m := 1) (EuclideanQuadrant 1) 1 where
  face _ := {0}
  isManifoldWithFaces := FaceSanity.isManifoldWithFaces_quadrantOne
  isFace _ := isFace_of_mem_connectedFaces (by rw [connectedFaces_quadrantOne]; rfl)
  iUnion_face := by rw [iUnion_const, boundary_quadrantOne]
  isFaceOfFace_inter i j h := absurd (Subsingleton.elim i j) h

theorem exists_facedStructure_quadrantOne_face :
    ∃ J : FacedStructure (m := 1) (EuclideanQuadrant 1) 1, J.face 0 = {0} :=
  ⟨facedStructureQuadrantOne, rfl⟩

/-- The half-line is not a ⟨0⟩-manifold: its boundary is not empty. -/
theorem isEmpty_facedStructure_quadrantOne_zero :
    IsEmpty (FacedStructure (m := 1) (EuclideanQuadrant 1) 0) :=
  ⟨fun J => by
    have h := J.iUnion_face
    rw [iUnion_of_empty, boundary_quadrantOne] at h
    exact singleton_ne_empty _ h.symm⟩

/-- The end point of the half-line, listed twice, is not a structure of ⟨2⟩-manifold: the end
point is not a face of itself. -/
theorem not_facedStructure_quadrantOne_repeated :
    ¬∃ J : FacedStructure (m := 1) (EuclideanQuadrant 1) 2, J.face = fun _ => {0} := by
  rintro ⟨J, hJ⟩
  have h := (J.isFaceOfFace_inter 0 1 (by decide)).1
  rw [isFaceOfFace_quadrantOne_iff, hJ, inter_self] at h
  exact singleton_ne_empty _ h

/-! ### The quadrant of the plane -/

theorem quadrantTwo_eq_zero_iff (y : EuclideanQuadrant 2) :
    y = 0 ↔ y.1 0 = 0 ∧ y.1 1 = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    apply EuclideanQuadrant.ext
    ext i
    fin_cases i
    exacts [h0, h1]

/-- The corner is the only point of depth `2` of the quadrant. -/
theorem cornerIndex_quadrantTwo_eq_two_iff (y : EuclideanQuadrant 2) :
    cornerIndex (m := 2) y = 2 ↔ y = 0 := by
  rw [cornerIndex_quadrantTwo (k := 0) (l := 1) (by decide), quadrantTwo_eq_zero_iff]
  by_cases h0 : y.1 0 = 0 <;> by_cases h1 : y.1 1 = 0 <;> simp [h0, h1]

/-- The two axes of the quadrant meet at the corner. -/
theorem quadrantTwo_axis_inter_axis {i j : Fin 2} (hij : i ≠ j) :
    {x : EuclideanQuadrant 2 | x.1 i = 0} ∩ {x | x.1 j = 0} = {0} := by
  ext y
  rw [mem_singleton_iff, quadrantTwo_eq_zero_iff]
  constructor
  · rintro ⟨hi, hj⟩
    have hall : ∀ k : Fin 2, y.1 k = 0 := fun k => by
      rcases fin_two_eq_or hij k with rfl | rfl
      exacts [hi, hj]
    exact ⟨hall 0, hall 1⟩
  · rintro ⟨h0, h1⟩
    have hall : ∀ k : Fin 2, y.1 k = 0 := fun k => by
      fin_cases k
      exacts [h0, h1]
    exact ⟨hall i, hall j⟩

/-- An axis of the quadrant has one connected face, the corner. -/
theorem connectedFacesOfFace_quadrantTwo_axis (l : Fin 2) :
    connectedFacesOfFace (m := 2) (EuclideanQuadrant 2) {x | x.1 l = 0} = {{0}} := by
  have hS : {y ∈ {x : EuclideanQuadrant 2 | x.1 l = 0} | cornerIndex (m := 2) y = 2} = {0} := by
    ext y
    show y.1 l = 0 ∧ cornerIndex (m := 2) y = 2 ↔ y = 0
    rw [cornerIndex_quadrantTwo_eq_two_iff]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ rfl, h⟩⟩
  have hC : connectedComponentIn ({0} : Set (EuclideanQuadrant 2)) 0 = {0} :=
    Subset.antisymm (connectedComponentIn_subset _ _)
      (singleton_subset_iff.2 (mem_connectedComponentIn rfl))
  ext G
  show (∃ x ∈ {x : EuclideanQuadrant 2 | x.1 l = 0}, cornerIndex (m := 2) x = 2 ∧ G = closure
    (connectedComponentIn {y ∈ {x : EuclideanQuadrant 2 | x.1 l = 0} |
      cornerIndex (m := 2) y = 2} x)) ↔ G = {0}
  rw [hS]
  constructor
  · rintro ⟨x, -, hx, rfl⟩
    rw [(cornerIndex_quadrantTwo_eq_two_iff x).1 hx, hC, closure_singleton]
  · rintro rfl
    exact ⟨0, rfl, cornerIndex_quadrantTwo_zero, by rw [hC, closure_singleton]⟩

/-- The faces of an axis of the quadrant are the empty set and the corner. -/
theorem isFaceOfFace_quadrantTwo_axis_iff (l : Fin 2) (G : Set (EuclideanQuadrant 2)) :
    IsFaceOfFace (m := 2) (EuclideanQuadrant 2) {x | x.1 l = 0} G ↔ G = ∅ ∨ G = {0} := by
  constructor
  · rintro ⟨𝓖, h𝓖, -, rfl⟩
    rw [connectedFacesOfFace_quadrantTwo_axis] at h𝓖
    rcases subset_singleton_iff_eq.1 h𝓖 with rfl | rfl
    · exact Or.inl sUnion_empty
    · exact Or.inr (sUnion_singleton _)
  · rintro (rfl | rfl)
    · exact isFaceOfFace_empty _
    · exact isFaceOfFace_of_mem_connectedFacesOfFace
        (by rw [connectedFacesOfFace_quadrantTwo_axis]; rfl)

/-- The parametrisation of the `k`-th axis of the quadrant by the half-line. -/
def quadrantTwoAxis (k : Fin 2) (t : EuclideanQuadrant 1) : EuclideanQuadrant 2 :=
  ⟨EuclideanSpace.single k (t.1 0), fun i => by
    by_cases h : i = k
    · subst h
      simpa using t.2 0
    · simp [h]⟩

theorem quadrantTwoAxis_apply_self (k : Fin 2) (t : EuclideanQuadrant 1) :
    (quadrantTwoAxis k t).1 k = t.1 0 := by
  simp [quadrantTwoAxis]

theorem quadrantTwoAxis_apply_of_ne {k l : Fin 2} (h : k ≠ l) (t : EuclideanQuadrant 1) :
    (quadrantTwoAxis k t).1 l = 0 := by
  simp [quadrantTwoAxis, h.symm]

theorem quadrantTwoAxis_zero (k : Fin 2) : quadrantTwoAxis k 0 = 0 := by
  apply EuclideanQuadrant.ext
  ext i
  by_cases hi : k = i
  · subst hi
    rw [quadrantTwoAxis_apply_self]
    rfl
  · rw [quadrantTwoAxis_apply_of_ne hi]
    rfl

theorem injective_quadrantTwoAxis (k : Fin 2) : Function.Injective (quadrantTwoAxis k) := by
  intro s t h
  have h' := congrArg (fun y : EuclideanQuadrant 2 => y.1 k) h
  simp only [quadrantTwoAxis_apply_self] at h'
  apply EuclideanQuadrant.ext
  ext i
  rw [Subsingleton.elim i 0]
  exact h'

/-- The half-line parametrises the axis of the quadrant on which the other coordinate
vanishes. -/
theorem range_quadrantTwoAxis {k l : Fin 2} (h : k ≠ l) :
    range (quadrantTwoAxis k) = {x | x.1 l = 0} := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact quadrantTwoAxis_apply_of_ne h t
  · intro hy
    refine ⟨⟨EuclideanSpace.single 0 (y.1 k), fun i => ?_⟩, ?_⟩
    · rw [Subsingleton.elim i 0]
      simpa using y.2 k
    · apply EuclideanQuadrant.ext
      ext i
      rcases fin_two_eq_or h i with rfl | rfl
      · rw [quadrantTwoAxis_apply_self]
        simp
      · rw [quadrantTwoAxis_apply_of_ne h]
        exact hy.symm

/-- **The faces of a face are its faces as a manifold with corners.** Under the
parametrisation of an axis of the quadrant by the half-line `[0, ∞)`, the faces of the axis,
as a face of the quadrant, are the faces of the half-line: the empty set and the end point. -/
theorem isFaceOfFace_image_quadrantTwoAxis_iff (k : Fin 2) (F : Set (EuclideanQuadrant 1)) :
    IsFaceOfFace (m := 2) (EuclideanQuadrant 2) (range (quadrantTwoAxis k))
        (quadrantTwoAxis k '' F) ↔
      IsFace (m := 1) (EuclideanQuadrant 1) F := by
  have hl : ∃ l, k ≠ l := by
    fin_cases k
    exacts [⟨1, by decide⟩, ⟨0, by decide⟩]
  obtain ⟨l, hkl⟩ := hl
  rw [range_quadrantTwoAxis hkl, isFaceOfFace_quadrantTwo_axis_iff, isFace_quadrantOne_iff,
    image_eq_empty]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · rw [← quadrantTwoAxis_zero k, ← image_singleton] at h
    exact (injective_quadrantTwoAxis k).image_injective h
  · rw [h, image_singleton, quadrantTwoAxis_zero]

/-- An axis of the quadrant is not a face of itself. -/
theorem not_isFaceOfFace_quadrantTwo_axis_self (l : Fin 2) :
    ¬ IsFaceOfFace (m := 2) (EuclideanQuadrant 2) {x | x.1 l = 0} {x | x.1 l = 0} := by
  have hl : ∃ k, k ≠ l := by
    fin_cases l
    exacts [⟨1, by decide⟩, ⟨0, by decide⟩]
  obtain ⟨k, hk⟩ := hl
  have hmem : quadrantTwoRay k 1 ∈ {x : EuclideanQuadrant 2 | x.1 l = 0} :=
    (quadrantTwoRay_one_mem hk).1
  intro h
  rcases (isFaceOfFace_quadrantTwo_axis_iff l _).1 h with h | h
  · exact (h ▸ hmem : quadrantTwoRay k 1 ∈ (∅ : Set _))
  · have h1 : quadrantTwoRay k 1 ∈ ({0} : Set (EuclideanQuadrant 2)) := h ▸ hmem
    exact (quadrantTwoRay_one_mem hk).2 (mem_singleton_iff.1 h1 ▸ rfl)

/-- **The quadrant of the plane with its two axes is a ⟨2⟩-manifold.** -/
def facedStructureQuadrantTwo : FacedStructure (m := 2) (EuclideanQuadrant 2) 2 where
  face l := {x | x.1 l = 0}
  isManifoldWithFaces := FaceSanity.isManifoldWithFaces_quadrantTwo
  isFace := isFace_quadrantTwoFace
  iUnion_face := janichStructureQuadrantTwo.iUnion_face
  isFaceOfFace_inter i j hij := by
    rw [quadrantTwo_axis_inter_axis hij]
    exact ⟨(isFaceOfFace_quadrantTwo_axis_iff i _).2 (Or.inr rfl),
      (isFaceOfFace_quadrantTwo_axis_iff j _).2 (Or.inr rfl)⟩

theorem exists_facedStructure_quadrantTwo_face :
    ∃ J : FacedStructure (m := 2) (EuclideanQuadrant 2) 2, ∀ i, J.face i = {x | x.1 i = 0} :=
  ⟨facedStructureQuadrantTwo, fun _ => rfl⟩

/-- On the quadrant with its two axes the structure of ⟨2⟩-manifold and the Jänich structure
`janichStructureQuadrantTwo` have the same faces. -/
theorem toJanichStructure_facedStructureQuadrantTwo_face :
    facedStructureQuadrantTwo.toJanichStructure.face = janichStructureQuadrantTwo.face :=
  rfl

/-- The quadrant is not a ⟨1⟩-manifold: its boundary, the union of the two axes, is not a
face. -/
theorem isEmpty_facedStructure_quadrantTwo_one :
    IsEmpty (FacedStructure (m := 2) (EuclideanQuadrant 2) 1) :=
  ⟨fun J => isEmpty_janichStructure_quadrantTwo_one.false J.toJanichStructure⟩

/-- The quadrant with its two axes and the empty face is a ⟨3⟩-manifold. -/
theorem exists_facedStructure_quadrantTwo_three_face_empty :
    ∃ J : FacedStructure (m := 2) (EuclideanQuadrant 2) 3,
      J.face 0 = {x | x.1 0 = 0} ∧ J.face 1 = {x | x.1 1 = 0} ∧ J.face 2 = ∅ := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hc : ∀ l : Fin 2,
      IsFaceOfFace (m := 2) (EuclideanQuadrant 2) {x | x.1 l = 0} {0} :=
    fun l => (isFaceOfFace_quadrantTwo_axis_iff l _).2 (Or.inr rfl)
  refine ⟨{ face := ![{x | x.1 0 = 0}, {x | x.1 1 = 0}, ∅]
            isManifoldWithFaces := FaceSanity.isManifoldWithFaces_quadrantTwo
            isFace := ?_
            iUnion_face := ?_
            isFaceOfFace_inter := ?_ }, rfl, rfl, rfl⟩
  · intro i
    fin_cases i
    exacts [isFace_quadrantTwoFace 0, isFace_quadrantTwoFace 1, isFace_empty _]
  · rw [boundary_quadrant]
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      exacts [⟨0, hi⟩, ⟨1, hi⟩, absurd hi (notMem_empty x)]
    · rintro ⟨j, hj⟩
      rcases fin_two_eq_or h01 j with rfl | rfl
      exacts [⟨0, hj⟩, ⟨1, hj⟩]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · show IsFaceOfFace _ _ ({x : EuclideanQuadrant 2 | x.1 0 = 0} ∩ {x | x.1 1 = 0}) ∧
        IsFaceOfFace _ _ ({x : EuclideanQuadrant 2 | x.1 0 = 0} ∩ {x | x.1 1 = 0})
      rw [quadrantTwo_axis_inter_axis h01]
      exact ⟨hc 0, hc 1⟩
    · show IsFaceOfFace _ _ ({x : EuclideanQuadrant 2 | x.1 0 = 0} ∩ ∅) ∧
        IsFaceOfFace _ _ ({x : EuclideanQuadrant 2 | x.1 0 = 0} ∩ ∅)
      rw [inter_empty]
      exact ⟨isFaceOfFace_empty _, isFaceOfFace_empty _⟩
    · show IsFaceOfFace _ _ ({x : EuclideanQuadrant 2 | x.1 1 = 0} ∩ {x | x.1 0 = 0}) ∧
        IsFaceOfFace _ _ ({x : EuclideanQuadrant 2 | x.1 1 = 0} ∩ {x | x.1 0 = 0})
      rw [quadrantTwo_axis_inter_axis h01.symm]
      exact ⟨hc 1, hc 0⟩
    · exact absurd rfl hij
    · show IsFaceOfFace _ _ ({x : EuclideanQuadrant 2 | x.1 1 = 0} ∩ ∅) ∧
        IsFaceOfFace _ _ ({x : EuclideanQuadrant 2 | x.1 1 = 0} ∩ ∅)
      rw [inter_empty]
      exact ⟨isFaceOfFace_empty _, isFaceOfFace_empty _⟩
    · show IsFaceOfFace _ _ (∅ ∩ {x : EuclideanQuadrant 2 | x.1 0 = 0}) ∧
        IsFaceOfFace _ _ (∅ ∩ {x : EuclideanQuadrant 2 | x.1 0 = 0})
      rw [empty_inter]
      exact ⟨isFaceOfFace_empty _, isFaceOfFace_empty _⟩
    · show IsFaceOfFace _ _ (∅ ∩ {x : EuclideanQuadrant 2 | x.1 1 = 0}) ∧
        IsFaceOfFace _ _ (∅ ∩ {x : EuclideanQuadrant 2 | x.1 1 = 0})
      rw [empty_inter]
      exact ⟨isFaceOfFace_empty _, isFaceOfFace_empty _⟩
    · exact absurd rfl hij

/-! ### The teardrop -/

/-- **The teardrop is not an ⟨n⟩-manifold**, for any `n`: for a corner structure on the closed
disc with the depth function of the teardrop (`2` at one point `p` of the circle, `1` on the
rest of the circle, `0` inside) the circle is one connected face, which passes twice through
`p`, and the disc is not a manifold with faces. -/
theorem isEmpty_facedStructure_teardrop (p : FaceSanity.Disc) (hp : ‖p.1‖ = 1)
    [ChartedSpace (EuclideanQuadrant 2) FaceSanity.Disc]
    (hc : ∀ x : FaceSanity.Disc, cornerIndex (m := 2) x =
      if x = p then 2 else if ‖x.1‖ = 1 then 1 else 0) (n : ℕ) :
    IsEmpty (FacedStructure (m := 2) FaceSanity.Disc n) :=
  ⟨fun J => FaceSanity.teardrop_not p hp hc J.isManifoldWithFaces⟩

/-! ### A space that is not second countable -/

/-- The real numbers with the discrete topology: a space that is locally a point and is not
second countable, so not a manifold. -/
def DiscreteLine : Type := ℝ

instance : TopologicalSpace DiscreteLine := ⊥

instance : DiscreteTopology DiscreteLine := ⟨rfl⟩

instance : ChartedSpace (EuclideanQuadrant 0) DiscreteLine :=
  letI : Unique (EuclideanQuadrant 0) :=
    ⟨⟨0⟩, fun x => EuclideanQuadrant.ext _ _ (by ext i; exact i.elim0)⟩
  ChartedSpace.ofDiscreteTopology

/-- **An ⟨n⟩-manifold is second countable**: the discrete real line, which has no boundary and
in which no face can be listed, is not a ⟨0⟩-manifold, nor an ⟨n⟩-manifold for any `n`. -/
theorem isEmpty_facedStructure_discreteLine (n : ℕ) :
    IsEmpty (FacedStructure (m := 0) DiscreteLine n) :=
  ⟨fun J => by
    have := J.isManifoldWithFaces.2.1
    have hc : Countable DiscreteLine :=
      TopologicalSpace.separableSpace_iff_countable.1 inferInstance
    exact not_countable (α := ℝ) hc⟩

end ChartedSpace

end
