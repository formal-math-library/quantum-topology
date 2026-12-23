import Canon.Lemmas.Autonomous.ListTensorCongr
import Canon.Lemmas.BordismPresentation.StringNet.Cells.DualPaths

/-!
# The data of a dual graph

The vertices at the chosen points of the polygons and the paths across the edges, with given
colours: the data of a coloured graph and its laws, the discs at the vertices apart.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- A numbering of the faces. -/
noncomputable def faceNumber (M : CombinatorialMapB D V E F) : F ≃ Fin (Nat.card F) :=
  haveI : Finite F := Finite.of_surjective _ M.face_surjective
  Finite.equivFin F

/-- A numbering of the edges. -/
noncomputable def edgeNumber (M : CombinatorialMapB D V E F) : E ≃ Fin (Nat.card E) :=
  haveI : Finite E := Finite.of_surjective _ M.edge_surjective
  Finite.equivFin E

/-- The positive dart of an edge. -/
noncomputable def positiveDart (o : _root_.StringNet.Orientation M) (e : E) : D :=
  if o.1 (M.edge_surjective e).choose then (M.edge_surjective e).choose
  else M.flip (M.edge_surjective e).choose

/-- The positive dart of an edge is a positive dart of it. -/
theorem positiveDart_spec (o : _root_.StringNet.Orientation M) (e : E) :
    M.edge (positiveDart o e) = e ∧ o.1 (positiveDart o e) = true := by
  have he := (M.edge_surjective e).choose_spec
  rw [positiveDart]
  split_ifs with h
  · exact ⟨he, h⟩
  · refine ⟨?_, by rw [o.2]; simpa using h⟩
    exact ((M.edge_eq_iff _ _).2 (.inr rfl)).symm.trans he

/-- A dart is determined by its edge and its sign. -/
theorem dart_eq_of_edge_eq (o : _root_.StringNet.Orientation M) {d d' : D}
    (he : M.edge d = M.edge d') (ho : o.1 d = o.1 d') : d = d' := by
  rcases (M.edge_eq_iff d d').1 he with h | h
  · exact h.symm
  · rw [h, o.2] at ho
    exact absurd ho (by cases o.1 d <;> decide)

/-- A dart is the positive dart of its edge or the opposite of it. -/
theorem positiveDart_edge (o : _root_.StringNet.Orientation M) (d : D) :
    positiveDart o (M.edge d) = if o.1 d then d else M.flip d := by
  obtain ⟨h1, h2⟩ := positiveDart_spec o (M.edge d)
  split_ifs with h
  · exact dart_eq_of_edge_eq o h1 (h2.trans h.symm)
  · refine dart_eq_of_edge_eq o (h1.trans ((M.edge_eq_iff _ _).2 (.inr rfl))) ?_
    rw [h2, o.2]
    simpa using h

/-- The half-edge of a dual graph across a dart. -/
noncomputable abbrev dualHalfEdge (o : _root_.StringNet.Orientation M) (d : D) :
    Fin (Nat.card E) × Bool :=
  (edgeNumber M (M.edge d), o.1 d)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (P : DualPlaces M) (Δ : CellDecomposition σ M base) (o : _root_.StringNet.Orientation M)
  (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f)

omit P in
/-- The word of the half-edges at a face is the word of the face. -/
theorem dualWord_eq (f : F) :
    lineObj (((_root_.StringNet.walk M (base.1 f)).map (dualHalfEdge o)).map
      fun a => (X ((edgeNumber M).symm a.1), a.2)) =
      _root_.StringNet.boundaryWord M o base.1 X f :=
  listObj_eq_of_map_eq (by simp [Function.comp_def])

/-- The data of the dual graph drawn at the given places. -/
noncomputable def DualPlaces.dualData : GraphData C S where
  numVertices := Nat.card F
  numEdges := Nat.card E
  vertex i := Δ.cell ((faceNumber M).symm i) (P.apex ((faceNumber M).symm i))
  edge i := P.crossPath Δ (positiveDart o ((edgeNumber M).symm i))
  source i := faceNumber M (M.face (positiveDart o ((edgeNumber M).symm i)))
  target i := faceNumber M (M.face (M.flip (positiveDart o ((edgeNumber M).symm i))))
  colour i := X ((edgeNumber M).symm i)
  halfEdges i := (_root_.StringNet.walk M (base.1 ((faceNumber M).symm i))).map (dualHalfEdge o)
  vertexColour i := ψ ((faceNumber M).symm i) ≫ eqToHom (dualWord_eq o X _).symm

/-- The half-edge across a dart runs along the crossing path of that dart. -/
theorem DualPlaces.germ_dualHalfEdge (d : D) (t : ℝ) :
    (P.dualData Δ o X ψ).germ (dualHalfEdge o d) t = P.crossPath Δ d t := by
  show P.crossPath Δ (positiveDart o ((edgeNumber M).symm (edgeNumber M (M.edge d))))
    (cond (o.1 d) t (1 - t)) = _
  rw [Equiv.symm_apply_apply, positiveDart_edge]
  cases h : o.1 d
  · simp [P.crossPath_flip]
  · simp

/-- An inner time of a crossing path is a time of one of its two segments. -/
theorem DualPlaces.exists_halfPath_eq (d : D) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ x s, s ∈ Ioc (0 : ℝ) 1 ∧ P.crossPath Δ d t = P.halfPath Δ x s ∧
      (x = d ∧ t = s / 2 ∨ x = M.flip d ∧ t = 1 - s / 2 ∧ s < 1) := by
  by_cases h : t ≤ 1 / 2
  · exact ⟨d, 2 * t, ⟨by linarith [ht.1], by linarith⟩, by rw [DualPlaces.crossPath, if_pos h],
      .inl ⟨rfl, by ring⟩⟩
  · exact ⟨M.flip d, 2 - 2 * t, ⟨by linarith [ht.2], by linarith⟩,
      by rw [DualPlaces.crossPath, if_neg h], .inr ⟨rfl, by ring, by linarith⟩⟩

/-- A vertex is the start of a segment. -/
theorem DualPlaces.vertex_eq_halfPath (i : Fin (P.dualData Δ o X ψ).numVertices) :
    (P.dualData Δ o X ψ).vertex i =
      P.halfPath Δ (base.1 ((faceNumber M).symm i)) 0 := by
  rw [P.halfPath_zero, base.2]
  rfl

/-- The vertices differ. -/
theorem DualPlaces.vertex_injective : Function.Injective (P.dualData Δ o X ψ).vertex := by
  intro i i' h
  refine (faceNumber M).symm.injective ?_
  by_contra hne
  exact Δ.cell_disjoint _ _ hne _ (P.apex_mem _) _ (P.apex_mem _) h

/-- The vertices avoid the vertices of the decomposition. -/
theorem DualPlaces.vertex_mem (i : Fin (P.dualData Δ o X ψ).numVertices) :
    (P.dualData Δ o X ψ).vertex i ∈ (range Δ.point)ᶜ := by
  rw [P.vertex_eq_halfPath]
  exact P.halfPath_notMem_point Δ _ ⟨le_rfl, zero_le_one⟩

/-- An edge starts at its source. -/
theorem DualPlaces.edge_zero (i : Fin (P.dualData Δ o X ψ).numEdges) :
    (P.dualData Δ o X ψ).edge i 0 =
      (P.dualData Δ o X ψ).vertex ((P.dualData Δ o X ψ).source i) := by
  simp [DualPlaces.dualData, DualPlaces.crossPath, P.halfPath_zero]

/-- An edge ends at its target. -/
theorem DualPlaces.edge_one (i : Fin (P.dualData Δ o X ψ).numEdges) :
    (P.dualData Δ o X ψ).edge i 1 =
      (P.dualData Δ o X ψ).vertex ((P.dualData Δ o X ψ).target i) := by
  show P.crossPath Δ _ 1 = Δ.cell _ (P.apex _)
  rw [DualPlaces.crossPath, if_neg (by norm_num), show (2 : ℝ) - 2 * 1 = 0 by norm_num,
    P.halfPath_zero]
  simp [DualPlaces.dualData]

/-- An edge does not meet itself. -/
theorem DualPlaces.edge_injOn (i : Fin (P.dualData Δ o X ψ).numEdges) :
    InjOn ((P.dualData Δ o X ψ).edge i) (Ioo 0 1) := by
  intro t ht t' ht' h
  obtain ⟨x, s, hs, hx, hxt⟩ := P.exists_halfPath_eq Δ (positiveDart o ((edgeNumber M).symm i)) ht
  obtain ⟨x', s', hs', hx', hxt'⟩ :=
    P.exists_halfPath_eq Δ (positiveDart o ((edgeNumber M).symm i)) ht'
  change P.crossPath Δ _ t = P.crossPath Δ _ t' at h
  rw [hx, hx'] at h
  obtain ⟨rfl, hor⟩ := P.halfPath_eq Δ hs (Ioc_subset_Icc_self hs') h
  set d := positiveDart o ((edgeNumber M).symm i)
  rcases hxt with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hs1⟩ <;>
    rcases hxt' with ⟨e', rfl⟩ | ⟨e', rfl, hs1'⟩
  · rfl
  · rcases hor with hd | ⟨rfl, -⟩
    · exact absurd (hd.trans e').symm (M.flip_ne _)
    · exact absurd hs1' (lt_irrefl 1)
  · rcases hor with hd | ⟨rfl, -⟩
    · exact absurd (hd.trans e') (M.flip_ne _)
    · exact absurd hs1 (lt_irrefl 1)
  · rfl

/-- An edge avoids the vertices. -/
theorem DualPlaces.edge_mem (i : Fin (P.dualData Δ o X ψ).numEdges) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (P.dualData Δ o X ψ).edge i t ∈
      (range Δ.point)ᶜ \ range (P.dualData Δ o X ψ).vertex := by
  obtain ⟨x, s, hs, hx, -⟩ := P.exists_halfPath_eq Δ (positiveDart o ((edgeNumber M).symm i)) ht
  refine ⟨show P.crossPath Δ _ t ∉ _ by
    rw [hx]; exact P.halfPath_notMem_point Δ x (Ioc_subset_Icc_self hs), ?_⟩
  rintro ⟨j, hj⟩
  rw [P.vertex_eq_halfPath] at hj
  have := (P.halfPath_eq Δ hs ⟨le_rfl, zero_le_one⟩ (hx.symm.trans hj.symm)).1
  linarith [hs.1]

/-- Two edges do not meet. -/
theorem DualPlaces.edge_disjoint (i i' : Fin (P.dualData Δ o X ψ).numEdges) (hne : i ≠ i') {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {t' : ℝ} (ht' : t' ∈ Ioo (0 : ℝ) 1) :
    (P.dualData Δ o X ψ).edge i t ≠ (P.dualData Δ o X ψ).edge i' t' := by
  intro h
  obtain ⟨x, s, hs, hx, hxt⟩ := P.exists_halfPath_eq Δ (positiveDart o ((edgeNumber M).symm i)) ht
  obtain ⟨x', s', hs', hx', hxt'⟩ :=
    P.exists_halfPath_eq Δ (positiveDart o ((edgeNumber M).symm i')) ht'
  have he : ∀ (j : Fin (Nat.card E)) (y : D), y = positiveDart o ((edgeNumber M).symm j) ∨
      y = M.flip (positiveDart o ((edgeNumber M).symm j)) →
      M.edge y = (edgeNumber M).symm j := by
    rintro j y (rfl | rfl)
    · exact (positiveDart_spec o _).1
    · exact ((M.edge_eq_iff _ _).2 (.inr rfl)).symm.trans (positiveDart_spec o _).1
  have h1 := he i x (hxt.imp And.left And.left)
  have h2 := he i' x' (hxt'.imp And.left And.left)
  change P.crossPath Δ _ t = P.crossPath Δ _ t' at h
  rw [hx, hx'] at h
  refine hne ((edgeNumber M).symm.injective ?_)
  rw [← h1, ← h2]
  rcases (P.halfPath_eq Δ hs (Ioc_subset_Icc_self hs') h).2 with rfl | ⟨-, rfl⟩
  · rfl
  · exact (M.edge_eq_iff _ _).2 (.inr rfl)

omit P Δ X ψ in
/-- The half-edges at a face are listed once. -/
theorem nodup_dualHalfEdges (f : F) :
    ((_root_.StringNet.walk M (base.1 f)).map (dualHalfEdge o)).Nodup :=
  (_root_.StringNet.nodup_walk M _).map fun _ _ h =>
    dart_eq_of_edge_eq o ((edgeNumber M).injective (congrArg Prod.fst h)) (congrArg Prod.snd h)

/-- The half-edges at a vertex are the starts and ends there. -/
theorem DualPlaces.mem_halfEdges (i : Fin (P.dualData Δ o X ψ).numVertices)
    (a : Fin (P.dualData Δ o X ψ).numEdges × Bool) :
    a ∈ (P.dualData Δ o X ψ).halfEdges i ↔
      cond a.2 ((P.dualData Δ o X ψ).source a.1 = i) ((P.dualData Δ o X ψ).target a.1 = i) := by
  obtain ⟨j, b⟩ := a
  suffices key : ∀ (i : Fin (Nat.card F)) (j : Fin (Nat.card E)),
      ((j, b) ∈ (_root_.StringNet.walk M (base.1 ((faceNumber M).symm i))).map (dualHalfEdge o) ↔
        cond b (faceNumber M (M.face (positiveDart o ((edgeNumber M).symm j))) = i)
          (faceNumber M (M.face (M.flip (positiveDart o ((edgeNumber M).symm j)))) = i)) from
    key i j
  clear i j
  intro i j
  obtain ⟨he, ho⟩ := positiveDart_spec o ((edgeNumber M).symm j)
  set d := positiveDart o ((edgeNumber M).symm j) with hd
  rw [List.mem_map]
  simp only [dualHalfEdge, Prod.mk.injEq,
    _root_.StringNet.mem_walk_base_iff M base.2, ← Equiv.eq_symm_apply (edgeNumber M)]
  constructor
  · rintro ⟨x, hx, hxe, rfl⟩
    have hxd := positiveDart_edge o x
    rw [hxe, ← hd] at hxd
    cases h : o.1 x <;> simp [h] at hxd <;>
      simp [hxd, hx, M.flip_flip]
  · intro h
    cases b
    · simp only [cond_false] at h
      refine ⟨M.flip d, ?_, ((M.edge_eq_iff _ _).2 (.inr rfl)).symm.trans he, by rw [o.2, ho]; rfl⟩
      rw [← h, Equiv.symm_apply_apply]
    · simp only [cond_true] at h
      exact ⟨d, by rw [← h, Equiv.symm_apply_apply], he, ho⟩

end BordismPresentation.StringNets
