import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Zigzag

/-!
# Pasting cells of a pinned space along two simplices

Horizontal composition of cells between edges extends from one simplex of a pinned bisimplicial
space to two: cells from the two short sides of a triangle of one to those of a triangle of the
other have a composite between the long sides. It is functorial, associative and unital.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.paste`, with `paste_id`, `paste_comp`, `paste_assoc`
* `CobordismLow.DimensionTwo.DualPart.paste_degenerate_left`, `paste_degenerate_right`
* `CobordismLow.DimensionTwo.DualPart.paste_self`: on one simplex it is `IsPinned.hcomp`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace CobordismLow.DimensionTwo.DualPart

variable {W : SimplicialObject (SimplicialObject SSet.{u})} (hW : IsPinned W)
  {N M L : ℕ} {ω : levelPoint W N} {ω' : levelPoint W M} {ω'' : levelPoint W L}

section

variable {i j k : Fin (N + 1)} {i' j' k' : Fin (M + 1)}

/-- The composite between the long sides of two triangles of cells between their short sides. -/
noncomputable def paste (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j') (hjk' : j' ≤ k')
    (α : hW.Cell (edgeOf W ω i j) (edgeOf W ω' i' j'))
    (β : hW.Cell (edgeOf W ω j k) (edgeOf W ω' j' k')) :
    hW.Cell (edgeOf W ω i k) (edgeOf W ω' i' k') :=
  hW.face _ (IsPinned.levelMap_δ_one ω hij hjk) (IsPinned.levelMap_δ_one ω' hij' hjk')
    (hW.existsUnique_two (IsPinned.levelMap_δ_two ω i j k) (IsPinned.levelMap_δ_zero ω hij hjk)
      (IsPinned.levelMap_δ_two ω' i' j' k') (IsPinned.levelMap_δ_zero ω' hij' hjk') α
      β).exists.choose

variable {hij : i ≤ j} {hjk : j ≤ k} {hij' : i' ≤ j'} {hjk' : j' ≤ k'}
  {α : hW.Cell (edgeOf W ω i j) (edgeOf W ω' i' j')}
  {β : hW.Cell (edgeOf W ω j k) (edgeOf W ω' j' k')}

/-- A cell over the triangles has the composite of its short sides as long side. -/
theorem paste_eq_face (w : hW.Cell (triangleOf W ω i j k) (triangleOf W ω' i' j' k'))
    (h₂ : hW.face _ (IsPinned.levelMap_δ_two ω i j k) (IsPinned.levelMap_δ_two ω' i' j' k') w = α)
    (h₀ : hW.face _ (IsPinned.levelMap_δ_zero ω hij hjk) (IsPinned.levelMap_δ_zero ω' hij' hjk') w =
      β) :
    paste hW hij hjk hij' hjk' α β =
      hW.face _ (IsPinned.levelMap_δ_one ω hij hjk) (IsPinned.levelMap_δ_one ω' hij' hjk') w :=
  congrArg (hW.face _ _ _) ((hW.existsUnique_two (IsPinned.levelMap_δ_two ω i j k)
    (IsPinned.levelMap_δ_zero ω hij hjk) (IsPinned.levelMap_δ_two ω' i' j' k')
    (IsPinned.levelMap_δ_zero ω' hij' hjk') α β).unique
      (hW.existsUnique_two (IsPinned.levelMap_δ_two ω i j k)
        (IsPinned.levelMap_δ_zero ω hij hjk) (IsPinned.levelMap_δ_two ω' i' j' k')
        (IsPinned.levelMap_δ_zero ω' hij' hjk') α β).exists.choose_spec ⟨h₂, h₀⟩)

variable (hij hjk) in
/-- The composite of identities is the identity. -/
theorem paste_id : paste hW (ω := ω) (ω' := ω) hij hjk hij hjk (𝟙 _) (𝟙 _) = 𝟙 _ := by
  rw [paste_eq_face hW (𝟙 _) (hW.face_id _ _) (hW.face_id _ _), IsPinned.face_id]

/-- The interchange law. -/
theorem paste_comp {i'' j'' k'' : Fin (L + 1)} {hij'' : i'' ≤ j''} {hjk'' : j'' ≤ k''}
    {α' : hW.Cell (edgeOf W ω' i' j') (edgeOf W ω'' i'' j'')}
    {β' : hW.Cell (edgeOf W ω' j' k') (edgeOf W ω'' j'' k'')} :
    paste hW hij hjk hij' hjk' α β ≫ paste hW hij' hjk' hij'' hjk'' α' β' =
      paste hW hij hjk hij'' hjk'' (α ≫ α') (β ≫ β') := by
  obtain ⟨w, ⟨hw₂, hw₀⟩, -⟩ := hW.existsUnique_two (IsPinned.levelMap_δ_two ω i j k)
    (IsPinned.levelMap_δ_zero ω hij hjk) (IsPinned.levelMap_δ_two ω' i' j' k')
    (IsPinned.levelMap_δ_zero ω' hij' hjk') α β
  obtain ⟨w', ⟨hw₂', hw₀'⟩, -⟩ := hW.existsUnique_two (IsPinned.levelMap_δ_two ω' i' j' k')
    (IsPinned.levelMap_δ_zero ω' hij' hjk') (IsPinned.levelMap_δ_two ω'' i'' j'' k'')
    (IsPinned.levelMap_δ_zero ω'' hij'' hjk'') α' β'
  rw [paste_eq_face hW w hw₂ hw₀, paste_eq_face hW w' hw₂' hw₀',
    paste_eq_face hW (α := α ≫ α') (β := β ≫ β') (w ≫ w')]
  · exact (hW.face_comp _ _ _ _ _ _).symm
  · rw [hW.face_comp _ _ (IsPinned.levelMap_δ_two ω' i' j' k'), hw₂, hw₂']
  · rw [hW.face_comp _ _ (IsPinned.levelMap_δ_zero ω' hij' hjk'), hw₀, hw₀']

/-- Composites of invertible cells are invertible. -/
theorem isIso_paste [IsIso α] [IsIso β] : IsIso (paste hW hij hjk hij' hjk' α β) :=
  ⟨paste hW hij' hjk' hij hjk (inv α) (inv β),
    by rw [paste_comp, IsIso.hom_inv_id, IsIso.hom_inv_id, paste_id],
    by rw [paste_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, paste_id]⟩

end

/-- The tetrahedron on four vertices has the named edges and triangles. -/
theorem tetrahedron_faces (ω : levelPoint W N) {i j k l : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k)
    (hkl : k ≤ l) :
    levelMap (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
        (levelMap (IsPinned.tetrahedronMap i j k l) ω) = edgeOf W ω i j ∧
      levelMap (SimplexCategory.δ (0 : Fin 4)) (levelMap (IsPinned.tetrahedronMap i j k l) ω) =
        triangleOf W ω j k l ∧
      levelMap (SimplexCategory.δ (1 : Fin 4)) (levelMap (IsPinned.tetrahedronMap i j k l) ω) =
        triangleOf W ω i k l ∧
      levelMap (SimplexCategory.δ (2 : Fin 4)) (levelMap (IsPinned.tetrahedronMap i j k l) ω) =
        triangleOf W ω i j l ∧
      levelMap (SimplexCategory.δ (3 : Fin 4)) (levelMap (IsPinned.tetrahedronMap i j k l) ω) =
        triangleOf W ω i j k := by
  have hik := hij.trans hjk
  have hjl := hjk.trans hkl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine IsPinned.levelMap_levelMap ?_ ω
    ext q
    fin_cases q <;>
      simp [IsPinned.tetrahedronMap, SimplexCategory.mkHom, SimplexCategory.δ,
        SimplexCategory.mkOfLe, SimplexCategory.mkOfLeComp, sup_of_le_right hij,
        sup_of_le_right hjk, sup_of_le_right hkl, sup_of_le_right hik, sup_of_le_right hjl] <;>
      rfl

/-- Pasting is associative. -/
theorem paste_assoc {i j k l : Fin (N + 1)} {i' j' k' l' : Fin (M + 1)} (hij : i ≤ j)
    (hjk : j ≤ k) (hkl : k ≤ l) (hij' : i' ≤ j') (hjk' : j' ≤ k') (hkl' : k' ≤ l')
    (α : hW.Cell (edgeOf W ω i j) (edgeOf W ω' i' j'))
    (β : hW.Cell (edgeOf W ω j k) (edgeOf W ω' j' k'))
    (γ : hW.Cell (edgeOf W ω k l) (edgeOf W ω' k' l')) :
    paste hW (hij.trans hjk) hkl (hij'.trans hjk') hkl' (paste hW hij hjk hij' hjk' α β) γ =
      paste hW hij (hjk.trans hkl) hij' (hjk'.trans hkl') α
        (paste hW hjk hkl hjk' hkl' β γ) := by
  obtain ⟨w, ⟨hw₂, hw₀⟩, -⟩ := hW.existsUnique_two (IsPinned.levelMap_δ_two ω j k l)
    (IsPinned.levelMap_δ_zero ω hjk hkl) (IsPinned.levelMap_δ_two ω' j' k' l')
    (IsPinned.levelMap_δ_zero ω' hjk' hkl') β γ
  obtain ⟨f, s₀, s₁, s₂, s₃⟩ := tetrahedron_faces ω hij hjk hkl
  obtain ⟨f', s₀', s₁', s₂', s₃'⟩ := tetrahedron_faces ω' hij' hjk' hkl'
  obtain ⟨V, hV, hV₀⟩ := hW.exists_three f s₀ f' s₀' α w
  have e₃ : paste hW hij hjk hij' hjk' α β =
      hW.face _ (IsPinned.levelMap_δ_one ω hij hjk) (IsPinned.levelMap_δ_one ω' hij' hjk')
        (hW.face _ s₃ s₃' V) := by
    refine paste_eq_face hW _ (Eq.trans ?_ hV) ?_
    · apply HoPoint.arrow_injective
      rw [IsPinned.arrow_face, IsPinned.arrow_face, IsPinned.arrow_face, HoArrow.map_map,
        ← Functor.map_comp, ← op_comp]
      congr 3
      ext q
      fin_cases q <;> rfl
    · refine Eq.trans (hW.face_face_eq _ _ (SimplexCategory.δ (0 : Fin 4))
        (SimplexCategory.δ (2 : Fin 3)) (by ext q; fin_cases q <;> rfl) _ _ _ _ s₀ s₀'
        (IsPinned.levelMap_δ_two ω j k l) (IsPinned.levelMap_δ_two ω' j' k' l') V) ?_
      rw [hV₀, hw₂]
  rw [paste_eq_face hW (α := paste hW hij hjk hij' hjk' α β) (β := γ) (hW.face _ s₁ s₁' V),
    paste_eq_face hW (α := α) (β := paste hW hjk hkl hjk' hkl' β γ) (hW.face _ s₂ s₂' V)]
  · exact hW.face_face_eq _ _ _ _ (by ext q; fin_cases q <;> rfl) _ _ _ _ _ _ _ _ V
  · refine Eq.trans ?_ hV
    apply HoPoint.arrow_injective
    rw [IsPinned.arrow_face, IsPinned.arrow_face, IsPinned.arrow_face, HoArrow.map_map,
      ← Functor.map_comp, ← op_comp]
    congr 3
    ext q
    fin_cases q <;> rfl
  · refine (hW.face_face_eq _ _ (SimplexCategory.δ (0 : Fin 4)) (SimplexCategory.δ (1 : Fin 3))
      (by ext q; fin_cases q <;> rfl) _ _ _ _ s₀ s₀'
      (IsPinned.levelMap_δ_one ω hjk hkl) (IsPinned.levelMap_δ_one ω' hjk' hkl') V).trans ?_
    rw [hV₀, ← paste_eq_face hW w hw₂ hw₀]
  · rw [e₃]
    exact hW.face_face_eq _ _ _ _ (by ext q; fin_cases q <;> rfl) _ _ _ _ _ _ _ _ V
  · refine (hW.face_face_eq _ _ (SimplexCategory.δ (0 : Fin 4)) (SimplexCategory.δ (0 : Fin 3))
      (by ext q; fin_cases q <;> rfl) _ _ _ _ s₀ s₀'
      (IsPinned.levelMap_δ_zero ω hjk hkl) (IsPinned.levelMap_δ_zero ω' hjk' hkl') V).trans ?_
    rw [hV₀, hw₀]

/-- The degenerate edge at a vertex. -/
theorem levelMap_σ_vertex (ω : levelPoint W N) (i : Fin (N + 1)) :
    levelMap (SimplexCategory.σ (0 : Fin 1))
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω) = edgeOf W ω i i := by
  refine IsPinned.levelMap_levelMap ?_ ω
  ext q
  fin_cases q <;> simp [SimplexCategory.mkOfLe, SimplexCategory.σ]

/-- The cell between degenerate edges on a cell between their vertices. -/
noncomputable def vertexCell (i : Fin (N + 1)) (i' : Fin (M + 1))
    (κ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋M⦌ i') ω')) :
    hW.Cell (edgeOf W ω i i) (edgeOf W ω' i' i') :=
  hW.face _ (levelMap_σ_vertex ω i) (levelMap_σ_vertex ω' i') κ

/-- Pasting with a degenerate cell on the left changes nothing. -/
theorem paste_degenerate_left {i k : Fin (N + 1)} {i' k' : Fin (M + 1)} (hik : i ≤ k)
    (hik' : i' ≤ k') (κ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋M⦌ i') ω'))
    (β : hW.Cell (edgeOf W ω i k) (edgeOf W ω' i' k')) :
    paste hW le_rfl hik le_rfl hik' (vertexCell hW i i' κ) β = β := by
  have h : ∀ {N : ℕ} (ω : levelPoint W N) {i k : Fin (N + 1)}, i ≤ k →
      levelMap (SimplexCategory.σ (0 : Fin 2)) (edgeOf W ω i k) = triangleOf W ω i i k := by
    intro N ω i k hik
    refine IsPinned.levelMap_levelMap ?_ ω
    ext q
    fin_cases q <;>
      simp [SimplexCategory.mkOfLe, SimplexCategory.mkOfLeComp, SimplexCategory.σ,
        sup_of_le_right hik]
  rw [paste_eq_face hW (hW.face _ (h ω hik) (h ω' hik') β)]
  · apply HoPoint.arrow_injective
    rw [IsPinned.arrow_face, IsPinned.arrow_face, HoArrow.map_map, ← Functor.map_comp, ← op_comp,
      show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by
        ext q; fin_cases q <;> rfl, op_id, CategoryTheory.Functor.map_id]
    exact HoPoint.map_id_arrow_eq _
  · rw [hW.cell_zero_eq κ (hW.face _ (IsPinned.levelMap_edge_vertex ω hik).1
      (IsPinned.levelMap_edge_vertex ω' hik').1 β)]
    exact hW.face_face_eq _ _ _ _ (by ext q; fin_cases q <;> rfl) _ _ _ _ _ _ _ _ β
  · apply HoPoint.arrow_injective
    rw [IsPinned.arrow_face, IsPinned.arrow_face, HoArrow.map_map, ← Functor.map_comp, ← op_comp,
      show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by
        ext q; fin_cases q <;> rfl, op_id, CategoryTheory.Functor.map_id]
    exact HoPoint.map_id_arrow_eq _

/-- Pasting with a degenerate cell on the right changes nothing. -/
theorem paste_degenerate_right {i k : Fin (N + 1)} {i' k' : Fin (M + 1)} (hik : i ≤ k)
    (hik' : i' ≤ k') (κ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ k) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋M⦌ k') ω'))
    (α : hW.Cell (edgeOf W ω i k) (edgeOf W ω' i' k')) :
    paste hW hik le_rfl hik' le_rfl α (vertexCell hW k k' κ) = α := by
  have h : ∀ {N : ℕ} (ω : levelPoint W N) {i k : Fin (N + 1)}, i ≤ k →
      levelMap (SimplexCategory.σ (1 : Fin 2)) (edgeOf W ω i k) = triangleOf W ω i k k := by
    intro N ω i k hik
    refine IsPinned.levelMap_levelMap ?_ ω
    ext q
    fin_cases q <;>
      simp [SimplexCategory.mkOfLe, SimplexCategory.mkOfLeComp, SimplexCategory.σ,
        sup_of_le_right hik] <;>
      rfl
  rw [paste_eq_face hW (hW.face _ (h ω hik) (h ω' hik') α)]
  · apply HoPoint.arrow_injective
    rw [IsPinned.arrow_face, IsPinned.arrow_face, HoArrow.map_map, ← Functor.map_comp, ← op_comp,
      show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by
        ext q; fin_cases q <;> rfl, op_id, CategoryTheory.Functor.map_id]
    exact HoPoint.map_id_arrow_eq _
  · apply HoPoint.arrow_injective
    rw [IsPinned.arrow_face, IsPinned.arrow_face, HoArrow.map_map, ← Functor.map_comp, ← op_comp,
      show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by
        ext q; fin_cases q <;> rfl, op_id, CategoryTheory.Functor.map_id]
    exact HoPoint.map_id_arrow_eq _
  · rw [hW.cell_zero_eq κ (hW.face _ (IsPinned.levelMap_edge_vertex ω hik).2
      (IsPinned.levelMap_edge_vertex ω' hik').2 α)]
    exact hW.face_face_eq _ _ _ _ (by ext q; fin_cases q <;> rfl) _ _ _ _ _ _ _ _ α

/-- On one simplex pasting is horizontal composition. -/
theorem paste_self {i j k i' j' k' : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j')
    (hjk' : j' ≤ k') (α : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j'))
    (β : hW.Cell (edgeOf W ω j k) (edgeOf W ω j' k')) :
    paste hW hij hjk hij' hjk' α β = hW.hcomp hij hjk hij' hjk' α β :=
  paste_eq_face hW _ hW.face_fillTriangle.1 hW.face_fillTriangle.2

end CobordismLow.DimensionTwo.DualPart
