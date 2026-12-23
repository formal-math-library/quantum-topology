import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Zigzag

/-!
# Transport of triangle identities along cells of 4-simplices

An invertible cell between two 4-simplices of a pinned bisimplicial space restricts to invertible
cells between their edges, which commute with horizontal composition.  So conjugating the
identifications, the unit and the counit keeps the triangle identities.

## Main definitions and results

* `HigherCat.Bridge.IsPinned.edgeCell`: the cell between the edges.
* `HigherCat.Bridge.IsPinned.hcomp_natural`
* `HigherCat.Bridge.IsPinned.IsTriangleData.transport`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge.IsPinned

variable {W : SimplicialObject (SimplicialObject SSet.{u})} (hW : IsPinned W) {N : ℕ}

variable {ω ω' : levelPoint W N} (Θ : hW.Cell ω ω')

/-- The edge of a simplex is the image along its operator. -/
theorem levelMap_edgeMap (x : levelPoint W N) (i j : Fin (N + 1)) :
    levelMap (SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left) x = edgeOf W x i j := rfl

/-- The triangle of a simplex is the image along its operator. -/
theorem levelMap_triangleMap (x : levelPoint W N) (i j k : Fin (N + 1)) :
    levelMap (SimplexCategory.mkOfLeComp i (i ⊔ j) (i ⊔ j ⊔ k) le_sup_left le_sup_left) x =
      triangleOf W x i j k := rfl

/-- The cell between the edges of two simplices given by a cell between the simplices. -/
noncomputable def edgeCell (i j : Fin (N + 1)) : hW.Cell (edgeOf W ω i j) (edgeOf W ω' i j) :=
  hW.face _ (levelMap_edgeMap ω i j) (levelMap_edgeMap ω' i j) Θ

/-- The cell between the triangles of two simplices given by a cell between the simplices. -/
noncomputable def triangleFace (i j k : Fin (N + 1)) :
    hW.Cell (triangleOf W ω i j k) (triangleOf W ω' i j k) :=
  hW.face _ (levelMap_triangleMap ω i j k) (levelMap_triangleMap ω' i j k) Θ

instance [IsIso Θ] (i j : Fin (N + 1)) : IsIso (hW.edgeCell Θ i j) :=
  hW.isIso_face _ _ _ Θ

variable {i j k i' j' k' : Fin (N + 1)} {hij : i ≤ j} {hjk : j ≤ k} {hij' : i' ≤ j'}
  {hjk' : j' ≤ k'}

/-- The cell between triangles given by a cell between the simplices has the cells between the
edges as sides. -/
theorem face_triangleFace (φ : ⦋1⦌ ⟶ ⦋2⦌) (p q r i j : Fin (N + 1))
    (e : φ ≫ SimplexCategory.mkOfLeComp p (p ⊔ q) (p ⊔ q ⊔ r) le_sup_left le_sup_left =
      SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left)
    (hx : levelMap φ (triangleOf W ω p q r) = edgeOf W ω i j)
    (hy : levelMap φ (triangleOf W ω' p q r) = edgeOf W ω' i j) :
    hW.face φ hx hy (hW.triangleFace Θ p q r) = hW.edgeCell Θ i j := by
  apply HoPoint.arrow_injective
  rw [arrow_face, triangleFace, arrow_face, edgeCell, arrow_face, HoArrow.map_map,
    ← Functor.map_comp, ← op_comp, e]

/-- Horizontal composition is natural in the simplex. -/
theorem hcomp_natural {α : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j')}
    {α' : hW.Cell (edgeOf W ω' i j) (edgeOf W ω' i' j')}
    {β : hW.Cell (edgeOf W ω j k) (edgeOf W ω j' k')}
    {β' : hW.Cell (edgeOf W ω' j k) (edgeOf W ω' j' k')}
    (hα : α ≫ hW.edgeCell Θ i' j' = hW.edgeCell Θ i j ≫ α')
    (hβ : β ≫ hW.edgeCell Θ j' k' = hW.edgeCell Θ j k ≫ β') :
    hW.hcomp hij hjk hij' hjk' α β ≫ hW.edgeCell Θ i' k' =
      hW.edgeCell Θ i k ≫ hW.hcomp hij hjk hij' hjk' α' β' := by
  have e₂ : ∀ i j k : Fin (N + 1), SimplexCategory.δ (2 : Fin 3) ≫
      SimplexCategory.mkOfLeComp i (i ⊔ j) (i ⊔ j ⊔ k) le_sup_left le_sup_left =
      SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left := fun i j k => by
    ext q; fin_cases q <;> rfl
  have e₀ : ∀ {i j k : Fin (N + 1)}, i ≤ j → j ≤ k → SimplexCategory.δ (0 : Fin 3) ≫
      SimplexCategory.mkOfLeComp i (i ⊔ j) (i ⊔ j ⊔ k) le_sup_left le_sup_left =
      SimplexCategory.mkOfLe j (j ⊔ k) le_sup_left := fun {i j k} h h' => by
    ext q
    fin_cases q <;> simp [SimplexCategory.δ, SimplexCategory.mkOfLeComp, SimplexCategory.mkOfLe,
      sup_of_le_right h, sup_of_le_right h']
  have e₁ : ∀ {i j k : Fin (N + 1)}, i ≤ j → j ≤ k → SimplexCategory.δ (1 : Fin 3) ≫
      SimplexCategory.mkOfLeComp i (i ⊔ j) (i ⊔ j ⊔ k) le_sup_left le_sup_left =
      SimplexCategory.mkOfLe i (i ⊔ k) le_sup_left := fun {i j k} h h' => by
    ext q
    fin_cases q <;> simp [SimplexCategory.δ, SimplexCategory.mkOfLeComp, SimplexCategory.mkOfLe,
      sup_of_le_right h, sup_of_le_right h', sup_of_le_right (h.trans h')]
  have key : hW.fillTriangle hij hjk hij' hjk' α β ≫ hW.triangleFace Θ i' j' k' =
      hW.triangleFace Θ i j k ≫ hW.fillTriangle hij hjk hij' hjk' α' β' := by
    refine (hW.existsUnique_two (levelMap_δ_two ω i j k) (levelMap_δ_zero ω hij hjk)
      (levelMap_δ_two ω' i' j' k') (levelMap_δ_zero ω' hij' hjk')
      (α ≫ hW.edgeCell Θ i' j') (β ≫ hW.edgeCell Θ j' k')).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rw [hW.face_comp _ _ (levelMap_δ_two ω i' j' k'), hW.face_fillTriangle.1,
        hW.face_triangleFace Θ _ _ _ _ _ _ (e₂ i' j' k')]
    · rw [hW.face_comp _ _ (levelMap_δ_zero ω hij' hjk'), hW.face_fillTriangle.2,
        hW.face_triangleFace Θ _ _ _ _ _ _ (e₀ hij' hjk')]
    · rw [hW.face_comp _ _ (levelMap_δ_two ω' i j k), hW.face_fillTriangle.1,
        hW.face_triangleFace Θ _ _ _ _ _ _ (e₂ i j k), hα]
    · rw [hW.face_comp _ _ (levelMap_δ_zero ω' hij hjk), hW.face_fillTriangle.2,
        hW.face_triangleFace Θ _ _ _ _ _ _ (e₀ hij hjk), hβ]
  have h := congrArg
    (hW.face _ (levelMap_δ_one ω hij hjk) (levelMap_δ_one ω' hij' hjk')) key
  rw [hW.face_comp _ _ (levelMap_δ_one ω hij' hjk'),
    hW.face_comp _ _ (levelMap_δ_one ω' hij hjk),
    hW.face_triangleFace Θ _ _ _ _ _ _ (e₁ hij' hjk'),
    hW.face_triangleFace Θ _ _ _ _ _ _ (e₁ hij hjk)] at h
  exact h

/-- Degenerate cells are natural in the simplex. -/
theorem degenerateCell_natural (i i' : Fin (N + 1))
    (κ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i') ω))
    (κ' : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω')
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i') ω')) :
    hW.degenerateCell i i' κ ≫ hW.edgeCell Θ i' i' =
      hW.edgeCell Θ i i ≫ hW.degenerateCell i i' κ' := by
  have h : ∀ (x : levelPoint W N) (i : Fin (N + 1)), levelMap (SimplexCategory.σ (0 : Fin 1))
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) x) = edgeOf W x i i := fun x i => by
    refine levelMap_levelMap ?_ x
    ext q
    fin_cases q <;> simp [SimplexCategory.mkOfLe, SimplexCategory.σ]
  have e : ∀ i : Fin (N + 1), hW.edgeCell Θ i i =
      hW.face (SimplexCategory.σ (0 : Fin 1)) (h ω i) (h ω' i)
        (hW.face (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) rfl rfl Θ) := fun i => by
    apply HoPoint.arrow_injective
    rw [arrow_face, arrow_face, edgeCell, arrow_face, HoArrow.map_map, ← Functor.map_comp,
      ← op_comp]
    congr 3
    ext q
    fin_cases q <;> simp [SimplexCategory.mkOfLe, SimplexCategory.σ]
  rw [e, e]
  exact (hW.face_comp _ (h ω i) (h ω i') (h ω' i') κ _).symm.trans
    ((congrArg (hW.face _ (h ω i) (h ω' i')) (hW.cell_zero_eq _ _)).trans
      (hW.face_comp _ (h ω i) (h ω' i) (h ω' i') _ κ'))

section Four

variable {ω ω' : levelPoint W 4} {Θ : hW.Cell ω ω'} [IsIso Θ]
  {a : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4)} {b : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)}
  [IsIso a] [IsIso b] {η : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3)}
  {ε : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)}
  {a' : hW.Cell (edgeOf W ω' 1 2) (edgeOf W ω' 3 4)}
  {b' : hW.Cell (edgeOf W ω' 0 1) (edgeOf W ω' 2 3)} [IsIso a'] [IsIso b']
  {η' : hW.Cell (edgeOf W ω' 1 1) (edgeOf W ω' 1 3)}
  {ε' : hW.Cell (edgeOf W ω' 0 2) (edgeOf W ω' 2 2)}

/-- Conjugation along a cell of 4-simplices keeps the triangle identities. -/
theorem IsTriangleData.transport (h : hW.IsTriangleData a b η ε)
    (ha : a ≫ hW.edgeCell Θ 3 4 = hW.edgeCell Θ 1 2 ≫ a')
    (hb : b ≫ hW.edgeCell Θ 2 3 = hW.edgeCell Θ 0 1 ≫ b')
    (hη : η ≫ hW.edgeCell Θ 1 3 = hW.edgeCell Θ 1 1 ≫ η')
    (hε : ε ≫ hW.edgeCell Θ 2 2 = hW.edgeCell Θ 0 2 ≫ ε') :
    hW.IsTriangleData a' b' η' ε' := by
  have ha' : inv a ≫ hW.edgeCell Θ 1 2 = hW.edgeCell Θ 3 4 ≫ inv a' := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ha, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have hb' : inv b ≫ hW.edgeCell Θ 0 1 = hW.edgeCell Θ 2 3 ≫ inv b' := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, hb, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have one : ∀ i j : Fin 5, 𝟙 (⟨edgeOf W ω i j⟩ : HoPoint (hW.segal 1)) ≫ hW.edgeCell Θ i j =
      hW.edgeCell Θ i j ≫ 𝟙 _ := fun i j =>
    (Category.id_comp _).trans (Category.comp_id _).symm
  have hc : hW.copyCounit a b ε ≫ hW.edgeCell Θ 2 2 =
      hW.edgeCell Θ 2 4 ≫ hW.copyCounit a' b' ε' := by
    rw [copyCounit, copyCounit, Category.assoc, hε, ← Category.assoc,
      hW.hcomp_natural Θ hb' ha', Category.assoc]
  have hs : (hW.sourceCell (by decide) (by decide) (inv a) ≫ η) ≫ hW.edgeCell Θ 1 3 =
      hW.edgeCell Θ 3 3 ≫ hW.sourceCell (by decide) (by decide) (inv a') ≫ η' := by
    rw [Category.assoc, hη, sourceCell, sourceCell, ← Category.assoc,
      hW.degenerateCell_natural Θ, Category.assoc]
  refine ⟨?_, ?_⟩
  · rw [← cancel_epi (hW.edgeCell Θ 1 2), ← Category.assoc, ← ha, Category.assoc,
      Category.comp_id]
    have hz : hW.leftZigzag a b η ε ≫ hW.edgeCell Θ 1 2 =
        hW.edgeCell Θ 3 4 ≫ hW.leftZigzag a' b' η' ε' := by
      rw [leftZigzag, leftZigzag, Category.assoc, hW.hcomp_natural Θ (one 1 2) hc,
        ← Category.assoc, hW.hcomp_natural Θ hs (one 3 4), Category.assoc]
    rw [← hz, ← Category.assoc, h.left, Category.id_comp]
  · rw [← cancel_epi (hW.edgeCell Θ 0 1), ← hb]
    have hz : hW.rightZigzag η ε ≫ hW.edgeCell Θ 2 3 =
        hW.edgeCell Θ 0 1 ≫ hW.rightZigzag η' ε' := by
      rw [rightZigzag, rightZigzag, Category.assoc, hW.hcomp_natural Θ hε (one 2 3),
        ← Category.assoc, hW.hcomp_natural Θ (one 0 1) hη, Category.assoc]
    rw [← hz, h.right]

end Four

end HigherCat.Bridge.IsPinned
