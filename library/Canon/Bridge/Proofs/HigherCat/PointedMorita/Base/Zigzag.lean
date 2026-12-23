import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellCalculus
import Canon.Lemmas.HigherCat.AdjunctionNamed

/-!
# Adjunctions from invertible zigzags

Over a pinned bisimplicial space let a 4-simplex have sides `r', l, r, l'`, with invertible cells
between the two copies of `l` and between those of `r`, and let a unit and a counit be given whose
left zigzag has a section and whose right zigzag is invertible.  Then a modified counit and the given unit present an adjunction.

## Main results

* `HigherCat.Bridge.IsPinned.leftZigzag`, `rightZigzag`: the two zigzags.
* `HigherCat.Bridge.IsPinned.IsTriangleData`, `exists_isTriangleData`
* `HigherCat.Bridge.IsPinned.isAdjunctionCell_of_isIso_zigzag`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge.IsPinned

variable {W : SimplicialObject (SimplicialObject SSet.{u})} (hW : IsPinned W)
  {ω : levelPoint W 4}

/-- The vertices of a simplex, as the ends of its edges. -/
theorem levelMap_edge_vertex {N : ℕ} (ω : levelPoint W N) {i j : Fin (N + 1)} (hij : i ≤ j) :
    levelMap (SimplexCategory.δ (1 : Fin 2)) (edgeOf W ω i j) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω ∧
      levelMap (SimplexCategory.δ (0 : Fin 2)) (edgeOf W ω i j) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ j) ω := by
  constructor
  · refine levelMap_levelMap ?_ ω
    ext q
    fin_cases q
    rfl
  · refine levelMap_levelMap ?_ ω
    ext q
    fin_cases q
    exact congrArg Fin.val (sup_of_le_right hij)

/-- The cell between the degenerate edges at the sources of the ends of a cell between edges. -/
noncomputable def sourceCell {i j i' j' : Fin 5} (hij : i ≤ j) (hij' : i' ≤ j')
    (f : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j')) :
    hW.Cell (edgeOf W ω i i) (edgeOf W ω i' i') :=
  hW.degenerateCell i i' (hW.face _ (levelMap_edge_vertex ω hij).1 (levelMap_edge_vertex ω hij').1 f)

/-- The copy of a counit along the identifications of the two pairs of sides. -/
noncomputable def copyCounit (a : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4))
    (b : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)) [IsIso a] [IsIso b]
    (ε : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)) :
    hW.Cell (edgeOf W ω 2 4) (edgeOf W ω 2 2) :=
  hW.hcomp (by decide) (by decide) (by decide) (by decide) (inv b) (inv a) ≫ ε

/-- The zigzag on the left adjoint, from its second copy to its first. -/
noncomputable def leftZigzag (a : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4))
    (b : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)) [IsIso a] [IsIso b]
    (η : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3))
    (ε : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)) :
    hW.Cell (edgeOf W ω 3 4) (edgeOf W ω 1 2) :=
  hW.hcomp (ω := ω) (i := 3) (j := 3) (k := 4) (i' := 1) (j' := 3) (k' := 4)
      (by decide) (by decide) (by decide) (by decide)
      (hW.sourceCell (by decide) (by decide) (inv a) ≫ η) (𝟙 _) ≫
    hW.hcomp (ω := ω) (i := 1) (j := 2) (k := 4) (i' := 1) (j' := 2) (k' := 2)
      (by decide) (by decide) (by decide) (by decide) (𝟙 _) (hW.copyCounit a b ε)

/-- The zigzag on the right adjoint, from its first copy to its second. -/
noncomputable def rightZigzag (η : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3))
    (ε : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)) :
    hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3) :=
  hW.hcomp (ω := ω) (i := 0) (j := 1) (k := 1) (i' := 0) (j' := 1) (k' := 3)
      (by decide) (by decide) (by decide) (by decide) (𝟙 _) η ≫
    hW.hcomp (ω := ω) (i := 0) (j := 2) (k := 3) (i' := 2) (j' := 2) (k' := 3)
      (by decide) (by decide) (by decide) (by decide) ε (𝟙 _)

variable (a : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4))
  (b : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)) [IsIso a] [IsIso b]
  (η : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3))
  (ε : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2))

/-- The composite of a zigzag on the right with the identification, beside the left adjoint and
followed by the counit, gives back the cell. -/
theorem hcomp_rightZigzag_comp (h : a ≫ hW.leftZigzag a b η ε = 𝟙 _)
    (g : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)) :
    hW.hcomp (ω := ω) (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 2)
      (by decide) (by decide) (by decide) (by decide)
      (hW.rightZigzag η g ≫ inv b) (𝟙 _) ≫ ε = g := by
  rw [← IsIso.hom_inv_id a, ← hW.hcomp_comp (i' := 2) (j' := 3) (k' := 4)
    (hij' := by decide) (hjk' := by decide), Category.assoc,
    show hW.hcomp _ _ _ _ (inv b) (inv a) ≫ ε = hW.copyCounit a b ε from rfl]
  generalize hε : hW.copyCounit a b ε = ε'
  have ha : a = a ≫ 𝟙 _ := (Category.comp_id a).symm
  rw [rightZigzag, ha, ← hW.hcomp_comp (i' := 0) (j' := 3) (k' := 4) (hij' := by decide)
    (hjk' := by decide), hW.hcomp_assoc (hij := by decide) (hjk := by decide) (hij' := by decide)
    (hjk' := by decide), hW.hcomp_assoc (hij := by decide) (hjk := by decide) (hij' := by decide)
    (hjk' := by decide), hW.hcomp_id, Category.assoc]
  have key : hW.hcomp (ω := ω) (i := 0) (j := 2) (k := 4) (i' := 2) (j' := 2) (k' := 4)
      (by decide) (by decide) (by decide) (by decide) g (𝟙 _) ≫ ε' =
      hW.hcomp (ω := ω) (i := 0) (j := 2) (k := 4) (i' := 0) (j' := 2) (k' := 2)
      (by decide) (by decide) (by decide) (by decide) (𝟙 _) ε' ≫ g := by
    conv_lhs =>
      rw [← hW.hcomp_id_left (i := 2) (k := 4) (k' := 2) (by decide) (by decide) ε',
        hW.hcomp_comp, Category.comp_id, Category.id_comp]
    conv_rhs =>
      rw [← hW.hcomp_id_right (i := 0) (k := 2) (i' := 2) (by decide) (by decide) g,
        hW.hcomp_comp, Category.comp_id, Category.id_comp]
  rw [key, ← hW.hcomp_id (ω := ω) (i := 0) (j := 1) (k := 2) (by decide) (by decide),
    hW.hcomp_assoc (hij := by decide) (hjk := by decide) (hij' := by decide) (hjk' := by decide),
    ← Category.assoc, hW.hcomp_comp, Category.comp_id]
  have hη : η = hW.sourceCell (by decide) (by decide) a ≫
      hW.sourceCell (by decide) (by decide) (inv a) ≫ η := by
    rw [sourceCell, sourceCell, ← Category.assoc, hW.degenerateCell_comp, Category.id_comp]
  have hT : hW.hcomp (ω := ω) (i := 1) (j := 1) (k := 2) (i' := 1) (j' := 3) (k' := 4)
      (by decide) (by decide) (by decide) (by decide) η a =
      a ≫ hW.hcomp (ω := ω) (i := 3) (j := 3) (k := 4) (i' := 1) (j' := 3) (k' := 4)
      (by decide) (by decide) (by decide) (by decide)
      (hW.sourceCell (by decide) (by decide) (inv a) ≫ η) (𝟙 _) := by
    have h' := hW.hcomp_comp (ω := ω) (i := 1) (j := 1) (k := 2) (i' := 3) (j' := 3) (k' := 4)
      (i'' := 1) (j'' := 3) (k'' := 4) (hij := by decide) (hjk := by decide) (hij' := by decide)
      (hjk' := by decide) (hij'' := by decide) (hjk'' := by decide)
      (α := hW.sourceCell (by decide) (by decide) a) (β := a)
      (α' := hW.sourceCell (by decide) (by decide) (inv a) ≫ η) (β' := 𝟙 _)
    rw [← hη, Category.comp_id] at h'
    rw [← h', sourceCell, hW.hcomp_thin_left]
  rw [hT, Category.assoc, ← hε]
  change hW.hcomp _ _ _ _ (𝟙 _) (a ≫ hW.leftZigzag a b η ε) ≫ g = g
  rw [h, hW.hcomp_id, Category.id_comp]

/-- Whiskering a cell on the left adjoint and going back gives the cell followed by the zigzag. -/
theorem rightZigzag_hcomp_comp (f : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 0 1)) :
    hW.rightZigzag η (hW.hcomp (ω := ω) (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 2)
      (by decide) (by decide) (by decide) (by decide) f (𝟙 _) ≫ ε) =
      f ≫ hW.rightZigzag η ε := by
  rw [rightZigzag, ← Category.comp_id (𝟙 (⟨edgeOf W ω 2 3⟩ : HoPoint (hW.segal 1)))]
  rw [← hW.hcomp_comp (i' := 0) (j' := 2) (k' := 3) (hij' := by decide) (hjk' := by decide),
    hW.hcomp_assoc (hij := by decide) (hjk := by decide) (hij' := by decide) (hjk' := by decide),
    hW.hcomp_id, ← Category.assoc, hW.hcomp_comp, Category.id_comp, Category.comp_id]
  conv_rhs =>
    rw [rightZigzag, ← Category.assoc,
      ← hW.hcomp_id_right (i := 0) (k := 1) (i' := 0) (by decide) (by decide) f,
      hW.hcomp_comp, Category.comp_id, Category.id_comp]

/-- The two triangle identities, for the identifications of the two copies of the sides. -/
structure IsTriangleData (hW : IsPinned W) {ω : levelPoint W 4}
    (a : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4))
    (b : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)) [IsIso a] [IsIso b]
    (η : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3))
    (ε : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)) : Prop where
  left : a ≫ hW.leftZigzag a b η ε = 𝟙 _
  right : hW.rightZigzag η ε = b

/-- A unit and a counit whose left zigzag has a section and whose right zigzag is invertible have
a modified counit with the two triangle identities. -/
theorem exists_isTriangleData (hl : IsSplitEpi (hW.leftZigzag a b η ε))
    (hr : IsIso (hW.rightZigzag η ε)) : ∃ ε₁, hW.IsTriangleData a b η ε₁ := by
  set θ := section_ (hW.leftZigzag a b η ε) ≫ inv a with hθ
  set ε₁ := hW.hcomp (ω := ω) (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 2)
    (by decide) (by decide) (by decide) (by decide) (𝟙 _) θ ≫ ε with hε₁
  have hl₁ : a ≫ hW.leftZigzag a b η ε₁ = 𝟙 _ := by
    have hc : hW.copyCounit a b ε₁ = hW.hcomp (ω := ω) (i := 2) (j := 3) (k := 4) (i' := 2)
        (j' := 3) (k' := 4) (by decide) (by decide) (by decide) (by decide) (𝟙 _)
        (inv a ≫ θ ≫ a) ≫ hW.copyCounit a b ε := by
      rw [copyCounit, copyCounit, hε₁, ← Category.assoc, ← Category.assoc, hW.hcomp_comp,
        hW.hcomp_comp]
      simp
    have hz : hW.leftZigzag a b η ε₁ = (inv a ≫ θ ≫ a) ≫ hW.leftZigzag a b η ε := by
      rw [leftZigzag, leftZigzag, hc]
      conv_lhs =>
        rw [← Category.comp_id (𝟙 (⟨edgeOf W ω 1 2⟩ : HoPoint (hW.segal 1))),
          ← hW.hcomp_comp (i' := 1) (j' := 2) (k' := 4) (hij' := by decide)
            (hjk' := by decide),
          ← hW.hcomp_assoc (hij := by decide) (hjk := by decide) (hij' := by decide)
            (hjk' := by decide), hW.hcomp_id, ← Category.assoc, hW.hcomp_comp, Category.comp_id,
          Category.id_comp]
      conv_rhs =>
        rw [← hW.hcomp_id_left (i := 3) (k := 4) (k' := 4) (by decide) (by decide)
          (inv a ≫ θ ≫ a), ← Category.assoc, hW.hcomp_comp, Category.comp_id, Category.id_comp]
    rw [hz]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    rw [hθ]
    simp
  have hw : inv b ≫ hW.rightZigzag η ε₁ = 𝟙 _ := by
    have h := hW.rightZigzag_hcomp_comp η ε₁ (hW.rightZigzag η ε ≫ inv b)
    rw [hW.hcomp_rightZigzag_comp a b η ε₁ hl₁, Category.assoc] at h
    exact ((cancel_epi (hW.rightZigzag η ε)).1 (h.symm.trans (Category.comp_id _).symm))
  exact ⟨ε₁, hl₁, (cancel_epi (inv b)).1 (hw.trans (by simp))⟩

include hW in
/-- A simplex with the two triangle identities presents an adjunction with their unit and
counit. -/
theorem unitCounitCellOf_of_isTriangleData (h : hW.IsTriangleData a b η ε) :
    UnitCounitCellOf W ω (HoPoint.arrow η) (HoPoint.arrow ε) := by
  set T := hW.fillTriangle (i := 0) (j := 1) (k := 2) (i' := 2) (j' := 3) (k' := 4)
    (by decide) (by decide) (by decide) (by decide) b a with hT
  set T' := hW.fillTriangle (i := 2) (j := 3) (k := 4) (i' := 0) (j' := 1) (k' := 2)
    (by decide) (by decide) (by decide) (by decide) (inv b) (inv a) with hT'
  have triangle_ext : ∀ {i j k i' j' k' : Fin 5} (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j')
      (hjk' : j' ≤ k') (f g : hW.Cell (triangleOf W ω i j k) (triangleOf W ω i' j' k')),
      hW.face _ (levelMap_δ_two ω i j k) (levelMap_δ_two ω i' j' k') f =
        hW.face _ (levelMap_δ_two ω i j k) (levelMap_δ_two ω i' j' k') g →
      hW.face _ (levelMap_δ_zero ω hij hjk) (levelMap_δ_zero ω hij' hjk') f =
        hW.face _ (levelMap_δ_zero ω hij hjk) (levelMap_δ_zero ω hij' hjk') g → f = g :=
    fun hij hjk hij' hjk' f g h₂ h₀ => (hW.existsUnique_two _ _ _ _ _ _).unique ⟨rfl, rfl⟩
      ⟨h₂.symm, h₀.symm⟩
  have hTT' : T ≫ T' = 𝟙 _ := triangle_ext (by decide) (by decide) (by decide) (by decide) _ _
    (by rw [hW.face_comp _ _ (levelMap_δ_two ω 2 3 4), hW.face_fillTriangle.1,
      hW.face_fillTriangle.1, hW.face_id, IsIso.hom_inv_id])
    (by rw [hW.face_comp _ _ (levelMap_δ_zero ω (by decide) (by decide)), hW.face_fillTriangle.2,
      hW.face_fillTriangle.2, hW.face_id, IsIso.hom_inv_id])
  have hT'T : T' ≫ T = 𝟙 _ := triangle_ext (by decide) (by decide) (by decide) (by decide) _ _
    (by rw [hW.face_comp _ _ (levelMap_δ_two ω 0 1 2), hW.face_fillTriangle.1,
      hW.face_fillTriangle.1, hW.face_id, IsIso.inv_hom_id])
    (by rw [hW.face_comp _ _ (levelMap_δ_zero ω (by decide) (by decide)), hW.face_fillTriangle.2,
      hW.face_fillTriangle.2, hW.face_id, IsIso.inv_hom_id])
  have a₂ : ∀ {i j k i' j' k' : Fin 5} {hij : i ≤ j} {hjk : j ≤ k} {hij' : i' ≤ j'}
      {hjk' : j' ≤ k'} {α : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j')}
      {β : hW.Cell (edgeOf W ω j k) (edgeOf W ω j' k')},
      (HoPoint.arrow (hW.fillTriangle hij hjk hij' hjk' α β)).map (W.δ 2) = HoPoint.arrow α ∧
      (HoPoint.arrow (hW.fillTriangle hij hjk hij' hjk' α β)).map (W.δ 0) = HoPoint.arrow β ∧
      (HoPoint.arrow (hW.fillTriangle hij hjk hij' hjk' α β)).map (W.δ 1) =
        HoPoint.arrow (hW.hcomp hij hjk hij' hjk' α β) :=
    ⟨(hW.arrow_face _ _ _ _).symm.trans (congrArg _ hW.face_fillTriangle.1),
      (hW.arrow_face _ _ _ _).symm.trans (congrArg _ hW.face_fillTriangle.2),
      (hW.arrow_face _ _ _ _).symm⟩
  refine ⟨HoPoint.arrow T, HoPoint.arrow T',
    HoPoint.arrow (hW.sourceCell (i := 3) (j := 4) (i' := 1) (j' := 2) (by decide) (by decide)
      (inv a) ≫ η), HoPoint.arrow (hW.copyCounit a b ε), _, _, _, _, rfl, rfl,
    (hTT' ▸ HoPoint.isComposite_arrow T T' :), (hT'T ▸ HoPoint.isComposite_arrow T' T :),
    rfl, rfl, rfl, rfl, ?_, ?_,
    ⟨HoPoint.arrow (hW.fillTriangle (i := 0) (j := 1) (k := 1) (i' := 0) (j' := 1) (k' := 3)
      (by decide) (by decide) (by decide) (by decide) (𝟙 _) η), rfl, rfl, a₂.1, a₂.2.1, a₂.2.2⟩,
    ⟨HoPoint.arrow (hW.fillTriangle (i := 0) (j := 2) (k := 3) (i' := 2) (j' := 2) (k' := 3)
      (by decide) (by decide) (by decide) (by decide) ε (𝟙 _)), rfl, rfl, a₂.1, a₂.2.1, a₂.2.2⟩,
    ⟨HoPoint.arrow (hW.fillTriangle (i := 3) (j := 3) (k := 4) (i' := 1) (j' := 3) (k' := 4)
      (by decide) (by decide) (by decide) (by decide) _ (𝟙 _)), rfl, rfl, a₂.1, a₂.2.1, a₂.2.2⟩,
    ⟨HoPoint.arrow (hW.fillTriangle (i := 1) (j := 2) (k := 4) (i' := 1) (j' := 2) (k' := 2)
      (by decide) (by decide) (by decide) (by decide) (𝟙 _) _), rfl, rfl, a₂.1, a₂.2.1, a₂.2.2⟩,
    ⟨_, HoPoint.isComposite_arrow _ _, ?_⟩, ⟨_, HoPoint.isComposite_arrow _ _, ?_⟩⟩
  · have e : (((HoPoint.arrow T').map (W.δ 0)).map (W.δ 1)).map (W.σ 0) =
        HoPoint.arrow (hW.sourceCell (i := 3) (j := 4) (i' := 1) (j' := 2) (by decide) (by decide)
          (inv a)) := by
      rw [a₂.2.1, sourceCell, hW.arrow_degenerateCell, hW.arrow_face]
      rfl
    exact e ▸ HoPoint.isComposite_arrow _ _
  · exact a₂.2.2.symm ▸ HoPoint.isComposite_arrow _ _
  · rw [a₂.2.1]
    exact (HoPoint.isComposite_arrow_iff a (hW.leftZigzag a b η ε) (𝟙 _)).2 h.left
  · rw [a₂.1]
    exact (HoPoint.isComposite_arrow_iff (hW.rightZigzag η ε) (inv b) (𝟙 _)).2
      (by rw [h.right, IsIso.hom_inv_id])

include hW in
/-- A simplex with the two triangle identities presents an adjunction. -/
theorem isAdjunctionCell_of_isTriangleData (h : hW.IsTriangleData a b η ε) :
    AdmitsAdjoints.IsAdjunctionCell W ω :=
  (unitCounitCell_iff_exists_unitCounitCellOf ω).2
    ⟨_, _, hW.unitCounitCellOf_of_isTriangleData a b η ε h⟩

include hW in
/-- A unit and a counit whose left zigzag has a section and whose right zigzag is invertible make
the simplex present an adjunction. -/
theorem isAdjunctionCell_of_isIso_zigzag (hl : IsSplitEpi (hW.leftZigzag a b η ε))
    (hr : IsIso (hW.rightZigzag η ε)) : AdmitsAdjoints.IsAdjunctionCell W ω := by
  obtain ⟨ε₁, h⟩ := hW.exists_isTriangleData a b η ε hl hr
  exact hW.isAdjunctionCell_of_isTriangleData a b η ε₁ h

end HigherCat.Bridge.IsPinned
