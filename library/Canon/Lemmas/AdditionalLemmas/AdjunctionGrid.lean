import Canon.HigherCat.Adjoints
import Canon.Lemmas.FurtherTheory.FusionLoops.Marked.Paste

/-!
# Adjunctions from a cup and two caps

In a 2-category let `η` be a cell from an identity to a composite `l ≫ r`, and let `ε` and `ε'` be
two cells from `r ≫ l` to an identity. If the zigzag of `η` and `ε'` on `l` is invertible, and the
zigzag of `η` and `ε` on `r` is invertible, then `l` is left adjoint to `r`.

## Main results

* `AdditionalLemmas.isAdjunctionCell_of_zigzags`: this fact for the edges of a 4-simplex.
* `AdditionalLemmas.isAdjunctionCell_of_grid`: the same, with zigzags cut out of larger cells.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat
open FurtherTheory.FusionLoops FurtherTheory.FusionLoops.HigherCat
  FurtherTheory.FusionLoops.HigherCat.Bridge
  FurtherTheory.FusionLoops.CobordismLow.DimensionTwo.DualPart

namespace AdditionalLemmas

variable {W : SimplicialObject (SimplicialObject SSet.{u})} (hW : IsPinned W)

/-- The arrow of a composite is a composite of the arrows. -/
theorem isComposite_arrow {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z} {x y z : HoPoint hZ}
    (f : x ⟶ y) (g : y ⟶ z) :
    HoArrow.IsComposite (HoPoint.arrow f) (HoPoint.arrow g) (HoPoint.arrow (f ≫ g)) :=
  ⟨x.point, y.point, z.point, f, g, f ≫ g, HoPoint.isComposite_composite hZ f g, rfl, rfl, rfl⟩

/-- A composite of the arrows of two morphisms is the arrow of their composite. -/
theorem arrow_comp_eq {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z} {x y z : HoPoint hZ}
    {f : x ⟶ y} {g : y ⟶ z} {w : HoArrow Z}
    (h : HoArrow.IsComposite (HoPoint.arrow f) (HoPoint.arrow g) w) :
    HoPoint.arrow (f ≫ g) = w := by
  obtain ⟨x', y', z', u, v, w, h, e, e', rfl⟩ := h
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain ⟨z⟩ := z
  cases e
  cases e'
  exact congrArg (fun t => (⟨x, z, t⟩ : HoArrow Z)) (HoPoint.composite_eq hZ h)

/-- A morphism is invertible when its arrow is. -/
theorem isIso_of_isIso_arrow {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {x y : HoPoint hZ} {f : x ⟶ y} (hf : (HoPoint.arrow f).IsIso) : IsIso f := by
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩⟩ := hf
  obtain ⟨g, rfl⟩ : ∃ g : y ⟶ x, HoPoint.arrow g = v := by
    obtain ⟨x', y', z', u, v, w, -, e, rfl, e'⟩ := hv
    cases e
    cases e'
    exact ⟨v, rfl⟩
  obtain ⟨h, rfl⟩ : ∃ h : y ⟶ x, HoPoint.arrow h = w := by
    obtain ⟨x', y', z', u, v, w, -, rfl, e, e'⟩ := hw
    cases e
    cases e'
    exact ⟨u, rfl⟩
  have h₁ : f ≫ g = 𝟙 x := HoPoint.arrow_injective (arrow_comp_eq hv)
  have h₂ : h ≫ f = 𝟙 y := HoPoint.arrow_injective (arrow_comp_eq hw)
  obtain rfl : h = g := by
    rw [← Category.comp_id h, ← h₁, ← Category.assoc, h₂, Category.id_comp]
  exact ⟨h, h₁, h₂⟩

/-- Pasting is horizontal composition. -/
theorem isHorizontalComposite_paste {N M : ℕ} {ω : levelPoint W N} {ω' : levelPoint W M}
    {i j k : Fin (N + 1)} {i' j' k' : Fin (M + 1)} (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j')
    (hjk' : j' ≤ k') (α : hW.Cell (edgeOf W ω i j) (edgeOf W ω' i' j'))
    (β : hW.Cell (edgeOf W ω j k) (edgeOf W ω' j' k')) :
    AdmitsAdjoints.IsHorizontalComposite W (triangleOf W ω i j k) (triangleOf W ω' i' j' k')
      (HoPoint.arrow α) (HoPoint.arrow β)
      (HoPoint.arrow (paste hW hij hjk hij' hjk' α β)) := by
  obtain ⟨w, ⟨h₂, h₀⟩, -⟩ := hW.existsUnique_two (IsPinned.levelMap_δ_two ω i j k)
    (IsPinned.levelMap_δ_zero ω hij hjk) (IsPinned.levelMap_δ_two ω' i' j' k')
    (IsPinned.levelMap_δ_zero ω' hij' hjk') α β
  refine ⟨HoPoint.arrow w, rfl, rfl, ?_, ?_, ?_⟩
  · rw [← h₂, IsPinned.arrow_face]
    rfl
  · rw [← h₀, IsPinned.arrow_face]
    rfl
  · rw [paste_eq_face hW w h₂ h₀, IsPinned.arrow_face]
    rfl

/-- A cell between triangles is invertible when its short sides are. -/
theorem isIso_of_isIso_face {s t : levelPoint W 2} {x y x' y' : levelPoint W 1}
    (hx : levelMap (SimplexCategory.δ (2 : Fin 3)) s = x)
    (hy : levelMap (SimplexCategory.δ (0 : Fin 3)) s = y)
    (hx' : levelMap (SimplexCategory.δ (2 : Fin 3)) t = x')
    (hy' : levelMap (SimplexCategory.δ (0 : Fin 3)) t = y') (w : hW.Cell s t)
    (h₂ : IsIso (hW.face _ hx hx' w)) (h₀ : IsIso (hW.face _ hy hy' w)) : IsIso w := by
  obtain ⟨v, ⟨hv₂, hv₀⟩, -⟩ := hW.existsUnique_two hx' hy' hx hy (inv (hW.face _ hx hx' w))
    (inv (hW.face _ hy hy' w))
  exact ⟨v, (hW.existsUnique_two hx hy hx hy (𝟙 _) (𝟙 _)).unique
      ⟨by rw [hW.face_comp _ _ hx', hv₂, IsIso.hom_inv_id],
        by rw [hW.face_comp _ _ hy', hv₀, IsIso.hom_inv_id]⟩ ⟨hW.face_id _ _, hW.face_id _ _⟩,
    (hW.existsUnique_two hx' hy' hx' hy' (𝟙 _) (𝟙 _)).unique
      ⟨by rw [hW.face_comp _ _ hx, hv₂, IsIso.inv_hom_id],
        by rw [hW.face_comp _ _ hy, hv₀, IsIso.inv_hom_id]⟩ ⟨hW.face_id _ _, hW.face_id _ _⟩⟩

section Zigzag

variable {ω : levelPoint W 4}

/-- The horizontal composite of two cells between edges of a 4-simplex. -/
noncomputable abbrev glue {i j k i' j' k' : Fin 5} (α : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j'))
    (β : hW.Cell (edgeOf W ω j k) (edgeOf W ω j' k'))
    (h : (i ≤ j ∧ j ≤ k) ∧ i' ≤ j' ∧ j' ≤ k' := by decide) :
    hW.Cell (edgeOf W ω i k) (edgeOf W ω i' k') :=
  paste hW h.1.1 h.1.2 h.2.1 h.2.2 α β

variable (ω) in
/-- The identity cell of an edge of a 4-simplex. -/
noncomputable abbrev idle (i j : Fin 5) : hW.Cell (edgeOf W ω i j) (edgeOf W ω i j) :=
  𝟙 _

/-- Composing the short sides of cells between triangles with invertible cells changes the composite
of the long sides by invertible cells. -/
theorem isIso_paste_comp_paste {i j l k i' j' k' i'' j'' k'' : Fin 5} {s t : levelPoint W 2}
    (a : hW.Cell s (triangleOf W ω i j k)) (b : hW.Cell (triangleOf W ω i l k) t)
    (f₂ : hW.Cell (edgeOf W ω i' j') (levelMap (SimplexCategory.δ (2 : Fin 3)) s))
    (f₀ : hW.Cell (edgeOf W ω j' k') (levelMap (SimplexCategory.δ (0 : Fin 3)) s))
    (g₂ : hW.Cell (levelMap (SimplexCategory.δ (2 : Fin 3)) t) (edgeOf W ω i'' j''))
    (g₀ : hW.Cell (levelMap (SimplexCategory.δ (0 : Fin 3)) t) (edgeOf W ω j'' k''))
    (hf₂ : IsIso f₂) (hf₀ : IsIso f₀) (hg₂ : IsIso g₂) (hg₀ : IsIso g₀)
    (hij : i ≤ j) (hjk : j ≤ k) (hil : i ≤ l) (hlk : l ≤ k) (hij' : i' ≤ j') (hjk' : j' ≤ k')
    (hij'' : i'' ≤ j'') (hjk'' : j'' ≤ k'')
    (h : IsIso (hW.face _ rfl (IsPinned.levelMap_δ_one ω hij hjk) a ≫
      hW.face _ (IsPinned.levelMap_δ_one ω hil hlk) rfl b)) :
    IsIso (paste hW hij' hjk' hij hjk (f₂ ≫ hW.face _ rfl (IsPinned.levelMap_δ_two ω i j k) a)
        (f₀ ≫ hW.face _ rfl (IsPinned.levelMap_δ_zero ω hij hjk) a) ≫
      paste hW hil hlk hij'' hjk'' (hW.face _ (IsPinned.levelMap_δ_two ω i l k) rfl b ≫ g₂)
        (hW.face _ (IsPinned.levelMap_δ_zero ω hil hlk) rfl b ≫ g₀)) := by
  obtain ⟨w, ⟨hw₂, hw₀⟩, -⟩ := hW.existsUnique_two (IsPinned.levelMap_δ_two ω i' j' k')
    (IsPinned.levelMap_δ_zero ω hij' hjk') rfl rfl f₂ f₀
  obtain ⟨v, ⟨hv₂, hv₀⟩, -⟩ := hW.existsUnique_two rfl rfl (IsPinned.levelMap_δ_two ω i'' j'' k'')
    (IsPinned.levelMap_δ_zero ω hij'' hjk'') g₂ g₀
  have : IsIso w := isIso_of_isIso_face hW _ _ _ _ w (hw₂ ▸ hf₂) (hw₀ ▸ hf₀)
  have : IsIso v := isIso_of_isIso_face hW _ _ _ _ v (hv₂ ▸ hg₂) (hv₀ ▸ hg₀)
  rw [paste_eq_face hW (w ≫ a) (by rw [hW.face_comp _ _ rfl, hw₂])
      (by rw [hW.face_comp _ _ rfl, hw₀]),
    paste_eq_face hW (b ≫ v) (by rw [hW.face_comp _ _ rfl, hv₂])
      (by rw [hW.face_comp _ _ rfl, hv₀]),
    hW.face_comp _ _ rfl, hW.face_comp _ _ rfl, Category.assoc]
  have := hW.isIso_face _ (IsPinned.levelMap_δ_one ω hij' hjk') rfl w
  have := hW.isIso_face _ rfl (IsPinned.levelMap_δ_one ω hij'' hjk'') v
  rw [← Category.assoc (hW.face _ _ _ a)]
  infer_instance

/-- A counit is the zigzag of a unit with it, followed by another counit whose first zigzag is the
identity. -/
theorem eq_glue_zigzag_comp
    (κ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 3) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) ω))
    (η : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3)) (ε : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2))
    (ε' : hW.Cell (edgeOf W ω 2 4) (edgeOf W ω 2 2)) (e : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4))
    (he : e ≫ glue hW (vertexCell hW 3 1 κ ≫ η) (idle hW ω 3 4) ≫ glue hW (idle hW ω 1 2) ε' =
      𝟙 _) :
    ε = glue hW (glue hW (idle hW ω 0 1) η ≫ glue hW ε (idle hW ω 2 3)) e ≫ ε' := by
  let κ' := hW.face _ (IsPinned.levelMap_edge_vertex ω (by decide : (1 : Fin 5) ≤ 2)).1
    (IsPinned.levelMap_edge_vertex ω (by decide : (3 : Fin 5) ≤ 4)).1 e
  have hκ : vertexCell hW 1 3 κ' ≫ vertexCell hW 3 1 κ = 𝟙 _ := by
    rw [vertexCell, vertexCell, ← IsPinned.face_comp, hW.cell_zero_eq (κ' ≫ κ) (𝟙 _),
      IsPinned.face_id]
  have h₁ : e ≫ glue hW (vertexCell hW 3 1 κ ≫ η) (idle hW ω 3 4) = glue hW η e := by
    have h := paste_comp hW (hij := le_refl 1) (hjk := (by decide : (1 : Fin 5) ≤ 2))
      (hij' := le_refl 3) (hjk' := (by decide : (3 : Fin 5) ≤ 4)) (hij'' := by decide)
      (hjk'' := by decide) (α := vertexCell hW 1 3 κ') (β := e) (α' := vertexCell hW 3 1 κ ≫ η)
      (β' := idle hW ω 3 4)
    rwa [paste_degenerate_left, ← Category.assoc, hκ, Category.id_comp, Category.comp_id] at h
  have h₂ : glue hW (idle hW ω 0 2) ε' = glue hW (idle hW ω 0 1) (glue hW (idle hW ω 1 2) ε') := by
    rw [idle, ← paste_id hW (ω := ω) (by decide : (0 : Fin 5) ≤ 1) (by decide : (1 : Fin 5) ≤ 2)]
    exact paste_assoc hW _ _ _ _ _ _ _ _ _
  have h₃ : glue hW ε (idle hW ω 2 4) = glue hW (glue hW ε (idle hW ω 2 3)) (idle hW ω 3 4) := by
    rw [idle, ← paste_id hW (ω := ω) (by decide : (2 : Fin 5) ≤ 3) (by decide : (3 : Fin 5) ≤ 4)]
    exact (paste_assoc hW _ _ _ _ _ _ _ _ _).symm
  have h₄ : glue hW (idle hW ω 0 1) (glue hW η e) = glue hW (glue hW (idle hW ω 0 1) η) e :=
    (paste_assoc hW _ _ _ _ _ _ _ _ _).symm
  have h₅ : glue hW (glue hW (idle hW ω 0 1) η) e ≫ glue hW (idle hW ω 0 2) ε' = 𝟙 _ := by
    rw [← h₄, ← h₁, h₂, paste_comp, Category.assoc, he, Category.comp_id, paste_id]
  have h₆ : glue hW (idle hW ω 0 2) ε' ≫ ε = glue hW ε (idle hW ω 2 4) ≫ ε' := by
    have hi : vertexCell hW (ω := ω) (ω' := ω) 2 2 (𝟙 _) = idle hW ω 2 2 := hW.face_id _ _
    have hε := paste_degenerate_right hW (by decide : (0 : Fin 5) ≤ 2) (le_refl 2) (𝟙 _) ε
    have hε' := paste_degenerate_left hW (by decide : (2 : Fin 5) ≤ 4) (le_refl 2) (𝟙 _) ε'
    rw [hi] at hε hε'
    conv_lhs => rw [← hε]
    conv_rhs => rw [← hε']
    rw [paste_comp, paste_comp, Category.id_comp, Category.comp_id, Category.id_comp,
      Category.comp_id]
  refine (Category.id_comp ε).symm.trans ?_
  rw [← h₅, Category.assoc, h₆, h₃, ← Category.assoc, paste_comp, Category.comp_id]

/-- If the zigzag of a unit and a counit and the zigzag of the same unit and another counit are
invertible, then a 4-simplex presents an adjunction. -/
theorem isAdjunctionCell_of_zigzags
    (κ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 3) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) ω))
    (η : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3)) (ε : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2))
    (ε' : hW.Cell (edgeOf W ω 2 4) (edgeOf W ω 2 2))
    (hl : IsIso (glue hW (vertexCell hW 3 1 κ ≫ η) (idle hW ω 3 4) ≫ glue hW (idle hW ω 1 2) ε'))
    (hr : IsIso (glue hW (idle hW ω 0 1) η ≫ glue hW ε (idle hW ω 2 3))) :
    AdmitsAdjoints.IsAdjunctionCell W ω := by
  obtain ⟨e, he', he⟩ := hl
  have hε := eq_glue_zigzag_comp hW κ η ε ε' e he
  set lη := glue hW (vertexCell hW 3 1 κ ≫ η) (idle hW ω 3 4)
  set εl := glue hW (idle hW ω 1 2) ε'
  set ηr := glue hW (idle hW ω 0 1) η
  set rε := glue hW ε (idle hW ω 2 3)
  have : IsIso e := ⟨_, he, he'⟩
  obtain ⟨t, ⟨ht₂, ht₀⟩, -⟩ := hW.existsUnique_two (IsPinned.levelMap_δ_two ω 0 1 2)
    (IsPinned.levelMap_δ_zero ω (by decide) (by decide)) (IsPinned.levelMap_δ_two ω 2 3 4)
    (IsPinned.levelMap_δ_zero ω (by decide) (by decide)) (ηr ≫ rε) e
  have : IsIso t := isIso_of_isIso_face hW _ _ _ _ t (ht₂ ▸ hr) (ht₀ ▸ this)
  have hid : ∀ {a : ℕ} {x y : levelPoint W a} (f : hW.Cell x y) (g : hW.Cell y x), f ≫ g = 𝟙 _ →
      HoArrow.IsComposite (HoPoint.arrow f) (HoPoint.arrow g) (HoArrow.id x) := fun f g h => by
    have := isComposite_arrow f g
    rwa [h] at this
  refine ⟨HoPoint.arrow t, HoPoint.arrow (inv t), HoPoint.arrow η, HoPoint.arrow ε,
    HoPoint.arrow (vertexCell hW 3 1 κ ≫ η), HoPoint.arrow ε', HoPoint.arrow lη, HoPoint.arrow εl,
    HoPoint.arrow ηr, HoPoint.arrow rε, rfl, rfl, hid _ _ (IsIso.hom_inv_id _),
    hid _ _ (IsIso.inv_hom_id _), rfl, rfl, rfl, rfl, ?_, ?_, isHorizontalComposite_paste hW ..,
    isHorizontalComposite_paste hW .., isHorizontalComposite_paste hW ..,
    isHorizontalComposite_paste hW .., ⟨_, isComposite_arrow lη εl, ?_⟩,
    ⟨_, isComposite_arrow ηr rε, ?_⟩⟩
  · have h : HoPoint.arrow (vertexCell hW 3 1 κ) =
        (((HoPoint.arrow (inv t)).map (W.δ 0)).map (W.δ 1)).map (W.σ 0) := by
      rw [vertexCell, IsPinned.arrow_face, hW.cell_zero_eq κ (hW.face _
        (IsPinned.levelMap_edge_vertex ω (by decide)).1
        (IsPinned.levelMap_edge_vertex ω (by decide)).1 (hW.face _
          (IsPinned.levelMap_δ_zero ω (i := 2) (j := 3) (k := 4) (by decide) (by decide))
          (IsPinned.levelMap_δ_zero ω (i := 0) (j := 1) (k := 2) (by decide) (by decide)) (inv t))),
        IsPinned.arrow_face, IsPinned.arrow_face]
      rfl
    exact h ▸ isComposite_arrow _ η
  · have h : hW.face _ (IsPinned.levelMap_δ_one ω (by decide) (by decide))
        (IsPinned.levelMap_δ_one ω (by decide) (by decide)) (inv t) ≫ ε = ε' := by
      rw [hε, glue, paste_eq_face hW t ht₂ ht₀, ← Category.assoc, ← IsPinned.face_comp,
        IsIso.inv_hom_id, IsPinned.face_id, Category.id_comp]
    have := isComposite_arrow (hW.face _ (IsPinned.levelMap_δ_one ω (i := 2) (j := 3) (k := 4)
      (by decide) (by decide)) (IsPinned.levelMap_δ_one ω (i := 0) (j := 1) (k := 2) (by decide)
      (by decide)) (inv t)) ε
    rwa [h, IsPinned.arrow_face] at this
  · have h := hid e _ he
    rwa [← ht₀, IsPinned.arrow_face] at h
  · have h := hid (ηr ≫ rε) (hW.face _ (IsPinned.levelMap_δ_two ω 2 3 4)
      (IsPinned.levelMap_δ_two ω 0 1 2) (inv t))
      (by rw [← ht₂, ← IsPinned.face_comp, IsIso.hom_inv_id, IsPinned.face_id])
    rwa [IsPinned.arrow_face] at h

include hW in
/-- **Adjunctions from a grid.** Let `α`, `β`, `γ`, `δ` be cells between triangles: `α` to the
triangle `ω₁₃₄`, `β` from `ω₁₂₄`, `γ` to `ω₀₁₃` and `δ` from `ω₀₂₃`. Suppose that the long sides of
`α` and `β` have an invertible composite, and so have those of `γ` and `δ`, that one short side of
each of the four is invertible, and that the other one is a cup for `α`, the same cup for `γ`, and a
cap for `β` and `δ`: it starts, or ends, at a copy of an identity. Then `ω` presents an adjunction.
-/
theorem isAdjunctionCell_of_grid {α β γ δ : HoArrow (W _⦋2⦌)}
    (hα : α.tgt = triangleOf W ω 1 3 4) (hβ : β.src = triangleOf W ω 1 2 4)
    (hγ : γ.tgt = triangleOf W ω 0 1 3) (hδ : δ.src = triangleOf W ω 0 2 3)
    (hα₀ : (α.map (W.δ 0)).IsIso) (hβ₂ : (β.map (W.δ 2)).IsIso) (hγ₂ : (γ.map (W.δ 2)).IsIso)
    (hδ₀ : (δ.map (W.δ 0)).IsIso)
    (hl : ∃ z, HoArrow.IsIso z ∧ HoArrow.IsComposite (α.map (W.δ 1)) (β.map (W.δ 1)) z)
    (hr : ∃ z, HoArrow.IsIso z ∧ HoArrow.IsComposite (γ.map (W.δ 1)) (δ.map (W.δ 1)) z)
    (hu : ∃ z, HoArrow.IsIso z ∧ HoArrow.IsComposite z (α.map (W.δ 2)) (γ.map (W.δ 0)))
    (hη : ∃ z, HoArrow.IsIso z ∧ z.src = edgeOf W ω 1 1 ∧ z.tgt = (α.map (W.δ 2)).src)
    (hε : ∃ z, HoArrow.IsIso z ∧ z.src = (δ.map (W.δ 2)).tgt ∧ z.tgt = edgeOf W ω 2 2)
    (hε' : ∃ z, HoArrow.IsIso z ∧ z.src = (β.map (W.δ 0)).tgt ∧ z.tgt = edgeOf W ω 2 2) :
    AdmitsAdjoints.IsAdjunctionCell W ω := by
  obtain ⟨sA, _, a⟩ := α
  obtain ⟨_, tB, b⟩ := β
  obtain ⟨sC, _, c⟩ := γ
  obtain ⟨_, tD, d⟩ := δ
  obtain rfl := hα
  obtain rfl := hβ
  obtain rfl := hγ
  obtain rfl := hδ
  have iso : ∀ {θ : ⦋1⦌ ⟶ ⦋2⦌} {x y : levelPoint W 2} {x' y' : levelPoint W 1}
      (hx : levelMap θ x = x') (hy : levelMap θ y = y') (f : hW.Cell x y),
      ((HoPoint.arrow f).map (W.map θ.op)).IsIso → IsIso (hW.face θ hx hy f) := fun hx hy f h =>
    isIso_of_isIso_arrow (by rwa [IsPinned.arrow_face])
  have comp : ∀ {x y y' z : levelPoint W 2} {x₁ y₁ z₁ : levelPoint W 1}
      (hx : levelMap (SimplexCategory.δ (1 : Fin 3)) x = x₁)
      (hy : levelMap (SimplexCategory.δ (1 : Fin 3)) y = y₁)
      (hy' : levelMap (SimplexCategory.δ (1 : Fin 3)) y' = y₁)
      (hz : levelMap (SimplexCategory.δ (1 : Fin 3)) z = z₁) (f : hW.Cell x y) (g : hW.Cell y' z),
      (∃ w, HoArrow.IsIso w ∧ HoArrow.IsComposite ((HoPoint.arrow f).map (W.δ 1))
        ((HoPoint.arrow g).map (W.δ 1)) w) → IsIso (hW.face _ hx hy f ≫ hW.face _ hy' hz g) := by
    rintro x y y' z x₁ y₁ z₁ hx hy hy' hz f g ⟨w, hw, hc⟩
    have e := arrow_comp_eq (f := hW.face _ hx hy f) (g := hW.face _ hy' hz g) (w := w)
      (by rwa [IsPinned.arrow_face, IsPinned.arrow_face])
    exact isIso_of_isIso_arrow (e ▸ hw)
  have hl' := comp rfl (IsPinned.levelMap_δ_one ω (by decide) (by decide))
    (IsPinned.levelMap_δ_one ω (by decide) (by decide)) rfl a b hl
  have hr' := comp rfl (IsPinned.levelMap_δ_one ω (by decide) (by decide))
    (IsPinned.levelMap_δ_one ω (by decide) (by decide)) rfl c d hr
  have ha₀ := iso rfl (IsPinned.levelMap_δ_zero ω (by decide) (by decide)) a hα₀
  have hb₂ := iso (IsPinned.levelMap_δ_two ω _ _ _) rfl b hβ₂
  have hc₂ := iso rfl (IsPinned.levelMap_δ_two ω _ _ _) c hγ₂
  have hd₀ := iso (IsPinned.levelMap_δ_zero ω (by decide) (by decide)) rfl d hδ₀
  have cell : ∀ {x y : levelPoint W 1}, (∃ z, HoArrow.IsIso z ∧ z.src = x ∧ z.tgt = y) →
      ∃ f : hW.Cell x y, IsIso f := by
    rintro x y ⟨z, hz, hs, ht⟩
    obtain ⟨f, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 1) z (p := ⟨x⟩) (q := ⟨y⟩) hs ht
    exact ⟨f, isIso_of_isIso_arrow hz⟩
  obtain ⟨p, hp⟩ := cell (y := levelMap (SimplexCategory.δ (2 : Fin 3)) sA) hη
  obtain ⟨r, hr⟩ := cell (x := levelMap (SimplexCategory.δ (0 : Fin 3)) tB) hε'
  obtain ⟨s, hs⟩ := cell (x := levelMap (SimplexCategory.δ (2 : Fin 3)) tD) hε
  obtain ⟨q, hq, hqa⟩ : ∃ q : hW.Cell (levelMap (SimplexCategory.δ (0 : Fin 3)) sC)
      (levelMap (SimplexCategory.δ (2 : Fin 3)) sA), IsIso q ∧
      q ≫ hW.face _ rfl (IsPinned.levelMap_δ_two ω 1 3 4) a =
        hW.face _ rfl (IsPinned.levelMap_δ_zero ω (by decide) (by decide)) c := by
    obtain ⟨z, hz, hc⟩ := hu
    obtain ⟨hs, ht⟩ : z.src = levelMap (SimplexCategory.δ (0 : Fin 3)) sC ∧
        z.tgt = levelMap (SimplexCategory.δ (2 : Fin 3)) sA := by
      obtain ⟨x, y, t, u, v, w, -, rfl, e, e'⟩ := hc
      exact ⟨(congrArg HoArrow.src e').symm, (congrArg HoArrow.src e).symm⟩
    obtain ⟨q, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 1) z (p := ⟨_⟩) (q := ⟨_⟩) hs ht
    refine ⟨q, isIso_of_isIso_arrow hz, HoPoint.arrow_injective ?_⟩
    refine (arrow_comp_eq (w := (HoPoint.arrow c).map (W.δ 0)) ?_).trans
      (IsPinned.arrow_face ..).symm
    rwa [IsPinned.arrow_face]
  have hv : levelMap (SimplexCategory.δ (1 : Fin 2)) (levelMap (SimplexCategory.δ (0 : Fin 3)) sA) =
      levelMap (SimplexCategory.δ (0 : Fin 2)) (levelMap (SimplexCategory.δ (2 : Fin 3)) sA) :=
    (IsPinned.levelMap_levelMap (by ext i; fin_cases i; rfl) sA).trans
      (IsPinned.levelMap_levelMap rfl sA).symm
  let κ := hW.face _ (IsPinned.levelMap_edge_vertex ω (by decide : (3 : Fin 5) ≤ 4)).1 hv
    (inv (hW.face _ rfl (IsPinned.levelMap_δ_zero ω (by decide) (by decide)) a)) ≫
      hW.face _ rfl (IsPinned.levelMap_edge_vertex ω (le_refl 1)).2 (inv p)
  have hκ : IsIso (vertexCell hW 3 1 κ) := by
    have := hW.isIso_face _ (IsPinned.levelMap_edge_vertex ω (by decide : (3 : Fin 5) ≤ 4)).1 hv
      (inv (hW.face _ rfl (IsPinned.levelMap_δ_zero ω (by decide) (by decide)) a))
    have := hW.isIso_face _ rfl (IsPinned.levelMap_edge_vertex ω (le_refl 1)).2 (inv p)
    have : IsIso κ := inferInstance
    exact hW.isIso_face _ _ _ κ
  refine isAdjunctionCell_of_zigzags hW κ
    (p ≫ hW.face _ rfl (IsPinned.levelMap_δ_two ω 1 3 4) a)
    (hW.face _ (IsPinned.levelMap_δ_two ω 0 2 3) rfl d ≫ s)
    (hW.face _ (IsPinned.levelMap_δ_zero ω (by decide) (by decide)) rfl b ≫ r) ?_ ?_
  · have h := isIso_paste_comp_paste hW a b (vertexCell hW 3 1 κ ≫ p)
      (inv (hW.face _ rfl (IsPinned.levelMap_δ_zero ω (by decide) (by decide)) a))
      (inv (hW.face _ (IsPinned.levelMap_δ_two ω _ _ _) rfl b)) r inferInstance inferInstance
      inferInstance hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hl'
    rwa [Category.assoc, IsIso.inv_hom_id, IsIso.hom_inv_id] at h
  · have h := isIso_paste_comp_paste hW c d
      (inv (hW.face _ rfl (IsPinned.levelMap_δ_two ω _ _ _) c)) (p ≫ inv q) s
      (inv (hW.face _ (IsPinned.levelMap_δ_zero ω (by decide) (by decide)) rfl d)) inferInstance
      inferInstance hs inferInstance (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hr'
    rwa [← hqa, Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, IsIso.hom_inv_id] at h

end Zigzag

end AdditionalLemmas
