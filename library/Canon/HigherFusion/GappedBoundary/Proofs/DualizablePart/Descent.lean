import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Cells

/-!
# Triangle identities for given lifts of zigzag data

Zigzag data at a pinned simplex, with given cells over the vertices of the path and given cells
over the unit and the counit, has invertible zigzag on the right adjoint, and the given unit has a
counit with the triangle identities.

## Main results

* `HigherFusion.DualizablePart.exists_isTriangleData_of_lifts`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace HigherFusion.DualizablePart

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}
  (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) {ω : levelPoint (pinned Y) 4}
  {q : HoArrow (constSimplicialSpace ((Y _⦋2⦌) _⦋0⦌))} {η ε : HoArrow (Y _⦋1⦌)}

/-- The given cell over the unit of zigzag data has a counit with the triangle identities, and
with the given cell over the counit an invertible zigzag on the right adjoint. -/
theorem exists_isTriangleData_of_lifts (h : IsLevelZigzag (mapPoint (pinnedι Y) ω) q η ε)
    (κ₀ : (isPinned_pinned hrows hcols).Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 2) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 0) ω)) (h₀ : pinnedImage κ₀ = copyVertex q 0)
    (κ₁ : (isPinned_pinned hrows hcols).Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 3) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) ω)) (h₁ : pinnedImage κ₁ = copyVertex q 1)
    (κ₂ : (isPinned_pinned hrows hcols).Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 4) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 2) ω)) (h₂ : pinnedImage κ₂ = copyVertex q 2)
    (η' : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω 1 1) (edgeOf _ ω 1 3))
    (hη : pinnedImage η' = η)
    (ε' : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω 0 2) (edgeOf _ ω 2 2))
    (hε : pinnedImage ε' = ε) :
    IsIso ((isPinned_pinned hrows hcols).rightZigzag η' ε') ∧
      ∃ (a : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω 1 2) (edgeOf _ ω 3 4))
        (b : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω 0 1) (edgeOf _ ω 2 3))
        (_ : IsIso a) (_ : IsIso b) (ε₁ : (isPinned_pinned hrows hcols).Cell
          (edgeOf _ ω 0 2) (edgeOf _ ω 2 2)),
        (isPinned_pinned hrows hcols).IsTriangleData a b η' ε₁ := by
  have hW := isPinned_pinned hrows hcols
  obtain ⟨A, B, hA, hB, hsA, hBA⟩ :=
    exists_pinned_copies hrows hcols h.src_copy h.tgt_copy κ₀ h₀ κ₁ h₁ κ₂ h₂
  have hr : IsIso (hW.rightZigzag η' ε') := by
    obtain ⟨W, V, r, hWs, hWt, hW₂, hW₀, hVs, hVt, hV₂, hV₀, hr, hi⟩ := h.right_zigzag
    obtain ⟨c₁, hc₁, ⟨e₁, _, h₁'⟩, -⟩ := exists_whisker_left hrows hcols
      (i := 0) (j := 1) (k := 1) (k' := 3) (by decide) (by decide) (by decide) η' W hWs hWt
      (hW₀.trans hη.symm) hW₂
    obtain ⟨c₂, hc₂, -, e₂, _, h₂'⟩ := exists_whisker_right hrows hcols
      (i := 0) (j := 2) (k := 3) (i' := 2) (by decide) (by decide) (by decide) ε' V hVs hVt
      (hV₂.trans hε.symm) hV₀
    have e : pinnedImage (c₁ ≫ c₂) = r := pinnedImage_comp_eq (hrows _) c₁ c₂ hc₁ hc₂ hr
    have := isIso_of_isIso_image hrows hcols (c₁ ≫ c₂) (by rw [e]; exact hi)
    rw [h₁', h₂', Category.assoc, isIso_comp_left_iff, ← Category.assoc, isIso_comp_right_iff]
      at this
    exact this
  refine ⟨hr, inv A, inv B, inferInstance, inferInstance,
    hW.exists_isTriangleData (inv A) (inv B) η' ε' ?_ hr⟩
  obtain ⟨W, V, r, s, hWs, hWt, hW₂, hW₀, hVs, hVt, hV₂, hV₀, hr, hs⟩ := h.left_zigzag
  rw [IsPinned.leftZigzag, IsPinned.copyCounit]
  simp only [IsIso.inv_inv]
  obtain ⟨c₁, hc₁, ⟨e₁, _, h₁'⟩, -⟩ := exists_whisker_right hrows hcols
    (i := 3) (j := 3) (k := 4) (i' := 1) (by decide) (by decide) (by decide)
    (hW.sourceCell (by decide) (by decide) A ≫ η') W hWs hWt
    (pinnedImage_comp_eq (hrows _) _ _ hsA hη hW₂).symm hW₀
  obtain ⟨c₂, hc₂, -, e₂, _, h₂'⟩ := exists_whisker_left hrows hcols
    (i := 1) (j := 2) (k := 4) (k' := 2) (by decide) (by decide) (by decide)
    (hW.hcomp (by decide) (by decide) (by decide) (by decide) B A ≫ ε') V hVs hVt
    (pinnedImage_comp_eq (hrows _) _ _ hBA hε hV₀).symm hV₂
  have e : pinnedImage (c₁ ≫ c₂) = r := pinnedImage_comp_eq (hrows _) c₁ c₂ hc₁ hc₂ hr
  obtain ⟨⟨g, hg⟩⟩ := isSplitEpi_of_image hrows hcols (c₁ ≫ c₂) (v := s)
    (by rw [e, IsPinned.mapPoint_edgeOf]; exact hs)
  refine IsSplitEpi.mk' ⟨e₂ ≫ g ≫ e₁, ?_⟩
  rw [h₁', h₂'] at hg
  rw [← cancel_mono e₂]
  simpa only [Category.assoc, Category.id_comp, Category.comp_id] using
    congrArg (e₂ ≫ ·) hg

end HigherFusion.DualizablePart
