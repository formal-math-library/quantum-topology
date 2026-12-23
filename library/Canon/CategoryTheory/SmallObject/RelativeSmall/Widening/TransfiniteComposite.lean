import Canon.CategoryTheory.SmallObject.RelativeSmall

namespace CategoryTheory

namespace MorphismProperty

open Limits

universe w v u

/-- Under the source's standing hypothesis (`C` cocomplete), a map `f` is a transfinite
composite of shape `J` of maps in `W` in the library's sense exactly when, as printed, there is a
`J`-sequence `V` (a functor continuous at every limit element) whose successor maps
`V(α) ⟶ V(α + 1)` lie in `W` and such that `f` is, up to isomorphism of arrows, the map
`V(⊥) ⟶ colim V`.
Regime: the source assumes `C` cocomplete; the library's notion asks only that the colimit of the
sequence at hand exist (it is part of the data), so the hypothesis `HasColimitsOfSize.{w, w} C`
is relaxed there and imposed here.
See more: Schwede, Symmetric spectra, §1.1, unnumbered (Transfinite composition), p. 416. -/
theorem nonempty_transfiniteCompositionOfShape_iff_printed {C : Type u} [Category.{v} C]
    [HasColimitsOfSize.{w, w} C] (W : MorphismProperty C) (J : Type w) [LinearOrder J]
    [SuccOrder J] [OrderBot J] [WellFoundedLT J] {X Y : C} (f : X ⟶ Y) :
    Nonempty (W.TransfiniteCompositionOfShape J f) ↔
      ∃ (V : J ⥤ C) (_ : V.IsWellOrderContinuous),
        (∀ j : J, ¬IsMax j → W (V.map (homOfLE (Order.le_succ j)))) ∧
          Nonempty (Arrow.mk f ≅ Arrow.mk (colimit.ι V ⊥)) := by
  constructor
  · rintro ⟨h⟩
    refine ⟨h.F, inferInstance, h.map_mem, ⟨Arrow.isoMk h.isoBot.symm
      (h.isColimit.coconePointUniqueUpToIso (colimit.isColimit h.F)) ?_⟩⟩
    have hc := h.isColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit h.F) ⊥
    simp only [Arrow.mk_hom, Iso.symm_hom, ← h.fac, Category.assoc]
    rw [hc]
    rfl
  · rintro ⟨V, hV, hmem, ⟨e⟩⟩
    let t : W.TransfiniteCompositionOfShape J (colimit.ι V ⊥) :=
      { F := V
        isoBot := Iso.refl _
        incl := (colimit.cocone V).ι
        isColimit := colimit.isColimit V
        fac := by simp
        map_mem := hmem }
    exact ⟨t.ofArrowIso e.symm⟩

/-- The poset `ℕ`, as a category, is not cocomplete, yet the map `0 ⟶ 1` is a transfinite
composite of shape `Fin 2` of maps in the class of all maps: the library's notion applies in a
category where the source's standing hypothesis fails.
Regime: the source assumes `C` cocomplete; here that hypothesis fails (the identity diagram of
`ℕ` has no colimit) while the library's notion is inhabited.
See more: Schwede, Symmetric spectra, §1.1, unnumbered (Transfinite composition), p. 416. -/
theorem nat_not_cocomplete_and_transfiniteComposite :
    ¬ HasColimitsOfSize.{0, 0} ℕ ∧
      Nonempty ((⊤ : MorphismProperty ℕ).TransfiniteCompositionOfShape (Fin 2)
        (homOfLE (Nat.zero_le 1) : (0 : ℕ) ⟶ 1)) := by
  refine ⟨fun h ↦ ?_, ⟨TransfiniteCompositionOfShape.ofMem _ trivial⟩⟩
  have hle : colimit (𝟭 ℕ) + 1 ≤ colimit (𝟭 ℕ) := leOfHom (colimit.ι (𝟭 ℕ) _)
  omega

end MorphismProperty

end CategoryTheory
