import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Globular

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

namespace CategoryTheory

namespace UpleInfiniteDirections

/-- The object `c = (⟨1⟩, ([0], [0], …))` of `Γᵒᵖ × Δ^{ℕ ∖ {1}}`, in every direction but direction
`1`,
one `[0]`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.8, p. 12.
Catalogue: qt-def-non-smooth-d-categories-uple-and-globular-model-structures. -/
def pointObject : FinPointed × (↥({1}ᶜ : Set ℕ) → SimplexCategory)ᵒᵖ :=
  (FinPointed.of 1, op fun _ => ⦋0⦌)

/-- (1) The declaration at `ι = ℕ`: `Y_c ⊠ φ_{1,1}`, the Segal map `Y[1] ⊔_{Y[0]} Y[1] → Y[2]` in
direction `1`, lies in the uple localising set on `Γ × Δ^ℕ`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.8, p. 12.
Catalogue: qt-def-non-smooth-d-categories-uple-and-globular-model-structures. -/
theorem mem_upleLocalizingSet_nat :
    GammaMultisimplicialPresheaf.upleLocalizingSet ℕ
      ((((𝟭 _).prod (Multisimplex.restrict ({1}ᶜ : Set ℕ)).op).prod'
          (Prod.snd _ _ ⋙ (Pi.eval (fun _ => SimplexCategory) 1).op)).whiskerLeft
        ((externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr pointObject))
            (SimplicialPresheaf.deltaSegalLocalizer 1 1)))) := by
  have hw : SimplicialPresheaf.rezkLocalizingMaps (SimplicialPresheaf.deltaSegalLocalizer 1 1) :=
    Or.inl (MorphismProperty.ofHoms.mk ((1, 1) : ℕ × ℕ))
  refine Or.inl ((MorphismProperty.iSup_iff _ _).2 ⟨1, MorphismProperty.ofHoms.mk
    (⟨pointObject, ⟨Arrow.mk (SimplicialPresheaf.deltaSegalLocalizer 1 1), hw⟩⟩ :
      (FinPointed × (↥({1}ᶜ : Set ℕ) → SimplexCategory)ᵒᵖ) ×
        {f : Arrow (SimplexCategoryᵒᵖ ⥤ SSet.{0}) //
          SimplicialPresheaf.rezkLocalizingMaps f.hom})⟩)

/-- (2) The index `ι = ℕ` is not of the print's finite form `Fin d`: `ℕ` is in bijection with no
`Fin d`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.8, p. 12.
Catalogue: qt-def-non-smooth-d-categories-uple-and-globular-model-structures. -/
theorem nat_not_equiv_fin (d : ℕ) : IsEmpty (ℕ ≃ Fin d) :=
  ⟨fun e => by
    have : Finite ℕ := Finite.of_equiv _ e.symm
    exact not_finite ℕ⟩

end UpleInfiniteDirections

end CategoryTheory
