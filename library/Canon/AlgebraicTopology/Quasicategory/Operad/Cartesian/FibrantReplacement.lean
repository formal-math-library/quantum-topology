import Canon.AlgebraicTopology.Quasicategory.Operad.Cartesian

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace CategoryTheory.MorphismProperty

/-- A fibrant replacement for a class `A` of `P`-anodyne maps: `α : id → E`, `E` preserving
filtered colimits, `EX` with the extension property for `A`, `α_X ∈ A`.
See more: Lurie, Higher Algebra, §B.2, unnumbered (within the proof of Theorem B.0.20).
Catalogue: qt-con-fibrant-replacement-functor-e-for-set-p-case-of-finite-k. -/
structure FibrantReplacementFunctor {𝒞 : Type*} [Category 𝒞] [HasTerminal 𝒞]
    (A : MorphismProperty 𝒞) where
  /-- The replacement functor `E`. -/
  E : 𝒞 ⥤ 𝒞
  /-- The transformation `α : id → E`. -/
  α : 𝟭 𝒞 ⟶ E
  /-- `E` preserves filtered colimits. -/
  preservesFilteredColimits : PreservesFilteredColimits E
  /-- `EX → ∗` has the right lifting property against `A`: `EX` is fibrant. -/
  fibrant (X : 𝒞) : A.rlp (terminal.from (E.obj X))
  /-- `α_X : X → EX` lies in `A`. -/
  anodyne (X : 𝒞) : A (α.app X)

end CategoryTheory.MorphismProperty
