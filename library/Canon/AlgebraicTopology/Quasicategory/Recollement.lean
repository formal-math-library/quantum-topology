import Canon.AlgebraicTopology.Quasicategory.Stable

universe u

open CategoryTheory Simplicial

namespace SSet

/-- A *recollement* of an ∞-category `C` by full subcategories `C₀` and `C₁` (predicates on the
objects, realised as the full sub-simplicial sets `SSet.fullSubcomplex C Cᵢ`): `C` admits finite
limits; (a) `C₀` and `C₁` are stable under equivalence in `C`; (b) the inclusions `Cᵢ ↪ C` admit
left adjoints `Lᵢ : C ⟶ Cᵢ` (adjunctions in the homotopy 2-category `SSet.QCat`); (c) `L₀` and
`L₁` are left exact; (d) `L₁` carries every object of `C₀` to a final object of `C`; (e) a
morphism `α` of `C` such that `L₀(α)` and `L₁(α)` are equivalences is an equivalence. The left
adjoints are part of the data; `C` *is* a recollement of `C₀` and `C₁` when this type is
inhabited, and `L₀` is then said to be complementary to `L₁`.
See more: Lurie, Higher Algebra, Definition A.8.1.
Catalogue: ht-def-recollement. -/
structure Recollement (C : SSet.{u}) [C.Quasicategory] (C₀ C₁ : C _⦋0⦌ → Prop)
    [(fullSubcomplex C C₀ : SSet.{u}).Quasicategory]
    [(fullSubcomplex C C₁ : SSet.{u}).Quasicategory] where
  /-- `C` admits finite limits: finite diagrams in `C` have limit cones (colimits in `C.op`). -/
  hasFiniteLimits : HasFiniteColimits C.op
  /-- (a) `C₀` is stable under equivalence: an equivalence `x ⟶ y` with `x ∈ C₀` has `y ∈ C₀`. -/
  isClosedUnderEquivalences₀ (s : C _⦋1⦌) : IsEquivalenceEdge s → C₀ (C.δ 1 s) → C₀ (C.δ 0 s)
  /-- (a) `C₁` is stable under equivalence: an equivalence `x ⟶ y` with `x ∈ C₁` has `y ∈ C₁`. -/
  isClosedUnderEquivalences₁ (s : C _⦋1⦌) : IsEquivalenceEdge s → C₁ (C.δ 1 s) → C₁ (C.δ 0 s)
  /-- (b) The localization `L₀ : C ⟶ C₀`. -/
  reflector₀ : (⟨C, ‹_›⟩ : QCat.{u}) ⟶ ⟨fullSubcomplex C C₀, ‹_›⟩
  /-- (b) The adjunction `L₀ ⊣ (C₀ ↪ C)` in `SSet.QCat`. -/
  adj₀ : Bicategory.Adjunction reflector₀ (ObjectProperty.homMk (fullSubcomplex C C₀).ι)
  /-- (b) The localization `L₁ : C ⟶ C₁`. -/
  reflector₁ : (⟨C, ‹_›⟩ : QCat.{u}) ⟶ ⟨fullSubcomplex C C₁, ‹_›⟩
  /-- (b) The adjunction `L₁ ⊣ (C₁ ↪ C)` in `SSet.QCat`. -/
  adj₁ : Bicategory.Adjunction reflector₁ (ObjectProperty.homMk (fullSubcomplex C C₁).ι)
  /-- (c) `L₀` is left exact. -/
  isLeftExact₀ : IsLeftExact reflector₀.hom
  /-- (c) `L₁` is left exact. -/
  isLeftExact₁ : IsLeftExact reflector₁.hom
  /-- (d) `L₁` carries every object of `C₀` to a final object of `C`. -/
  isHomTerminal_reflector₁ (x : C _⦋0⦌) :
    C₀ x → IsHomTerminal C ((reflector₁.hom ≫ (fullSubcomplex C C₁).ι).app _ x)
  /-- (e) `L₀` and `L₁` are jointly conservative. -/
  isEquivalenceEdge_of_reflector (s : C _⦋1⦌) : IsEquivalenceEdge (reflector₀.hom.app _ s) →
    IsEquivalenceEdge (reflector₁.hom.app _ s) → IsEquivalenceEdge s

end SSet
