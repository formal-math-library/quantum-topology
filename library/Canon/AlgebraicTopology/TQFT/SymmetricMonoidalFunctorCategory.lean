import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal
import Canon.AlgebraicTopology.TQFT.CobordismHypothesis

open CategoryTheory Limits Opposite

noncomputable section

universe u

local notation "Γᵒᵖ" => InducedCategory Pointed fun l : ℕ => Pointed.of (none : Option (Fin l))

namespace CategoryTheory.SymmetricMonoidalInftyNCategory

open NFoldSimplicialObject

variable {n : ℕ}

/-- Maps of Γ-objects in n-fold simplicial spaces that are levelwise (in `Γ^op` and in every
simplicial degree) weak homotopy equivalences.
Ours: a device for stating `FunctorCategory`; the print names no homotopy theory
of Γ-objects.
See more: Lurie, On the classification of topological field theories, Notation 2.4.1.
See more: Lurie, On the classification of topological field theories, Variant 2.4.3.
Catalogue: qt-con-n-category-fun-c-d-of-symmetric-monoidal-functors. -/
abbrev gammaWeakEquivalences (n : ℕ) :
    MorphismProperty (Γᵒᵖ ⥤ NFoldSimplicialObject n DeltaGenerated.{u}) :=
  (levelwiseWeakEquivalences n).functorCategory _

/-- The Γ-object `⟨l⟩ ↦ E × C⟨l⟩`, with `E` a constant factor.
Ours: a device for stating `FunctorCategory`; the print has only the product
`C′ × C` of Notation 2.4.1.
See more: Lurie, On the classification of topological field theories, Notation 2.4.1.
See more: Lurie, On the classification of topological field theories, Variant 2.4.3.
Catalogue: qt-con-n-category-fun-c-d-of-symmetric-monoidal-functors. -/
abbrev prodGamma (C : SpecialSegalGammaObject.{u} n)
    (E : NFoldSimplicialObject n DeltaGenerated.{u}) :
    Γᵒᵖ ⥤ NFoldSimplicialObject n DeltaGenerated.{u} :=
  C.toGamma ⋙ prod.functor.obj E

/-- `E ↦ E × C⟨•⟩` descends to the homotopy categories: from `Ho` of n-fold simplicial spaces to
the homotopy category of Γ-objects.
Ours: a device for stating `curry_symm_comp`; the print has no such functor.
See more: Lurie, On the classification of topological field theories, Notation 2.4.1.
See more: Lurie, On the classification of topological field theories, Variant 2.4.3.
Catalogue: qt-con-n-category-fun-c-d-of-symmetric-monoidal-functors. -/
def prodGammaHo (C : SpecialSegalGammaObject.{u} n) :
    (levelwiseWeakEquivalences n).Localization ⥤ (gammaWeakEquivalences.{u} n).Localization :=
  Localization.Construction.lift
    ((prod.functor ⋙ (Functor.whiskeringLeft _ _ _).obj C.toGamma) ⋙
      (gammaWeakEquivalences n).Q)
    fun _ _ w hw => Localization.inverts (gammaWeakEquivalences n).Q (gammaWeakEquivalences n) _
      (fun l => levelwiseWeakEquivalences_prod_map_id (C.toGamma.obj l) w hw)

/-- `Fun⊗(C, D)`: an (∞,n)-category with an evaluation `Fun⊗(C, D) × C⟨•⟩ → D⟨•⟩` in the
homotopy category of Γ-objects, such that for every (∞,n)-category `E` classes of maps of
Γ-objects `E × C⟨•⟩ → D⟨•⟩` match morphisms `E → Fun⊗(C, D)` of `Ho`, naturally in `E`, the
identity uncurrying to the evaluation.
The source does not define this object: Variant 2.4.3 only refers to it without a construction.
The hom-sets of the levelwise localisation are classes of functors only for complete levels;
`C⟨l⟩` and `D⟨l⟩` are strict-Segal, not complete, so maps into `D⟨l⟩` may miscount functors.
For this reason no inhabitant and no evaluation at the point are given here.
See more: Lurie, On the classification of topological field theories, Variant 2.4.3.
See more: Lurie, On the classification of topological field theories, Notation 2.4.1.
Catalogue: qt-con-n-category-fun-c-d-of-symmetric-monoidal-functors. -/
structure FunctorCategory (C D : SpecialSegalGammaObject.{u} n) where
  /-- The (∞,n)-category `Fun⊗(C, D)`. -/
  obj : InftyNCategory.{u} n
  /-- The evaluation `Fun⊗(C, D) × C⟨•⟩ → D⟨•⟩`, a morphism of Γ-objects up to homotopy. -/
  ev : (gammaWeakEquivalences n).Q.obj (prodGamma C obj.obj) ⟶
    (gammaWeakEquivalences n).Q.obj D.toGamma
  /-- Currying: classes of maps `E × C⟨•⟩ → D⟨•⟩` match classes of `E → Fun⊗(C, D)`. -/
  curry : ∀ E : InftyNCategory.{u} n,
    ((gammaWeakEquivalences n).Q.obj (prodGamma C E.obj) ⟶
        (gammaWeakEquivalences n).Q.obj D.toGamma) ≃
      ((levelwiseWeakEquivalences n).Q.obj E.obj ⟶ (levelwiseWeakEquivalences n).Q.obj obj.obj)
  /-- Uncurrying is natural along every morphism `φ : E' → E` of `Ho`. -/
  curry_symm_comp : ∀ ⦃E E' : InftyNCategory.{u} n⦄
    (φ : (levelwiseWeakEquivalences n).Q.obj E'.obj ⟶ (levelwiseWeakEquivalences n).Q.obj E.obj)
    (g : (levelwiseWeakEquivalences n).Q.obj E.obj ⟶ (levelwiseWeakEquivalences n).Q.obj obj.obj),
    (curry E').symm (φ ≫ g) = (prodGammaHo C).map φ ≫ (curry E).symm g
  /-- The identity of `Fun⊗(C, D)` uncurries to the evaluation. -/
  curry_symm_id : (curry obj).symm (𝟙 _) = ev

end CategoryTheory.SymmetricMonoidalInftyNCategory
