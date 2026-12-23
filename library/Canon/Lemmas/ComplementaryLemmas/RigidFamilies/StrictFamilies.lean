import Canon.Lemmas.ComplementaryLemmas.RigidFamilies.Invariance
import Canon.Lemmas.ComplementaryLemmas.RigidFamilies.OrderedFamilies
import Canon.Lemmas.InfinityCat.ModuleCategory.OrderedStrictAction
import Canon.Lemmas.InfinityCat.OrderedMonoidModule
import Canon.Lemmas.FurtherNotions.AssociatedMap.ActionEnds

/-!
# Strict families of partial orders

Let the values of a functor `G` from a category to infinity-categories be, naturally, the nerves of
those of a functor `F` to partial orders.  Then the infinity-categories of the diagram of `G` form
the family of `F`, so that adjoints and adjointable squares are read off from the monotone maps.

## Main results

* `ComplementaryLemmas.isEquivalenceOver_strictAction`: the comparison of the two families.
* `ComplementaryLemmas.exists_continuous_rightAdjoint`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.OrderedElements Opposite

namespace ComplementaryLemmas

attribute [local instance] TwoCells.homCategoryQCat

variable {I : Type} [Category.{0} I] {F : I ⥤ PartOrd.{0}}

/-- The family classified by the diagram of `G` is the family of partial orders of `F`. -/
theorem isEquivalenceOver_strictAction {G : I ⥤ CatObj.{0}}
    (φ : ∀ i, (G.obj i).carrier ≅ nerve (Fibre F i))
    (hφ : ∀ {i j : I} (f : i ⟶ j) (x : (G.obj i).carrier _⦋0⦌),
      (nerveEquiv ((φ j).hom.app _
        ((show (G.obj i).carrier ⟶ (G.obj j).carrier from G.map f).app _ x))).val =
        F.map f (nerveEquiv ((φ i).hom.app _ x)).val) :
    IsEquivalenceOver (catElements.proj (strictDiagram G)) (nerveMap (π F))
      (strictAction φ hφ).toFibration := by
  have hG := isCoCartesianFibration_catElementsProj (strictDiagram G)
  have := hG.1
  have : Quasicategory (catElements (strictDiagram G)) :=
    quasicategory_of_innerFibration (catElements.proj (strictDiagram G))
  have h := (strictAction φ hφ).isClassifyingEquivalence_toFibration
    (isCoCartesianFibration_nerveMap_π F)
  exact h.2.isEquivalence.isEquivalenceOver hG (isCoCartesianFibration_nerveMap_π F) h.2.1

/-- The fibre over `b` is the nerve of `F b`. -/
noncomputable def nerveIsoFibre (b : I) : nerve (F.obj b) ≅ (orderedFibre F b).obj where
  hom := (fromNerve b).hom
  inv := (toNerve b).hom
  hom_inv_id := (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((fibreIso F b).hom_inv_id_assoc _)).trans rfl)
  inv_hom_id := (Category.assoc _ _ _).trans ((congrArg ((fibreIso F b).inv ≫ ·) (show _ =
    (fibreIso F b).hom from rfl)).trans (fibreIso F b).inv_hom_id)

/-- A monotone map that preserves all least upper bounds gives a functor of fibres that preserves
small colimits. -/
theorem preservesSmallColimits_fibreMap {a b : I} (f : F.obj a →o F.obj b)
    (h : ∀ S x, IsLUB S x → IsLUB (f '' S) (f x)) :
    PreservesSmallColimits.{w} (OrderedElements.fibreMap f).hom :=
  (OrderedAction.preservesSmallColimits_conj_iff (nerveIsoFibre a) (nerveIsoFibre b) _).2
    (OrderedMonoidModule.preservesSmallColimits_nerveMap f.monotone h)

/-- **Continuous right adjoints of transports** from monotone maps that preserve least upper
bounds. -/
theorem exists_continuous_rightAdjoint {a b : I} {f : a ⟶ b} {R : F.obj b → F.obj a}
    (h : GaloisConnection (F.map f) R) (hR : ∀ S x, IsLUB S x → IsLUB (R '' S) (R x)) :
    ∃ (t : Transport (nerveMap (π F)) f) (R' : orderedFibre F b ⟶ orderedFibre F a),
      Nonempty (Bicategory.Adjunction t.functor R') ∧ PreservesSmallColimits.{w} R'.hom := by
  obtain ⟨t⟩ := Transport.exists_transport (isCoCartesianFibration_nerveMap_π F) f
  refine ⟨t, OrderedElements.fibreMap ⟨R, h.monotone_u⟩, ⟨adjunctionOfGaloisConnection ?_⟩,
    preservesSmallColimits_fibreMap ⟨R, h.monotone_u⟩ hR⟩
  rw [funext (elementMap_fibreMap _), funext (elementMap_transport t)]
  exact h

end ComplementaryLemmas
