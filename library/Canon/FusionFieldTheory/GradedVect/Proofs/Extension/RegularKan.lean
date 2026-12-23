/-
The levels of the oriented bordisms without critical points.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedSlice

/-!
# Oriented bordisms without critical points, level by level

The oriented products of framed curves are weakly equivalent to the levels of the bordisms without
critical points of the last time. So operators which keep the cuts of the other directions act on
these levels by weak equivalences: this holds for the degeneracies of the last direction.

## Main results

* `FusionFieldTheory.Extension.isWeakEquivalence_orientedProducts_app`: the products.
* `FusionFieldTheory.Extension.isWeakEquivalence_orientedRegular_map`: **operators of the last
  direction alone are weak equivalences**.
-/

open CategoryTheory Simplicial Opposite HigherCat Canon Canon.Bordism
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (IsRegular regularSub forgetLast toRegular ofRegular Directions)

noncomputable section

namespace FusionFieldTheory.Extension

/-- Framed curves times the interval, oriented by the positive sign, at all indices. -/
def orientedProducts : forgetLast ⋙ fieldBord (frameType 1 1) ⟶ orientedRegular.toDiagram :=
  Functor.whiskerLeft forgetLast baseColour ≫ toRegular ≫ positiveFrames

/-- **The oriented products are weak equivalences** at every index. -/
theorem isWeakEquivalence_orientedProducts_app (d : CobordismLow.Local.Index 2) :
    HigherCat.IsWeakEquivalence (orientedProducts.app d) := by
  let r := regularFrame.app d ≫ ofRegular d ≫ (forgetColour Directions).app (forgetLast.obj d)
  have hl : orientedProducts.app d ≫ r = 𝟙 _ := by
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun τ ↦ ?_
    change ((forgetColour Directions).app (forgetLast.obj d)).app L ((ofRegular d).app L
      ((regularFrame.app d).app L ((positiveFrames.app d).app L ((toRegular.app d).app L
        ((baseColour.app (forgetLast.obj d)).app L τ))))) = τ
    rw [regularFrame_baseProduct]
    refine (congrArg (((forgetColour Directions).app (forgetLast.obj d)).app L)
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (CobordismLow.Slices.toRegular_app_comp_ofRegular d) L) _)).trans ?_
    exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl
  intro W _
  refine ⟨fun a b hab ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := HomotopyClass.mk_surjective a
    obtain ⟨b, rfl⟩ := HomotopyClass.mk_surjective b
    refine mk_eq_of_baseProduct d a b ?_
    rw [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk] at hab
    simpa only [orientedProducts, NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc]
      using hab
  · obtain ⟨c, rfl⟩ := HomotopyClass.mk_surjective c
    refine ⟨HomotopyClass.mk (r ≫ c), ?_⟩
    rw [HomotopyClass.precomp_mk, ← Category.assoc, hl, Category.id_comp]

/-- **Operators of the last direction alone** act by weak equivalences on the oriented bordisms
without critical points. -/
theorem isWeakEquivalence_orientedRegular_map {d d' : CobordismLow.Local.Index 2} (f : d ⟶ d')
    [IsIso (forgetLast.map f)] :
    HigherCat.IsWeakEquivalence (orientedRegular.toDiagram.map f) := by
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_orientedProducts_app d) ?_
  rw [← orientedProducts.naturality]
  have : IsIso ((forgetLast ⋙ fieldBord (frameType 1 1)).map f) :=
    inferInstanceAs (IsIso ((fieldBord (frameType 1 1)).map (forgetLast.map f)))
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_orientedProducts_app d')

end FusionFieldTheory.Extension
