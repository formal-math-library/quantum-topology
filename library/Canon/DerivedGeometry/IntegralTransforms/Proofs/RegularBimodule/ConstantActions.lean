import Canon.DerivedGeometry.SurfaceTFT.Proofs.CircleValue.ConstantTuples
import Canon.Lemmas.FurtherNotions.AssociatedMap.Actions
import Canon.Lemmas.FurtherNotions.BimoduleTuples.Filling

/-!
# Constant tuples act strictly on the sheaves on a stack

The sheaves on the constant tuples of a perfect stack `Y` over `S` act on the pointed maps out of
their positions, naturally in `Y`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.1.

## Main definitions and results

* `FurtherNotions.BimoduleTuples.constantStrictAction Y`: the action.
* `FurtherNotions.BimoduleTuples.constantStrictAction_natural`: it commutes with pullback.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory FurtherNotions.AssociatedMap
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT FieldTheoryResults.SurfaceTFT

noncomputable section

namespace FurtherNotions.BimoduleTuples

variable {k : Type u} [CommRing k] {S : Prestack k}

/-- **The constant tuples of a stack act on its sheaves.** -/
def constantStrictAction (Y : PerfectOver S) :
    StrictAction (spanDiagramsOver.forwardValues (quasicategory_sheaves (S := S)) (everywhere Y))
      (qcProj (stackOf Y)) where
  act a := constantSections ((simplicialPointsOver k).obj (stackOf Y))
    (simplicialModuleFamilyProj k) a
  act_proj a := constantSections_proj ((simplicialPointsOver k).obj (stackOf Y)) _ a
  act_natural {a b} g := by
    have h : (sheaves S).map ((everywhere Y).map (FinPtd.changeUniverse.map g)) =
        (tupleSections (simplicialModuleFamilyProj k)).map
          ((constantTuples ((simplicialPointsOver k).obj (stackOf Y))).map g) :=
      congrArg (tupleSections (simplicialModuleFamilyProj k)).map
        (Hom.ext' rfl fun _ _ _ _ => ((simplicialPointsOver k).congr_map
          ((PerfectOver.forget S).map_id Y)).trans ((simplicialPointsOver k).map_id _))
    exact (congrArg (fun r => r ▷ _ ≫ _) h).trans
      (constantSections_map ((simplicialPointsOver k).obj (stackOf Y))
        (simplicialModuleFamilyProj k) g)
  isCoCartesianEdge_act a x v hx :=
    isCoCartesianEdge_constantSections ((simplicialPointsOver k).obj (stackOf Y))
      (isCoCartesianFamily_simplicialModuleFamilyProj k).1 a x v hx
  exists_isEquivalence a :=
    ⟨constantValue ((simplicialPointsOver k).obj (stackOf Y)) (simplicialModuleFamilyProj k) (𝟙 a),
      isEquivalence_constantValue_id ((simplicialPointsOver k).obj (stackOf Y))
        (isCoCartesianFamily_simplicialModuleFamilyProj k) a,
      constantValue_ι ((simplicialPointsOver k).obj (stackOf Y)) (𝟙 a)⟩

/-- The action of constant tuples commutes with pullback. -/
theorem constantStrictAction_natural {Y Y' : PerfectOver S} (g : Y' ⟶ Y) (a : FinPtd.{u + 1}) :
    (sheaves S).map ((everywhereHom g).app (FinPtd.changeUniverse.obj a)) ▷ nerve (Under a) ≫
        (constantStrictAction Y').act a =
      (constantStrictAction Y).act a ≫ qcPullback ((PerfectOver.forget S).map g) := by
  have hc : ∀ Z : Prestack k, constantSections ((simplicialPointsOver k).obj Z)
      (simplicialModuleFamilyProj k) a =
      PointedTuple.spreadFamily (n := a.card) (simplicialModuleFamilyProj k)
        ((simplicialPointsOver k).obj Z) (𝟙 (nerve (Under a))) := fun Z =>
    MarkedPair.sectionsAlong_congr rfl (Category.id_comp _).symm _ _
  have h := spreadFamily_natural (n := a.card) ((PerfectOver.forget S).map g) (𝟙 (nerve (Under a)))
  rw [← hc, ← hc] at h
  exact h

end FurtherNotions.BimoduleTuples

end
