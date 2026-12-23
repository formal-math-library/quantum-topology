/-
Detection at the base point between any families of a part.
-/
import Canon.FusionFieldTheory.Proofs.Extension.PartTwoHom
import Canon.FusionFieldTheory.Proofs.Powers.CircleSymmetry

/-!
# Detection at the base point in a part

The spaces of 3-morphisms between any 2-morphisms of a part on classes of semisimple bimodule
categories are homotopy discrete. So over the circle the 3-morphisms of the part are detected at
the base point, between any families of 1-morphisms over any families of objects.

## Main results

* `FusionFieldTheory.Powers.faithful_baseValue_part`: **detection in a part.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (HasEdgesIn EdgeClasses separableEdges)
open TensorCat

noncomputable section

namespace FusionFieldTheory.Powers

variable {k : Type} [Field k] [PerfectField k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hD : IsSymmetricMonoidalComplete D) {F : Set (EdgeClasses A)}
  (hF : F ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)
  {x y : (circleSpace D).Obj} {x₀ y₀ : (D.obj oneLabel).Obj}
  (hx : objMap (circleEval D) x = x₀) (hy : objMap (circleEval D) y = y₀)
  {b b' : (homSpace (circleSpace D) x y).Obj} {c c' : ((D.obj oneLabel).homSpace x₀ y₀).Obj}
  (hb : objMap (homSpaceMapOfEq (circleEval D) hx hy) b = c)
  (hb' : objMap (homSpaceMapOfEq (circleEval D) hx hy) b' = c')

include hD hF hι in
/-- **Detection in a part.** Over the circle the 3-morphisms of the part are detected at the base
point, between any families. -/
theorem faithful_baseValue_part :
    (hoCat.map (homSpaceMapOfEq (homSpaceMapOfEq (circleEval D) hx hy) hb hb')).Faithful := by
  obtain ⟨_, _, _, _, -, -, -, -, -, hdisc⟩ := exists_twoHom_label P hD hF hι c c'
  have hYc : IsCompleteNFoldSegal
      (D.obj oneLabel ⋙ ihom circle : NUpleSimplicialSpace.{0} 3) :=
    (isSymmetricMonoidalComplete_powerTarget circle hD).2 oneLabel
  exact faithful_baseValue hx hy hb hb' (hD.2 oneLabel) hYc hdisc

end FusionFieldTheory.Powers
