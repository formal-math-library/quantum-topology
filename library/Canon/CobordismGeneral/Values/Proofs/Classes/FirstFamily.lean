import Canon.CobordismGeneral.Values.Proofs.Classes.Families
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.AttachPath

/-!
# The classes of the caps and of the families of old data

Let the cube times the old data of a pair map to some old data and the cube times the corner to a
cap inside them.  If at each parameter of a family the two regular boxes have no critical points,
the theories with units on all members are those with a universal cap at the members at
representatives of the components.  For the first family this says that its classes are those of
the chosen caps.

## Main results

* `CobordismGeneral.Values.hasRegularBoxes_whiskerLeft_homOfLE`: regular boxes by membership.
* `CobordismGeneral.Values.classesOver_units_eq_iInter_caps`, and `_eq_caps` over connected
  parameters.
-/

open CategoryTheory MonoidalCategory Opposite HigherCat CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

section

open Simplicial

variable {j : ℕ}

/-- Boxes are regular when their values lie in the smaller class. -/
theorem hasRegularBoxes_whiskerLeft_homOfLE {X : Local.Diagram (j + 2)} {R V : Local.Sub X}
    (h : R ≤ V) (v : (Local.part Local.pairOld).toDiagram ⟶ lastTwo j ⋙ V.toDiagram)
    (hmem : ∀ (α : ⦋1⦌ ⟶ ⦋3⦌) (β : ⦋1⦌ ⟶ ⦋2⦌)
      (hf : Local.face (d := Local.Index.mk 1 (cellIndex 1 1)) (pairFace α β) ∈ Local.pairOld),
      (α = SimplexCategory.mkOfLe (n := 3) 0 1 (by decide) ∧ β = SimplexCategory.δ (2 : Fin 3) ∨
        α = SimplexCategory.mkOfLe (n := 3) 2 3 (by decide) ∧ β = SimplexCategory.δ (0 : Fin 3)) →
      R.Mem ((v.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) ⟨pairFace α β, hf⟩).1) :
    HasRegularBoxes v (Functor.whiskerLeft (lastTwo j) (Local.Sub.homOfLE h)) :=
  ⟨⟨⟨_, hmem _ _ _ (Or.inl ⟨rfl, rfl⟩)⟩, rfl⟩, ⟨⟨_, hmem _ _ _ (Or.inr ⟨rfl, rfl⟩)⟩, rfl⟩⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)} {R Y O B : Local.Diagram (j + 2)}
  {L : SSet.{0}} {qO : cubePart j Local.pairOld ⟶ O} {qB : cubePart j Local.pairCorner ⟶ B}
  {i : B ⟶ O} {w : O ⋙ tensorRight L ⟶ Y} {g : R ⟶ Y}

/-- **The theories with units on all members are those with universal caps at one parameter of
each component.** -/
theorem classesOver_units_eq_iInter_caps (hC : IsSymmetricMonoidalComplete C)
    (comm : cubePartMap j Local.pairCorner_le_old ≫ qO = qB ≫ i) (hR : IsConstantLast R)
    (h : ∀ t, HasRegularBoxes (toLastTwo j (qO ≫ Local.insertParam O t ≫ w))
      (Functor.whiskerLeft (lastTwo j) g))
    {ι : Type*} (s : ι → L _⦋0⦌) (hs : ∀ t, ∃ k, SSet.π₀.mk (s k) = SSet.π₀.mk t) :
    Local.classesOver w (Local.pointClasses (Local.classesOver qO (unitClasses hC)) L) =
      ⋂ k, Local.classesOver (i ≫ Local.insertParam O (s k) ≫ w)
        (Local.classesOver qB (capClasses hC)) := by
  have e : ∀ t, Local.insertParam (cubePart j Local.pairOld) t ≫
      Functor.whiskerRight qO (tensorRight L) ≫ w = qO ≫ Local.insertParam O t ≫ w := fun t ↦ by
    rw [← Category.assoc, ← Local.insertParam_naturality, Category.assoc]
  rw [← Local.classesOver_whiskerRight_pointClasses, ← Local.classesOver_comp,
    classesOver_pointClasses_unitClasses hC hR (g := g) (fun t ↦ by rw [e]; exact h t) s hs]
  refine Set.iInter_congr fun k ↦ ?_
  rw [e, reassoc_of% comm, ← Local.classesOver_comp qB]

/-- **Over connected parameters the classes of the family are those of a cap in it.** -/
theorem classesOver_units_eq_caps (hC : IsSymmetricMonoidalComplete C)
    (comm : cubePartMap j Local.pairCorner_le_old ≫ qO = qB ≫ i) (hR : IsConstantLast R)
    (h : ∀ t, HasRegularBoxes (toLastTwo j (qO ≫ Local.insertParam O t ≫ w))
      (Functor.whiskerLeft (lastTwo j) g))
    (hL : ∀ s t : L _⦋0⦌, SSet.π₀.mk s = SSet.π₀.mk t) (s : L _⦋0⦌) :
    Local.classesOver w (Local.pointClasses (Local.classesOver qO (unitClasses hC)) L) =
      Local.classesOver (i ≫ Local.insertParam O s ≫ w)
        (Local.classesOver qB (capClasses hC)) := by
  rw [classesOver_units_eq_iInter_caps hC comm hR h (fun _ : Unit ↦ s) fun t ↦ ⟨(), hL s t⟩]
  exact Set.iInter_const _

end

end CobordismGeneral.Values
