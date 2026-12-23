/-
The homotopy bicategories between labelled cells of a presented space.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.Levels
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.MarkedCells

/-!
# Homotopy bicategories of labelled cells

For a presented space the homotopy bicategory of dimension `j` has as objects the labelled
`(j - 1)`-cells with given ends. When in the second of these every 1-morphism between labelled
objects has both adjoints, the space has adjoints for its 2-morphisms.

## Main results

* `BraidedDualizability.OneBicat`, `TwoBicat`, `ThreeBicat`: the three homotopy bicategories.
* `BraidedDualizability.admitsAdjointCells_two_of_twoBicat`
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability

open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

variable {k : Type u} [Field k] {S : SubBrTens k}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S B)

/-- The homotopy bicategory of a 2-fold space, at a named length of indices. -/
abbrev levelHomotopyBicatTwo {X : NUpleSimplicialSpace.{v} 2} (hX : IsNUpleSegal X) : Type v :=
  levelHomotopyBicat (n := 0) hX

/-- An object of a 2-fold space as a point of the objects of its cells. -/
noncomputable abbrev levelObjectTwo {X : NUpleSimplicialSpace.{v} 2} (x : X.Obj) :
    levelPoint (X.cells 1) 0 :=
  levelObject (n := 0) x

/-- The homotopy bicategory of 1- and 2-morphisms. -/
abbrev OneBicat : Type v :=
  levelHomotopyBicat (X := B.obj (1 : ℕ)) P.complete.1.1

/-- A labelled object in the homotopy bicategory of 1- and 2-morphisms. -/
noncomputable abbrev oneBicatObj (X : S.Obj) : OneBicat P :=
  ⟨levelObject (P.obj X)⟩

/-- The homotopy bicategory of 2- and 3-morphisms between two labelled objects. -/
abbrev TwoBicat (X Y : S.Obj) : Type v :=
  levelHomotopyBicat (X := (B.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y))
    (Reading.isComplete_oneHom P X Y).1.1

/-- A labelled 1-morphism in the homotopy bicategory of 2- and 3-morphisms. -/
noncomputable abbrev twoBicatObj {X Y : S.Obj} (C : S.One X Y) : TwoBicat P X Y :=
  ⟨levelObject (P.one C)⟩

/-- The homotopy bicategory of 3- and 4-morphisms between two labelled 1-morphisms. -/
abbrev ThreeBicat {X Y : S.Obj} (C D : S.One X Y) : Type v :=
  levelHomotopyBicatTwo (Reading.isComplete_twoHom P C D).1.1

/-- A labelled 2-morphism in the homotopy bicategory of 3- and 4-morphisms. -/
noncomputable abbrev threeBicatObj {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D) :
    ThreeBicat P C D :=
  ⟨levelObjectTwo (P.two M)⟩

/-- Adjoints in the second bicategories give adjoints of all 2-morphisms. -/
theorem admitsAdjointCells_two_of_twoBicat
    (h : ∀ {X Y : S.Obj} {C D : S.One X Y} (f : twoBicatObj P C ⟶ twoBicatObj P D),
      (∃ g, Nonempty (f ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ f)) :
    AdmitsAdjointCells ((B.obj (1 : ℕ)).cells 2) := by
  refine admitsAdjointCells_succ_of_homSpace P.complete (Set.range P.obj)
    (fun x => (P.obj_essSurj x).elim fun X e => ⟨_, ⟨X, rfl⟩, e⟩) one_pos ?_
  rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩
  refine admitsAdjointCells_one_of_markedBicat (Reading.isComplete_oneHom P X Y)
    (Set.range fun C : S.One X Y => P.one C)
    (fun x => (P.one_essSurj x).elim fun C e => ⟨_, ⟨C, rfl⟩, e⟩) ?_
  rintro _ ⟨C, rfl⟩ _ ⟨D, rfl⟩ f
  exact h f

end BraidedDualizability
