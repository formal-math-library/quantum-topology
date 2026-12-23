/-
Spaces of morphisms between labels; adjoints of 3-morphisms from those of labels.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.FirstCells
import Canon.PrTensor.Presentation

/-!
# Adjoints of 3-morphisms from adjoints of labels

The spaces of morphisms between labelled cells of a presented space are complete, and the labels
meet every class of equivalent cells. So the space has adjoints for all its 3-morphisms as soon
as each labelled 3-morphism has, up to paths, a left and a right adjoint in the space of arrows
between the two labels of its ends.

## Main results

* `BraidedDualizability.Reading.isComplete_oneHom`, `Reading.isComplete_twoHom`
* `BraidedDualizability.admitsAdjointCells_three_of_labels`
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability

open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace PrTensor

variable {k : Type u} [Field k] {S : SubBrTens k}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S B)

/-- The space of 1-morphisms between two labelled objects is complete. -/
theorem Reading.isComplete_oneHom (X Y : S.Obj) :
    IsCompleteNFoldSegal ((B.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)) :=
  isCompleteNFoldSegal_homSpace P.complete _ _

/-- The space of 2-morphisms between two labelled 1-morphisms is complete. -/
theorem Reading.isComplete_twoHom {X Y : S.Obj} (C D : S.One X Y) :
    IsCompleteNFoldSegal
      (((B.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one D)) :=
  isCompleteNFoldSegal_homSpace (Reading.isComplete_oneHom P X Y) _ _

/-- The 1-cell of an arrow of a 2-fold space, at a named length of indices. -/
noncomputable abbrev cellOfArrowTwo {X : NUpleSimplicialSpace.{v} 2} {x y : X.Obj}
    (g : (X.homSpace x y).Obj) : levelPoint (X.cells 1) 1 :=
  cellOfArrow (n := 0) g

/-- The 1-cell of a labelled 3-morphism in the space of 2-morphisms between its ends. -/
noncomputable abbrev threeCell {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    (f : S.Three M N) :
    levelPoint
      ((((B.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one D)).cells 1) 1 :=
  cellOfArrowTwo (P.three f)

/-- Adjoints of 1-cells of a 2-fold space from chosen arrows, at a named length of indices. -/
theorem admitsAdjointCells_one_of_arrowsTwo {X : NUpleSimplicialSpace.{v} 2}
    (hX : IsCompleteNFoldSegal X) (R : Set X.Obj) (hR : ∀ x, ∃ r ∈ R, IsEquivalentObj X r x)
    (h : ∀ x ∈ R, ∀ y ∈ R, ∀ f : (X.homSpace x y).Obj, ∃ g : (X.homSpace x y).Obj,
      IsEquivalentObj (X.homSpace x y) g f ∧ HasAdjointCells (X.cells 1) (cellOfArrowTwo g)) :
    AdmitsAdjointCells (X.cells 1) :=
  admitsAdjointCells_one_of_arrows (n := 0) hX R hR h

/-- Adjoints of labelled 3-morphisms give adjoints of all 3-morphisms. -/
theorem admitsAdjointCells_three_of_labels
    (h : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : S.Three M N),
      HasAdjointCells
        ((((B.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one D)).cells 1)
        (threeCell P f)) :
    AdmitsAdjointCells ((B.obj (1 : ℕ)).cells 3) := by
  refine admitsAdjointCells_succ_of_homSpace P.complete (Set.range P.obj)
    (fun x => (P.obj_essSurj x).elim fun X e => ⟨_, ⟨X, rfl⟩, e⟩) two_pos ?_
  rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩
  refine admitsAdjointCells_succ_of_homSpace (Reading.isComplete_oneHom P X Y)
    (Set.range fun C : S.One X Y => P.one C)
    (fun x => (P.one_essSurj x).elim fun C e => ⟨_, ⟨C, rfl⟩, e⟩) one_pos ?_
  rintro _ ⟨C, rfl⟩ _ ⟨D, rfl⟩
  refine admitsAdjointCells_one_of_arrowsTwo (Reading.isComplete_twoHom P C D)
    (Set.range fun M : S.Two C D => P.two M)
    (fun x => (P.two_essSurj x).elim fun M e => ⟨_, ⟨M, rfl⟩, e⟩)
    ?_
  rintro _ ⟨M, rfl⟩ _ ⟨N, rfl⟩ f
  exact (P.three_essSurj f).elim fun F e => ⟨_, e, h F⟩

end BraidedDualizability
