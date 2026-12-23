/-
Symmetric monoidal structures on a bicategory with one object and one 1-cell.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Canon.Lemmas.Supplements.SymmetricBicategory.CocycleStructures
import Mathlib.Algebra.Group.PUnit

/-!
# Symmetric monoidal structures on a bicategory with one object and one 1-cell

For an abelian group `K` and two elements `p` and `s` the bicategory with one object, one 1-cell and
the 2-cells `K` is a symmetric monoidal bicategory with the pentagonator `p` and the hexagonators
`2 p + s` and `s`.
-/

universe w

open CategoryTheory Bicategory DiscDeloop Supplements.SymmetricBicategory

noncomputable section

namespace ComplementaryLemmas.UnitHomomorphism

variable {K : Type w} [AddCommGroup K] (p s : K)

/-- The monoidal structure with the pentagonator `p`. -/
def pointMonoidal : MonoidalBicategory (DiscDeloop PUnit.{1} K) where
  toTensorAssociator := tensorAssociator PUnit.{1} K
  pentagonator := DiscDeloop.pentagonator K fun _ _ _ _ => p
  associahedron := (associahedron_iff _).2 fun _ _ _ _ _ => rfl
  tensorUnit := tensorUnit PUnit.{1} K
  twoUnitors := twoUnitors K (fun _ _ => p) (fun _ _ => 0) fun _ _ => p
  unitPrism₂ := (unitPrism₂_iff _ _).2 fun _ _ _ => by simp
  unitPrism₃ := (unitPrism₃_iff _ _).2 fun _ _ _ => by simp [add_comm]

/-- The braided structure with the pentagonator `p` and the second hexagonator `s`. -/
def pointBraided : BraidedMonoidalBicategory (pointMonoidal p).toTensorAssociator
    (pointMonoidal p).pentagonator (pointMonoidal p).associahedron (pointMonoidal p).tensorUnit
    (pointMonoidal p).twoUnitors :=
  braidedOf (fun _ _ _ _ => p) (pointMonoidal p).associahedron (fun _ _ => p) (fun _ _ => 0)
    (fun _ _ => p) (R := fun _ _ _ => 2 • p + s) (S := fun _ _ _ => s) (l' := fun _ _ => p)
    (r' := fun _ _ => p) (fun _ _ _ => by simp) (fun _ _ _ => by simp [add_comm])
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => by dsimp only; abel, fun _ _ _ => rfl⟩

/-- The sylleptic structure with the syllepsis `-(2 p + 2 s)`. -/
def pointSylleptic : SyllepticMonoidalBicategory (pointMonoidal p).toTensorAssociator
    (pointMonoidal p).pentagonator (pointMonoidal p).associahedron (pointMonoidal p).tensorUnit
    (pointMonoidal p).twoUnitors where
  toBraidedMonoidalBicategory := pointBraided p s
  syllepsis := syllepsis fun _ _ => -(2 • p + 2 • s)
  compatR := (Supplements.DiscDeloopLaws.compatR_iff (Supplements.DiscDeloopLaws.hexagonators
    (fun _ _ _ => 2 • p + s) fun _ _ _ => s) _).2 fun _ _ _ => by
      simp only [Supplements.DiscDeloopLaws.valR_hexagonators,
        Supplements.DiscDeloopLaws.valS_hexagonators, Supplements.DiscDeloopLaws.valV_syllepsis]
      abel
  compatS := (Supplements.DiscDeloopLaws.compatS_iff (Supplements.DiscDeloopLaws.hexagonators
    (fun _ _ _ => 2 • p + s) fun _ _ _ => s) _).2 fun _ _ _ => by
      simp only [Supplements.DiscDeloopLaws.valR_hexagonators,
        Supplements.DiscDeloopLaws.valS_hexagonators, Supplements.DiscDeloopLaws.valV_syllepsis]
      abel

variable (K) in
/-- The symmetric monoidal bicategory with one object, one 1-cell and the 2-cells `K`. -/
def pointSymmetric : SymMonBicat.{w, 0, 0} where
  carrier := DiscDeloop PUnit.{1} K
  monoidal := pointMonoidal p
  sylleptic := pointSylleptic p s
  isSymmetric := (Supplements.DiscDeloopLaws.symmetric_iff _).2 fun _ _ => rfl

end ComplementaryLemmas.UnitHomomorphism
