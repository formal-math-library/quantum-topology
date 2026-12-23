import Canon.CobordismLurie.RecursiveAdjoints.Proofs.AllAdjoints
import Canon.CobordismLurie.RecursiveAdjoints.Proofs.Base
import Canon.CobordismLurie.HomotopyBicategory.Proofs.MarkedPseudofunctor

/-!
# Adjoints for 1-morphisms through a comparison with the pinned cells

A bicategory compared with the bicategory of the pinned cells of a complete space by local
equivalences that are surjective on objects has all adjoints exactly when the space admits
adjoints for 1-morphisms.

## Main results

* `CobordismLurie.RecursiveAdjoints.admitsAdjoints_one_iff_of_comparison`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace CobordismLurie.RecursiveAdjoints

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
  {hr : ∀ a, IsSegalSpace ((X.cells 1).obj a)}
  {hc : ∀ b, IsSegalSpace (X.cells 1 ⋙ (evaluation _ _).obj b)}

/-- A complete space admits adjoints for 1-morphisms exactly when every 1-morphism has both
adjoints in a bicategory with a surjective local equivalence to that of its pinned cells. -/
theorem admitsAdjoints_one_iff_of_comparison (hX : IsCompleteNFoldSegal X) {B : Type u}
    [Bicategory.{u, u} B] (M : HomotopyBicategory.MarkedComparison B (isMarked_pinned hr hc))
    (hM : ∀ a b : B, (M.hom a b).IsEquivalence) (hobj : Function.Surjective M.obj) :
    AdmitsAdjoints 1 X ↔
      ∀ (a b : B) (f : a ⟶ b),
        (∃ g : b ⟶ a, Nonempty (g ⊣ f)) ∧ ∃ g : b ⟶ a, Nonempty (f ⊣ g) := by
  refine (admitsAdjoints_one_iff_marked hX hr hc).trans
    (forall_adjoints_iff_of_localEquivalence M.pseudofunctor (fun a b => ?_) hobj).symm
  have : (M.hom a b).IsEquivalence := hM a b
  exact Functor.isEquivalence_of_iso (F := M.hom a b)
    (NatIso.ofComponents (fun _ => Iso.refl _)
      fun φ => (Category.comp_id _).trans (Category.id_comp _).symm)

end CobordismLurie.RecursiveAdjoints
