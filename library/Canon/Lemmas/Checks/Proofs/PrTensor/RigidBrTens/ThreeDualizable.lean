/-
The Morita 4-category of cp-rigid braided tensor categories is 3-dualizable.
-/
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.Dualizable
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.LabelAdjoints
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.OverBrTens

/-!
# `RigidBrTens` is 3-dualizable

The cp-rigid braided tensor categories over a field, with their Morita morphisms, form a symmetric
monoidal 4-category in which objects have duals and 1- and 2-morphisms have both adjoints.

* `BraidedDualizability.RigidSpace.exists_isKDualizable_three`

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Theorem 1.10.
-/

universe u

open CategoryTheory HigherCat PrTensor

namespace BraidedDualizability.RigidSpace

variable {k : Type u} [Field k] {S : SubBrTens k}

/-- **`RigidBrTens` is 3-dualizable**: there is a symmetric monoidal complete 4-fold Segal space
presented as `RigidBrTens`, and it is 3-dualizable. -/
theorem exists_isKDualizable_three (hS : S.IsRigidBrTens) :
    ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4, IsSymmetricMonoidalComplete A ∧
      Nonempty (BrTensPresentation S A) ∧ IsKDualizable 3 A := by
  obtain ⟨A', A, F, P', P, hA', -, h, hc⟩ :=
    BrTensModel.exists_carriesComposites_of_isRigidBrTens hS
  exact ⟨A', hA', ⟨P'⟩, isKDualizable_three h (fun f hf => exists_inverse hS hc f hf) hS
    fun f => exists_adjunctions hS hc f⟩

end BraidedDualizability.RigidSpace
