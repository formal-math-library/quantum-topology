/-
Every space presented as Tens is 1-dualizable.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Duals
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Exchange
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Fixed
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Invertible
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Labels

/-!
# Presented Tens spaces are 1-dualizable

* `BraidedDualizability.tensPresentation_isKDualizable_one`: in a space presented as Tens every
  object has a dual.
-/

universe u

open CategoryTheory HigherCat PrTensor

namespace BraidedDualizability

/-- Every symmetric monoidal complete 3-fold Segal space presented as `Tens` is 1-dualizable. -/
theorem tensPresentation_isKDualizable_one {k : Type u} [Field k]
    {T : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3} (P : TensPresentation k T) :
    IsKDualizable 1 T := by
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  obtain ⟨L⟩ := TensBridge.exists_labelData P
  exact isKDualizable_one_of_exactPairing P.monoidal.1 fun x =>
    L.exists_exactPairing_of_exchange
      (fun D C F _ hF => (L.coev_exchange_and_ev_exchange F hF).symm) L.exists_fixed x

end BraidedDualizability
