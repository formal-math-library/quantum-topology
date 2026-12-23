/-
Right adjoints of centred bimodule categories, by reversal.
-/
import Canon.BraidedDualizability.RigidBrTens.Proofs.LowCells
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Reversal.Adjunction

/-!
# Right adjoints of centred bimodules over cp-rigid algebras

Reversal keeps cp-rigidity and enough compact projectives and exchanges left with right adjoints.

* `BraidedDualizability.exists_right_adjoint_of_left`: if every centred bimodule with enough
  compact projectives over cp-rigid algebras has a left adjoint with enough compact projectives,
  it has such a right adjoint.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Corollary 5.5 and Theorem 5.16.
-/

open CategoryTheory MonoidalCategory

universe u

namespace BraidedDualizability

attribute [local instance] Canon.monoidalOppositePreadditive Canon.monoidalOppositeLinear

variable {k : Type u} [Field k] {A B : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {C D : Canon.CentralAlgebra A B}

/-- The multiplication opposite of a cp-rigid central algebra is cp-rigid. -/
theorem isCpRigid_algebra_mop (hC : PrTensor.IsCpRigid k C.carrier) :
    PrTensor.IsCpRigid k C.mop.carrier :=
  RigidCells.isCpRigid_mop C.toTensorCat hC

/-- If every centred bimodule with enough compact projectives out of a cp-rigid algebra has a
left adjoint with enough compact projectives, then every centred bimodule with enough compact
projectives into a cp-rigid algebra has a right adjoint with enough compact projectives: the
left adjoint of its reversal, reversed. -/
theorem exists_right_adjoint_of_left
    (hleft : ∀ {A' B' : Canon.BraidedTensorCat.{u, u, u + 1} k}
      {C' D' : Canon.CentralAlgebra A' B'} (M' : Canon.CenteredBimodule C' D'),
      PrTensor.IsCpRigid k C'.carrier → PrTensor.HasEnoughCompactProjectives k M'.carrier →
        ∃ N : Canon.CenteredBimodule D' C', PrTensor.HasEnoughCompactProjectives k N.carrier ∧
          Nonempty (Canon.CenteredBimoduleAdjunction N M'))
    (M : Canon.CenteredBimodule C D) (hD : PrTensor.IsCpRigid k D.carrier)
    (hM : PrTensor.HasEnoughCompactProjectives k M.carrier) :
    ∃ N : Canon.CenteredBimodule D C, PrTensor.HasEnoughCompactProjectives k N.carrier ∧
      Nonempty (Canon.CenteredBimoduleAdjunction M N) := by
  obtain ⟨N, hN, ⟨h⟩⟩ := hleft M.mop (isCpRigid_algebra_mop hD) hM
  exact ⟨N.unmop, hN, ⟨h.unmop⟩⟩

end BraidedDualizability
