import Canon.GroupTheory.Coxeter.AffineBraid
import Canon.GroupTheory.Coxeter.Bruhat
import Canon.RepresentationTheory.QuantumGroup.PBW


namespace RootPairing

section Weight

variable {ι R M N : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) {B : Type*} {C : CoxeterMatrix B}

def weightExtendedAffineWeylGroup : Subgroup (M ≃ᵃ[R] M) :=
  P.extendedAffineWeylGroup P.weightLattice.toAddSubgroup

noncomputable def weightExtendedLength (b : P.flip.Base) (γ : ι)
    (cs : CoxeterSystem C P.affineWeylGroup) (_hcs : P.flip.IsAlcoveCoxeterSystem b γ cs)
    (x : P.weightExtendedAffineWeylGroup) : ℕ :=
  P.extendedLength P.weightLattice.toAddSubgroup cs x

end Weight

end RootPairing
