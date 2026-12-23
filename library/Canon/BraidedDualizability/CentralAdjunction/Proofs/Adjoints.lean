import Canon.BraidedDualizability.CentralAdjunction.Proofs.Assembly
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Membership

/-!
# Adjoints of 1-cells in `BrFus`

The two opposites of a multifusion central algebra are its adjoints by cells of `BrFus`.

* `BraidedDualizability.exists_adjoints`: every 1-morphism of `BrFus` has both adjoints.
* `BraidedDualizability.exists_adjoints_of_one`: the same for a central algebra satisfying
  `S.one`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory MonoidalCategory

namespace BraidedDualizability

open Canon.Bridge.PrTensorCells PrTensor.SubBrTens

universe u

variable {k : Type u} [Field k] {S : PrTensor.SubBrTens k}

/-- Every 1-cell of `BrFus` has a left and a right adjoint in `BrFus`: its two opposites. -/
theorem exists_adjoints (hS : IsBrFus S) {X Y : S.Obj} (C : S.One X Y) :
    (∃ L : S.One Y X, Nonempty (CentralAdjunction S L C)) ∧
      ∃ R : S.One Y X, Nonempty (CentralAdjunction S C R) :=
  ⟨⟨⟨mopInvAlg C.1, one_mopInv hS C⟩,
      exists_centralAdjunction (S := S) ⟨mopInvAlg C.1, one_mopInv hS C⟩ C
        (mopInvAlgPairing C.1)
        (fun M hM => two_of_eq hS ⟨mopInvAlg C.1, one_mopInv hS C⟩ M hM)⟩,
    ⟨⟨mopAlg C.1, one_mop hS C⟩,
      exists_centralAdjunction (S := S) C ⟨mopAlg C.1, one_mop hS C⟩ (mopAlgPairing C.1)
        (fun M hM => two_of_eq hS C M hM)⟩⟩

/-- Every central algebra that is a 1-cell of `BrFus` has a left and a right adjoint by cells of
`BrFus`. -/
theorem exists_adjoints_of_one (hS : IsBrFus S) {X Y : PrTensor.BrTensCat k}
    (C : PrTensor.CentralAlg X Y) (hC : S.one C) :
    (∃ (L : PrTensor.CentralAlg Y X) (hL : S.one L),
        Nonempty (CentralAdjunction S (X := ⟨Y, S.obj_target hC⟩)
          (Y := ⟨X, S.obj_source hC⟩) ⟨L, hL⟩ ⟨C, hC⟩)) ∧
      ∃ (R : PrTensor.CentralAlg Y X) (hR : S.one R),
        Nonempty (CentralAdjunction S (X := ⟨X, S.obj_source hC⟩)
          (Y := ⟨Y, S.obj_target hC⟩) ⟨C, hC⟩ ⟨R, hR⟩) :=
  have h := exists_adjoints hS (X := ⟨X, S.obj_source hC⟩) (Y := ⟨Y, S.obj_target hC⟩) ⟨C, hC⟩
  ⟨h.1.elim fun L hL => ⟨L.1, L.2, hL⟩, h.2.elim fun R hR => ⟨R.1, R.2, hR⟩⟩

end BraidedDualizability
