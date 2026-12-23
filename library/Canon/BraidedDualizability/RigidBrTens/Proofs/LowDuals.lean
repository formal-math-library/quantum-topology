/-
Duals of objects and adjoints of 1-morphisms between cp-rigid categories.
-/
import Canon.BraidedDualizability.BrTensDuality.Proofs.DualExistence
import Canon.BraidedDualizability.RigidBrTens.Proofs.LowCells
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Assembly

/-!
# Duals of objects and adjoints of 1-morphisms in `RigidBrTens`

The dual and the two opposites that are duals and adjoints in `BrTens` lie in `RigidBrTens`.

* `BraidedDualizability.RigidCells.exists_brTensDuality`: every object has a dual.
* `BraidedDualizability.RigidCells.exists_adjoints_of_one`: every 1-morphism has both adjoints.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16, parts (1) and (2).
-/

universe u

open CategoryTheory MonoidalCategory MonoidalOpposite

namespace BraidedDualizability.RigidCells

open PrTensor Canon.Bridge.PrTensorCells

attribute [local instance] Canon.monoidalOppositePreadditive Canon.monoidalOppositeLinear

variable {k : Type u} [Field k]

variable {S : SubBrTens k} (hS : S.IsRigidBrTens)

include hS

/-- In `RigidBrTens` every object has a dual, its braiding reverse. -/
theorem exists_brTensDuality (A : BrTensCat k) (hA : S.obj A) :
    ∃ (D : BrTensCat k) (hD : S.obj D), Nonempty (BrTensDuality S ⟨A, hA⟩ ⟨D, hD⟩) := by
  have hD := obj_bop hS hA
  obtain ⟨P, ⟨π⟩⟩ := exists_brProduct A A.bop
  obtain ⟨Q, ⟨ρ⟩⟩ := exists_brProduct A.bop A
  exact ⟨A.bop, hD, nonempty_brTensDuality_bop S hA hD π ρ
    (one_of_toTensCat_eq hS hA (S.obj_product π hA hD) S.obj_vect rfl)
    (one_of_toTensCat_eq hS hA S.obj_vect (S.obj_product ρ hD hA) rfl)
    (isBopZigzag_regular π ρ)⟩

/-- In `RigidBrTens` every 1-morphism has a left and a right adjoint: its two opposites. -/
theorem exists_adjoints_of_one {X Y : BrTensCat k} (C : CentralAlg X Y) (hC : S.one C) :
    (∃ (L : CentralAlg Y X) (hL : S.one L),
        Nonempty (CentralAdjunction S (X := ⟨Y, S.obj_target hC⟩)
          (Y := ⟨X, S.obj_source hC⟩) ⟨L, hL⟩ ⟨C, hC⟩)) ∧
      ∃ (R : CentralAlg Y X) (hR : S.one R),
        Nonempty (CentralAdjunction S (X := ⟨X, S.obj_source hC⟩)
          (Y := ⟨Y, S.obj_target hC⟩) ⟨C, hC⟩ ⟨R, hR⟩) := by
  let C₁ : S.One ⟨X, S.obj_source hC⟩ ⟨Y, S.obj_target hC⟩ := ⟨C, hC⟩
  exact ⟨⟨mopInvAlg C, one_mopInvAlg hS C₁,
      exists_centralAdjunction (S := S) ⟨mopInvAlg C, one_mopInvAlg hS C₁⟩ C₁
        (mopInvAlgPairing C)
        (fun M hM => two_of_eq hS (mopInvAlg C)
          (isCpRigid_of_one hS (X := ⟨Y, S.obj_target hC⟩) (Y := ⟨X, S.obj_source hC⟩)
            ⟨mopInvAlg C, one_mopInvAlg hS C₁⟩) M hM)⟩,
    ⟨mopAlg C, one_mopAlg hS C₁,
      exists_centralAdjunction (S := S) C₁ ⟨mopAlg C, one_mopAlg hS C₁⟩ (mopAlgPairing C)
        (fun M hM => two_of_eq hS C (isCpRigid_of_one hS C₁) M hM)⟩⟩

end BraidedDualizability.RigidCells
