/-
Adjoints of 2-morphisms between cp-rigid categories.
-/
import Canon.BraidedDualizability.BimoduleAdjunction.Proofs.LeftZigzag
import Canon.BraidedDualizability.BimoduleAdjunction.Proofs.OfData
import Canon.BraidedDualizability.BimoduleAdjunction.Proofs.RightZigzag
import Canon.BraidedDualizability.RigidBrTens.Proofs.CentredAdjoints
import Canon.BraidedDualizability.RigidBrTens.Proofs.TwoData

/-!
# Adjoints of 2-morphisms in `RigidBrTens`

* `BraidedDualizability.exists_bimoduleAdjunctions`: every 2-morphism has both adjoints.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16, part (3).
-/

namespace BraidedDualizability

open CategoryTheory PrTensor

open RigidCells (three_of_two)

universe u

variable {k : Type u} [Field k]

/-- Cells in `S` with both zigzags on generators form an adjunction in it. -/
theorem nonempty_bimoduleAdjunction {S : SubBrTens k} (hS : S.IsRigidBrTens) {X Y : S.Obj}
    {C D : S.One X Y} {M : S.Two C D} {N : S.Two D C} (d : BimoduleAdjoints.Data M.1 N.1)
    (hd : d.IsIn S) : Nonempty (BimoduleAdjunction S M N) := by
  refine exists_bimoduleAdjunction_of_data d hd
    (fun {_ _ _ _ P Q} e => ⟨three_of_two hS e.hom P.2 Q.2, three_of_two hS e.inv Q.2 P.2⟩)
    (fun P Q cP cQ h₁ a h₂ hh₁ ha hh₂ => ?_) (fun P Q cP cQ h₁ a h₂ hh₁ ha hh₂ => ?_)
  · obtain ⟨z, hz⟩ := d.left_triangle
    exact nonempty_left_zigzag z hz cP cQ hh₁ ha hh₂
  · obtain ⟨z, hz⟩ := d.right_triangle
    exact nonempty_right_zigzag z hz cP cQ hh₁ ha hh₂

/-- Every 2-morphism of `S` has a left and a right adjoint in it. -/
theorem exists_bimoduleAdjunctions {S : SubBrTens k} (hS : S.IsRigidBrTens) {X Y : BrTensCat k}
    {C D : CentralAlg X Y} (M : CenteredBimod C D) (hM : S.two M) :
    (∃ (L : CenteredBimod D C) (hL : S.two L),
        Nonempty (BimoduleAdjunction S (X := ⟨X, S.obj_source (S.one_source hM)⟩)
          (Y := ⟨Y, S.obj_target (S.one_source hM)⟩) (C := ⟨D, S.one_target hM⟩)
          (D := ⟨C, S.one_source hM⟩) ⟨L, hL⟩ ⟨M, hM⟩)) ∧
      ∃ (R : CenteredBimod D C) (hR : S.two R),
        Nonempty (BimoduleAdjunction S (X := ⟨X, S.obj_source (S.one_source hM)⟩)
          (Y := ⟨Y, S.obj_target (S.one_source hM)⟩) (C := ⟨C, S.one_source hM⟩)
          (D := ⟨D, S.one_target hM⟩) ⟨M, hM⟩ ⟨R, hR⟩) := by
  obtain ⟨⟨L, l, hl⟩, R, r, hr⟩ := RigidCells.exists_data_two hS
    exists_left_adjoint_of_isCpRigid (X := ⟨X, S.obj_source (S.one_source hM)⟩)
    (Y := ⟨Y, S.obj_target (S.one_source hM)⟩) (F := ⟨C, S.one_source hM⟩)
    (G := ⟨D, S.one_target hM⟩) ⟨M, hM⟩
  exact ⟨⟨L.1, L.2, nonempty_bimoduleAdjunction hS l hl⟩,
    R.1, R.2, nonempty_bimoduleAdjunction hS r hr⟩

end BraidedDualizability
