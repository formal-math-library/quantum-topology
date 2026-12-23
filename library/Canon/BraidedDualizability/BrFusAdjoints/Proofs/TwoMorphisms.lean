/-
Adjoints of the 2-morphisms of a sub-4-category that is BrFus.
-/
import Canon.BraidedDualizability.BimoduleAdjunction.Proofs.LeftZigzag
import Canon.BraidedDualizability.BimoduleAdjunction.Proofs.OfData
import Canon.BraidedDualizability.BimoduleAdjunction.Proofs.RightZigzag
import Canon.BraidedDualizability.BrFusAdjoints.Proofs.Membership

/-!
# Adjoints of the 2-morphisms of `BrFus`

* `BraidedDualizability.exists_bimoduleAdjunctions_of_isBrFus`: in characteristic zero every
  2-morphism of a sub-4-category that is `BrFus` has a left and a right adjoint.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

universe u

namespace BraidedDualizability

open CategoryTheory PrTensor

/-- In characteristic zero every 2-morphism of a sub-4-category that is `BrFus` has a left and
a right adjoint along 1-morphisms, with all cells in it. -/
theorem exists_bimoduleAdjunctions_of_isBrFus {k : Type u} [Field k] [CharZero k] {S : SubBrTens k}
    (hS : S.IsBrFus) {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D) :
    (∃ L : S.Two D C, Nonempty (BimoduleAdjunction S L M)) ∧
      ∃ R : S.Two D C, Nonempty (BimoduleAdjunction S M R) := by
  have key : ∀ {C D : S.One X Y} {M : S.Two C D} {N : S.Two D C}
      (d : BimoduleAdjoints.Data M.1 N.1), d.IsIn S → Nonempty (BimoduleAdjunction S M N) :=
    fun d hd => exists_bimoduleAdjunction_of_data d hd (fun e => three_of_equivalence hS e)
      (fun _ _ cP cQ _ _ _ hh₁ ha hh₂ => d.left_triangle.elim fun z hz =>
        nonempty_left_zigzag z hz cP cQ hh₁ ha hh₂)
      (fun _ _ cP cQ _ _ _ hh₁ ha hh₂ => d.right_triangle.elim fun z hz =>
        nonempty_right_zigzag z hz cP cQ hh₁ ha hh₂)
  obtain ⟨⟨L, l, hl⟩, R, r, hr⟩ := BimoduleAdjoints.exists_data_two hS M
  exact ⟨⟨L, key l hl⟩, R, key r hr⟩

end BraidedDualizability
