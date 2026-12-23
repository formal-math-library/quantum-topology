/-
Duals of objects and adjoints of 1-morphisms in the Morita 4-category of braided fusion
categories: the proof.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Existence
import Canon.BraidedDualizability.BrFus.Proofs.Closure.ExistenceProducts
import Canon.BraidedDualizability.BrFus.Statements
import Canon.BraidedDualizability.BrTensDuality.Proofs.DualExistence
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Adjoints

/-!
# `BrFus` is 2-dualizable: proof

The sub-4-category comes from the closure of the cells of `BrFus`, the products and composites
in it from the universal constructions of presentable categories, the duals from the braiding
reverse and the adjoints from the two opposites of a central algebra.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 4.8 and Theorem 5.16.
-/

namespace BraidedDualizability

open PrTensor

universe u

/-- **`BrFus` is 2-dualizable** (Brochier, Jordan and Snyder, Theorem 1.10 in degrees 0 and 1).

Route: Definition-Proposition 4.8 cites Douglas, Schommer-Pries and Snyder and Etingof, Nikshych
and Ostrik for closure in finite abelian categories and says that this passes to ind-completions.
Departure: the closure is proved on the ind-completed categories
(`BraidedDualizability.Closure.isPrMultifusion_product`,
`BraidedDualizability.Closure.isPrMultifusion_balanced`,
`BraidedDualizability.Closure.isFiniteSemisimple_deligneKelly`,
`BraidedDualizability.Closure.isFiniteSemisimple_balanced`), which gives the sub-4-category
(`BraidedDualizability.Closure.exists_isBrFus`). The proof of parts (1) and (2) of Theorem 5.16
cites Lurie, Calaque and Scheimbauer, and Gwilliam and Scheimbauer for duals and adjoints in
Morita categories of E₂-algebras. Departure: these theorems are not used. The dual is the
braiding reverse, with zigzags computed directly
(`BraidedDualizability.exists_brTensDuality`), and the adjoints are the two multiplication
opposites, with triangles computed directly
(`BraidedDualizability.exists_adjoints_of_one`). The proof uses the centre of the opposite,
Proposition 2.35 there, through `BraidedDualizability.mopAlg` and
`BraidedDualizability.mopInvAlg`. -/
theorem brFus_twoDualizable_proved (k : Type u) [Field k] [CharZero k] :
    ∃ S : SubBrTens k, S.IsBrFus ∧
      (∀ X Y : BrTensCat k, S.obj X → S.obj Y →
        ∃ P, S.obj P ∧ Nonempty (BrTensCat.Product X Y P)) ∧
      (∀ {X Y X' Y' XX YY : BrTensCat k} (PX : BrTensCat.Product X X' XX)
          (PY : BrTensCat.Product Y Y' YY) (C : CentralAlg X Y) (C' : CentralAlg X' Y'),
        S.one C → S.one C' →
          ∃ E : CentralAlg XX YY, S.one E ∧ Nonempty (CentralAlg.Product C C' PX PY E)) ∧
      (∀ {X Y X' Y' XX YY : BrTensCat k} {C D : CentralAlg X Y} {C' D' : CentralAlg X' Y'}
          {CC DD : CentralAlg XX YY} {PX : BrTensCat.Product X X' XX}
          {PY : BrTensCat.Product Y Y' YY} (PC : CentralAlg.Product C C' PX PY CC)
          (PD : CentralAlg.Product D D' PX PY DD) (M : CenteredBimod C D)
          (M' : CenteredBimod C' D'), S.two M → S.two M' →
        ∃ Q : CenteredBimod CC DD, S.two Q ∧
          Nonempty (CenteredBimod.Product M M' PC PD Q)) ∧
      (∀ {X Y Z : BrTensCat k} (C : CentralAlg X Y) (D : CentralAlg Y Z), S.one C → S.one D →
        ∃ E : CentralAlg X Z, S.one E ∧ Nonempty (CentralAlg.Composite C D E)) ∧
      (∀ {X Y : BrTensCat k} {C D E : CentralAlg X Y} (M : CenteredBimod C D)
          (N : CenteredBimod D E), S.two M → S.two N →
        ∃ Q : CenteredBimod C E, S.two Q ∧ Nonempty (CenteredBimod.Composite M N Q)) ∧
      (∀ {X Y Z : BrTensCat k} {C₁ D₁ : CentralAlg X Y} {C₂ D₂ : CentralAlg Y Z}
          {CC DD : CentralAlg X Z} (cC : CentralAlg.Composite C₁ C₂ CC)
          (cD : CentralAlg.Composite D₁ D₂ DD) (M : CenteredBimod C₁ D₁)
          (N : CenteredBimod C₂ D₂), S.two M → S.two N →
        ∃ Q : CenteredBimod CC DD, S.two Q ∧
          Nonempty (CenteredBimod.HComposite M N cC cD Q)) ∧
      (∀ (A : BrTensCat k) (hA : S.obj A),
        ∃ (D : BrTensCat k) (hD : S.obj D), Nonempty (BrTensDuality S ⟨A, hA⟩ ⟨D, hD⟩)) ∧
      ∀ {X Y : BrTensCat k} (C : CentralAlg X Y) (hC : S.one C),
        (∃ (L : CentralAlg Y X) (hL : S.one L),
            Nonempty (CentralAdjunction S (X := ⟨Y, S.obj_target hC⟩)
              (Y := ⟨X, S.obj_source hC⟩) ⟨L, hL⟩ ⟨C, hC⟩)) ∧
          ∃ (R : CentralAlg Y X) (hR : S.one R),
            Nonempty (CentralAdjunction S (X := ⟨X, S.obj_source hC⟩)
              (Y := ⟨Y, S.obj_target hC⟩) ⟨C, hC⟩ ⟨R, hR⟩) := by
  obtain ⟨S, hS⟩ := Closure.exists_isBrFus k
  exact ⟨S, hS, Closure.exists_obj_product S, Closure.exists_one_product S,
    Closure.exists_two_product S, Closure.exists_one_composite S, Closure.exists_two_composite S,
    Closure.exists_two_hcomposite S, fun A hA => exists_brTensDuality hS A hA,
    exists_adjoints_of_one hS⟩

end BraidedDualizability
