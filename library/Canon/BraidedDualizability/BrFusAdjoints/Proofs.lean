/-
Adjoints of 2- and 3-morphisms in the Morita 4-category of braided fusion categories: the proof.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure
import Canon.BraidedDualizability.BrFus.Proofs.Closure.ExistenceProducts
import Canon.BraidedDualizability.BrFusAdjoints.Proofs.FunctorAdjoints
import Canon.BraidedDualizability.BrFusAdjoints.Proofs.TwoMorphisms
import Canon.BraidedDualizability.BrFusAdjoints.Statements

/-!
# Adjoints of 2- and 3-morphisms of `BrFus`: proof

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorems 5.16 and 5.21.
-/

namespace BraidedDualizability

open CategoryTheory PrTensor

universe u

/-- **Adjoints of 2- and 3-morphisms of `BrFus`** (Brochier, Jordan and Snyder, Theorem 1.10 in
degrees 2 and 3).

Route: Definition-Proposition 4.8 cites Douglas, Schommer-Pries and Snyder and Etingof, Nikshych
and Ostrik for closure in finite abelian categories and passes to ind-completions. Departure: the
closure is proved on the ind-completed categories
(`BraidedDualizability.Closure.exists_isBrFus`). For Theorem 5.16 (3) the paper cites Theorem 5.13
for the left dual of a mere bimodule, Propositions 5.17 and 5.18, Corollary 3.15 and Lemma 5.19:
the dual and the endomorphisms with their centred structures are
`Canon.CenteredBimodule.dual` and `Canon.CenteredBimodule.endomorphisms`, the composites and
their centred structures `Canon.CenteredBimodule.dualComposition` and
`Canon.CenteredBimodule.exists_isComposite`, the unit and counit
`Canon.CenteredBimodule.toEndomorphisms` and `Canon.VerticalComposition.exists_dualCounit`, and
the left adjoint `Canon.CenteredBimodule.IsFiniteSemisimple.exists_left_adjoint`. Departures:
Theorem 5.13 is not used, the dual of a finite semisimple bimodule and both zigzags being
computed directly; right adjoints come from left ones by reversal
(`Canon.BraidedMoritaCells.bimodule_adjoints_of_left`); the zigzags are read through
associativity equivalences (`BraidedDualizability.exists_centeredAssociator`,
`BraidedDualizability.nonempty_left_zigzag`, `BraidedDualizability.nonempty_right_zigzag`).
Theorem 5.21 cites Proposition 3.4.1 of Douglas, Schommer-Pries and Snyder for the adjoint
functors, which are `Canon.IsIndFiniteSemisimple.exists_adjoints`, and Corollary 4.3 for their
centred bimodule structures, which are `Canon.exists_bicategoryAdjunction_left` and
`Canon.exists_bicategoryAdjunction_right`, used through
`BraidedDualizability.FunctorAdjoints.exists_adjoints_three`. -/
theorem brFus_hasAdjoints_two_three_proved (k : Type u) [Field k] [CharZero k] :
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
      (∀ {X Y : BrTensCat k} {C D : CentralAlg X Y} (M : CenteredBimod C D) (hM : S.two M),
        (∃ (L : CenteredBimod D C) (hL : S.two L),
            Nonempty (BimoduleAdjunction S (X := ⟨X, S.obj_source (S.one_source hM)⟩)
              (Y := ⟨Y, S.obj_target (S.one_source hM)⟩) (C := ⟨D, S.one_target hM⟩)
              (D := ⟨C, S.one_source hM⟩) ⟨L, hL⟩ ⟨M, hM⟩)) ∧
          ∃ (R : CenteredBimod D C) (hR : S.two R),
            Nonempty (BimoduleAdjunction S (X := ⟨X, S.obj_source (S.one_source hM)⟩)
              (Y := ⟨Y, S.obj_target (S.one_source hM)⟩) (C := ⟨C, S.one_source hM⟩)
              (D := ⟨D, S.one_target hM⟩) ⟨M, hM⟩ ⟨R, hR⟩)) ∧
      ∀ {X Y : BrTensCat k} {C D : CentralAlg X Y} {M N : CenteredBimod C D} (F : M ⟶ N),
        S.three F →
          (∃ L : N ⟶ M, S.three L ∧ Nonempty (Bicategory.Adjunction L F)) ∧
            ∃ R : N ⟶ M, S.three R ∧ Nonempty (Bicategory.Adjunction F R) := by
  obtain ⟨S, hS⟩ := Closure.exists_isBrFus k
  refine ⟨S, hS, Closure.exists_obj_product S, Closure.exists_one_product S,
    Closure.exists_two_product S, Closure.exists_one_composite S, Closure.exists_two_composite S,
    Closure.exists_two_hcomposite S, fun {X Y C D} M hM => ?_, fun {X Y C D M N} F hF => ?_⟩
  · obtain ⟨⟨L, hL⟩, R, hR⟩ := exists_bimoduleAdjunctions_of_isBrFus hS
      (X := ⟨X, S.obj_source (S.one_source hM)⟩) (Y := ⟨Y, S.obj_target (S.one_source hM)⟩)
      (C := ⟨C, S.one_source hM⟩) (D := ⟨D, S.one_target hM⟩) ⟨M, hM⟩
    exact ⟨⟨L.1, L.2, hL⟩, R.1, R.2, hR⟩
  · obtain ⟨⟨L, hL⟩, R, hR⟩ := FunctorAdjoints.exists_adjoints_three hS
      (X := ⟨X, S.obj_source (S.one_source (S.two_source hF))⟩)
      (Y := ⟨Y, S.obj_target (S.one_source (S.two_source hF))⟩)
      (E := ⟨C, S.one_source (S.two_source hF)⟩) (E' := ⟨D, S.one_target (S.two_source hF)⟩)
      (M := ⟨M, S.two_source hF⟩) (N := ⟨N, S.two_target hF⟩) ⟨F, hF⟩
    exact ⟨⟨L.1, L.2, hL⟩, R.1, R.2, hR⟩

end BraidedDualizability
