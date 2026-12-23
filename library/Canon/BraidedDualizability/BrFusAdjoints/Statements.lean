/-
Adjoints of 2-morphisms and of 3-morphisms in the Morita 4-category of braided fusion
categories.
-/
import Canon.BraidedDualizability.BimoduleAdjunction
import Canon.PrTensor.CentralProduct
import Canon.PrTensor.HComposite
import Mathlib.Algebra.CharZero.Defs
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjoints of 2- and 3-morphisms of `BrFus`

* `BraidedDualizability.brFus_hasAdjoints_two_three`: in characteristic zero the
  sub-4-category `BrFus` exists, with products and composites of its cells, and in it every
  2-morphism and every 3-morphism has a left adjoint and a right adjoint.
-/

namespace BraidedDualizability

open CategoryTheory PrTensor

universe u

/-- Let `k` be a field of characteristic zero. The Morita 4-category `BrTens` of braided
tensor categories over `k` has a sub-4-category `BrFus`, closed under the monoidal product
and under composition at every level: its objects are the braided fusion categories, its
1-morphisms the multifusion central algebras, its 2-morphisms the finite semisimple centered
bimodule categories, its 3-morphisms the centered bimodule functors that preserve compact
objects and its 4-morphisms the bimodule transformations between these. In it
* two objects have a Deligne–Kelly product, and so have two 1-morphisms and two 2-morphisms;
* two composable 1-morphisms have a composite, and so have two 2-morphisms composable along
  a 1-morphism or along an object;
* every 2-morphism has a left adjoint and a right adjoint with respect to composition along
  1-morphisms, with the composites, unit, counit and all the cells that witness the zigzag
  identities in `BrFus`;
* every 3-morphism has a left adjoint and a right adjoint among the 3-morphisms of `BrFus`,
  the units and counits being bimodule transformations, hence 4-morphisms of `BrFus`, that
  satisfy the zigzag identities.

Catalogue: qt-thm-w-step-brfus-adjoints-of-2-and-3-morphisms -/
theorem brFus_hasAdjoints_two_three (k : Type u) [Field k] [CharZero k] :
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
            ∃ R : N ⟶ M, S.three R ∧ Nonempty (Bicategory.Adjunction F R) :=
  sorry

end BraidedDualizability
