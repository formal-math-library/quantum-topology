/-
Duals of objects and adjoints of 1-morphisms in the Morita 4-category of braided fusion
categories.
-/
import Canon.BraidedDualizability.BrTensDuality
import Canon.BraidedDualizability.CentralAdjunction
import Canon.PrTensor.CentralProduct
import Canon.PrTensor.HComposite
import Mathlib.Algebra.CharZero.Defs

/-!
# `BrFus` is 2-dualizable

* `BraidedDualizability.brFus_twoDualizable`: in characteristic zero the sub-4-category
  `BrFus` of braided fusion categories exists, has products and composites of its cells, and
  in it every object has a dual and every 1-morphism has both adjoints.
-/

namespace BraidedDualizability

open PrTensor

universe u

/-- Let `k` be a field of characteristic zero. The Morita 4-category `BrTens` of braided
tensor categories over `k` has a sub-4-category `BrFus`, closed under the monoidal product
and under composition at every level: its objects are the braided fusion categories, its
1-morphisms the multifusion central algebras, its 2-morphisms the finite semisimple centered
bimodule categories, its 3-morphisms the centered bimodule functors that preserve compact
objects, and its 4-morphisms the bimodule transformations between these. In it
* two objects have a Deligne–Kelly product, and so have two 1-morphisms and two 2-morphisms;
* two composable 1-morphisms have a composite, and so have two 2-morphisms composable along
  a 1-morphism or along an object;
* every object has a dual: the dual object, the evaluation, the coevaluation and all the
  cells that witness the zigzag identities are cells of `BrFus`;
* every 1-morphism has a left adjoint and a right adjoint, with unit, counit and all the
  cells that witness the zigzag identities in `BrFus`.

Catalogue: qt-thm-w-step-brfus-is-2-dualizable -/
theorem brFus_twoDualizable (k : Type u) [Field k] [CharZero k] :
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
              (Y := ⟨Y, S.obj_target hC⟩) ⟨C, hC⟩ ⟨R, hR⟩) :=
  sorry

end BraidedDualizability
