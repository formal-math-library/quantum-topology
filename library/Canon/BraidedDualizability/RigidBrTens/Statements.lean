/-
Closure, duals and adjoints in the Morita 4-category of cp-rigid braided tensor categories.
-/
import Canon.BraidedDualizability.BimoduleAdjunction
import Canon.BraidedDualizability.BrTensDuality
import Canon.BraidedDualizability.CentralAdjunction
import Canon.BraidedDualizability.ProductDiagram
import Canon.PrTensor.HInducedDiagram
import Canon.PrTensor.InducedDiagram
import Canon.PrTensor.RigidBrTens
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# `RigidBrTens` is 3-dualizable

* `BraidedDualizability.rigidBrTens_threeDualizable`: over every field the sub-4-category
  `RigidBrTens` of cp-rigid braided tensor categories exists, its cells have products and
  composites at every level, every object has a dual in it, and every 1-morphism and every
  2-morphism has both adjoints in it.
-/

namespace BraidedDualizability

open CategoryTheory PrTensor

universe u

/-- Let `k` be a field. The Morita 4-category `BrTens` of braided tensor categories over `k`
has a sub-4-category `RigidBrTens`, closed under the monoidal product and under composition
at every level, whose objects are the cp-rigid braided tensor categories, whose 1-morphisms
are the cp-rigid central algebras, whose 2-morphisms are the centered bimodule categories
with enough compact projectives, and which has all 3- and 4-morphisms between these. In it
* two objects have a Deligne–Kelly product, and so have two 1-morphisms and two 2-morphisms;
* two composable 1-morphisms have a composite, and so have two 2-morphisms composable along
  a 1-morphism or along an object;
* two 3-morphisms `F` and `G` have a product, and they induce a 3-morphism on composites
  along a 1-morphism and on composites along an object; likewise, for two 4-morphisms
  `α : F ⟶ F'` and `β : G ⟶ G'` there are 3-morphisms `H` and `H'` of `RigidBrTens` and a
  4-morphism `γ : H ⟶ H'` between them that are the products, or the composites, of the
  sources, the targets and `α` and `β`. Along higher cells 3- and 4-morphisms compose as
  functors and natural transformations, in the bicategories of centered bimodule categories;
* every object has a dual: the dual object, the evaluation, the coevaluation and all the
  cells that witness the zigzag identities are cells of `RigidBrTens`;
* every 1-morphism and every 2-morphism has a left adjoint and a right adjoint, with units,
  counits and all the cells that witness the zigzag identities in `RigidBrTens`.

Catalogue: qt-thm-w-step-rigidbrtens-is-3-dualizable -/
theorem rigidBrTens_threeDualizable (k : Type u) [Field k] :
    ∃ S : SubBrTens k, S.IsRigidBrTens ∧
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
      (∀ {X Y X' Y' XX YY : BrTensCat k} {C D : CentralAlg X Y} {C' D' : CentralAlg X' Y'}
          {CC DD : CentralAlg XX YY} {PX : BrTensCat.Product X X' XX}
          {PY : BrTensCat.Product Y Y' YY} {PC : CentralAlg.Product C C' PX PY CC}
          {PD : CentralAlg.Product D D' PX PY DD} {M N : CenteredBimod C D}
          {M' N' : CenteredBimod C' D'} {Q R : CenteredBimod CC DD}
          (E : CenteredBimod.Product M M' PC PD Q) (E' : CenteredBimod.Product N N' PC PD R),
        (∀ (F : M ⟶ N) (G : M' ⟶ N'), S.three F → S.three G →
          ∃ H : Q ⟶ R, S.three H ∧
            BimodCatB.IsProductFunctor E.toExternalProduct E'.toExternalProduct F.toHom G.toHom
              H.toHom) ∧
        ∀ {F F' : M ⟶ N} {G G' : M' ⟶ N'}, S.three F → S.three F' → S.three G → S.three G' →
          ∀ (α : F ⟶ F') (β : G ⟶ G'), ∃ (H H' : Q ⟶ R) (γ : H ⟶ H'),
            S.three H ∧ S.three H' ∧ IsProductDiagram E.toExternalProduct E'.toExternalProduct
              (ComposableArrows.mk₁ (X₀ := F.toHom) (X₁ := F'.toHom) α)
              (ComposableArrows.mk₁ (X₀ := G.toHom) (X₁ := G'.toHom) β)
              (ComposableArrows.mk₁ (X₀ := H.toHom) (X₁ := H'.toHom) γ)) ∧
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
      (∀ {X Y : BrTensCat k} {C D E : CentralAlg X Y} {M M' : CenteredBimod C D}
          {N N' : CenteredBimod D E} {Q Q' : CenteredBimod C E}
          (c : CenteredBimod.Composite M N Q) (c' : CenteredBimod.Composite M' N' Q'),
        (∀ (F : M ⟶ M') (G : N ⟶ N'), S.three F → S.three G →
          ∃ H : Q ⟶ Q', S.three H ∧
            BimodCatB.IsInducedFunctor c.toComposite c'.toComposite F.toHom G.toHom H.toHom) ∧
        ∀ {F F' : M ⟶ M'} {G G' : N ⟶ N'}, S.three F → S.three F' → S.three G → S.three G' →
          ∀ (α : F ⟶ F') (β : G ⟶ G'), ∃ (H H' : Q ⟶ Q') (γ : H ⟶ H'),
            S.three H ∧ S.three H' ∧
              BimodCatB.IsInducedDiagram c.toComposite c'.toComposite
                (ComposableArrows.mk₁ (X₀ := F.toHom) (X₁ := F'.toHom) α)
                (ComposableArrows.mk₁ (X₀ := G.toHom) (X₁ := G'.toHom) β)
                (ComposableArrows.mk₁ (X₀ := H.toHom) (X₁ := H'.toHom) γ)) ∧
      (∀ {X Y Z : BrTensCat k} {C₁ D₁ : CentralAlg X Y} {C₂ D₂ : CentralAlg Y Z}
          {CC DD : CentralAlg X Z} {cC : CentralAlg.Composite C₁ C₂ CC}
          {cD : CentralAlg.Composite D₁ D₂ DD} {M M' : CenteredBimod C₁ D₁}
          {N N' : CenteredBimod C₂ D₂} {Q Q' : CenteredBimod CC DD}
          (c : CenteredBimod.HComposite M N cC cD Q)
          (c' : CenteredBimod.HComposite M' N' cC cD Q'),
        (∀ (F : M ⟶ M') (G : N ⟶ N'), S.three F → S.three G →
          ∃ H : Q ⟶ Q', S.three H ∧ CenteredBimod.IsHInducedFunctor c c' F G H) ∧
        ∀ {F F' : M ⟶ M'} {G G' : N ⟶ N'}, S.three F → S.three F' → S.three G → S.three G' →
          ∀ (α : F ⟶ F') (β : G ⟶ G'), ∃ (H H' : Q ⟶ Q') (γ : H ⟶ H'),
            S.three H ∧ S.three H' ∧ CenteredBimod.IsHInducedDiagram c c'
              (ComposableArrows.mk₁ α) (ComposableArrows.mk₁ β) (ComposableArrows.mk₁ γ)) ∧
      (∀ (A : BrTensCat k) (hA : S.obj A),
        ∃ (D : BrTensCat k) (hD : S.obj D), Nonempty (BrTensDuality S ⟨A, hA⟩ ⟨D, hD⟩)) ∧
      (∀ {X Y : BrTensCat k} (C : CentralAlg X Y) (hC : S.one C),
        (∃ (L : CentralAlg Y X) (hL : S.one L),
            Nonempty (CentralAdjunction S (X := ⟨Y, S.obj_target hC⟩)
              (Y := ⟨X, S.obj_source hC⟩) ⟨L, hL⟩ ⟨C, hC⟩)) ∧
          ∃ (R : CentralAlg Y X) (hR : S.one R),
            Nonempty (CentralAdjunction S (X := ⟨X, S.obj_source hC⟩)
              (Y := ⟨Y, S.obj_target hC⟩) ⟨C, hC⟩ ⟨R, hR⟩)) ∧
      ∀ {X Y : BrTensCat k} {C D : CentralAlg X Y} (M : CenteredBimod C D) (hM : S.two M),
        (∃ (L : CenteredBimod D C) (hL : S.two L),
            Nonempty (BimoduleAdjunction S (X := ⟨X, S.obj_source (S.one_source hM)⟩)
              (Y := ⟨Y, S.obj_target (S.one_source hM)⟩) (C := ⟨D, S.one_target hM⟩)
              (D := ⟨C, S.one_source hM⟩) ⟨L, hL⟩ ⟨M, hM⟩)) ∧
          ∃ (R : CenteredBimod D C) (hR : S.two R),
            Nonempty (BimoduleAdjunction S (X := ⟨X, S.obj_source (S.one_source hM)⟩)
              (Y := ⟨Y, S.obj_target (S.one_source hM)⟩) (C := ⟨C, S.one_source hM⟩)
              (D := ⟨D, S.one_target hM⟩) ⟨M, hM⟩ ⟨R, hR⟩) :=
  sorry

end BraidedDualizability
