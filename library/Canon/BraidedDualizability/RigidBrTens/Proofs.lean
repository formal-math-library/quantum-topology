/-
Closure, duals and adjoints in the Morita 4-category of cp-rigid braided tensor categories: the
proof.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Existence
import Canon.BraidedDualizability.BrFus.Proofs.Closure.ExistenceProducts
import Canon.BraidedDualizability.RigidBrTens.Proofs.HInduced
import Canon.BraidedDualizability.RigidBrTens.Proofs.HInducedTransformation
import Canon.BraidedDualizability.RigidBrTens.Proofs.InducedTransformations
import Canon.BraidedDualizability.RigidBrTens.Proofs.LowDuals
import Canon.BraidedDualizability.RigidBrTens.Proofs.ProductFunctor
import Canon.BraidedDualizability.RigidBrTens.Proofs.ProductTransformation
import Canon.BraidedDualizability.RigidBrTens.Proofs.TwoAdjunctions
import Canon.BraidedDualizability.RigidBrTens.Statements
import Canon.Lemmas.PrTensor.RigidBrTensClosure

/-!
# `RigidBrTens` is 3-dualizable: proof

* `BraidedDualizability.rigidBrTens_threeDualizable_proved`.

The closure conjuncts hold in every sub-4-category closed under the operations concerned; the
work is in the adjoints of 2-morphisms, `RigidBrTens.Proofs.TwoData`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorems 1.9 and 5.16.
-/

namespace BraidedDualizability

open CategoryTheory PrTensor

open RigidCells (three_of_two)

universe u

variable {k : Type u} [Field k]

/-- `RigidBrTens` exists, is closed under products and composites at every level, and in it
every object has a dual and every 1- and 2-morphism has both adjoints.

Route: Theorem 1.9 is Definition-Proposition 4.7 with Theorem 5.16. The sub-4-category of
Definition-Proposition 4.7 is `PrTensorLemmas.rigidBrTens`
(`PrTensorLemmas.isRigidBrTens_rigidBrTens`); products and composites, which the source takes
from the Morita theory, exist in it by `Closure.exists_obj_product` and its companions,
`exists_isProductFunctor`, `exists_isInducedFunctor_bimodCatB` and `exists_isHInducedFunctor`.
For items (1) and (2) of Theorem 5.16 the source cites general facts on E₂-algebras. Departure:
the dual and the adjoints with their witnesses are written down, on the braiding reverse
(`RigidCells.exists_brTensDuality`) and on the multiplication opposites
(`RigidCells.exists_adjoints_of_one`). For item (3) the source cites Theorem 5.13 for the left
dual `Hom_C(M, C)` of a bimodule: here it is `exists_left_adjoint_of_isCpRigid`. Its centred
structure and that of the endofunctors of `M` (Propositions 5.17 and 5.18) are those of
`Canon.CenteredBimodule.dual` and `dualComposition`, the centred composite of Corollary 3.15 is
`Canon.CenteredBimodule.exists_isComposite`, and Lemma 5.19 is `exists_adjunction_dual`.
Departure: Propositions 5.3 and 5.10 (dualizability over the enveloping algebra) are not used; in
their place `isBalancedDeligneKellyProduct_tensor` shows on compact projective generators that
the dual composes with `L` to the module functors into `L`. The right adjoint follows by reversal
(`exists_right_adjoint_of_left`), and the zigzags are made isomorphisms by `nonempty_left_zigzag`
and `nonempty_right_zigzag`. -/
theorem rigidBrTens_threeDualizable_proved (k : Type u) [Field k] :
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
              (D := ⟨D, S.one_target hM⟩) ⟨M, hM⟩ ⟨R, hR⟩) := by
  have hS := PrTensorLemmas.isRigidBrTens_rigidBrTens k
  generalize PrTensorLemmas.rigidBrTens k = S at hS
  refine ⟨S, hS, Closure.exists_obj_product S, Closure.exists_one_product S,
    Closure.exists_two_product S, ?_, Closure.exists_one_composite S,
    Closure.exists_two_composite S, Closure.exists_two_hcomposite S, ?_, ?_,
    fun A hA => RigidCells.exists_brTensDuality hS A hA,
    fun C hC => RigidCells.exists_adjoints_of_one hS C hC,
    fun M hM => exists_bimoduleAdjunctions hS M hM⟩
  · intro X Y X' Y' XX YY C D C' D' CC DD PX PY PC PD M N M' N' Q R E E'
    have hthree : ∀ {F : M ⟶ N} {G : M' ⟶ N'}, S.three F → S.three G → ∀ H : Q ⟶ R, S.three H :=
      fun hF hG H => three_of_two hS H (S.two_product E (S.two_source hF) (S.two_source hG))
        (S.two_product E' (S.two_target hF) (S.two_target hG))
    refine ⟨fun F G hF hG => ?_, fun {F F' G G'} hF hF' hG hG' α β => ?_⟩
    · obtain ⟨H, hH⟩ := exists_isProductFunctor E E' F G
      exact ⟨H, hthree hF hG H, hH⟩
    · obtain ⟨H, hH⟩ := exists_isProductFunctor E E' F G
      obtain ⟨H', hH'⟩ := exists_isProductFunctor E E' F' G'
      obtain ⟨γ, hγ⟩ := exists_isProductDiagram_arrow hH hH' α β
      exact ⟨H, H', γ, hthree hF hG H, hthree hF' hG' H', hγ⟩
  · intro X Y C D E M M' N N' Q Q' c c'
    have hthree : ∀ {F : M ⟶ M'} {G : N ⟶ N'}, S.three F → S.three G → ∀ H : Q ⟶ Q', S.three H :=
      fun hF hG H => three_of_two hS H (S.two_composite c (S.two_source hF) (S.two_source hG))
        (S.two_composite c' (S.two_target hF) (S.two_target hG))
    refine ⟨fun F G hF hG => ?_, fun {F F' G G'} hF hF' hG hG' α β => ?_⟩
    · obtain ⟨H, hH⟩ := exists_isInducedFunctor_bimodCatB c c' F G
      exact ⟨H, hthree hF hG H, hH⟩
    · obtain ⟨H, H', γ, hγ⟩ := exists_isInducedDiagram_mk₁ c c' α β
      exact ⟨H, H', γ, hthree hF hG H, hthree hF' hG' H', hγ⟩
  · intro X Y Z C₁ D₁ C₂ D₂ CC DD cC cD M M' N N' Q Q' c c'
    have hthree : ∀ {F : M ⟶ M'} {G : N ⟶ N'}, S.three F → S.three G → ∀ H : Q ⟶ Q', S.three H :=
      fun hF hG H => three_of_two hS H (S.two_hcomposite c (S.two_source hF) (S.two_source hG))
        (S.two_hcomposite c' (S.two_target hF) (S.two_target hG))
    refine ⟨fun F G hF hG => ?_, fun {F F' G G'} hF hF' hG hG' α β => ?_⟩
    · obtain ⟨H, hH⟩ := exists_isHInducedFunctor c c' F G
      exact ⟨H, hthree hF hG H, hH⟩
    · obtain ⟨H, hH⟩ := exists_isHInducedFunctor c c' F G
      obtain ⟨H', hH'⟩ := exists_isHInducedFunctor c c' F' G'
      obtain ⟨γ, hγ⟩ := exists_isHInducedDiagram c c' hH hH' α β
      exact ⟨H, H', γ, hthree hF hG H, hthree hF' hG' H', hγ⟩

end BraidedDualizability
