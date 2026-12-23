/-
Associativity of composites of `PrTensor.CentralAlg`, from that of `Canon.CentralAlgebra`.
-/
import Canon.BraidedDualizability.Base.Proofs.Algebra
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Coherence.Outer
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Coherence.Shift
import Canon.BraidedDualizability.CentralAdjunction

/-!
# Associated composites

When the two ways of forming a triple composite of central algebras, read as
`Canon.CentralAlgebra`s by `algComposition`, are matched by associativity, the composites are
associated composites.

* `BraidedDualizability.isAssociatedComposite_of_areAssociated`: the two notions of associativity.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod
open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability

open PrTensor Canon.Bridge.PrTensorCells

universe u

attribute [local instance] endofunctorMonoidalCategory PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal brBraided

variable {k : Type u} [Field k]

section Composite

variable {A₁ A₂ A₃ : BrTensCat k} {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
  {E : CentralAlg A₁ A₃} (c : CentralAlg.Composite C D E)

/-- The inverse of the outer comparison on the first category. -/
theorem algComposition_leftIso_inv_app (a : A₁.carrier) :
    (algComposition c).leftIso.inv.app a =
      (Functor.uncurry.obj c.balanced.functor).map
          (𝟙 (C.left.obj a).1 ×ₘ (ε D.functor).f) ≫
        c.centralIso.hom.app (a, 𝟙_ A₃.carrier) := by
  rw [← ε_right_forget D]
  refine (Iso.cancel_iso_hom_left ((algComposition c).leftIso.app a) _ _).1 ?_
  refine (Iso.hom_inv_id_app (algComposition c).leftIso a).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) (compositeLeftIso_hom_app c a)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine (c.centralIso.inv_hom_id_app _).symm.trans (congrArg (_ ≫ ·) ?_)
  refine Eq.trans (Category.id_comp _).symm ?_
  refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
  exact ((Functor.uncurry.obj c.balanced.functor).map_id _).symm.trans ((congrArg
    (Functor.uncurry.obj c.balanced.functor).map (Prod.ext (Category.id_comp _).symm
      (Functor.Monoidal.η_ε (D.right ⋙ Center.forget D.carrier)).symm)).trans
    ((Functor.uncurry.obj c.balanced.functor).map_comp _ _))

/-- The inverse of the outer comparison on the last category. -/
theorem algComposition_rightIso_inv_app (b : A₃.carrier) :
    (algComposition c).rightIso.inv.app b =
      (Functor.uncurry.obj c.balanced.functor).map
          ((ε C.functor).f ×ₘ 𝟙 (D.right.obj b).1) ≫
        c.centralIso.hom.app (𝟙_ A₁.carrier, b) := by
  rw [← ε_left_forget C]
  refine (Iso.cancel_iso_hom_left ((algComposition c).rightIso.app b) _ _).1 ?_
  refine (Iso.hom_inv_id_app (algComposition c).rightIso b).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) (compositeRightIso_hom_app c b)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine (c.centralIso.inv_hom_id_app _).symm.trans (congrArg (_ ≫ ·) ?_)
  refine Eq.trans (Category.id_comp _).symm ?_
  refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
  exact ((Functor.uncurry.obj c.balanced.functor).map_id _).symm.trans ((congrArg
    (Functor.uncurry.obj c.balanced.functor).map (Prod.ext
      (Functor.Monoidal.η_ε (C.left ⋙ Center.forget C.carrier)).symm
      (Category.id_comp _).symm)).trans
    ((Functor.uncurry.obj c.balanced.functor).map_comp _ _))

end Composite

variable {A₁ A₂ A₃ A₄ : BrTensCat k} {F : CentralAlg A₁ A₂} {G : CentralAlg A₂ A₃}
  {H : CentralAlg A₃ A₄} {FG : CentralAlg A₁ A₃} {GH : CentralAlg A₂ A₄} {T : CentralAlg A₁ A₄}

/-- Composites are associated when their `algComposition`s are matched by associativity. -/
theorem isAssociatedComposite_of_areAssociated (c₁₂ : CentralAlg.Composite F G FG)
    (cL : CentralAlg.Composite FG H T) (c₂₃ : CentralAlg.Composite G H GH)
    (cR : CentralAlg.Composite F GH T)
    (h : Canon.CentralAlgebraComposition.AreAssociated (algComposition c₁₂)
      (algComposition cL) (algComposition c₂₃) (algComposition cR)) :
    IsAssociatedComposite c₁₂ cL c₂₃ cR := by
  obtain ⟨α, hα⟩ := h
  let γP := algComposition c₁₂
  let γT := algComposition cL
  let γQ := algComposition c₂₃
  let γT' := algComposition cR
  refine ⟨α, fun u v w => ?_, fun f f' g g' x x' => hα.tensor f f' g g' x x', ?_,
    fun f a g x => ?_, fun f g a x => ?_, fun p => ?_⟩
  · exact (Category.assoc _ _ _).symm.trans (hα.naturality u v w)
  · rw [← CentralAlg.uncurry_map_fst, ← CentralAlg.uncurry_map_snd]
    exact hα.unit
  · have hb := isAssociativity_balance_fst hα f a g x
    have h₁ := (compositeMiddle_middleBalance c₁₂ f a g).symm
    have h₂ :=
      (compositeMiddle_middleBalance cR f a ((c₂₃.balanced.functor.obj g).obj x)).symm
    have h₃ := compositeLeftShift_eq_absorbLeft_inv c₂₃ (fun a => γQ.leftIso.app a)
      (algComposition_leftIso_inv_app c₂₃) a g x
    rw [← CentralAlg.uncurry_map_fst, ← CentralAlg.uncurry_map_snd, h₁, h₂, h₃]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hb).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.comp_id _)
    exact (γT'.proj.map_comp _ _).symm.trans ((congrArg γT'.proj.map
      (Prod.ext (Category.id_comp _) (Iso.hom_inv_id _))).trans (γT'.proj.map_id _))
  · have hb := isAssociativity_balance_snd hα f g a x
    have h₁ :=
      (compositeMiddle_middleBalance cL ((c₁₂.balanced.functor.obj f).obj g) a x).symm
    have h₂ := (compositeMiddle_middleBalance c₂₃ g a x).symm
    have h₃ := compositeRightShift_eq_absorbRight_inv c₁₂ (fun b => γP.rightIso.app b)
      (algComposition_rightIso_inv_app c₁₂) f g a
    rw [← CentralAlg.uncurry_map_fst, ← CentralAlg.uncurry_map_snd, h₁, h₂, h₃]
    refine (congrArg (_ ≫ ·) hb).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
    exact (γT.proj.map_comp _ _).symm.trans ((congrArg γT.proj.map
      (Prod.ext (Iso.inv_hom_id _) (Category.id_comp _))).trans (γT.proj.map_id _))
  · obtain ⟨a, x⟩ := p
    have hP : (c₁₂.balanced.functor.obj (F.left.obj a).1).map (ε G.functor).f ≫
        c₁₂.centralIso.hom.app (a, 𝟙_ A₃.carrier) = γP.leftIso.inv.app a :=
      ((congrArg (· ≫ _) (CentralAlg.uncurry_map_snd c₁₂.balanced _ _).symm)).trans
        (algComposition_leftIso_inv_app c₁₂ a).symm
    have hQ : (c₂₃.balanced.functor.map (ε G.functor).f).app (H.right.obj x).1 ≫
        c₂₃.centralIso.hom.app (𝟙_ A₂.carrier, x) = γQ.rightIso.inv.app x :=
      ((congrArg (· ≫ _) (CentralAlg.uncurry_map_fst c₂₃.balanced _ _).symm)).trans
        (algComposition_rightIso_inv_app c₂₃ x).symm
    have hT := centralIso_hom_app_eq cL (fun a => γT.leftIso.app a)
      (algComposition_leftIso_inv_app cL)
      (fun b => γT.rightIso.app b) (algComposition_rightIso_inv_app cL) a x
    have hT' := centralIso_hom_app_eq cR (fun a => γT'.leftIso.app a)
      (algComposition_leftIso_inv_app cR)
      (fun b => γT'.rightIso.app b) (algComposition_rightIso_inv_app cR) a x
    let y := (H.right.obj x).1
    let z := (F.left.obj a).1
    refine (congr_arg₂ (· ≫ ·) ((congrArg (fun t => (cL.balanced.functor.map t).app y) hP).trans
      (CentralAlg.uncurry_map_fst cL.balanced _ _).symm) hT).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (congr_arg₂ (· ≫ ·)
      ((congrArg (cR.balanced.functor.obj z).map hQ).trans
        (CentralAlg.uncurry_map_snd cR.balanced _ _).symm) hT')).symm
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (isAssociativity_outerPair hα a x)).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

end BraidedDualizability
