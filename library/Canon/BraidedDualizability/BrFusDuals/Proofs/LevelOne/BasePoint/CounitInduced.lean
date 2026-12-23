/-
Horizontal composites along the vector spaces with a free bimodule category as induced ones.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.InductionComposite
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.InductionVect
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.InducedModule.Left
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CounitInclusion
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CounitInclusionSnd
import Canon.Lemmas.BraidedDualizability.VectHComposite

/-!
# A horizontal composite with a free bimodule category is induced

Along the vector spaces, let `Q` be a horizontal composite of a centered bimodule category `M`,
from `C₁` to `D₁`, and one with a right generator `n`. As a bimodule category from `C₁` to the
composite `DD` of the targets, `Q` is then the relative Deligne–Kelly product of `M` and `DD`
over `D₁`: the functor `(m, x) ↦ (m ⊠ n) ⊙ᵣ x` is universal.

* `BraidedDualizability.nonempty_composite_induced`: the composite.
-/

noncomputable section

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor TensorCat

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

universe u

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal sectLMonoidal sectRMonoidal

variable {k : Type u} [Field k]

/-- A functor commuting with left actions over the identity is left linear. -/
@[reducible]
def leftLinearOfOverId {X Y W : Type*} [Category X] [MonoidalCategory X] [Category Y]
    [MonoidalLeftAction X Y] [Category W] [MonoidalLeftAction X W] {F : Y ⥤ W}
    (l : LeftLinearOver (𝟭 X) F) : F.LeftLinear X :=
  TensorCat.leftLinearOfLineator F l.iso l.naturality_left l.naturality_right
    (fun x x' y => by
      refine Eq.trans ?_ (l.associativity x x' y)
      change _ = _ ≫ (𝟙 _ : _ ⟶ _) ⊵ₗ _ ≫ _
      simp)
    (fun y => by
      refine Eq.trans ?_ (l.unitality y)
      change _ = _ ≫ (𝟙 _ : _ ⟶ _) ⊵ₗ _ ≫ _
      simp)

variable {A₁ A₃ : BrTensCat k} {C₁ D₁ : CentralAlg A₁ (BrTensCat.vect k)}
  {C₂ D₂ : CentralAlg (BrTensCat.vect k) A₃} {CC DD : CentralAlg A₁ A₃}
  {M : CenteredBimod C₁ D₁} {N : CenteredBimod C₂ D₂} {cC : CentralAlg.Composite C₁ C₂ CC}
  {cD : CentralAlg.Composite D₁ D₂ DD} {Q : CenteredBimod CC DD}

/-- The restriction to vector spaces of a central functor, on the second side. -/
abbrev vectRight (D : CentralAlg A₁ (BrTensCat.vect k)) :
    (BrTensCat.vect k).toTensCat.carrier ⥤ D.carrier :=
  D.right ⋙ Center.forget D.carrier

instance (D : CentralAlg A₁ (BrTensCat.vect k)) : (vectRight D).Monoidal :=
  inferInstanceAs (D.right ⋙ Center.forget D.carrier).Monoidal

/-- The restriction to vector spaces of a central functor, on the first side. -/
abbrev vectLeft (D : CentralAlg (BrTensCat.vect k) A₃) :
    (BrTensCat.vect k).toTensCat.carrier ⥤ D.carrier :=
  D.left ⋙ Center.forget D.carrier

instance (D : CentralAlg (BrTensCat.vect k) A₃) : (vectLeft D).Monoidal :=
  inferInstanceAs (D.left ⋙ Center.forget D.carrier).Monoidal

/-- The linearity of pairing with `n` on the left, into the restricted action. -/
def hcompositeLeftLinearOverRestrict (h : CenteredBimod.HComposite M N cC cD Q) (n : N.carrier) :
    letI := Canon.restrictLeftAction (fstInclusion cC) Q.carrier
    LeftLinearOver (𝟭 C₁.carrier) (h.functor.functor.flip.obj n) :=
  letI := Canon.restrictLeftAction (fstInclusion cC) Q.carrier
  let l := hcompositeLeftLinearOver h n
  { iso := l.iso
    naturality_left := l.naturality_left
    naturality_right := l.naturality_right
    associativity := fun c c' m => by
      refine Eq.trans ?_ (l.associativity c c' m)
      change _ ≫ (fstInclusion cC).map (𝟙 (c ⊗ c')) ⊵ₗ _ ≫ (δ (fstInclusion cC) c c' ⊵ₗ _ ≫ _) = _
      rw [CategoryTheory.Functor.map_id, MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
      rfl
    unitality := fun m => by
      refine Eq.trans ?_ (l.unitality m)
      change _ ≫ (fstInclusion cC).map (𝟙 (𝟙_ C₁.carrier)) ⊵ₗ _ ≫ (η (fstInclusion cC) ⊵ₗ _ ≫ _) = _
      rw [CategoryTheory.Functor.map_id, MonoidalLeftAction.id_actionHomLeft, Category.id_comp] }

/-- Along the vector spaces a horizontal composite with a bimodule category free of rank one on
the right is the composite of the first factor with the composed target. -/
theorem nonempty_composite_induced (h : CenteredBimod.HComposite M N cC cD Q) (n : N.carrier)
    [((MonoidalRightAction.curriedAction D₂.carrier N.carrier).flip.obj n).IsEquivalence] :
    Nonempty (BimodCatB.Composite M.toBimodCatB
      (TensBridge.restrictLeft (fstInclusion cD) (isCocontinuousLinear_fstInclusion cD)
        (BimodCatB.regular DD.toTensCat))
      (TensBridge.restrictLeft (fstInclusion cC) (isCocontinuousLinear_fstInclusion cC)
        Q.toBimodCatB)) := by
  let Q' := TensBridge.restrictLeft (fstInclusion cC) (isCocontinuousLinear_fstInclusion cC)
    Q.toBimodCatB
  have hF : IsCocontinuousLinear k (h.functor.functor.flip.obj n) :=
    h.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 n
  refine TensBridge.nonempty_composite_of_universal (Q := Q') (fstInclusion cD)
    (isCocontinuousLinear_fstInclusion cD) hF (hcompositeRightLinearOver h n)
    (hcompositeLeftLinearOverRestrict h n)
    (fun c m d => isBilinearOver_hcomposite h n c m d) ?_
  let : MonoidalLeftAction D₁.carrier DD.carrier :=
    Canon.restrictLeftAction (fstInclusion cD) DD.carrier
  let I := TensBridge.inducedBalanced (Q := Q') (fstInclusion cD) hF (hcompositeRightLinearOver h n)
  have hI : IsCocontinuousBilinear k I.functor :=
    TensBridge.isCocontinuousBilinear_inducedBalanced (Q := Q') (fstInclusion cD) hF
      (hcompositeRightLinearOver h n)
  let g := vectRight D₁
  let g' := vectLeft D₂
  have hg : IsCocontinuousLinear k g := CentralAlg.isCocontinuousLinear_right_forget D₁
  have hg' : IsCocontinuousLinear k g' := PrTensorLemmas.isCocontinuousLinear_left_forget D₂
  let j : D₂.carrier ⥤ DD.carrier := sndInclusion cD
  have hj : IsCocontinuousLinear k j := isCocontinuousLinear_sndInclusion cD
  obtain ⟨lj⟩ := TensBridge.exists_leftLinearOver_vect
    (M := TensBridge.restrictLeft g' hg' (BimodCatB.regular D₂.toTensCat))
    (Q := TensBridge.restrictLeft g hg (TensBridge.restrictLeft (fstInclusion cD)
      (isCocontinuousLinear_fstInclusion cD) (BimodCatB.regular DD.toTensCat)))
    (F := j) hj
  let : MonoidalLeftAction (BrTensCat.vect k).toTensCat.carrier D₂.carrier :=
    Canon.restrictLeftAction g' D₂.carrier
  have hl : letI := Canon.restrictLeftAction g DD.carrier
      Nonempty (j.LeftLinear (BrTensCat.vect k).toTensCat.carrier) :=
    letI := Canon.restrictLeftAction g DD.carrier
    ⟨leftLinearOfOverId lj⟩
  obtain ⟨hl⟩ := hl
  let : MonoidalRightAction (BrTensCat.vect k).toTensCat.carrier M.carrier :=
    Canon.restrictRightAction g M.carrier
  let B : Canon.CocontinuousBalancedFunctor k D₁.carrier M.carrier DD.carrier Q.carrier :=
    ⟨I.toOther, isCocontinuousBilinear_iff.1 hI⟩
  refine (isRelativeDeligneKellyProduct_iff _).2 ?_
  have h₁ : ∀ a : D₁.carrier,
      Canon.IsCocontinuousLinear k (MonoidalLeftAction.actionLeft DD.carrier a) := fun a =>
    isCocontinuousLinear_iff.1 ((TensBridge.restrictLeft (fstInclusion cD)
      (isCocontinuousLinear_fstInclusion cD)
        (BimodCatB.regular DD.toTensCat)).leftAction_bilinear.1 a)
  have h₂ : ∀ x : DD.carrier, Canon.IsCocontinuousLinear k
      (MonoidalLeftAction.actionRight D₁.carrier x : D₁.carrier ⥤ DD.carrier) := fun x =>
    isCocontinuousLinear_iff.1 ((TensBridge.restrictLeft (fstInclusion cD)
      (isCocontinuousLinear_fstInclusion cD)
        (BimodCatB.regular DD.toTensCat)).leftAction_bilinear.2 x)
  refine (Canon.BalancedFunctor.isBalancedDeligneKellyProduct_restrictAlongRight_iff
    (g := g) (j := j) (hj := hl) (isCocontinuousLinear_iff.1 hj) h₁ h₂ ?_
    (fun a => isCocontinuousLinear_iff.1 (M.toBimodCatB.rightAction_bilinear.1 a))
    (fun m => isCocontinuousLinear_iff.1 (M.toBimodCatB.rightAction_bilinear.2 m)) B).1 ?_
  · -- acting on the second factor of `DD` gives all pure tensors
    let : MonoidalRightAction D₁.carrier D₁.carrier := MonoidalCategory.selRightfAction _
    let : MonoidalRightAction (BrTensCat.vect k).toTensCat.carrier D₁.carrier :=
      Canon.restrictRightAction g D₁.carrier
    let E := (Canon.BalancedFunctor.ofLeftAction (fun a => (h₁ a).isRightExactLinear)
      fun x => (h₂ x).isRightExactLinear).restrictAlongRight g j hl
        (isCocontinuousLinear_iff.1 hj).isRightExactLinear
    refine (isRelativeDeligneKellyProduct_iff (TensorCat.BalancedFunctor.ofOther E)).1 ?_
    refine isRelativeDeligneKellyProduct_of_isDeligneKellyProduct _
      ((isDeligneKellyProduct_composite cD).of_iso ?_)
      (fun a => hg.comp k (D₁.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.1 a))
      fun hG _ _ => natTrans_ext_at_tensorUnit hG
    let P := Functor.uncurry.obj cD.balanced.functor
    exact NatIso.ofComponents (fun a => NatIso.ofComponents (fun x => Canon.splitPair P a x)
      fun {x y} f => by
        have e : P.map (𝟙 a ×ₘ f) = (cD.balanced.functor.obj a).map f := by simp [P]
        rw [← e]
        exact (Canon.splitPair_hom_naturality (P := P) (𝟙 a) f).trans (congrArg (_ ≫ ·)
          ((congrArg (· ⊗ₘ _)
            (CategoryTheory.Functor.map_id (Canon.inclLeft D₁.carrier D₂.carrier ⋙ P) a)).trans
              (id_tensorHom _ _)))) fun {a b} f => by
        ext x
        have e : P.map (f ×ₘ 𝟙 x) = (cD.balanced.functor.map f).app x := by simp [P]
        change (cD.balanced.functor.map f).app x ≫ _ = _
        rw [← e]
        exact (Canon.splitPair_hom_naturality (P := P) f (𝟙 x)).trans (congrArg (_ ≫ ·)
          ((congrArg (_ ⊗ₘ ·)
            (CategoryTheory.Functor.map_id (Canon.inclRight D₁.carrier D₂.carrier ⋙ P) x)).trans
              (tensorHom_id _ _)))
  · let R := B.obj.restrictAlongRight g j hl (isCocontinuousLinear_iff.1 hj).isRightExactLinear
    refine (isRelativeDeligneKellyProduct_iff (TensorCat.BalancedFunctor.ofOther R)).1 ?_
    let b := (MonoidalRightAction.curriedAction D₂.carrier N.carrier).flip.obj n
    have hb : IsCocontinuousLinear k b := N.toBimodCatB.rightAction_bilinear.2 n
    have : b.asEquivalence.functor.Additive := hb.1
    have : b.asEquivalence.functor.Linear k := hb.2.1
    have : (CategoryTheory.Equivalence.refl (C := M.carrier)).functor.Additive :=
      inferInstanceAs (𝟭 M.carrier).Additive
    have : (CategoryTheory.Equivalence.refl (C := M.carrier)).functor.Linear k :=
      inferInstanceAs ((𝟭 M.carrier).Linear k)
    have hdk := (isDeligneKellyProduct_hcomposite h).precomp_equivalence
      (CategoryTheory.Equivalence.refl (C := M.carrier)) b.asEquivalence
    refine isRelativeDeligneKellyProduct_of_isDeligneKellyProduct _ (hdk.of_iso ?_)
      (fun m => hg.comp k (M.toBimodCatB.rightAction_bilinear.2 m))
      fun hG _ _ => natTrans_ext_at_tensorUnit hG
    let T := h.functor.functor
    exact NatIso.ofComponents (fun m => NatIso.ofComponents
      (fun x => (T.mapIso (ρᵣ[D₁.carrier] m).symm).app (n ⊙ᵣ x) ≪≫
        h.rightIso m n (𝟙_ D₁.carrier) x)
      fun {x y} f => by
        have hn := h.rightIso_naturality (𝟙 m) (𝟙 n) (𝟙 (𝟙_ D₁.carrier)) f
        simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.unit_actionHomRight,
          Category.id_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
          MonoidalRightAction.id_actionHom, Category.comp_id] at hn
        change (T.obj m).map (n ⊴ᵣ f) ≫ (T.map (ρᵣ[D₁.carrier] m).inv).app (n ⊙ᵣ y) ≫
            (h.rightIso m n (𝟙_ D₁.carrier) y).hom =
          ((T.map (ρᵣ[D₁.carrier] m).inv).app (n ⊙ᵣ x) ≫
            (h.rightIso m n (𝟙_ D₁.carrier) x).hom) ≫
            (T.obj m).obj n ⊴ᵣ ((cD.balanced.functor.map (𝟙 (𝟙_ D₁.carrier))).app x ≫
              (cD.balanced.functor.obj (𝟙_ D₁.carrier)).map f)
        simp only [NatTrans.naturality_assoc, CategoryTheory.Functor.map_id, NatTrans.id_app,
          Category.id_comp, Category.assoc]
        rw [← hn]) fun {m m'} u => by
        ext x
        have hn := h.rightIso_naturality u (𝟙 n) (𝟙 (𝟙_ D₁.carrier)) (𝟙 x)
        simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.unit_actionHomRight,
          Functor.map_comp, NatTrans.comp_app, MonoidalRightAction.id_actionHomLeft,
          CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, Category.comp_id,
          NatTrans.id_app] at hn
        change (T.map u).app (n ⊙ᵣ x) ≫ (T.map (ρᵣ[D₁.carrier] m').inv).app (n ⊙ᵣ x) ≫
            (h.rightIso m' n (𝟙_ D₁.carrier) x).hom =
          ((T.map (ρᵣ[D₁.carrier] m).inv).app (n ⊙ᵣ x) ≫
            (h.rightIso m n (𝟙_ D₁.carrier) x).hom) ≫ (T.map u).app n ⊵ᵣ _
        rw [Category.assoc, ← hn]
        simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp]
        simp [T]

end BraidedDualizability

end
