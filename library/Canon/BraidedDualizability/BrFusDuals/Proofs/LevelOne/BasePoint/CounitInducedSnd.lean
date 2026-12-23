/-
Horizontal composites along the vector spaces with a free first factor as induced ones.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CounitInclusionSnd
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CounitInduced
import Canon.Lemmas.BraidedDualizability.UnitProduct

/-!
# A horizontal composite with a free first factor is induced

Along the vector spaces, let `Q` be a horizontal composite of a centered bimodule category with a
right generator `m` and of `N`, from `C₂` to `D₂`. As a bimodule category from `C₂` to the
composite `DD` of the targets, `Q` is then the relative Deligne–Kelly product of `N` and `DD`
over `D₂`: the functor `(n, x) ↦ (m ⊠ n) ⊙ᵣ x` is universal.

* `BraidedDualizability.nonempty_composite_induced_snd`: the composite.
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

variable {A₁ A₃ : BrTensCat k} {C₁ D₁ : CentralAlg A₁ (BrTensCat.vect k)}
  {C₂ D₂ : CentralAlg (BrTensCat.vect k) A₃} {CC DD : CentralAlg A₁ A₃}
  {M : CenteredBimod C₁ D₁} {N : CenteredBimod C₂ D₂} {cC : CentralAlg.Composite C₁ C₂ CC}
  {cD : CentralAlg.Composite D₁ D₂ DD} {Q : CenteredBimod CC DD}

/-- The linearity of pairing with `m` on the left, into the restricted action. -/
def hcompositeSndLeftLinearOverRestrict (h : CenteredBimod.HComposite M N cC cD Q) (m : M.carrier) :
    letI := Canon.restrictLeftAction (sndInclusion cC) Q.carrier
    LeftLinearOver (𝟭 C₂.carrier) (h.functor.functor.obj m) :=
  letI := Canon.restrictLeftAction (sndInclusion cC) Q.carrier
  let l := hcompositeSndLeftLinearOver h m
  { iso := l.iso
    naturality_left := l.naturality_left
    naturality_right := l.naturality_right
    associativity := fun c c' n => by
      refine Eq.trans ?_ (l.associativity c c' n)
      change _ ≫ (sndInclusion cC).map (𝟙 (c ⊗ c')) ⊵ₗ _ ≫ (δ (sndInclusion cC) c c' ⊵ₗ _ ≫ _) = _
      rw [CategoryTheory.Functor.map_id, MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
      rfl
    unitality := fun n => by
      refine Eq.trans ?_ (l.unitality n)
      change _ ≫ (sndInclusion cC).map (𝟙 (𝟙_ C₂.carrier)) ⊵ₗ _ ≫ (η (sndInclusion cC) ⊵ₗ _ ≫ _) = _
      rw [CategoryTheory.Functor.map_id, MonoidalLeftAction.id_actionHomLeft, Category.id_comp] }

/-- Along the vector spaces a horizontal composite with a first factor free of rank one on
the right is the composite of the second factor with the composed target. -/
theorem nonempty_composite_induced_snd (h : CenteredBimod.HComposite M N cC cD Q) (m : M.carrier)
    [((MonoidalRightAction.curriedAction D₁.carrier M.carrier).flip.obj m).IsEquivalence] :
    Nonempty (BimodCatB.Composite N.toBimodCatB
      (TensBridge.restrictLeft (sndInclusion cD) (isCocontinuousLinear_sndInclusion cD)
        (BimodCatB.regular DD.toTensCat))
      (TensBridge.restrictLeft (sndInclusion cC) (isCocontinuousLinear_sndInclusion cC)
        Q.toBimodCatB)) := by
  let Q' := TensBridge.restrictLeft (sndInclusion cC) (isCocontinuousLinear_sndInclusion cC)
    Q.toBimodCatB
  have hF : IsCocontinuousLinear k (h.functor.functor.obj m) :=
    h.isRelativeDeligneKellyProduct.isCocontinuousBilinear.1 m
  refine TensBridge.nonempty_composite_of_universal (Q := Q') (sndInclusion cD)
    (isCocontinuousLinear_sndInclusion cD) hF (hcompositeSndRightLinearOver h m)
    (hcompositeSndLeftLinearOverRestrict h m)
    (fun c n d => isBilinearOver_hcomposite_snd h m c n d) ?_
  let : MonoidalLeftAction D₂.carrier DD.carrier :=
    Canon.restrictLeftAction (sndInclusion cD) DD.carrier
  let I := TensBridge.inducedBalanced (Q := Q') (sndInclusion cD) hF
    (hcompositeSndRightLinearOver h m)
  have hI : IsCocontinuousBilinear k I.functor :=
    TensBridge.isCocontinuousBilinear_inducedBalanced (Q := Q') (sndInclusion cD) hF
      (hcompositeSndRightLinearOver h m)
  let g := vectLeft D₂
  let g' := vectRight D₁
  have hg : IsCocontinuousLinear k g := PrTensorLemmas.isCocontinuousLinear_left_forget D₂
  have hg' : IsCocontinuousLinear k g' := CentralAlg.isCocontinuousLinear_right_forget D₁
  let j : D₁.carrier ⥤ DD.carrier := fstInclusion cD
  have hj : IsCocontinuousLinear k j := isCocontinuousLinear_fstInclusion cD
  obtain ⟨lj⟩ := TensBridge.exists_leftLinearOver_vect
    (M := TensBridge.restrictLeft g' hg' (BimodCatB.regular D₁.toTensCat))
    (Q := TensBridge.restrictLeft g hg (TensBridge.restrictLeft (sndInclusion cD)
      (isCocontinuousLinear_sndInclusion cD) (BimodCatB.regular DD.toTensCat)))
    (F := j) hj
  let : MonoidalLeftAction (BrTensCat.vect k).toTensCat.carrier D₁.carrier :=
    Canon.restrictLeftAction g' D₁.carrier
  have hl : letI := Canon.restrictLeftAction g DD.carrier
      Nonempty (j.LeftLinear (BrTensCat.vect k).toTensCat.carrier) :=
    letI := Canon.restrictLeftAction g DD.carrier
    ⟨leftLinearOfOverId lj⟩
  obtain ⟨hl⟩ := hl
  let : MonoidalRightAction (BrTensCat.vect k).toTensCat.carrier N.carrier :=
    Canon.restrictRightAction g N.carrier
  let B : Canon.CocontinuousBalancedFunctor k D₂.carrier N.carrier DD.carrier Q.carrier :=
    ⟨I.toOther, isCocontinuousBilinear_iff.1 hI⟩
  refine (isRelativeDeligneKellyProduct_iff _).2 ?_
  have h₁ : ∀ a : D₂.carrier,
      Canon.IsCocontinuousLinear k (MonoidalLeftAction.actionLeft DD.carrier a) := fun a =>
    isCocontinuousLinear_iff.1 ((TensBridge.restrictLeft (sndInclusion cD)
      (isCocontinuousLinear_sndInclusion cD)
        (BimodCatB.regular DD.toTensCat)).leftAction_bilinear.1 a)
  have h₂ : ∀ x : DD.carrier, Canon.IsCocontinuousLinear k
      (MonoidalLeftAction.actionRight D₂.carrier x : D₂.carrier ⥤ DD.carrier) := fun x =>
    isCocontinuousLinear_iff.1 ((TensBridge.restrictLeft (sndInclusion cD)
      (isCocontinuousLinear_sndInclusion cD)
        (BimodCatB.regular DD.toTensCat)).leftAction_bilinear.2 x)
  refine (Canon.BalancedFunctor.isBalancedDeligneKellyProduct_restrictAlongRight_iff
    (g := g) (j := j) (hj := hl) (isCocontinuousLinear_iff.1 hj) h₁ h₂ ?_
    (fun a => isCocontinuousLinear_iff.1 (N.toBimodCatB.rightAction_bilinear.1 a))
    (fun n => isCocontinuousLinear_iff.1 (N.toBimodCatB.rightAction_bilinear.2 n)) B).1 ?_
  · -- acting on the first factor of `DD` gives all pure tensors
    let : MonoidalRightAction D₂.carrier D₂.carrier := MonoidalCategory.selRightfAction _
    let : MonoidalRightAction (BrTensCat.vect k).toTensCat.carrier D₂.carrier :=
      Canon.restrictRightAction g D₂.carrier
    let E := (Canon.BalancedFunctor.ofLeftAction (fun a => (h₁ a).isRightExactLinear)
      fun x => (h₂ x).isRightExactLinear).restrictAlongRight g j hl
        (isCocontinuousLinear_iff.1 hj).isRightExactLinear
    refine (isRelativeDeligneKellyProduct_iff (TensorCat.BalancedFunctor.ofOther E)).1 ?_
    refine isRelativeDeligneKellyProduct_of_isDeligneKellyProduct _
      ((isDeligneKellyProduct_flip (isDeligneKellyProduct_composite cD)).of_iso ?_)
      (fun a => hg.comp k (D₂.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.1 a))
      fun hG _ _ => natTrans_ext_at_tensorUnit hG
    let P := Functor.uncurry.obj cD.balanced.functor
    let s : ∀ (a : D₂.carrier) (x : D₁.carrier),
        P.obj (x, a) ≅ P.obj (𝟙_ D₁.carrier, a) ⊗ P.obj (x, 𝟙_ D₂.carrier) := fun a x =>
      P.mapIso ((λ_ x).symm.prod (ρ_ a).symm) ≪≫
        (Functor.Monoidal.μIso P (𝟙_ D₁.carrier, a) (x, 𝟙_ D₂.carrier)).symm
    have hs : ∀ {a b : D₂.carrier} (f : a ⟶ b) {x y : D₁.carrier} (u : x ⟶ y),
        P.map (u ×ₘ f) ≫ (s b y).hom = (s a x).hom ≫
          (P.map (𝟙 (𝟙_ D₁.carrier) ×ₘ f) ⊗ₘ P.map (u ×ₘ 𝟙 (𝟙_ D₂.carrier))) := by
      intro a b f x y u
      simp [s, ← Functor.map_comp_assoc, δ_natural]
    exact NatIso.ofComponents (fun a => NatIso.ofComponents (fun x => s a x)
      fun {x y} u => by
        have e : P.map (u ×ₘ 𝟙 a) = (cD.balanced.functor.map u).app a := by simp [P]
        change (cD.balanced.functor.map u).app a ≫ _ = _
        rw [← e]
        exact (hs (𝟙 a) u).trans (congrArg (_ ≫ ·)
          ((congrArg (· ⊗ₘ _)
            (CategoryTheory.Functor.map_id (sndInclusion cD) a)).trans (id_tensorHom _ _))))
      fun {a b} f => by
        ext x
        have e : P.map (𝟙 x ×ₘ f) = (cD.balanced.functor.obj x).map f := by simp [P]
        change (cD.balanced.functor.obj x).map f ≫ _ = _
        rw [← e]
        exact (hs f (𝟙 x)).trans (congrArg (_ ≫ ·)
          ((congrArg (_ ⊗ₘ ·)
            (CategoryTheory.Functor.map_id (fstInclusion cD) x)).trans (tensorHom_id _ _)))
  · let R := B.obj.restrictAlongRight g j hl (isCocontinuousLinear_iff.1 hj).isRightExactLinear
    refine (isRelativeDeligneKellyProduct_iff (TensorCat.BalancedFunctor.ofOther R)).1 ?_
    let b := (MonoidalRightAction.curriedAction D₁.carrier M.carrier).flip.obj m
    have hb : IsCocontinuousLinear k b := M.toBimodCatB.rightAction_bilinear.2 m
    have : b.asEquivalence.functor.Additive := hb.1
    have : b.asEquivalence.functor.Linear k := hb.2.1
    have : (CategoryTheory.Equivalence.refl (C := N.carrier)).functor.Additive :=
      inferInstanceAs (𝟭 N.carrier).Additive
    have : (CategoryTheory.Equivalence.refl (C := N.carrier)).functor.Linear k :=
      inferInstanceAs ((𝟭 N.carrier).Linear k)
    have hdk := isDeligneKellyProduct_flip ((isDeligneKellyProduct_hcomposite h).precomp_equivalence
      b.asEquivalence (CategoryTheory.Equivalence.refl (C := N.carrier)))
    refine isRelativeDeligneKellyProduct_of_isDeligneKellyProduct _ (hdk.of_iso ?_)
      (fun n => hg.comp k (N.toBimodCatB.rightAction_bilinear.2 n))
      fun hG _ _ => natTrans_ext_at_tensorUnit hG
    let T := h.functor.functor
    exact NatIso.ofComponents (fun n => NatIso.ofComponents
      (fun x => (T.obj (m ⊙ᵣ x)).mapIso (ρᵣ[D₂.carrier] n).symm ≪≫
        h.rightIso m n x (𝟙_ D₂.carrier))
      fun {x y} f => by
        have hn := h.rightIso_naturality (𝟙 m) (𝟙 n) f (𝟙 (𝟙_ D₂.carrier))
        simp only [MonoidalRightAction.id_actionHom, MonoidalRightAction.actionHom_id,
          MonoidalRightAction.unit_actionHomRight, Category.id_comp, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id] at hn
        change (T.map (m ⊴ᵣ f)).app n ≫ (T.obj (m ⊙ᵣ y)).map (ρᵣ[D₂.carrier] n).inv ≫
            (h.rightIso m n y (𝟙_ D₂.carrier)).hom =
          ((T.obj (m ⊙ᵣ x)).map (ρᵣ[D₂.carrier] n).inv ≫
            (h.rightIso m n x (𝟙_ D₂.carrier)).hom) ≫
            (T.obj m).obj n ⊴ᵣ ((cD.balanced.functor.map f).app (𝟙_ D₂.carrier) ≫
              (cD.balanced.functor.obj y).map (𝟙 (𝟙_ D₂.carrier)))
        simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc]
        rw [← hn, NatTrans.naturality_assoc]) fun {n n'} v => by
        ext x
        have hn := h.rightIso_naturality (𝟙 m) v (𝟙 x) (𝟙 (𝟙_ D₂.carrier))
        simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
          CategoryTheory.Functor.map_id, NatTrans.id_app, MonoidalRightAction.unit_actionHomRight,
          Functor.map_comp, Category.assoc, Category.id_comp, Category.comp_id] at hn
        change (T.obj (m ⊙ᵣ x)).map v ≫ (T.obj (m ⊙ᵣ x)).map (ρᵣ[D₂.carrier] n').inv ≫
            (h.rightIso m n' x (𝟙_ D₂.carrier)).hom =
          ((T.obj (m ⊙ᵣ x)).map (ρᵣ[D₂.carrier] n).inv ≫
            (h.rightIso m n x (𝟙_ D₂.carrier)).hom) ≫ (T.obj m).map v ⊵ᵣ _
        rw [Category.assoc, ← hn]
        simp only [← Functor.map_comp_assoc]
        simp [T]

end BraidedDualizability

end
