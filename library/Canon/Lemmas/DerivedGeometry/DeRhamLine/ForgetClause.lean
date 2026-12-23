import Canon.Lemmas.DerivedGeometry.DeRhamLine.ClassifiedPoints
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConnectionSections
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConstantFamilyPullback
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ForgetHomotopy
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.CoCartesianTargets

/-!
# Connections as sheaves, evaluated at the identity of the line

Let tuples of connections go to sheaves on a prestack `Y`, agreeing with the crystal at a point
`y₀` over the resolution of `k[X]`, and let an edge over the map to the polynomial algebra join
`y₀` to the image of the identity point of the line.  Then the pullback to the line, evaluated at
the identity, is the forgetful functor.

## Main result

* `DerivedGeometry.DeRhamLine.areNaturallyEquivalentOver_forget`;
* `DerivedGeometry.DeRhamLine.areNaturallyEquivalentOver_forget_of_restrict`: the same, for
  families that restrict to the tuples of connections over the points of finite type.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open DerivedGeometry.Prestack

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k] [CharZero k]

/-- **Compatibility with the forgetful functor.** -/
theorem areNaturallyEquivalentOver_forget {Y : Prestack k}
    (q : Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))) ⟶ Y)
    {y₀ : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge y₀ ((dgPointsMap q).app _
      (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1)))))
    (he : (dgPoints.algebra Y).app _ e.edge = (tautEdge k).edge)
    (Λ : nerve (ConnectionTuples (lineDerivation k)) ⟶ QCohTensor Y)
    (hΛ : Λ ≫ qcohProj Y = ConnectionTuples.toNFin (lineDerivation k))
    (h₀ : AreNaturallyEquivalentOver (moduleFamilyProj k)
      (Λ ≫ coCartesianSectionsEval (moduleFamilyProj k)
        (dgPoints.algebra Y ▷ NFin.{u + 1}) y₀)
      (nerveMap (CategoryTheory.Prod.sectR (LinePoint.taut k)
        (ConnectionTuples (lineDerivation k))) ≫ connectionFamily k)) :
    AreNaturallyEquivalentOver (modProj (algebraVertex (polynomialDGAlgebra k 1)))
      (Λ ≫ pullback q ≫
        evaluation (Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))))
          (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))))
      (nerveMap (ConnectionTuples.forget (lineDerivation k)) ≫
        constantForms (polynomialDGAlgebra k 1)) := by
  let line := Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1)))
  let x : (dgPoints line : SSet.{u + 1}) _⦋0⦌ :=
    Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))
  let g := dgPoints.algebra Y ▷ NFin.{u + 1}
  let U := MonoidalClosed.uncurry (Λ ≫ (QCohTensor Y).ι ≫ fst _ _)
  let T : nerve (ConnectionTuples (lineDerivation k)) ⊗ Δ[1] ⟶ moduleFamily k :=
    lift (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) (fst _ _) ≫ U
  have hq := isCoCartesianFibration_moduleFamilyProj (k := k)
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
  have hU : ∀ v, lift (SSet.const v) (𝟙 _) ≫ U =
      Λ ≫ coCartesianSectionsEval (moduleFamilyProj k) g v := fun v => by
    refine Eq.trans ?_ (comp_lift_const_assoc _ _ _).symm
    exact congrArg (lift (SSet.const v) (𝟙 _) ≫ ·) (MonoidalClosed.uncurry_natural_left Λ _)
  have hT₀ : ι₀ ≫ T = Λ ≫ coCartesianSectionsEval (moduleFamilyProj k) g y₀ := by
    rw [← hU]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ U) ?_)
    rw [comp_lift, ι₀_snd_yonedaEquiv_symm, ι₀_fst, e.src_eq]
  have hT₁ : ι₁ ≫ T =
      Λ ≫ coCartesianSectionsEval (moduleFamilyProj k) g ((dgPointsMap q).app _ x) := by
    rw [← hU]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ U) ?_)
    rw [comp_lift, ι₁_snd_yonedaEquiv_symm, ι₁_fst, e.tgt_eq]
  have hTp : T ≫ moduleFamilyProj k = forgetHomotopy k ≫ moduleFamilyProj k := by
    rw [forgetHomotopy_proj]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (lift _ _ ≫ ·) (uncurry_coCartesianSections_comp Λ)).trans ?_
    refine (congrArg (fun c => lift _ _ ≫ _ ◁ c ≫ _) hΛ).trans ?_
    rw [lift_whiskerLeft_assoc]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, Category.assoc]
      refine congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv.injective
        ((SSet.yonedaEquiv_comp _ _).trans ?_))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact he
    · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
  have hTc : ∀ X, IsCoCartesianEdge (moduleFamilyProj k)
      (SSet.yonedaEquiv (lift (SSet.const X) (𝟙 Δ[1]) ≫ T)) := fun X => by
    have hX : lift (SSet.const X) (𝟙 Δ[1]) ≫ T =
        lift (SSet.yonedaEquiv.symm e.edge) (SSet.const X) ≫ U := by
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ U) ?_)
      rw [comp_lift, lift_snd_assoc, Category.id_comp, lift_fst]
    rw [hX, SSet.yonedaEquiv_comp]
    refine cast (congrArg (fun z => IsCoCartesianEdge (moduleFamilyProj k) (U.app _ z))
      (Prod.ext ?_ ?_).symm) (isCoCartesianEdge_uncurry_coCartesianSections Λ e.edge X)
    · exact (Equiv.apply_symm_apply SSet.yonedaEquiv e.edge)
    · exact const_app_one (A := (Δ[1] : SSet.{u + 1})) X (SSet.yonedaEquiv (𝟙 Δ[1]))
  have hends := hq.areNaturallyEquivalentOver_ends T (forgetHomotopy k) hTp hTc
    (isCoCartesianEdge_forgetHomotopy k) (by rw [hT₀, ι₀_forgetHomotopy]; exact h₀)
  rw [hT₁, ι₁_forgetHomotopy] at hends
  refine areNaturallyEquivalentOver_of_isPullback
    (isPullback_mod (algebraVertex (polynomialDGAlgebra k 1))) hq ?_ ?_
  · refine Eq.trans (b := ConnectionTuples.toNFin (lineDerivation k)) ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (Λ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (pullback q ≫ ·) (evaluation_proj line x)).trans (pullback_proj q)))).trans hΛ)
    · refine ((Category.assoc _ _ _).trans ?_).symm
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun X => ?_
      refine (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k)
        d.unop.len _).trans ?_
      refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
      exact levelExtension_indexHom _ (op ⦋0⦌)
  · have h : (Λ ≫ pullback q ≫ evaluation line x) ≫ (Mod _).ι =
        Λ ≫ coCartesianSectionsEval (moduleFamilyProj k) g ((dgPointsMap q).app _ x) :=
      ((Category.assoc _ _ _).trans (congrArg (Λ ≫ ·) ((Category.assoc _ _ _).trans
        (pullback_evaluation_ι q x)))).trans
        (congrArg (Λ ≫ ·) (Subcomplex.lift_ι _ _))
    rw [Category.assoc] 
    exact cast (congrArg (fun a => AreNaturallyEquivalentOver (moduleFamilyProj k) a _)
      h.symm) hends

/-- **Compatibility with the forgetful functor, for families given over the points of finite
type.** -/
theorem areNaturallyEquivalentOver_forget_of_restrict {Y : Prestack k}
    (q : Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))) ⟶ Y)
    (j : nerve (finitePoints k).FullSubcategory ⟶ (dgPoints Y : SSet.{u + 1}))
    (res : (QCohTensor Y : SSet.{u + 1}) ⟶
      coCartesianSections (moduleFamilyProj k) (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}))
    (hres : res ≫ (coCartesianSections (moduleFamilyProj k)
        (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})).ι =
      (QCohTensor Y).ι ≫ (MonoidalClosed.pre j).app (moduleFamily k) ▷ _)
    (e : SSet.Edge (j.app _ (finiteTautVertex k)) ((dgPointsMap q).app _
      (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1)))))
    (he : (dgPoints.algebra Y).app _ e.edge = (tautEdge k).edge)
    (Λ : nerve (ConnectionTuples (lineDerivation k)) ⟶ QCohTensor Y)
    (hΛ : Λ ≫ qcohProj Y = ConnectionTuples.toNFin (lineDerivation k))
    (hΛres : AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
      (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})) (Λ ≫ res) (connectionSections k)) :
    AreNaturallyEquivalentOver (modProj (algebraVertex (polynomialDGAlgebra k 1)))
      (Λ ≫ pullback q ≫
        evaluation (Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))))
          (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))))
      (nerveMap (ConnectionTuples.forget (lineDerivation k)) ≫
        constantForms (polynomialDGAlgebra k 1)) := by
  refine areNaturallyEquivalentOver_forget q e he Λ hΛ ?_
  have := (isCoCartesianFibration_moduleFamilyProj (k := k)).1
  let g := finitePointsMap k ▷ InfinityCat.NFin.{u + 1}
  let ev := coCartesianSectionsEval (moduleFamilyProj k) g (finiteTautVertex k)
  have hev : ev ≫ moduleFamilyProj k = coCartesianSectionsProj (moduleFamilyProj k) g ≫
      lift (SSet.const (finiteTautVertex k)) (𝟙 InfinityCat.NFin.{u + 1}) ≫ g := by
    rw [coCartesianSectionsEval_comp, ← Category.assoc, comp_lift, SSet.comp_const,
      Category.comp_id]
  have h := hΛres.comp_of_comm (q := moduleFamilyProj k) ev _ hev
  have h₁ : (Λ ≫ res) ≫ ev = Λ ≫ coCartesianSectionsEval (moduleFamilyProj k)
      (dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1}) (j.app _ (finiteTautVertex k)) :=
    (Category.assoc _ _ _).trans (congrArg (Λ ≫ ·) (comp_eval_of_restriction hres _))
  have h₂ : connectionSections k ≫ ev = nerveMap (CategoryTheory.Prod.sectR (LinePoint.taut k)
      (ConnectionTuples (lineDerivation k))) ≫ connectionFamily k :=
    connectionSections_eval k (finiteTaut k)
  exact (congrArg₂ (AreNaturallyEquivalentOver (moduleFamilyProj k)) h₁ h₂).mp h

end DerivedGeometry.DeRhamLine
