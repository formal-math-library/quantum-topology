/-
The doubles under an isomorphism of the evaluation with the mirror of the coevaluation.
-/
import Canon.Lemmas.ConformalNet.Dual.FoldedExchanged
import Canon.Lemmas.ConformalNet.Dual.FoldedVacuumCoevaluation
import Canon.Lemmas.ConformalNet.ElementMapComp

/-!
# Doubles and exchanged colours

An isomorphism of the evaluation with the mirror image of the coevaluation, or the other way
round, is the identity on the doubles: both identifications are prescribed on the white intervals,
respectively on the black ones, and those determine a homomorphism.

## Main results

* `ConformalNet.Net.IsEvaluation.fold_iso_exchanged`,
  `ConformalNet.Net.IsCoevaluation.fold_iso_exchanged`.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet.Net

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {A T : Net} {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
  {s : BicolouredNet trivial T}

/-- **An isomorphism of the evaluation with the mirror of the coevaluation is the identity on the
doubles.** -/
theorem IsEvaluation.fold_iso_exchanged (hA : A.IsConformal) (hr : IsEvaluation τ r)
    (hs : IsCoevaluation τ.swap s) (β : DefectIso r s.exchanged) (I : BiInterval)
    (x : (r.alg I).Elements) :
    A.map I.blackDoubleExchanged (hs.fold I.exchanged (β.hom I x)) = hr.fold I x := by
  let Φ : NormalStarAlgHom (r.alg I).alg (A.alg I.mirrorWhite.oriented).alg :=
    (A.normalMapHom I.blackDoubleExchanged (Interval.Emb.isPreserving_incl _ _)).comp
      ((hs.fold I.exchanged).comp (β.hom I))
  refine congrArg (fun k => k x) (hr.ext_of_white hA Φ (hr.fold I) fun K g z => ?_)
  refine LinearMap.congr_fun (τ.hom_ext
    ((IsOrientedHom.of_hom Φ).comp (r.white_oriented g) (r := g.IsPreserving)
      (Iff.of_eq (true_iff _)).symm)
    ((IsOrientedHom.of_hom (hr.fold I)).comp (r.white_oriented g) (r := g.IsPreserving)
      (Iff.of_eq (true_iff _)).symm) (fun w v hw => ?_) fun w v hw => ?_) z
  · refine (congrArg (fun q => A.map I.blackDoubleExchanged (hs.fold I.exchanged q))
      (β.natural_white g w)).trans ((congrArg (A.map I.blackDoubleExchanged)
        (hs.choose_spec.2.2.2 g.exchanged (BiInterval.blackInPlace g.exchanged) (fun _ => rfl)
          w v (τ.swap_iso_eq_rightFactor_iff.2 hw))).trans ?_)
    refine Eq.trans ?_
      (hr.choose_spec.2.2.1 g (BiInterval.whiteInPlace g) (fun _ => rfl) w v hw).symm
    refine (A.map_comp _ _ v).symm.trans (A.map_congr (fun t => ?_) v)
    show I.exchanged.sign * -(g.toFun t : ℝ) = I.sign * (g.toFun t : ℝ)
    rw [BiInterval.sign_exchanged, neg_mul_neg]
  · refine (congrArg (fun q => A.map I.blackDoubleExchanged (hs.fold I.exchanged q))
      (β.natural_white g w)).trans ((congrArg (A.map I.blackDoubleExchanged)
        (hs.choose_spec.2.2.1 g.exchanged (BiInterval.blackMirror g.exchanged) (fun _ => rfl)
          w v (τ.swap_iso_eq_leftFactor_iff.2 hw))).trans ?_)
    refine Eq.trans ?_
      (hr.choose_spec.2.2.2 g (BiInterval.whiteMirror g) (fun _ => rfl) w v hw).symm
    refine (A.map_comp _ _ v).symm.trans (A.map_congr (fun t => ?_) v)
    show I.exchanged.sign * -(-(g.toFun ⟨-(t : ℝ), _⟩ : ℝ)) =
      I.sign * -(g.toFun ⟨-(t : ℝ), _⟩ : ℝ)
    rw [BiInterval.sign_exchanged, neg_mul_neg]

/-- **An isomorphism of the coevaluation with the mirror of the evaluation is the identity on the
doubles.** -/
theorem IsCoevaluation.fold_iso_exchanged (hA : A.IsConformal) (hr : IsEvaluation τ r)
    (hs : IsCoevaluation τ.swap s) (γ : DefectIso s r.exchanged) (I : BiInterval)
    (y : (s.alg I).Elements) :
    A.map I.whiteDoubleExchanged (hr.fold I.exchanged (γ.hom I y)) = hs.fold I y := by
  let Φ : NormalStarAlgHom (s.alg I).alg (A.alg I.mirrorBlack.oriented).alg :=
    (A.normalMapHom I.whiteDoubleExchanged (Interval.Emb.isPreserving_incl _ _)).comp
      ((hr.fold I.exchanged).comp (γ.hom I))
  refine congrArg (fun k => k y) (hs.ext_of_black hA Φ (hs.fold I) fun K g z => ?_)
  refine LinearMap.congr_fun (τ.hom_ext
    ((IsOrientedHom.of_hom Φ).comp (s.black_oriented g) (r := g.IsPreserving)
      (Iff.of_eq (true_iff _)).symm)
    ((IsOrientedHom.of_hom (hs.fold I)).comp (s.black_oriented g) (r := g.IsPreserving)
      (Iff.of_eq (true_iff _)).symm) (fun w v hw => ?_) fun w v hw => ?_) z
  · refine (congrArg (fun q => A.map I.whiteDoubleExchanged (hr.fold I.exchanged q))
      (γ.natural_black g w)).trans ((congrArg (A.map I.whiteDoubleExchanged)
        (hr.choose_spec.2.2.1 g.exchanged (BiInterval.whiteInPlace g.exchanged) (fun _ => rfl)
          w v hw)).trans ?_)
    refine Eq.trans ?_
      (hs.choose_spec.2.2.2 g (BiInterval.blackInPlace g) (fun _ => rfl) w v
        (τ.swap_iso_eq_rightFactor_iff.2 hw)).symm
    refine (A.map_comp _ _ v).symm.trans (A.map_congr (fun t => ?_) v)
    show I.exchanged.sign * -(g.toFun t : ℝ) = I.sign * (g.toFun t : ℝ)
    rw [BiInterval.sign_exchanged, neg_mul_neg]
  · refine (congrArg (fun q => A.map I.whiteDoubleExchanged (hr.fold I.exchanged q))
      (γ.natural_black g w)).trans ((congrArg (A.map I.whiteDoubleExchanged)
        (hr.choose_spec.2.2.2 g.exchanged (BiInterval.whiteMirror g.exchanged) (fun _ => rfl)
          w v hw)).trans ?_)
    refine Eq.trans ?_
      (hs.choose_spec.2.2.1 g (BiInterval.blackMirror g) (fun _ => rfl) w v
        (τ.swap_iso_eq_leftFactor_iff.2 hw)).symm
    refine (A.map_comp _ _ v).symm.trans (A.map_congr (fun t => ?_) v)
    show I.exchanged.sign * -(-(g.toFun ⟨-(t : ℝ), _⟩ : ℝ)) =
      I.sign * -(g.toFun ⟨-(t : ℝ), _⟩ : ℝ)
    rw [BiInterval.sign_exchanged, neg_mul_neg]

end ConformalNet.Net
