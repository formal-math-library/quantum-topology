/-
Fusions of defects with the colours exchanged.
-/
import Canon.ConformalNet.Fusion
import Canon.Lemmas.ConformalNet.Dual.FusionExchangedMaps
import Canon.Lemmas.ConformalNet.Dual.RotatedBimodule
import Canon.Lemmas.ConformalNet.Dual.SectorConjugate
import Canon.Lemmas.ConformalNet.Dual.GluingRotated
import Canon.Lemmas.ConformalNet.Dual.HorizontalTurned
import Canon.Lemmas.ConformalNet.OrientedTensor

/-!
# Exchanged fusions

A fusion of `D` and `E` gives one of `E` and `D` with the colours exchanged: it is realised on
the half turn of the gluing, turned upside down.

## Main definitions

* `ConformalNet.BicolouredNet.Fusion.exchanged`: the exchanged fusion.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace BiInterval

/-- A continued white part of the exchanged standard interval, in that of the standard one. -/
def standardLeftExchanged : Emb standard.exchanged.leftPart standard.leftPart :=
  Emb.incl (show (-1 : ℝ) ≤ -1 from le_rfl) (show (1 / 3 : ℝ) ≤ 1 / 3 from le_rfl)

/-- A continued black part of the exchanged standard interval, in that of the standard one. -/
def standardRightExchanged : Emb standard.exchanged.rightPart standard.rightPart :=
  Emb.incl (show -(1 / 3 : ℝ) ≤ -(1 / 3) from le_rfl) (show - -(1 : ℝ) ≤ 1 by norm_num)

/-- It continues the identity of points. -/
theorem isLeftContinuation_standardLeftExchanged :
    IsLeftContinuation standardExchanged standardLeftExchanged :=
  fun _ => ⟨fun _ => rfl, fun _ hx _ => hx.symm⟩

/-- It continues the identity of points. -/
theorem isRightContinuation_standardRightExchanged :
    IsRightContinuation standardExchanged standardRightExchanged :=
  fun _ => ⟨fun _ => rfl, fun _ hx _ => hx.symm⟩

end BiInterval

open BiInterval

namespace BicolouredNet.Fusion

variable {A B C : Net} {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}
    (φ : Fusion D E F)

/-- The map of the first defect of the exchanged fusion. -/
def exchangedLeft (I : BiInterval) :
    NormalStarAlgHom (E.exchanged.alg I.leftPart).alg (F.exchanged.alg I).alg :=
  φ.right I.exchanged

/-- The map of the second defect of the exchanged fusion. -/
def exchangedRight (I : BiInterval) :
    NormalStarAlgHom (D.exchanged.alg I.rightPart).alg (F.exchanged.alg I).alg :=
  (φ.left I.exchanged).comp
    ((D.map_oriented I.rightPartExchanged).toNormalStarAlgHom I.isPreserving_rightPartExchanged)

/-- The fusion with the colours exchanged. -/
def exchanged : Fusion E.exchanged D.exchanged F.exchanged where
  left := φ.exchangedLeft
  right := φ.exchangedRight
  left_natural f f' hf x := φ.right_natural f.exchanged f'.exchanged hf.exchanged x
  right_natural {I J} f f' hf x := by
    obtain ⟨g, hg, hc⟩ := hf.exists_exchanged
    show φ.left J.exchanged (D.map J.rightPartExchanged (D.map f'.exchanged x)) =
      F.map f.exchanged (φ.left I.exchanged (D.map I.rightPartExchanged x))
    rw [← φ.left_natural f.exchanged g hg]
    refine congrArg (φ.left J.exchanged) ?_
    exact ((D.map_comp _ _ x).symm.trans (congrArg (fun e => D.map e x) hc.symm)).trans
      (D.map_comp _ _ x)
  left_white g g' hg x :=
    φ.right_black g.exchanged g'.exchanged (fun u => congrArg Neg.neg (hg u)) x
  right_black {J I} g g' hg x := by
    show φ.left I.exchanged (D.map I.rightPartExchanged (D.white g'.exchanged x)) = _
    rw [← D.map_white]
    exact φ.left_white g.exchanged (I.rightPartExchanged.compWhite g'.exchanged)
      (fun u => congrArg Neg.neg (hg u)) x
  generate I := by
    have e₁ : Set.range (fun y => (φ.exchangedRight I y).1) =
        Set.range fun x => (φ.left I.exchanged x).1 :=
      (D.bijective_map_rightPartExchanged I).2.range_comp fun x => (φ.left I.exchanged x).1
    show (F.alg I.exchanged).alg.IsGeneratedBy (Set.range (fun x => (φ.right I.exchanged x).1) ∪
      Set.range fun y => (φ.exchangedRight I y).1)
    erw [e₁, Set.union_comm]
    exact φ.generate I.exchanged
  realised := by
    obtain ⟨H, K, hH, hK, G, π, hinj, hn, h₁, h₂⟩ := φ.realised
    obtain ⟨i, hi⟩ := exists_conjugation H.space
    obtain ⟨j, hj⟩ := exists_conjugation K.space
    obtain ⟨m, hm⟩ := exists_conjugation G.space
    obtain ⟨G₁, e₁, ef, es⟩ := G.exists_rotated
    obtain ⟨G₂, e₂, f₂, s₂⟩ := G₁.exists_turned (j := j) hj (k := i) hi
    let W : G₂.space ≃ₗᵢ[ℂ] G.space := (e₂.trans e₁).trans m
    let σ := transposedHom hm π (F.map standardExchanged) (F.map_oriented _)
      not_isPreserving_standardExchanged
    let π' : (F.exchanged.alg standard).Elements →⋆ₐ[ℂ] (G₂.space →L[ℂ] G₂.space) :=
      W.symm.conjStarAlgEquiv.toStarAlgHom.comp σ
    have hπ : ∀ x z,
        e₁ (e₂ (π' x z)) = star (π (F.map standardExchanged x)) (e₁ (e₂ z)) := fun x z => by
      refine m.injective ?_
      show W (W.symm (transpose m (π (F.map standardExchanged x)) (W z))) = _
      refine (W.apply_symm_apply _).trans ?_
      show m (star (π (F.map standardExchanged x)) (m (m (e₁ (e₂ z))))) = _
      rw [hm]
    refine ⟨K.rotated.turned hj, H.rotated.turned hi, hK.rotated.turned hj, hH.rotated.turned hi,
      G₂, π', fun x y h => ?_, ?_, fun x => ?_, fun x => ?_⟩
    · have h' := congrArg (transpose m) (W.symm.conjStarAlgEquiv.injective h)
      exact F.map_injective standardExchanged (hinj ((transpose_transpose hm _).symm.trans
        (h'.trans (transpose_transpose hm _))))
    · have h := (isNormalMap_transposedHom hm π (F.map standardExchanged) (F.map_oriented _)
        not_isPreserving_standardExchanged hn).compress
        (W.toContinuousLinearEquiv : G₂.space →L[ℂ] G.space)
        W.toLinearIsometry.norm_toContinuousLinearMap_le
      rwa [W.adjoint_eq_symm] at h
    · set y := E.map standardRightExchanged x
      have ha : (K.rotated.turned hj).upper _ isUpper_leftPart x =
          transpose j (K.upper _ isUpper_rightPart y) := by
        refine congrArg (transpose j) ((K.upper_incl
          isUpper_leftPart.isLower_reverse.isUpper_exchanged isUpper_rightPart
          (by norm_num [standard, leftPart, rightPart, BiInterval.exchanged, BiInterval.reverse])
          (by norm_num [standard, leftPart, rightPart, BiInterval.exchanged, BiInterval.reverse])
          _).symm.trans (congrArg (K.upper _ isUpper_rightPart) ?_))
        refine (E.map_comp _ standard.leftPart.flip.exchanged x).symm.trans ?_
        exact congrArg (fun f => E.map f x)
          (Emb.ext (funext fun u => Subtype.ext (neg_neg (u : ℝ))))
      have hn' : star (F.map standardExchanged (φ.exchangedLeft standard x)) =
          φ.right standard (star y) :=
        (congrArg star (φ.right_natural standardExchanged standardRightExchanged
          isRightContinuation_standardRightExchanged x).symm).trans
          (map_star (φ.right standard).toStarAlgHom y).symm
      refine f₂ _ _ (K.upper _ isUpper_rightPart (star y))
        ((e₁.symm.toContinuousLinearEquiv : G.space →L[ℂ] G₁.space) ∘L
          π (φ.right standard (star y)) ∘L
            (e₁.toContinuousLinearEquiv : G₁.space →L[ℂ] G.space))
        (fun v => ?_) (fun z => e₁.injective ?_)
        (es _ _ _ (fun z => e₁.apply_symm_apply _) (h₂ (star y)))
      · rw [ha, map_star]
        exact hj _
      · refine (hπ _ z).trans (Eq.trans ?_ (e₁.apply_symm_apply _).symm)
        rw [← hn', map_star]
        rfl
    · set y := D.map standardLeftExchanged (D.map standard.rightPartExchanged x)
      have ha : (H.rotated.turned hi).upper _ isUpper_rightPart x =
          transpose i (H.upper _ isUpper_leftPart y) := by
        refine congrArg (transpose i) ((H.upper_incl
          isUpper_rightPart.isLower_reverse.isUpper_exchanged isUpper_leftPart
          (by norm_num [standard, leftPart, rightPart, BiInterval.exchanged, BiInterval.reverse])
          (by norm_num [standard, leftPart, rightPart, BiInterval.exchanged, BiInterval.reverse])
          _).symm.trans (congrArg (H.upper _ isUpper_leftPart) ?_))
        refine ((D.map_comp _ standard.rightPart.flip.exchanged x).symm.trans ?_).trans
          (D.map_comp _ _ x)
        exact congrArg (fun f => D.map f x)
          (Emb.ext (funext fun u => Subtype.ext (neg_neg (u : ℝ))))
      have hn' : star (F.map standardExchanged (φ.exchangedRight standard x)) =
          φ.left standard (star y) :=
        (congrArg star (φ.left_natural standardExchanged standardLeftExchanged
          isLeftContinuation_standardLeftExchanged _).symm).trans
          (map_star (φ.left standard).toStarAlgHom y).symm
      refine s₂ _ _ (H.upper _ isUpper_leftPart (star y))
        ((e₁.symm.toContinuousLinearEquiv : G.space →L[ℂ] G₁.space) ∘L
          π (φ.left standard (star y)) ∘L
            (e₁.toContinuousLinearEquiv : G₁.space →L[ℂ] G.space))
        (fun v => ?_) (fun z => e₁.injective ?_)
        (ef _ _ _ (fun n => ConnesFusion.left_comp_right H.firstBimodule (star y) n)
          (fun z => e₁.apply_symm_apply _) (h₁ (star y)))
      · rw [ha, map_star]
        exact hi _
      · refine (hπ _ z).trans (Eq.trans ?_ (e₁.apply_symm_apply _).symm)
        rw [← hn', map_star]
        rfl

end BicolouredNet.Fusion

end ConformalNet
