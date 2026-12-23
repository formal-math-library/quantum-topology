/-
The boundary torus of a zero-framed tube and the classes of its slopes.
-/
import Canon.Bridge.Proofs.Knot.ExteriorMarking
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Skein.MeridianOperator.TubeCollar
import Canon.Other.Proofs.Lemmas.Knot.TorusClass

/-!
# The boundary torus of a tube

* `Knot.Tube.exists_isPeripheralPair_collar`: a peripheral pair on the collar of a zero-framed
  tube.
* `Knot.Tube.mapOfEq_torusBaseClass_eq`: the classes of the slopes of a map of the torus.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot.Tube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The boundary torus of a zero-framed tube, at height `0` of its collar: some peripheral pair of
the knot has for its meridian the class of the meridian circle or its inverse, and for its
longitude the class of the longitude circle. -/
theorem exists_isPeripheralPair_collar (T : Tube K) (hT : T.IsZeroFramed) :
    ∃ (F : C(Canon.Torus, K.complement)) (x : K.complement) (hx : F 1 = x)
      (μ ℓ : FundamentalGroup K.complement x),
      (∀ w, F w = Skein.tubeCollar T ((w.2, w.1), 0)) ∧ IsPeripheralPair K μ ℓ ∧
        (FundamentalGroup.mapOfEq F hx (Canon.torusBaseClass 1 0) = μ ∨
          FundamentalGroup.mapOfEq F hx (Canon.torusBaseClass 1 0) = μ⁻¹) ∧
        FundamentalGroup.mapOfEq F hx (Canon.torusBaseClass 0 1) = ℓ := by
  have key : ∀ T : Tube K, ∃ F : C(Canon.Torus, K.complement),
      (∀ w : Canon.Torus, ((F w : K.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T 0 (Complex.arg (w.1 : ℂ), (w.2 : ℂ))) ∧
      F 1 = T.basePoint 0 ∧ ∀ w, F w = Skein.tubeCollar T ((w.2, w.1), 0) := fun T => by
    have hcont : Continuous fun w : Canon.Torus => Skein.tubeCollar T ((w.2, w.1), (0 : ℝ)) :=
      (Skein.isLocalDiffeomorph_tubeCollar T).contMDiff.continuous.comp (by fun_prop)
    refine ⟨⟨_, hcont⟩, fun w => ?_, ?_, fun w => rfl⟩
    · show ((Skein.tubeCollar T _ : K.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
      rw [Skein.coe_tubeCollar]
      simp
    · refine Subtype.ext ?_
      show ((Skein.tubeCollar T _ : K.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
      rw [Skein.coe_tubeCollar]
      simp [basePoint]
  obtain ⟨F, hF, hF1, hFe⟩ := key T
  rcases T.preserves_or_preserves_neg 0 (Manifold.sphereOrientation 3)
    Manifold3.stdOrientationRealComplex with h | h
  · have ho : T.PreservesOrientation (Manifold.sphereOrientation 3) := fun i => by
      rw [Fin.fin_one_eq_zero i]
      exact h
    exact ⟨F, _, hF1, T.meridianClass 0, T.parallelClass 0, hFe,
      ⟨T, hT, ho, Path.refl _, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _,
        FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩,
      .inl (T.mapOfEq_torusBaseClass_torusLoop F hF hF1 1 0),
      T.mapOfEq_torusBaseClass_torusLoop F hF hF1 0 1⟩
  · have ho : T.conj.PreservesOrientation (Manifold.sphereOrientation 3) := fun i => by
      rw [Fin.fin_one_eq_zero i]
      exact T.preserves_comp_discConj 0 h
    obtain ⟨G, hG, hG1, -⟩ := key T.conj
    have hflip : F = G.comp (Canon.torusMatrixMap 1 0 0 (-1)) := by
      refine ContinuousMap.ext fun w => Subtype.ext ?_
      rw [ContinuousMap.comp_apply, hG, hF]
      simp [Canon.torusMatrixMap, Canon.torusCharacter, ← Circle.coe_inv_eq_conj]
    have hx : F 1 = T.conj.basePoint 0 := by
      rw [hflip, ContinuousMap.comp_apply, Canon.torusMatrixMap_one, hG1]
    have hmap : ∀ p q : ℤ, FundamentalGroup.mapOfEq F hx (Canon.torusBaseClass p q) =
        FundamentalGroup.mapOfEq G hG1
          (Canon.torusBaseClass (0 * q + -1 * p) (1 * q + 0 * p)) := fun p q => by
      rw [Canon.mapOfEq_congr hflip _ (by rw [← hflip]; exact hx),
        ← Canon.mapOfEq_comp G (Canon.torusMatrixMap 1 0 0 (-1))
          (Canon.torusMatrixMap_one ..) hG1, Canon.mapOfEq_torusMatrixMap]
    refine ⟨F, _, hx, T.conj.meridianClass 0, T.conj.parallelClass 0, hFe,
      ⟨T.conj, (isZeroFramed_conj_iff T).2 hT, ho, Path.refl _,
        FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _,
        FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩, .inr ?_,
      (hmap 0 1).trans (T.conj.mapOfEq_torusBaseClass_torusLoop G hG hG1 0 1)⟩
    rw [hmap]
    show FundamentalGroup.mapOfEq G hG1 (Canon.torusBaseClass (0 * 0 + -1 * 1) (1 * 0 + 0 * 1)) = _
    rw [show Canon.torusBaseClass (0 * 0 + -1 * 1) (1 * 0 + 0 * 1) =
        (Canon.torusBaseClass 1 0)⁻¹ by rw [← zpow_neg_one, Canon.torusBaseClass_zpow]; norm_num,
      map_inv, T.conj.mapOfEq_torusBaseClass_torusLoop G hG hG1 1 0]
    rfl

/-- The classes of the slopes `(1, 0)` and `(0, 1)` of a map of the torus commute, and their
products are those of the slopes `(1, 1)` and `(1, -1)`. -/
theorem mapOfEq_torusBaseClass_eq (F : C(Canon.Torus, K.complement)) {x : K.complement}
    (hx : F 1 = x) :
    Commute (FundamentalGroup.mapOfEq F hx (Canon.torusBaseClass 1 0))
        (FundamentalGroup.mapOfEq F hx (Canon.torusBaseClass 0 1)) ∧
      FundamentalGroup.mapOfEq F hx (Canon.torusBaseClass 1 0) *
          FundamentalGroup.mapOfEq F hx (Canon.torusBaseClass 0 1) =
        FundamentalGroup.mapOfEq F hx (Canon.torusBaseClass 1 1) ∧
      FundamentalGroup.mapOfEq F hx (Canon.torusBaseClass 1 0) *
          (FundamentalGroup.mapOfEq F hx (Canon.torusBaseClass 0 1))⁻¹ =
        FundamentalGroup.mapOfEq F hx (Canon.torusBaseClass 1 (-1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy, ← map_mul, ← map_mul, Canon.torusBaseClass_mul,
      Canon.torusBaseClass_mul]
    norm_num
  · rw [← map_mul, Canon.torusBaseClass_mul]
    norm_num
  · rw [← map_inv, ← map_mul, ← zpow_neg_one, Canon.torusBaseClass_zpow,
      Canon.torusBaseClass_mul]
    norm_num

end Knot.Tube
