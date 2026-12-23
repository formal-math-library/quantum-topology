/-
Horizontal fusion of sectors over the trivial net.
-/
import Canon.Lemmas.ConformalNet.Dual.ScalarFusion
import Canon.Lemmas.ConformalNet.Dual.SectorTensor
import Canon.Lemmas.ConformalNet.FusedHalves

/-!
# Horizontal fusion over the trivial net

Over scalars Connes fusion is the Hilbert tensor product, so where the fusions of the defects are
tensor products the horizontal fusion of two sectors is their tensor product.

## Main results

* `ConformalNet.BicolouredNet.left_reverse_eq_leftFactor`,
  `ConformalNet.BicolouredNet.right_reverse_eq_rightFactor`: the maps of such a fusion below.
* `ConformalNet.Sector.IsTensor.hasFusedHalves`: tensor products are horizontal fusions.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard)

variable {A B : Net} {D D' : BicolouredNet A Net.trivial} {E E' : BicolouredNet Net.trivial B}
  {F F' : BicolouredNet A B}
  {tp : BicolouredNet.TensorProduct (TensorUnit.unitRight A) (TensorUnit.unitLeft B) D E F}
  {tp' : BicolouredNet.TensorProduct (TensorUnit.unitRight A) (TensorUnit.unitLeft B) D' E' F'}
  {φ : BicolouredNet.Fusion D E F} {φ' : BicolouredNet.Fusion D' E' F'}

/-- The inclusion of the continued white part of the standard interval or of its reverse. -/
abbrev BiInterval.leftPartIncl (I : BiInterval) (h : 1 / 3 ≤ I.hi) : BiInterval.Emb I.leftPart I :=
  BiInterval.Emb.incl le_rfl h

/-- The inclusion of the continued black part of the standard interval or of its reverse. -/
abbrev BiInterval.rightPartIncl (I : BiInterval) (h : I.lo ≤ -(1 / 3)) :
    BiInterval.Emb I.rightPart I :=
  BiInterval.Emb.incl h le_rfl

theorem BiInterval.third_le_standard_hi : 1 / 3 ≤ standard.hi := by norm_num [standard]

theorem BiInterval.standard_lo_le_third : standard.lo ≤ -(1 / 3) := by norm_num [standard]

namespace BicolouredNet

/-- The first map, known on the upper half, on the lower half. -/
theorem left_reverse_eq_leftFactor
    (h : ∀ x, tp.iso standard (φ.left standard x) =
      leftFactor _ (D.map (standard.leftPartIncl BiInterval.third_le_standard_hi) x))
    (x : (D.alg standard.reverse.leftPart).Elements) :
    tp.iso standard.reverse (φ.left standard.reverse x) =
      leftFactor _ (D.map (standard.reverse.leftPartIncl BiInterval.third_le_standard_hi) x) := by
  let g : BiInterval.Emb standard.leftPart standard.reverse.leftPart := standard.leftPart.flip
  let g' : BiInterval.Emb standard.reverse.leftPart standard.leftPart :=
    BiInterval.Emb.incl le_rfl le_rfl
  have hx : D.map g (D.map g' x) = x := by
    rw [← D.map_comp]
    exact (congrArg (fun k => D.map k x) (BiInterval.Emb.ext (funext fun u => rfl) :
      g.comp g' = BiInterval.Emb.id _)).trans (D.map_id _ x)
  rw [← hx, φ.left_natural standard.flip g (fun x' => ⟨fun _ => rfl, fun u hu _ => hu.symm⟩),
    tp.map_left standard.flip _ _ (h _), ← D.map_comp, ← D.map_comp, ← D.map_comp, ← D.map_comp]
  exact congrArg (fun k => leftFactor _ (D.map k x))
    (BiInterval.Emb.ext (funext fun u => rfl))

/-- The second map, known on the upper half, on the lower half. -/
theorem right_reverse_eq_rightFactor
    (h : ∀ y, tp.iso standard (φ.right standard y) =
      rightFactor _ (E.map (standard.rightPartIncl BiInterval.standard_lo_le_third) y))
    (y : (E.alg standard.reverse.rightPart).Elements) :
    tp.iso standard.reverse (φ.right standard.reverse y) =
      rightFactor _ (E.map (standard.reverse.rightPartIncl BiInterval.standard_lo_le_third) y) := by
  let g : BiInterval.Emb standard.rightPart standard.reverse.rightPart := standard.rightPart.flip
  let g' : BiInterval.Emb standard.reverse.rightPart standard.rightPart :=
    BiInterval.Emb.incl le_rfl le_rfl
  have hy : E.map g (E.map g' y) = y := by
    rw [← E.map_comp]
    exact (congrArg (fun k => E.map k y) (BiInterval.Emb.ext (funext fun u => rfl) :
      g.comp g' = BiInterval.Emb.id _)).trans (E.map_id _ y)
  rw [← hy, φ.right_natural standard.flip g (fun x' => ⟨fun _ => rfl, fun u hu _ => hu.symm⟩),
    tp.map_right standard.flip _ _ (h _), ← E.map_comp, ← E.map_comp, ← E.map_comp, ← E.map_comp]
  exact congrArg (fun k => rightFactor _ (E.map k y))
    (BiInterval.Emb.ext (funext fun u => rfl))

end BicolouredNet

namespace Sector

/-- **Over the trivial net the tensor product of two sectors is their horizontal fusion.** -/
theorem IsTensor.hasFusedHalves {H : Sector D D'} {K : Sector E E'} {L : Sector F F'}
    {U : L.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space} (hL : IsTensor tp tp' H K L U)
    (h₁ : ∀ x, tp.iso standard (φ.left standard x) =
      leftFactor _ (D.map (standard.leftPartIncl BiInterval.third_le_standard_hi) x))
    (h₂ : ∀ y, tp.iso standard (φ.right standard y) =
      rightFactor _ (E.map (standard.rightPartIncl BiInterval.standard_lo_le_third) y))
    (h₁' : ∀ x, tp'.iso standard (φ'.left standard x) =
      leftFactor _ (D'.map (standard.leftPartIncl BiInterval.third_le_standard_hi) x))
    (h₂' : ∀ y, tp'.iso standard (φ'.right standard y) =
      rightFactor _ (E'.map (standard.rightPartIncl BiInterval.standard_lo_le_third) y)) :
    HasFusedHalves φ φ' H K L := by
  let S : StandardForm (Net.trivial.alg gluingInterval).alg := ScalarBimodule.standard
  obtain ⟨R⟩ := S.nonempty_relativeTensorProduct H.firstBimodule K.secondBimodule
  let G : Gluing H K := ⟨S, R⟩
  have : Nontrivial (Net.trivial.alg gluingInterval).space := TensorUnit.nontrivial_scalarAlgebra
  obtain ⟨v, hv⟩ := IsScalar.exists_norm_eq_one S
  obtain ⟨e, he, -, -⟩ := IsScalar.exists_fusionEquiv TensorUnit.isScalar_scalarAlgebra R hv
  let W : G.space ≃ₗᵢ[ℂ] L.space := e.trans U.symm
  have hW : ∀ ξ η, U (W (R.tmul ξ η)) = tensorVector (ξ.1 v) η := fun ξ η =>
    (U.apply_symm_apply _).trans (he ξ η)
  have hfirst : ∀ (a : H.space →L[ℂ] H.space) (T : L.space →L[ℂ] L.space),
      (∀ w, U (T w) = leftAmp a (U w)) → G.ActsOnFirst a
        ((W.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L T ∘L
          (W.toContinuousLinearEquiv : G.space →L[ℂ] L.space)) := by
    intro a T hT ξ ξ' η hξ
    show W.symm (T (W (R.tmul ξ η))) = R.tmul ξ' η
    refine W.injective (U.injective ?_)
    rw [W.apply_symm_apply, hT]
    exact (((congrArg (leftAmp a) (hW ξ η)).trans (leftAmp_tensorVector a _ _)).trans
      (congrArg (fun t => tensorVector t η) (DFunLike.congr_fun hξ v).symm)).trans (hW ξ' η).symm
  have hsecond : ∀ (b : K.space →L[ℂ] K.space) (T : L.space →L[ℂ] L.space),
      (∀ w, U (T w) = rightAmp b (U w)) → G.ActsOnSecond b
        ((W.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L T ∘L
          (W.toContinuousLinearEquiv : G.space →L[ℂ] L.space)) := by
    intro b T hT ξ η
    show W.symm (T (W (R.tmul ξ η))) = R.tmul ξ (b η)
    refine W.injective (U.injective ?_)
    rw [W.apply_symm_apply, hT]
    exact ((congrArg (rightAmp b) (hW ξ η)).trans (rightAmp_tensorVector b _ _)).trans
      (hW ξ (b η)).symm
  refine ⟨G, W, fun x => hfirst _ _ fun w => ?_, fun y => hsecond _ _ fun w => ?_,
    fun x => hfirst _ _ fun w => ?_, fun y => hsecond _ _ fun w => ?_⟩
  · exact ((hL.2.2.1 _ _ _ w).1 _ (h₁ x)).trans (congrArg (fun a => leftAmp a (U w))
      (H.upper_incl BiInterval.isUpper_leftPart BiInterval.isUpper_standard le_rfl
        BiInterval.third_le_standard_hi x))
  · exact ((hL.2.2.1 _ _ _ w).2 _ (h₂ y)).trans (congrArg (fun a => rightAmp a (U w))
      (K.upper_incl BiInterval.isUpper_rightPart BiInterval.isUpper_standard
        BiInterval.standard_lo_le_third le_rfl y))
  · exact ((hL.2.2.2 _ _ _ w).1 _ (BicolouredNet.left_reverse_eq_leftFactor h₁' x)).trans
      (congrArg (fun a => leftAmp a (U w))
        (H.lower_incl BiInterval.isLower_leftPart BiInterval.isLower_standard_reverse le_rfl
          BiInterval.third_le_standard_hi x))
  · exact ((hL.2.2.2 _ _ _ w).2 _ (BicolouredNet.right_reverse_eq_rightFactor h₂' y)).trans
      (congrArg (fun a => rightAmp a (U w))
        (K.lower_incl BiInterval.isLower_rightPart BiInterval.isLower_standard_reverse
          BiInterval.standard_lo_le_third le_rfl y))

end Sector

end ConformalNet
