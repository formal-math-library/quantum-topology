/-
The threefold fusion of a triangle identity.
-/
import Canon.Lemmas.ConformalNet.Dual.BoundaryFusion
import Canon.Lemmas.ConformalNet.Dual.ConstantVacuum
import Canon.Lemmas.ConformalNet.Dual.DefectIso
import Canon.Lemmas.ConformalNet.Dual.FoldedDefect
import Canon.Lemmas.ConformalNet.Dual.OuterFusion
import Canon.Lemmas.ConformalNet.Dual.ScalarHorizontal
import Canon.Lemmas.ConformalNet.Dual.TriangleParts
import Canon.Lemmas.VonNeumann.ConnesFusion.Amplified
import Canon.Lemmas.VonNeumann.StandardForm.Existence
import Canon.Lemmas.VonNeumann.StandardForm.SeparableSpace

/-!
# The threefold fusion of a triangle identity

The evaluation fused with the coevaluation, fused again with the evaluation, is the tensor product
of the evaluation with the constant defect of the inner fusion: Connes fusion commutes with
amplification. The same tensor product is the fusion in the other bracketing, and the identity is
the associator.

## Main results

* `ConformalNet.Net.exists_tensorGluing`: a gluing along one factor of a tensor product.
* `ConformalNet.Net.exists_triangleFusion`: the two fusions and their associator.
-/

open VonNeumannAlgebra TopologicalSpace

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard)

/-- The space of a vacuum sector is separable when the algebra of the upper half is isomorphic to
one on a separable space. -/
theorem Sector.IsVacuum.separableSpace_of_bijective {A B : Net} {D : BicolouredNet A B}
    {H : Sector D D} (hH : H.IsVacuum) {M : VonNeumannAlgCat.{0}} [SeparableSpace M.space]
    (ρ : NormalStarAlgHom (D.alg standard).alg M.alg) (hρ : Function.Bijective ρ.toStarAlgHom) :
    SeparableSpace H.space := by
  obtain ⟨S, U, -, -⟩ := hH
  obtain ⟨σ, hσ, hσ'⟩ := ρ.exists_inverse hρ
  have : SeparableSpace S.space := (S.pullback σ (Function.bijective_iff_has_inverse.2
    ⟨ρ, fun w => congrArg (fun f => f w) hσ', fun z => congrArg (fun f => f z) hσ⟩)).separableSpace
  have U' : S.space ≃ₗᵢ[ℂ] H.space := U
  exact U'.surjective.denseRange.separableSpace U'.continuous

namespace Net

variable {A T : Net} {τ : TensorProduct A A.reverse T} {τ' : TensorProduct A.reverse A T}
  {r : BicolouredNet T trivial} {s : BicolouredNet trivial T}

/-- The gluing of two vacuum sectors over the doubled net is on a separable space. -/
theorem separableSpace_gluing (hA : A.IsConformal) (hr : IsEvaluation τ r)
    (hs : IsCoevaluation τ' s) {H : Sector r r} (hH : H.IsVacuum) {K : Sector s s}
    (hK : K.IsVacuum) (G₀ : Sector.Gluing K H) : SeparableSpace G₀.space := by
  obtain ⟨e, he, -, -, -⟩ := hr
  obtain ⟨d, hd, -, -, -⟩ := hs
  have : SeparableSpace ((BicolouredNet.identity A).alg standard.mirrorWhite).space := hA.separable
      _
  have : SeparableSpace ((BicolouredNet.identity A).alg standard.mirrorBlack).space := hA.separable
      _
  obtain ⟨σ, hσ, hσ'⟩ := (τ.iso gluingInterval).exists_inverse (τ.bijective _)
  have : SeparableSpace (A.alg gluingInterval).space := hA.separable _
  have : SeparableSpace (A.reverse.alg gluingInterval).space := hA.separable _
  have : SeparableSpace (HilbertTensor (A.alg gluingInterval).space
    (A.reverse.alg gluingInterval).space) := HilbertTensor.separableSpace
  have : SeparableSpace G₀.std.space := (G₀.std.pullback σ (Function.bijective_iff_has_inverse.2
    ⟨τ.iso _, fun w => congrArg (fun f => f w) hσ', fun z => congrArg (fun f => f z) hσ⟩)
      ).separableSpace
  have : SeparableSpace H.secondBimodule.space := hH.separableSpace_of_bijective (e standard) (he _)
  have : SeparableSpace K.firstBimodule.space := hK.separableSpace_of_bijective (d standard) (hd _)
  exact G₀.product.separableSpace

/-- A gluing along the second factor of a tensor product of sectors is the first factor tensored
with the gluing of the second. -/
theorem exists_tensorGluing {F₁ : BicolouredNet T T}
    {tp : BicolouredNet.TensorProduct (TensorUnit.unitRight T) (TensorUnit.unitLeft T) r s F₁}
    {H : Sector r r} {K : Sector s s} {L : Sector F₁ F₁}
    {U : L.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space} (hU : Sector.IsTensor tp tp H K L U)
    (G₀ : Sector.Gluing K H) :
    ∃ (G₁ : Sector.Gluing L H) (e : G₁.space ≃ₗᵢ[ℂ] HilbertTensor H.space G₀.space),
      (∀ z x, tp.iso standard.leftPart z = leftFactor _ x → ∀ w,
        e (G₁.product.toBimodule.left z w) =
          leftAmp (H.upper _ BiInterval.isUpper_leftPart x) (e w)) ∧
      (∀ z y, tp.iso standard.leftPart z = rightFactor _ y → ∀ w,
        e (G₁.product.toBimodule.left z w) = rightAmp (G₀.product.toBimodule.left y) (e w)) ∧
      ∀ x (T₀ : G₀.space →L[ℂ] G₀.space),
        G₀.ActsOnSecond (H.upper _ BiInterval.isUpper_rightPart x) T₀ →
          ∀ w : G₁.space →L[ℂ] G₁.space, (∀ v, e (w v) = rightAmp T₀ (e v)) →
            G₁.ActsOnSecond (H.upper _ BiInterval.isUpper_rightPart x) w := by
  refine (StandardForm.nonempty_relativeTensorProduct G₀.std L.firstBimodule
    H.secondBimodule).elim fun R => ?_
  refine (R.exists_amplifiedEquiv G₀.product U fun y v =>
    (hU.2.1 _ isBlack_gluingBlack (T.map toGluingBlack y) v).2 _ rfl).elim fun e he => ?_
  obtain ⟨he₁, he₂, he₃⟩ := he
  refine ⟨⟨G₀.std, R⟩, e, fun z x hz => he₁ z _ fun v =>
      (hU.2.2.1 _ BiInterval.isUpper_leftPart z v).1 x hz,
    fun z y hz => he₂ z y fun v => (hU.2.2.1 _ BiInterval.isUpper_leftPart z v).2 y hz,
    fun x T₀ hT₀ w hw ξ η => ?_⟩
  have hcomm : ∀ n, H.upper _ BiInterval.isUpper_rightPart x ∘L H.secondBimodule.left n =
      H.secondBimodule.left n ∘L H.upper _ BiInterval.isUpper_rightPart x := fun n =>
    (H.white_upper_comm isWhite_gluingWhite BiInterval.isUpper_rightPart
      (by norm_num [BiInterval.standard, BiInterval.rightPart, gluingWhite]) _ x).symm
  have h : w = R.mapSecond R (H.upper _ BiInterval.isUpper_rightPart x) hcomm :=
    ContinuousLinearMap.ext fun v => e.injective <| (hw v).trans
      (he₃ _ T₀ _ (fun ξ η => R.mapSecond_tmul R _ hcomm ξ η) hT₀ v).symm
  exact (congrArg (fun t => t (R.tmul ξ η)) h).trans (R.mapSecond_tmul R _ hcomm ξ η)

/-- On such a gluing the two fusion maps are realised by an injective normal representation. -/
theorem exists_tensorRealised {F₁ : BicolouredNet T T} {Q : BicolouredNet T trivial}
    {G : BicolouredNet trivial trivial}
    (tp : BicolouredNet.TensorProduct (TensorUnit.unitRight T) (TensorUnit.unitLeft T) r s F₁)
    (tpQ : BicolouredNet.TensorProduct (TensorUnit.unitRight T) (TensorUnit.unitLeft trivial) r G Q)
    {H : Sector r r} (hH : H.IsVacuum) {K : Sector s s} {L : Sector F₁ F₁}
    {G₀ : Sector.Gluing K H} {M : VonNeumannAlgebra G₀.space}
    (ν : NormalStarAlgHom (G.alg standard).alg M) (hν : Function.Injective ν)
    (lG : NormalStarAlgHom (s.alg standard.leftPart).alg (G.alg standard).alg)
    (rG : NormalStarAlgHom (r.alg standard.rightPart).alg (G.alg standard).alg)
    (hfirst : ∀ y, G₀.ActsOnFirst (K.upper _ BiInterval.isUpper_leftPart y) (ν (lG y)).1)
    (hsecond : ∀ x, G₀.ActsOnSecond (H.upper _ BiInterval.isUpper_rightPart x) (ν (rG x)).1)
    (G₁ : Sector.Gluing L H) (e : G₁.space ≃ₗᵢ[ℂ] HilbertTensor H.space G₀.space)
    (he₁ : ∀ z x, tp.iso standard.leftPart z = leftFactor _ x → ∀ w,
      e (G₁.product.toBimodule.left z w) =
        leftAmp (H.upper _ BiInterval.isUpper_leftPart x) (e w))
    (he₂ : ∀ z y, tp.iso standard.leftPart z = rightFactor _ y → ∀ w,
      e (G₁.product.toBimodule.left z w) = rightAmp (G₀.product.toBimodule.left y) (e w))
    (he₃ : ∀ x (T₀ : G₀.space →L[ℂ] G₀.space),
      G₀.ActsOnSecond (H.upper _ BiInterval.isUpper_rightPart x) T₀ →
        ∀ w : G₁.space →L[ℂ] G₁.space, (∀ v, e (w v) = rightAmp T₀ (e v)) →
          G₁.ActsOnSecond (H.upper _ BiInterval.isUpper_rightPart x) w)
    (bl : NormalStarAlgHom (F₁.alg standard.leftPart).alg (Q.alg standard).alg)
    (br : NormalStarAlgHom (r.alg standard.rightPart).alg (Q.alg standard).alg)
    (hbl₁ : ∀ z x, tp.iso standard.leftPart z = leftFactor _ x → tpQ.iso standard (bl z) =
      leftFactor _ (r.map (standard.leftPartIncl BiInterval.third_le_standard_hi) x))
    (hbl₂ : ∀ z y, tp.iso standard.leftPart z = rightFactor _ y →
      tpQ.iso standard (bl z) = rightFactor _ (lG y))
    (hbr : ∀ x, tpQ.iso standard (br x) = rightFactor _ (rG x)) :
    ∃ π : (Q.alg standard).Elements →⋆ₐ[ℂ] (G₁.space →L[ℂ] G₁.space),
      Function.Injective π ∧ IsNormalMap (fun z => π z) ∧
        (∀ z, G₁.ActsOnFirst (L.upper _ BiInterval.isUpper_leftPart z) (π (bl z))) ∧
          ∀ x, G₁.ActsOnSecond (H.upper _ BiInterval.isUpper_rightPart x) (π (br x)) := by
  let ρ := H.upper _ BiInterval.isUpper_standard
  have hρn : IsNormalMap fun x => ρ x := H.upper_normal _ _
  refine ((IsNormalMap.toRange ρ hρn).exists_tensor ν).elim fun Ψ₀ hΨ₀ => ?_
  have hΨi : Function.Injective Ψ₀ := NormalStarAlgHom.injective_of_factors _ _
    (fun x y h => hH.left_injective (congrArg Subtype.val h)) hν Ψ₀ hΨ₀.1 hΨ₀.2
  let P := spatialTensor (IsNormalMap.range ρ hρn) M
  let Ψ := Ψ₀.comp (tpQ.iso standard)
  let π : (Q.alg standard).Elements →⋆ₐ[ℂ] (G₁.space →L[ℂ] G₁.space) :=
    (conjRep P e.symm).comp Ψ.toStarAlgHom
  have hπ : ∀ z w, e (π z w) = (Ψ₀ (tpQ.iso standard z)).1 (e w) := fun z w =>
    e.apply_symm_apply _
  have hπi : Function.Injective π := fun a b h => (tpQ.bijective _).1 <| hΨi <| Subtype.ext <|
    ContinuousLinearMap.ext fun w => by
      rw [← e.apply_symm_apply w, ← hπ, ← hπ, h]
  have hπn : IsNormalMap fun z => π z := (isNormalMap_conjRep P e.symm).comp Ψ
  have hl : ∀ z x, tp.iso standard.leftPart z = leftFactor _ x →
      π (bl z) = G₁.product.toBimodule.left z := fun z x hz => by
    refine ContinuousLinearMap.ext fun w => e.injective
      ((hπ _ w).trans (Eq.trans ?_ (he₁ z x hz w).symm))
    rw [hbl₁ z x hz, hΨ₀.1]
    exact congrArg (fun a => leftAmp a (e w))
      (H.upper_incl BiInterval.isUpper_leftPart BiInterval.isUpper_standard _ _ x)
  have hr' : ∀ z y, tp.iso standard.leftPart z = rightFactor _ y →
      π (bl z) = G₁.product.toBimodule.left z := fun z y hz => by
    refine ContinuousLinearMap.ext fun w => e.injective
      ((hπ _ w).trans (Eq.trans ?_ (he₂ z y hz w).symm))
    rw [hbl₂ z y hz, hΨ₀.2]
    refine congrArg (fun a => rightAmp a (e w)) (G₀.product.ext_tmul fun ξ η => ?_)
    exact (hfirst y ξ (G₀.std.boundedVectorsComp (K.firstBimodule.left y)
      (ConnesFusion.left_comp_right K.firstBimodule y) ξ) η rfl).trans
        (G₀.product.left_tmul_comp y ξ η).symm
  have hπl : ∀ z, π (bl z) = G₁.product.toBimodule.left z := fun z =>
    rep_ext_of_tensor (tp.iso standard.leftPart) (tp.bijective _) (π := π.comp bl.toStarAlgHom)
      (hπn.comp bl) G₁.product.toBimodule.left_normal hl hr' z
  refine ⟨π, hπi, hπn, fun z ξ ξ' η hξ => ?_, fun x => ?_⟩
  · exact (congrArg (fun t => t (G₁.product.tmul ξ η)) (hπl z)).trans
      (G₁.product.left_tmul z ξ ξ' η hξ)
  · exact he₃ x _ (hsecond x) _ fun v => (hπ _ v).trans
      (congrArg (fun a => a (e v))
        (congrArg Subtype.val ((congrArg Ψ₀ (hbr x)).trans (hΨ₀.2 _))))

/-- **The threefold fusion.** With `Q` the tensor product of the evaluation and the constant
defect, `c` is the fusion of these two and `b` that of the outer fusion with the evaluation; the
identity of `Q` is an associator. -/
theorem exists_triangleFusion (hA : A.IsConformal) (hr : IsEvaluation τ r)
    (hs : IsCoevaluation τ' s)
    {H : Sector r r} (hH : H.IsVacuum) {K : Sector s s} (hK : K.IsVacuum) (G₀ : Sector.Gluing K H)
    {M : VonNeumannAlgebra G₀.space} {G : BicolouredNet trivial trivial}
    {θ : ∀ I, M.toStarSubalgebra →ₗ[ℂ] (G.alg I).Elements}
    {θ' : ∀ I, (G.alg I).Elements →ₗ[ℂ] M.toStarSubalgebra} (φG : BicolouredNet.Fusion s r G)
    (hθ : ∀ I, IsOrientedHom (M := ⟨G₀.space, M⟩) (I.positive = true) (θ I))
    (hθ' : ∀ I, IsOrientedHom (N := ⟨G₀.space, M⟩) (I.positive = true) (θ' I))
    (h₁ : ∀ I x, θ' I (θ I x) = x) (h₂ : ∀ I x, θ I (θ' I x) = x)
    (hmap : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x, G.map f (θ I x) = θ J x)
    (hfirst : ∀ x, G₀.ActsOnFirst (K.upper _ BiInterval.isUpper_leftPart x)
      (θ' _ (φG.left standard x)).1)
    (hsecond : ∀ y, G₀.ActsOnSecond (H.upper _ BiInterval.isUpper_rightPart y)
      (θ' _ (φG.right standard y)).1)
    {F₁ : BicolouredNet T T}
    (tp : BicolouredNet.TensorProduct (TensorUnit.unitRight T) (TensorUnit.unitLeft T) r s F₁)
    (φF : BicolouredNet.Fusion r s F₁)
    (hl : ∀ x, tp.iso standard (φF.left standard x) =
      leftFactor _ (r.map (standard.leftPartIncl BiInterval.third_le_standard_hi) x))
    (hrt : ∀ y, tp.iso standard (φF.right standard y) =
      rightFactor _ (s.map (standard.rightPartIncl BiInterval.standard_lo_le_third) y)) :
    ∃ (Q : BicolouredNet T trivial)
      (tpQ : BicolouredNet.TensorProduct (TensorUnit.unitRight T) (TensorUnit.unitLeft trivial) r G
          Q)
      (c : BicolouredNet.Fusion r G Q) (b : BicolouredNet.Fusion F₁ r Q),
      (∀ x, tpQ.iso standard (c.left standard x) =
          leftFactor _ (r.map (standard.leftPartIncl BiInterval.third_le_standard_hi) x)) ∧
      (∀ y, tpQ.iso standard (c.right standard y) =
          rightFactor _ (G.map (standard.rightPartIncl BiInterval.standard_lo_le_third) y)) ∧
      (∀ z x, tp.iso standard.leftPart z = leftFactor _ x → tpQ.iso standard (b.left standard z) =
          leftFactor _ (r.map (standard.leftPartIncl BiInterval.third_le_standard_hi) x)) ∧
      (∀ z y, tp.iso standard.leftPart z = rightFactor _ y →
          tpQ.iso standard (b.left standard z) = rightFactor _ (φG.left standard y)) ∧
      (∀ x, tpQ.iso standard (b.right standard x) = rightFactor _ (φG.right standard x)) ∧
      BicolouredNet.IsAssociator φF b φG c (DefectIso.refl Q) := by
  let Mc : VonNeumannAlgCat.{0} := ⟨G₀.space, M⟩
  have hm : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x, θ' J (G.map f x) = θ' I x :=
    fun {I J} f x => by
      refine (congrArg (fun w => θ' J (G.map f w)) (h₂ I x).symm).trans ?_
      exact (congrArg (θ' J) (hmap f _)).trans (h₁ J _)
  refine hs.exists_rightPart_iso.elim fun κ hκ => ?_
  obtain ⟨-, hκn, -, hκ0⟩ := hκ
  -- the fusion with the constant defect
  refine hr.exists_leftPart_iso.elim fun ι' hι' => ?_
  obtain ⟨hι's, hι'n, hι'w, hι'0⟩ := hι'
  let κG : ∀ I, NormalStarAlgHom (G.alg I.rightPart).alg (G.alg I).alg := fun I =>
    ((hθ I).comp (hθ' I.rightPart) (r := True)
      (iff_of_true True.intro Iff.rfl)).toNormalStarAlgHom True.intro
  have : SeparableSpace G₀.space := separableSpace_gluing hA hr hs hH hK G₀
  refine (nonempty_standardForm M).elim fun SM => ?_
  refine (BicolouredNet.exists_constant_vacuum (M := Mc) hθ' h₁ h₂ hmap SM).elim fun KG hKG => ?_
  refine (StandardForm.nonempty_relativeTensorProduct
    (ScalarBimodule.standard : StandardForm (trivial.alg gluingInterval).alg)
    H.firstBimodule KG.secondBimodule).elim fun R₁ => ?_
  refine (BicolouredNet.exists_scalarFusion (D := r) (E := G) ι' hι's hι'n hι'w hι'0 κG
    (fun I y => ⟨θ I.rightPart (θ' I y), by
      show θ I (θ' I.rightPart (θ I.rightPart (θ' I y))) = y
      rw [h₁, h₂]⟩)
    (fun {I J} f f' _ x => by
      show θ J (θ' J.rightPart (G.map f' x)) = G.map f (θ I (θ' I.rightPart x))
      rw [hm, hmap])
    (fun {J I} g g' _ x => by
      refine ((congrArg (κG I) (Net.map_scalar (G.black_oriented g') x)).trans ?_).trans
        (Net.map_scalar (G.black_oriented g) x).symm
      exact (_root_.map_smul (κG I).toStarAlgHom _ _).trans
        (congrArg (Exchange.value x • ·) (_root_.map_one (κG I).toStarAlgHom)))
    (fun x => by
      show θ standard (θ' standard.rightPart x) = _
      refine Eq.trans ?_ (h₂ standard _)
      rw [hm])
    hH hKG ⟨_, R₁⟩).elim fun Q h => ?_
  refine h.elim fun tpQ h => ?_
  refine h.elim fun c hc => ?_
  obtain ⟨hcl, hcr⟩ := hc
  -- the fusion of the outer fusion with the evaluation
  choose σ hσ₁ hσ₂ using fun I => (tpQ.iso I).exists_inverse (tpQ.bijective I)
  have hiσ : ∀ I w, tpQ.iso I (σ I w) = w := fun I w => congrArg (fun g => g w) (hσ₂ I)
  choose Φ hΦl hΦr using fun I => (ι' I).exists_tensor (φG.left I)
  let bl : ∀ I, NormalStarAlgHom (F₁.alg I.leftPart).alg (Q.alg I).alg := fun I =>
    (σ I).comp ((Φ I).comp (tp.iso I.leftPart))
  let br : ∀ I, NormalStarAlgHom (r.alg I.rightPart).alg (Q.alg I).alg := fun I =>
    (σ I).comp ((rightFactorHom (r.alg I).alg (G.alg I).alg).comp (φG.right I))
  have hbl₁ : ∀ I z x, tp.iso I.leftPart z = leftFactor _ x →
      tpQ.iso I (bl I z) = leftFactor _ (ι' I x) := fun I z x hz =>
    (hiσ I _).trans ((congrArg (Φ I) hz).trans (hΦl I x))
  have hbl₂ : ∀ I z y, tp.iso I.leftPart z = rightFactor _ y →
      tpQ.iso I (bl I z) = rightFactor _ (φG.left I y) := fun I z y hz =>
    (hiσ I _).trans ((congrArg (Φ I) hz).trans (hΦr I y))
  have hbr : ∀ I x, tpQ.iso I (br I x) = rightFactor _ (φG.right I x) := fun I x => hiσ I _
  have hassoc : ∀ I : BiInterval, (∀ x, bl I (φF.left I.leftPart x) = c.left I x) ∧
      (∀ x, bl I (φF.right I.leftPart x) = c.right I (φG.left I.rightPart x)) ∧
        ∀ x, br I x = c.right I (φG.right I.rightPart x) := fun I => by
    refine ⟨fun x => (tpQ.bijective I).1 ?_, fun x => (tpQ.bijective I).1 ?_,
      fun x => (tpQ.bijective I).1 ?_⟩
    · exact (hbl₁ I _ _ (φF.tensor_left_leftPart (hr.isDefect hA) hl I x)).trans (hcl I x).symm
    · refine (hbl₂ I _ _ (φF.tensor_right_leftPart hrt κ hκn hκ0 I x)).trans
        (Eq.trans ?_ (hcr I _).symm)
      refine congrArg (rightFactor _) ((h₂ I _).symm.trans (congrArg (θ I) ?_))
      exact φG.left_middle (M := Mc) (θ := fun I x => θ' I x) hm κ hκn hκ0 I x
    · refine (hbr I x).trans (Eq.trans ?_ (hcr I _).symm)
      refine congrArg (rightFactor _) ((h₂ I _).symm.trans (congrArg (θ I) ?_))
      exact φG.right_middle (M := Mc) (θ := fun I x => θ' I x) hm I x
  have hgen : ∀ I, (Q.alg I).alg.IsGeneratedBy
      (Set.range (fun z => (bl I z).1) ∪ Set.range fun x => (br I x).1) := by
    refine fun I => ⟨?_, fun N hN => (c.generate I).2 ?_⟩
    · rintro _ (⟨z, rfl⟩ | ⟨x, rfl⟩)
      · exact (bl I z).2
      · exact (br I x).2
    · rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
      · exact hN (Or.inl ⟨φF.left I.leftPart x, congrArg Subtype.val ((hassoc I).1 x)⟩)
      · refine IsNormalMap.apply_mem_of_generators
          ((φG.generate I.rightPart).2 (subset_generated _)) (c.right I).rep (c.right I).isNormal N
          ?_ y
        rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
        · exact ⟨φG.left I.rightPart x, rfl, hN (Or.inl ⟨φF.right I.leftPart x,
            congrArg Subtype.val ((hassoc I).2.1 x)⟩)⟩
        · exact ⟨φG.right I.rightPart x, rfl,
            hN (Or.inr ⟨x, congrArg Subtype.val ((hassoc I).2.2 x)⟩)⟩
  -- its realisation on a fusion of vacuum sectors
  refine (Sector.exists_tensorProduct tp tp H K).elim fun L h => ?_
  refine h.elim fun U hU => ?_
  have hL : L.IsVacuum := by
    obtain ⟨er, her, -, -, -⟩ := hr
    obtain ⟨es, hes, -, -, -⟩ := hs
    have : SeparableSpace ((BicolouredNet.identity A).alg standard.mirrorWhite).space :=
        hA.separable _
    have : SeparableSpace ((BicolouredNet.identity A).alg standard.mirrorBlack).space :=
        hA.separable _
    exact hU.isVacuum hH hK (er standard) (her _) (es standard) (hes _)
  refine (exists_tensorGluing hU G₀).elim fun G₁ h => ?_
  refine h.elim fun e he => ?_
  obtain ⟨he₁, he₂, he₃⟩ := he
  refine (exists_tensorRealised tp tpQ hH ((hθ' standard).toNormalStarAlgHom rfl)
    (fun x y h => Function.LeftInverse.injective (g := θ standard) (h₂ standard) h)
    (φG.left standard) (φG.right standard) hfirst hsecond G₁ e he₁ he₂ he₃ (bl standard)
    (br standard)
    (fun z x hz => (hbl₁ standard z x hz).trans (congrArg (leftFactor _) (hι'0 x)))
    (hbl₂ standard) (hbr standard)).elim fun π hπ => ?_
  let b : BicolouredNet.Fusion F₁ r Q :=
    { left := bl
      right := br
      left_natural := fun {I J} f f' hf z => LinearMap.congr_fun
        (((IsOrientedHom.of_hom (bl J)).comp (F₁.map_oriented f') (r := f.IsPreserving)
            ⟨fun h => iff_of_true True.intro h, fun h => h.1 True.intro⟩).ext_of_tensor
          ((Q.map_oriented f).comp (IsOrientedHom.of_hom (bl I))
            ⟨fun h => iff_of_true h True.intro, fun h => h.2 True.intro⟩)
          (tp.iso I.leftPart) (tp.bijective _)
          (fun z x hz => (tpQ.bijective J).1 <| by
            refine (hbl₁ J _ _ (tp.map_left f' z x hz)).trans (Eq.trans ?_
              (tpQ.map_left f _ _ (hbl₁ I z x hz)).symm)
            exact congrArg (leftFactor _) (hι'n f f' hf x))
          fun z y hz => (tpQ.bijective J).1 <| by
            refine (hbl₂ J _ _ (tp.map_right f' z y hz)).trans (Eq.trans ?_
              (tpQ.map_right f _ _ (hbl₂ I z y hz)).symm)
            exact congrArg (rightFactor _) (φG.left_natural f f' hf y)) z
      right_natural := fun {I J} f f' hf x => (tpQ.bijective J).1 <| by
        refine (hbr J _).trans (Eq.trans ?_ (tpQ.map_right f _ _ (hbr I x)).symm)
        exact congrArg (rightFactor _) (φG.right_natural f f' hf x)
      left_white := fun {J I} g g' hg x => (tpQ.bijective I).1 <| by
        refine (hbl₁ I _ _ (tp.white_left g' x x rfl)).trans (Eq.trans ?_
          (tpQ.white_left g x x rfl).symm)
        exact congrArg (leftFactor _) (hι'w g g' hg x)
      right_black := fun {J I} g g' _ x => by
        refine ((congrArg (br I) (Net.map_scalar (r.black_oriented g') x)).trans ?_).trans
          (Net.map_scalar (Q.black_oriented g) x).symm
        exact (_root_.map_smul (br I).toStarAlgHom _ _).trans
          (congrArg (Exchange.value x • ·) (_root_.map_one (br I).toStarAlgHom))
      generate := hgen
      realised := ⟨L, H, hL, hH, G₁, π, hπ⟩ }
  refine ⟨Q, tpQ, c, b, fun x => (hcl standard x).trans (congrArg (leftFactor _) (hι'0 x)),
    fun y => (hcr standard y).trans (congrArg (rightFactor _) ?_),
    fun z x hz => (hbl₁ standard z x hz).trans (congrArg (leftFactor _) (hι'0 x)),
    hbl₂ standard, hbr standard, hassoc⟩
  show θ standard (θ' standard.rightPart y) = _
  refine Eq.trans ?_ (h₂ standard _)
  rw [hm]

end Net

end ConformalNet
