/-
Positive presentations of a vacuum sector as a fusion of two vacuum sectors.
-/
import Canon.FieldTheoryResults.ConformalNets.Fused
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionOperators
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalFusion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalHalves
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.ConeMap
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.FusionStandard
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.MiddleCone
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.TotalCone
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.VonNeumann.StandardForm.Existence
import Canon.Lemmas.VonNeumann.StandardForm.SeparableSpace

/-!
# The positive `1 ⊠ 1` isomorphism

A gap unit puts the cone of the vacuum sector of the identity defect on the middle standard
space. A presentation of a vacuum sector as the fusion of two vacuum sectors is positive when it
sends `ξ ⊠ k` into the cone for `ξ` completely positive from this cone to that of the first
sector and `k` in the cone of the second. For a real gap unit exactly one presentation is
positive, and it is the `1 ⊠ 1` isomorphism. It carries the modular conjugations of the two
vacuum sectors to that of the third.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsPositiveVector`: completely positive bounded vectors.
* `FieldTheoryResults.ConformalNets.IsPositivePresentation`: positive presentations.
* `FieldTheoryResults.ConformalNets.FusesConjugations`: presentations that respect modular conjugations.

## Main results

* `FieldTheoryResults.ConformalNets.exists_positivePresentation`: one exists.
* `FieldTheoryResults.ConformalNets.IsPositivePresentation.unique`: it is unique.
-/

open Set VonNeumannAlgebra ConformalNet TomitaTakesaki TopologicalSpace
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard isUpper_standard isUpper_leftPart isUpper_rightPart
  isLower_standard_reverse isLower_leftPart isLower_rightPart IsLeftContinuation
  IsRightContinuation)

variable {A B C : Net} {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}
  {φ : BicolouredNet.Fusion D E F} {S : StandardForm (B.alg gluingInterval).alg}
  {H : Sector D D} {K : Sector E E} {V : Sector F F}
  {SD : StandardForm (D.alg standard).alg} {SE : StandardForm (E.alg standard).alg}
  {SF : StandardForm (F.alg standard).alg}
  {S₀ : StandardForm ((BicolouredNet.identity B).alg standard).alg}

/-- `ξ` is completely positive from the cone that `U` puts on the middle space to that of the
first sector. -/
def IsPositiveVector (U : S.space ≃ₗᵢ[ℂ] S₀.space) (uH : SD.space ≃ₗᵢ[ℂ] H.space)
    (ξ : S.boundedVectors H.firstBimodule) : Prop :=
  IsConeMap S₀ SD ((uH.symm.toContinuousLinearEquiv : H.space →L[ℂ] SD.space) ∘L ξ.1 ∘L
    (U.symm.toContinuousLinearEquiv : S₀.space →L[ℂ] S.space))

/-- `c` sends the products of positive vectors and vectors of the cone into the cone. -/
def IsPositivePresentation (U : S.space ≃ₗᵢ[ℂ] S₀.space) (uH : SD.space ≃ₗᵢ[ℂ] H.space)
    (uK : SE.space ≃ₗᵢ[ℂ] K.space) (uV : SF.space ≃ₗᵢ[ℂ] V.space)
    (c : HorizontalFusion S φ φ H K V) : Prop :=
  ∀ (ξ : S.boundedVectors H.firstBimodule) (k : K.space), IsPositiveVector U uH ξ →
    uK.symm k ∈ SE.cone → uV.symm (c.iso (c.product.tmul ξ k)) ∈ SF.cone

/-- The modular conjugations of the two vacuum sectors fuse to that of the third, over the
conjugation that `U` puts on the middle space. -/
def FusesConjugations (U : S.space ≃ₗᵢ[ℂ] S₀.space) (uH : SD.space ≃ₗᵢ[ℂ] H.space)
    (uK : SE.space ≃ₗᵢ[ℂ] K.space) (uV : SF.space ≃ₗᵢ[ℂ] V.space)
    (c : HorizontalFusion S φ φ H K V) : Prop :=
  ∀ (ξ : S.boundedVectors H.firstBimodule) (η : K.space),
    ∃ ξ' : S.boundedVectors H.firstBimodule,
      (∀ v, ξ'.1 (U.symm (S₀.J (U v))) = uH (SD.J (uH.symm (ξ.1 v)))) ∧
        c.iso (c.product.tmul ξ' (uK (SE.J (uK.symm η)))) =
          uV (SF.J (uV.symm (c.iso (c.product.tmul ξ η))))

/-- The elementary tensors of positive vectors and vectors of the cone. -/
def positiveTensors (U : S.space ≃ₗᵢ[ℂ] S₀.space) (uH : SD.space ≃ₗᵢ[ℂ] H.space)
    (uK : SE.space ≃ₗᵢ[ℂ] K.space)
    (R : RelativeTensorProduct S H.firstBimodule K.secondBimodule) : Set R.toBimodule.space :=
  {z | ∃ (ξ : S.boundedVectors H.firstBimodule) (k : K.space),
    IsPositiveVector U uH ξ ∧ uK.symm k ∈ SE.cone ∧ R.tmul ξ k = z}

set_option maxHeartbeats 400000 in
-- the Connes fusion makes the unification of instances slow
/-- **A positive presentation exists**, it is the `1 ⊠ 1` isomorphism and respects the modular
conjugations; it is positive on a total set, and the product with a positive vector is completely
positive. -/
theorem exists_positivePresentation (φ : BicolouredNet.Fusion D E F) (hA : A.IsConformal)
    (hB : B.IsConformal) (hC : C.IsConformal) (hfin : B.IsFinite) (hD : D.IsDefect)
    (hE : E.IsDefect)
    (hid : (BicolouredNet.identity B).IsDefect)
    [SeparableSpace ((BicolouredNet.identity B).alg standard).space]
    [SeparableSpace (D.alg standard).space] [SeparableSpace (E.alg standard).space]
    {uH : SD.space ≃ₗᵢ[ℂ] H.space} (huH : IsBimoduleUnitary SD.toBimodule H.toBimodule uH)
    {uK : SE.space ≃ₗᵢ[ℂ] K.space} (huK : IsBimoduleUnitary SE.toBimodule K.toBimodule uK)
    {uV : SF.space ≃ₗᵢ[ℂ] V.space} (huV : IsBimoduleUnitary SF.toBimodule V.toBimodule uV)
    {I₀ : Sector (BicolouredNet.identity B) (BicolouredNet.identity B)}
    (uI : S₀.space ≃ₗᵢ[ℂ] I₀.space) (huI : IsBimoduleUnitary S₀.toBimodule I₀.toBimodule uI)
    {c d : ℝ → ℝ} (hc : IsGapCollapse c) (hci : ∀ y, -(2 / 3) ≤ y → c y = y)
    {U : S.space ≃ₗᵢ[ℂ] I₀.space} (hU : IsGapUnit c d S U)
    {r : Interval.Emb gluingInterval gluingInterval} (hr : ∀ t, (r t : ℝ) = -t)
    {Θ : S.space ≃ₗᵢ⋆[ℂ] S.space} (hΘC : ∀ v, v ∈ S.cone ↔ Θ v ∈ S.cone)
    (hΘ : ∀ x v, Θ (S.rep x v) = S.rep (B.map r (star x)) (Θ v))
    (hUΘ : ∀ v, uI.symm (U (Θ v)) = S₀.J (uI.symm (U v)))
    (R : RelativeTensorProduct S H.firstBimodule K.secondBimodule) :
    ∃ (p : R.toBimodule.space ≃ₗᵢ[ℂ] V.space)
      (hp : IsHorizontalFusionUnitary φ φ V (⟨S, R⟩ : Sector.Gluing H K) p),
      IsPositivePresentation (U.trans uI.symm) uH uK uV ⟨R, p, hp⟩ ∧
        Dense (Submodule.span ℂ (positiveTensors (U.trans uI.symm) uH uK R) :
          Set R.toBimodule.space) ∧
        (∀ (ξ : S.boundedVectors H.firstBimodule) (L : SE.space →L[ℂ] SF.space),
          IsPositiveVector (U.trans uI.symm) uH ξ →
            (∀ k, L k = uV.symm (p (R.tmul ξ (uK k)))) → IsConeMap SE SF L) ∧
          FusesConjugations (U.trans uI.symm) uH uK uV ⟨R, p, hp⟩ := by
  have : SeparableSpace SD.space := SD.separableSpace
  have : SeparableSpace SE.space := SE.separableSpace
  have : SeparableSpace H.space := uH.surjective.denseRange.separableSpace uH.continuous
  have : SeparableSpace K.space := uK.surjective.denseRange.separableSpace uK.continuous
  have := hB.separable upperHalf
  obtain ⟨S'⟩ := nonempty_standardForm (B.alg upperHalf).alg
  obtain ⟨C₀, hC₀⟩ := hB.exists_vacuum S'
  let Gl : Interval := ⟨-1, 1, by norm_num⟩
  let Gr : Interval := ⟨1, 3, by norm_num⟩
  let Uo : Interval := ⟨0, 2, by norm_num⟩
  have hl : Gl.hi - Gl.lo < 4 := by norm_num [Gl]
  have hrr : Gr.hi - Gr.lo < 4 := by norm_num [Gr]
  have hUo : Uo.hi - Uo.lo < 4 := by norm_num [Uo]
  obtain ⟨u, β, ρ, hβ, hρ, hul, hur⟩ := exists_middleCircleUnitary hB hC₀ S hl hrr rfl rfl rfl rfl
  obtain ⟨η, hη, hηr, hηJ, hηC, hmem, hmem'⟩ := exists_middleCone hB hC₀ hid uI huI hc hci hU hr
    hΘC hΘ hUΘ hl hrr hUo rfl rfl rfl rfl rfl rfl u β ρ hβ hρ hul hur
  obtain ⟨ζ, hζ, hζJ, hζC, hW⟩ := exists_cyclicSeparating_vacuum uH huH
  obtain ⟨ζ', hζ', hζJ', hζC', hW'⟩ := exists_cyclicSeparating_vacuum uK huK
  obtain ⟨T, W, h₁, h₂, h₃, h₄, hpos, hJ, hdense, hcp⟩ := exists_fusion_standardForm φ hB hfin
    hC₀ hD
    hE ⟨SD, uH, huH⟩ ⟨SE, uK, huK⟩ hζ hW hζ' hW' hUo rfl rfl hη hηr u hl hrr rfl rfl rfl rfl β ρ
    hβ hρ hul hur R
  -- the two classes of positive vectors agree
  let U₁ : S₀.space ≃ₗᵢ[ℂ] C₀.space := (uI.trans U.symm).trans u
  have hJ₁ : ∀ v, hη.subspace.J (U₁ v) = U₁ (S₀.J v) := fun v => by
    refine (hηJ _).trans (congrArg u (U.injective ?_))
    show U (Θ (U.symm (uI v))) = U (U.symm (uI (S₀.J v)))
    rw [U.apply_symm_apply, ← uI.apply_symm_apply (U (Θ _)), hUΘ, U.apply_symm_apply,
      uI.symm_apply_apply]
  have hC₁ : ∀ v, v ∈ S₀.cone ↔ U₁ v ∈ hη.naturalCone := fun v => by
    have e := hηC (U.symm (uI v))
    rwa [U.apply_symm_apply, uI.symm_apply_apply] at e
  have hclass : ∀ ξ : S.boundedVectors H.firstBimodule, IsPositiveVector (U.trans uI.symm) uH ξ ↔
      IsPositiveMap hη hζ (ξ.1 ∘L (u.symm.toContinuousLinearEquiv : C₀.space →L[ℂ] S.space)) :=
    fun ξ => by
    unfold IsPositiveVector
    rw [isConeMap_iff U₁ uH hη hζ hmem hmem'
      (fun x => ⟨_, IsNormalMap.mem_range.2 ⟨x, rfl⟩, huH.1 x⟩)
      (fun a ha => by
        obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
        exact ⟨x, huH.1 x⟩) hJ₁ hζJ hC₁ hζC]
    refine iff_of_eq (congrArg _ (ContinuousLinearMap.ext fun w => ?_))
    show uH (uH.symm (ξ.1 (U.symm (uI (uI.symm (U (u.symm w))))))) = ξ.1 (u.symm w)
    exact (uH.apply_symm_apply _).trans
      (congrArg ξ.1 ((congrArg U.symm (uI.apply_symm_apply _)).trans (U.symm_apply_apply _)))
  have hk : ∀ k, uK.symm k ∈ SE.cone ↔ k ∈ hζ'.naturalCone := fun k => by
    rw [hζC', uK.apply_symm_apply]
  -- the identification
  obtain ⟨W₁, hW₁, hW₁J, hW₁r, hW₁C⟩ := T.exists_unitary SF
  let p : R.toBimodule.space ≃ₗᵢ[ℂ] V.space := W.symm.trans (W₁.trans uV)
  have hp₁ : ∀ z w, p.symm (V.upper _ isUpper_standard z (p w)) = W (T.rep z (W.symm w)) :=
    fun z w => p.injective <| by
      rw [p.apply_symm_apply]
      show V.upper _ isUpper_standard z (uV (W₁ (W.symm w))) =
        uV (W₁ (W.symm (W (T.rep z (W.symm w)))))
      rw [W.symm_apply_apply, hW₁]
      exact (huV.1 z _).symm
  have hp₂ : ∀ z w, p.symm (V.lower _ isLower_standard_reverse z (p w)) =
      W ((T.right (F.map standard.reverse.flip z)).unop (W.symm w)) :=
    fun z w => p.injective <| by
      rw [p.apply_symm_apply]
      show V.lower _ isLower_standard_reverse z (uV (W₁ (W.symm w))) =
        uV (W₁ (W.symm (W _)))
      rw [W.symm_apply_apply]
      refine Eq.trans ?_ ((congrArg uV (hW₁r _ _)).trans (huV.2 _ _)).symm
      exact congrArg (fun q => V.lower _ isLower_standard_reverse q (uV (W₁ (W.symm w))))
        (map_flipBack_flip (D := F) (I := standard.reverse) z).symm
  have hcl : IsLeftContinuation standard.reverse.flip
      (standard.reverse.leftPart.flip : BiInterval.Emb standard.reverse.leftPart
        standard.leftPart) := fun x' => ⟨fun _ => rfl, fun x hx _ => hx.symm⟩
  have hcr : IsRightContinuation standard.reverse.flip
      (standard.reverse.rightPart.flip : BiInterval.Emb standard.reverse.rightPart
        standard.rightPart) := fun x' => ⟨fun _ => rfl, fun x hx _ => hx.symm⟩
  have hp : IsHorizontalFusionUnitary φ φ V (⟨S, R⟩ : Sector.Gluing H K) p :=
    isHorizontalFusionUnitary_of_halves ⟨fun x ξ ξ' k h => (hp₁ _ _).trans (h₁ x ξ ξ' k h),
      fun y ξ k => (hp₁ _ _).trans (h₂ y ξ k),
      fun x ξ ξ' k h => ((hp₂ _ _).trans (congrArg (fun q => W ((T.right q).unop _))
        (φ.left_natural _ _ hcl x).symm)).trans
          (h₃ (D.map standard.reverse.leftPart.flip x) ξ ξ' k (h.trans
            (congrArg (fun w => H.lower _ isLower_leftPart w ∘L ξ.1)
              (map_flipBack_flip (D := D) (I := standard.reverse.leftPart) x).symm))),
      fun y ξ k => ((hp₂ _ _).trans (congrArg (fun q => W ((T.right q).unop _))
        (φ.right_natural _ _ hcr y).symm)).trans
          ((h₄ (E.map standard.reverse.rightPart.flip y) ξ k).trans
            (congrArg (fun w => R.tmul ξ (K.lower _ isLower_rightPart w k))
              (map_flipBack_flip (D := E) (I := standard.reverse.rightPart) y)))⟩ hA hC hD hE hD hE
  have hp' : IsPositivePresentation (U.trans uI.symm) uH uK uV ⟨R, p, hp⟩ := fun ξ k hξ hk' => by
    show uV.symm (uV (W₁ (W.symm (R.tmul ξ k)))) ∈ SF.cone
    rw [uV.symm_apply_apply]
    exact (hW₁C _).1 (hpos ξ k ((hclass ξ).1 hξ) ((hk k).1 hk'))
  refine ⟨p, hp, hp', ?_, fun ξ L hξ hL => ?_, fun ξ k => ?_⟩
  rotate_left 2
  · obtain ⟨ξ', hξ', hJ'⟩ := hJ ξ
    refine ⟨ξ', fun v => ?_, ?_⟩
    · have e := hξ' v
      rw [hηJ, u.symm_apply_apply, ← (U.trans uI.symm).symm_apply_apply (Θ _)] at e
      rw [← show (U.trans uI.symm) (Θ v) = S₀.J ((U.trans uI.symm) v) from hUΘ v]
      exact e.trans ((congrArg hζ.subspace.J (uH.apply_symm_apply _).symm).trans (hζJ _))
    · show uV (W₁ (W.symm (R.tmul ξ' (uK (SE.J (uK.symm k)))))) =
        uV (SF.J (uV.symm (uV (W₁ (W.symm (R.tmul ξ k))))))
      rw [uV.symm_apply_apply, ← hW₁J]
      exact congrArg (fun w => uV (W₁ w)) ((hJ' k).trans (congrArg (fun q => W.symm (R.tmul ξ' q))
        ((congrArg hζ'.subspace.J (uK.apply_symm_apply k).symm).trans (hζJ' _)))).symm
  · refine hdense.mono (Submodule.span_mono ?_)
    rintro z ⟨ξ, k, h, h', rfl⟩
    exact ⟨ξ, k, (hclass ξ).2 h, (hk k).2 h', rfl⟩
  · intro P _ y z v hv w hw
    obtain ⟨t, rfl⟩ := W₁.surjective w
    let L' : K.space →L[ℂ] T.space := (W₁.symm.toContinuousLinearEquiv : SF.space →L[ℂ] T.space) ∘L
      L ∘L (uK.symm.toContinuousLinearEquiv : K.space →L[ℂ] SE.space)
    have hL' : ∀ k, W (L' k) = R.tmul ξ k := fun k => by
      show W (W₁.symm (L (uK.symm k))) = R.tmul ξ k
      rw [hL, uK.apply_symm_apply]
      show W (W₁.symm (uV.symm (uV (W₁ (W.symm (R.tmul ξ k)))))) = _
      rw [uV.symm_apply_apply, W₁.symm_apply_apply, W.apply_symm_apply]
    refine (hcp ξ L' ((hclass ξ).1 hξ) hL' y z (uK v) ((hk _).1
      ((uK.symm_apply_apply v).symm ▸ hv)) t ((hW₁C t).2 hw)).trans_eq
        (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)
    have e : ∀ x v, K.upper _ isUpper_standard x (uK v) = uK (SE.rep x v) :=
      fun x v => (huK.1 x v).symm
    rw [← W₁.inner_map_map, hW₁, hW₁J, hW₁, e, hζJ', e]
    show ⟪_, W₁ (W₁.symm (L (uK.symm (uK _))))⟫_ℂ = _
    rw [W₁.apply_symm_apply, uK.symm_apply_apply]

/-- Two identifications of a fusion with the same sector differ by a unitary that commutes with the
upper half circle. -/
theorem exists_comparison (p p' : HorizontalFusion S φ φ H K V) :
    ∃ z : V.space ≃ₗᵢ[ℂ] V.space,
      (∀ ξ k, z (p.iso (p.product.tmul ξ k)) = p'.iso (p'.product.tmul ξ k)) ∧
        ∀ x v, z (V.upper _ isUpper_standard x v) = V.upper _ isUpper_standard x (z v) := by
  let G : Sector.Gluing H K := ⟨S, p.product⟩
  obtain ⟨Q, hQ⟩ := exists_unitary_of_inner_eq
    (fun q : S.boundedVectors H.firstBimodule × K.space => p.product.tmul q.1 q.2)
    (fun q : S.boundedVectors H.firstBimodule × K.space => p'.product.tmul q.1 q.2)
    (fun q q' => (p.product.inner_tmul _ _ _ _).trans (p'.product.inner_tmul _ _ _ _).symm)
    p.product.dense_span
    p'.product.dense_span
  let z₀ : V.space ≃ₗᵢ[ℂ] V.space := p.iso.symm.trans (Q.trans p'.iso)
  have hz₀ : ∀ ξ k, z₀ (p.iso (p.product.tmul ξ k)) = p'.iso (p'.product.tmul ξ k) :=
    fun ξ k => by
      show p'.iso (Q (p.iso.symm (p.iso (p.product.tmul ξ k)))) = _
      rw [p.iso.symm_apply_apply]
      exact congrArg p'.iso (hQ (ξ, k))
  let zc : V.space →L[ℂ] V.space := z₀.toContinuousLinearEquiv
  have hext : ∀ a : V.space →L[ℂ] V.space,
      (∀ ξ k, zc (a (p.iso (p.product.tmul ξ k))) = a (zc (p.iso (p.product.tmul ξ k)))) →
        zc ∘L a = a ∘L zc := fun a ha => by
    have e : zc ∘L a ∘L (p.iso.toContinuousLinearEquiv :
          p.product.toBimodule.space →L[ℂ] V.space) =
        a ∘L zc ∘L (p.iso.toContinuousLinearEquiv :
          p.product.toBimodule.space →L[ℂ] V.space) := p.product.ext_tmul ha
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := p.iso.surjective v
    exact DFunLike.congr_fun e w
  obtain ⟨u₁, u₂, -⟩ := p.isHorizontalFusionUnitary.halves
  obtain ⟨u₁', u₂', -⟩ := p'.isHorizontalFusionUnitary.halves
  have hcomm : ∀ x, zc ∘L V.upper _ isUpper_standard x = V.upper _ isUpper_standard x ∘L zc :=
    Sector.comp_eq_of_generated (f₁ := φ.left standard)
      (f₂ := φ.right standard) (V.upper_normal _ _)
      (V.upper_normal _ _) (fun x => map_star (φ.left standard).toStarAlgHom x)
      (fun y => map_star (φ.right standard).toStarAlgHom y) (φ.generate standard) zc
      (fun x => hext _ fun ξ k => by
        let ξ' : S.boundedVectors H.firstBimodule :=
          ⟨_, comp_mem_boundedVectors G (upper_leftPart_comp_right H isUpper_standard x) ξ⟩
        have e := congrArg p.iso (u₁ x ξ ξ' k rfl)
        have e' := congrArg p'.iso (u₁' x ξ ξ' k rfl)
        refine Eq.trans (congrArg zc ((p.iso.apply_symm_apply _).symm.trans e)) ?_
        refine (hz₀ ξ' k).trans (e'.symm.trans ((p'.iso.apply_symm_apply _).trans ?_))
        exact congrArg (V.upper _ isUpper_standard _) (hz₀ ξ k).symm)
      fun y => hext _ fun ξ k => by
        have e := congrArg p.iso (u₂ y ξ k)
        have e' := congrArg p'.iso (u₂' y ξ k)
        refine Eq.trans (congrArg zc ((p.iso.apply_symm_apply _).symm.trans e)) ?_
        refine (hz₀ ξ _).trans (e'.symm.trans ((p'.iso.apply_symm_apply _).trans ?_))
        exact congrArg (V.upper _ isUpper_standard _) (hz₀ ξ k).symm
  exact ⟨z₀, hz₀, fun x => DFunLike.congr_fun (hcomm x)⟩

/-- **Positive presentations are unique.** -/
theorem IsPositivePresentation.unique {U : S.space ≃ₗᵢ[ℂ] S₀.space}
    {uH : SD.space ≃ₗᵢ[ℂ] H.space} {uK : SE.space ≃ₗᵢ[ℂ] K.space}
    {uV : SF.space ≃ₗᵢ[ℂ] V.space} (huV : IsBimoduleUnitary SF.toBimodule V.toBimodule uV)
    {p p' : HorizontalFusion S φ φ H K V} (hp : IsPositivePresentation U uH uK uV p)
    (hp' : IsPositivePresentation U uH uK uV p')
    (hd : Dense (Submodule.span ℂ (positiveTensors U uH uK p.product) :
      Set p.product.toBimodule.space))
    (ξ : S.boundedVectors H.firstBimodule) (k : K.space) :
    p.iso (p.product.tmul ξ k) = p'.iso (p'.product.tmul ξ k) := by
  obtain ⟨z₀, hz₀, hcomm⟩ := exists_comparison p p'
  let e : p.product.toBimodule.space ≃ₗᵢ[ℂ] SF.space := p.iso.trans uV.symm
  let z : SF.space ≃ₗᵢ[ℂ] SF.space := uV.trans (z₀.trans uV.symm)
  have hz : ∀ v, z v = v :=
    eq_self_of_commute_of_mem_cone SF z.toLinearIsometry (fun x v => uV.injective (by
      show uV (uV.symm (z₀ (uV (SF.rep x v)))) = uV (SF.rep x (uV.symm (z₀ (uV v))))
      rw [uV.apply_symm_apply]
      refine (congrArg z₀ (huV.1 x v)).trans ((hcomm x (uV v)).trans ?_)
      refine Eq.trans ?_ (huV.1 x _).symm
      exact congrArg (V.upper _ isUpper_standard x) (uV.apply_symm_apply _).symm))
      (P := e '' positiveTensors U uH uK p.product) (by
    rintro _ ⟨_, ⟨ξ, k, h, h', rfl⟩, rfl⟩
    refine ⟨hp ξ k h h', ?_⟩
    show uV.symm (z₀ (uV (uV.symm (p.iso (p.product.tmul ξ k))))) ∈ SF.cone
    rw [uV.apply_symm_apply]
    exact (congrArg (fun w => uV.symm w ∈ SF.cone) (hz₀ ξ k)).mpr (hp' ξ k h h')) (by
    refine (e.surjective.denseRange.dense_image e.continuous hd).mono ?_
    exact fun _ hw => (Submodule.map_span_le e.toLinearEquiv.toLinearMap _ _).2
      (fun x hx => Submodule.subset_span (Set.mem_image_of_mem e hx)) (Set.mem_image _ _ _ |>.2 hw))
  have h := congrArg uV (hz (uV.symm (p.iso (p.product.tmul ξ k))))
  show _ = p'.iso (p'.product.tmul ξ k)
  rw [uV.apply_symm_apply] at h
  refine h.symm.trans ?_
  show uV (uV.symm (z₀ (uV (uV.symm _)))) = _
  rw [uV.apply_symm_apply, uV.apply_symm_apply]
  exact hz₀ ξ k

end FieldTheoryResults.ConformalNets
