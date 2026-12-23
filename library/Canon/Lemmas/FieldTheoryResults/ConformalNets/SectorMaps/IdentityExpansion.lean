/-
The left identity expansion.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusionTransfer
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityTwist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerComposite

/-!
# The left identity expansion

The left identity sector of a defect, whiskered on the right by a second one, is the left identity
sector of their composite, over the associator of the three defects. With twists through one
collapse the isomorphism needs only the presentation of the fused vacuum sector.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsLeftIdentityExpansion`: its defining property.

## Main results

* `FieldTheoryResults.ConformalNets.exists_leftIdentityExpansion`: the isomorphism.
* `FieldTheoryResults.ConformalNets.IsLeftIdentityExpansion.comm`: it is natural.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse Emb IsLeftContinuation
  IsRightContinuation)

variable {O : Operations} {A B C : FiniteNet} {c : ℝ → ℝ} {hc : IsGapCollapse c}
  {D : Defect A B} {E : Defect B C}

/-- `W` carries `a η ⊠ x` to the twist of the image of `η ⊠ x` in the fused vacuum sector. -/
def IsLeftIdentityExpansion (p : O.VacuumPresentation D E)
    (a : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space)
    (a₂ : (O.vacuum (O.comp D E)).sector.space ≃ₗᵢ[ℂ] (O.leftUnit (O.comp D E)).sector.space)
    (W : (O.whiskerRight (O.leftUnit D) E).sector.space →L[ℂ]
      (O.leftUnit (O.comp D E)).sector.space) : Prop :=
  ∀ (η : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule)
    (ξ : (O.middle B).boundedVectors (O.leftUnit D).sector.firstBimodule) x,
    (∀ v, ξ.1 v = a (η.1 v)) →
      W ((O.rightFusion (O.leftUnit D) E).iso
        ((O.rightFusion (O.leftUnit D) E).product.tmul ξ x)) =
        a₂ (p.iso (p.product.tmul η x))

/-- **The left identity expansion.** -/
theorem exists_leftIdentityExpansion (p : O.VacuumPresentation D E)
    {a : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space} (ha : IsLeftTwist O hc a)
    {a₂ : (O.vacuum (O.comp D E)).sector.space ≃ₗᵢ[ℂ] (O.leftUnit (O.comp D E)).sector.space}
    (ha₂ : IsLeftTwist O hc a₂) :
    ∃ e : (⟨A, C, _, _, O.whiskerRight (O.leftUnit D) E⟩ : SectorObj) ≅
        ⟨A, C, _, _, O.leftUnit (O.comp D E)⟩,
      SectorObj.upperFunctor.map e.hom = (O.compAssociator (Defect.identity A) D E).hom ∧
      SectorObj.lowerFunctor.map e.hom = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
      IsLeftIdentityExpansion p a a₂ (SectorHom.toCLM e.hom) := by
  have hb := ha.comp_right
  obtain ⟨α, hα, hu, hl⟩ := ha
  obtain ⟨α₂, hα₂, hu₂, hl₂⟩ := ha₂
  let hcp := hc.1
  obtain ⟨η, hη, -, hfix⟩ := hc.2
  let r := O.rightFusion (O.leftUnit D) E
  let φ := O.fusion (Defect.identity A) D
  let ψ := O.fusion D E
  let H := (O.vacuum D).sector
  let K := (O.leftUnit D).sector
  let X := (O.whiskerRight (O.leftUnit D) E).sector
  let V := (O.vacuum (O.comp D E)).sector
  obtain ⟨T, hT⟩ := exists_fusionTransfer r p hb
    (b := LinearIsometryEquiv.refl ℂ (O.vacuum E).sector.space) fun _ _ => rfl
  let Tc : X.space →L[ℂ] V.space := T.toContinuousLinearEquiv
  obtain ⟨h₁, h₂, h₃, h₄⟩ := r.isHorizontalFusionUnitary.halves
  obtain ⟨g₁, g₂, g₃, g₄⟩ := p.isHorizontalFusionUnitary.halves
  let θ := (O.exists_compAssociator (Defect.identity A) D E).choose
  have hθ : BicolouredNet.IsAssociator _ _ _ _ θ :=
    (O.exists_compAssociator (Defect.identity A) D E).choose_spec
  -- the twist on a left part
  let f₀ : Emb standard.leftPart standard :=
    Emb.incl le_rfl (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  have part : ∀ y w, α ((O.comp (Defect.identity A) D).net.map f₀ w) = D.net.map f₀ y →
      ∀ v, a (H.upper _ BiInterval.isUpper_leftPart y v) =
        K.upper _ BiInterval.isUpper_leftPart w (a v) := fun y w e v => by
    rw [← H.upper_incl BiInterval.isUpper_leftPart isUpper_standard le_rfl
        (show (1 / 3 : ℝ) ≤ 1 by norm_num),
      ← K.upper_incl BiInterval.isUpper_leftPart isUpper_standard le_rfl
        (show (1 / 3 : ℝ) ≤ 1 by norm_num)]
    exact (congrArg (fun z => a (H.upper _ isUpper_standard z v)) e).symm.trans (hu _ v)
  have hup : ∀ z, Tc ∘L X.upper _ isUpper_standard z =
      V.upper _ isUpper_standard (α₂ (θ.hom standard z)) ∘L Tc := by
    refine comp_eq_of_iterated φ (O.fusion (O.comp (Defect.identity A) D) E) standard
      (π' := (V.upper _ isUpper_standard).comp (α₂.comp (θ.hom standard)).toStarAlgHom)
      (X.upper_normal _ _)
      (isNormalMap_comp (φ := fun x => (α₂.comp (θ.hom standard)).toStarAlgHom x)
        (α₂.comp (θ.hom standard)).isNormal (V.upper_normal _ _)) Tc
      (fun x => ?_) (fun x => ?_) (fun x => ?_)
    · -- the identity defect
      let g := hcp.standardEmb.compWhite standard.leftUnit
      let y := D.net.white (FusionAxioms.inLeftPart g) x
      have e₂ : α₂ (θ.hom standard ((O.fusion (O.comp (Defect.identity A) D) E).left standard
          (φ.left standard.leftPart x))) = ψ.left standard y :=
        (congrArg α₂ ((hθ standard).1 x)).trans
          ((hα₂.2.1 x).trans (FusionAxioms.white_eq ψ g x))
      have e₁ : α ((O.comp (Defect.identity A) D).net.map f₀ (φ.left standard.leftPart x)) =
          D.net.map f₀ y := by
        refine (congrArg α (φ.left_natural f₀ (Emb.id _)
            (fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩) x).symm).trans
          ((congrArg (fun t => α (φ.left standard t))
            ((Defect.identity A).net.map_id _ x)).trans ((hα.2.1 x).trans ?_))
        exact (congrArg (fun k => D.net.white k x)
          (BiInterval.WhiteEmb.ext (funext fun t => Subtype.ext rfl))).trans
            (D.net.map_white f₀ (FusionAxioms.inLeftPart g) x)
      refine (hT.comp_first hb (upper_leftPart_comp_right H isUpper_standard y) (part y _ e₁)
        (h₁ _) (g₁ y)).trans ?_
      exact congrArg (fun t => V.upper _ isUpper_standard t ∘L Tc) e₂.symm
    · -- the first defect
      let f : Emb standard.rightPart standard := hcp.standardEmb.comp standard.rightIncl
      let f' : Emb standard.leftPart.rightPart standard.leftPart :=
        ⟨Interval.Emb.ofFun c hcp.contDiff (fun t _ => (hcp.deriv_pos t).ne') fun t ht =>
            ⟨(f.toFun ⟨t, ht.1, le_trans ht.2 (show (1 / 3 : ℝ) ≤ 1 by norm_num)⟩).2.1,
              (hcp.strictMono.monotone ht.2).trans_eq
                (hfix (1 / 3 : ℝ) (by linarith))⟩,
          η, hη, fun t ht => hfix _ (abs_lt.1 ht).1⟩
      have hf : IsLeftContinuation f f' := fun t =>
        ⟨fun h => hfix _ (by linarith), fun s hs _ => congrArg c hs.symm⟩
      let y := D.net.map f' x
      have e₂ : α₂ (θ.hom standard ((O.fusion (O.comp (Defect.identity A) D) E).left standard
          (φ.right standard.leftPart x))) = ψ.left standard y :=
        (congrArg α₂ ((hθ standard).2.1 x)).trans
          ((hα₂.2.2 _).trans (ψ.left_natural f f' hf x).symm)
      have e₁ : α ((O.comp (Defect.identity A) D).net.map f₀ (φ.right standard.leftPart x)) =
          D.net.map f₀ y := by
        let f₁ : Emb standard.leftPart.rightPart standard.rightPart :=
          Emb.incl le_rfl (show (1 / 3 : ℝ) ≤ 1 by norm_num)
        rw [← φ.right_natural f₀ f₁ (fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩), hα.2.2,
          ← D.net.map_comp, ← D.net.map_comp]
        exact congrArg (fun k => D.net.map k x) (Emb.ext (funext fun t => Subtype.ext rfl))
      refine (hT.comp_first hb (upper_leftPart_comp_right H isUpper_standard y) (part y _ e₁)
        (h₁ _) (g₁ y)).trans ?_
      exact congrArg (fun t => V.upper _ isUpper_standard t ∘L Tc) e₂.symm
    · -- the second defect
      let f : Emb standard.rightPart standard := hcp.standardEmb.comp standard.rightIncl
      have hf : IsRightContinuation f (Emb.id standard.rightPart) := fun t =>
        ⟨fun _ => rfl, fun s hs h =>
          hs.symm.trans (hfix (s : ℝ) (by linarith)).symm⟩
      have e₂ : α₂ (θ.hom standard ((O.fusion (O.comp (Defect.identity A) D) E).right standard x)) =
          ψ.right standard x :=
        (congrArg α₂ ((hθ standard).2.2 x)).trans ((hα₂.2.2 _).trans
          ((ψ.right_natural f (Emb.id _) hf x).symm.trans
            (congrArg (ψ.right standard) (E.net.map_id _ x))))
      refine (hT.comp_second hb (fun _ => rfl) (h₂ x) (g₂ x)).trans ?_
      exact congrArg (fun t => V.upper _ isUpper_standard t ∘L Tc) e₂.symm
  have hlow : ∀ z, Tc ∘L X.lower _ isLower_standard_reverse z =
      V.lower _ isLower_standard_reverse z ∘L Tc :=
    Sector.comp_eq_of_generated
      (f₁ := ψ.left standard.reverse)
      (f₂ := ψ.right standard.reverse)
      (X.lower_normal _ _) (V.lower_normal _ _)
      (fun x => map_star (ψ.left standard.reverse).toStarAlgHom x)
      (fun x => map_star (ψ.right standard.reverse).toStarAlgHom x)
      (ψ.generate standard.reverse) Tc
      (fun y => hT.comp_first hb (lower_leftPart_comp_right H y)
        (fun v => by
          rw [← H.lower_incl BiInterval.isLower_leftPart isLower_standard_reverse le_rfl
              (show (1 / 3 : ℝ) ≤ 1 by norm_num),
            ← K.lower_incl BiInterval.isLower_leftPart isLower_standard_reverse le_rfl
              (show (1 / 3 : ℝ) ≤ 1 by norm_num)]
          exact hl _ v)
        (h₃ y) (g₃ y))
      fun y => hT.comp_second hb (fun _ => rfl) (h₄ y) (g₄ y)
  obtain ⟨e, he₁, he₂, he₃⟩ := exists_sectorIso_of_halves
    (H := O.whiskerRight (O.leftUnit D) E) (K := O.leftUnit (O.comp D E))
    ⟨θ.hom, θ.bijective, θ.natural, θ.natural_white, θ.natural_black⟩
    (DefectIsoOver.id (O.comp D E).net) (T.trans a₂)
    (fun x v => (congrArg a₂ (DFunLike.congr_fun (hup x) v)).trans (hu₂ _ _))
    (fun x v => (congrArg a₂ (DFunLike.congr_fun (hlow x) v)).trans (hl₂ _ _))
  refine ⟨e, he₁, he₂, fun η ξ x h => (he₃ _).trans ?_⟩
  exact congrArg a₂ (hT η ξ x h)

section Natural

variable {A' B' C' : FiniteNet} {D' : Defect A' B'} {E' : Defect B' C'}
  {p : O.VacuumPresentation D E} {p' : O.VacuumPresentation D' E'}
  {a : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
  {a' : (O.vacuum D').sector.space ≃ₗᵢ[ℂ] (O.leftUnit D').sector.space}
  {a₂ : (O.vacuum (O.comp D E)).sector.space ≃ₗᵢ[ℂ] (O.leftUnit (O.comp D E)).sector.space}
  {a₂' : (O.vacuum (O.comp D' E')).sector.space ≃ₗᵢ[ℂ] (O.leftUnit (O.comp D' E')).sector.space}
  {d : DefectHom ⟨A, B, D⟩ ⟨A', B', D'⟩} {e : DefectHom ⟨B, C, E⟩ ⟨B', C', E'⟩}
  {κ : DefectHom ⟨A, C, O.comp D E⟩ ⟨A', C', O.comp D' E'⟩}
  {m : SectorHom ⟨A, B, _, _, O.leftUnit D⟩ ⟨A', B', _, _, O.leftUnit D'⟩}

/-- **The left identity expansion is natural** for the values of the operations on morphisms. -/
theorem IsLeftIdentityExpansion.natural
    {W : (O.whiskerRight (O.leftUnit D) E).sector.space →L[ℂ]
      (O.leftUnit (O.comp D E)).sector.space}
    (hW : IsLeftIdentityExpansion p a a₂ W)
    {W' : (O.whiskerRight (O.leftUnit D') E').sector.space →L[ℂ]
      (O.leftUnit (O.comp D' E')).sector.space}
    (hW' : IsLeftIdentityExpansion p' a' a₂' W') (ha : IsLeftTwist O hc a)
    (ha' : IsLeftTwist O hc a') (hp : Operations.RespectsVacuumMaps p p' d e κ)
    (hm : ∀ v, m.toCLM (a v) =
      a' (SectorHom.toCLM (O.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d) v))
    {T₁ : (O.whiskerRight (O.leftUnit D) E).sector.space →L[ℂ]
      (O.whiskerRight (O.leftUnit D') E').sector.space}
    (h₁ : IsHorizontalValue (O.rightFusion (O.leftUnit D) E) (O.rightFusion (O.leftUnit D') E') m
      (O.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e) T₁)
    {T₂ : (O.leftUnit (O.comp D E)).sector.space →L[ℂ]
      (O.leftUnit (O.comp D' E')).sector.space}
    (h₂ : ∀ v, T₂ (a₂ v) = a₂' (SectorHom.toCLM (O.vacuumFunctor.map
      (X := ⟨A, C, O.comp D E⟩) (Y := ⟨A', C', O.comp D' E'⟩) κ) v)) :
    W' ∘L T₁ = T₂ ∘L W := by
  let r := O.rightFusion (O.leftUnit D) E
  let r' := O.rightFusion (O.leftUnit D') E'
  let g := O.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e
  obtain ⟨WB, v₁⟩ := h₁
  obtain ⟨WB', v₂⟩ := hp
  obtain rfl : WB' = WB := v₂.isCanonicalUnitary.unique
    ((SectorHom.src g).bijective gluingInterval) v₁.isCanonicalUnitary
  let L : r.product.toBimodule.space →L[ℂ] (O.whiskerRight (O.leftUnit D) E).sector.space :=
    r.iso.toContinuousLinearEquiv
  have key : (W' ∘L T₁) ∘L L = (T₂ ∘L W) ∘L L := r.product.ext_tmul fun ξ x => by
    let η : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule :=
      (O.middle B).boundedVectorsComp (X := (O.leftUnit D).sector.firstBimodule)
        (X' := (O.vacuum D).sector.firstBimodule)
        (a.symm.toContinuousLinearEquiv :
          (O.leftUnit D).sector.space →L[ℂ] (O.vacuum D).sector.space)
        (fun n => ContinuousLinearMap.ext fun v => a.injective <| (a.apply_symm_apply _).trans
          ((congrArg ((O.leftUnit D).sector.firstBimodule.right n).unop
            (a.apply_symm_apply v)).symm.trans (ha.comp_right n (a.symm v)).symm)) ξ
    have hξ : ∀ v, ξ.1 v = a (η.1 v) := fun v => (a.apply_symm_apply _).symm
    obtain ⟨η', hη⟩ := v₂.exists_boundedVector η
    obtain ⟨ξ', hξ'⟩ := exists_boundedVector_transfer ha'.comp_right η'
    have e₁ : T₁ (r.iso (r.product.tmul ξ x)) =
        r'.iso (r'.product.tmul ξ' (SectorHom.toCLM g x)) :=
      (r'.iso.apply_symm_apply _).symm.trans (congrArg r'.iso (v₁.map_tmul ξ ξ' x fun v =>
        (hξ' _).trans ((congrArg a' (hη v)).trans ((hm _).symm.trans
          (congrArg m.toCLM (hξ v)).symm))))
    show W' (T₁ (r.iso (r.product.tmul ξ x))) = T₂ (W (r.iso (r.product.tmul ξ x)))
    refine (congrArg W' e₁).trans ((hW' η' ξ' _ hξ').trans
      (Eq.trans ?_ ((congrArg T₂ (hW η ξ x hξ)).trans (h₂ _)).symm))
    exact congrArg a₂' ((congrArg p'.iso (v₂.map_tmul η η' x hη)).symm.trans
      (p'.iso.apply_symm_apply _))
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := r.iso.surjective v
  exact DFunLike.congr_fun key w

/-- **A square of the left identity expansion commutes** as soon as its values on the two defects
do and its sides are the values of the operations on morphisms. -/
theorem IsLeftIdentityExpansion.comm
    {i : (⟨A, C, _, _, O.whiskerRight (O.leftUnit D) E⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.leftUnit (O.comp D E)⟩}
    (hW : IsLeftIdentityExpansion p a a₂ (SectorHom.toCLM i))
    {i' : (⟨A', C', _, _, O.whiskerRight (O.leftUnit D') E'⟩ : SectorObj) ⟶
      ⟨A', C', _, _, O.leftUnit (O.comp D' E')⟩}
    (hW' : IsLeftIdentityExpansion p' a' a₂' (SectorHom.toCLM i')) (ha : IsLeftTwist O hc a)
    (ha' : IsLeftTwist O hc a') (hp : Operations.RespectsVacuumMaps p p' d e κ)
    (hm : ∀ v, m.toCLM (a v) =
      a' (SectorHom.toCLM (O.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d) v))
    {k : (⟨A, C, _, _, O.whiskerRight (O.leftUnit D) E⟩ : SectorObj) ⟶
      ⟨A', C', _, _, O.whiskerRight (O.leftUnit D') E'⟩}
    {l : (⟨A, C, _, _, O.leftUnit (O.comp D E)⟩ : SectorObj) ⟶
      ⟨A', C', _, _, O.leftUnit (O.comp D' E')⟩}
    (h₁ : IsHorizontalValue (O.rightFusion (O.leftUnit D) E) (O.rightFusion (O.leftUnit D') E') m
      (O.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e) (SectorHom.toCLM k))
    (h₂ : ∀ v, SectorHom.toCLM l (a₂ v) = a₂' (SectorHom.toCLM (O.vacuumFunctor.map
      (X := ⟨A, C, O.comp D E⟩) (Y := ⟨A', C', O.comp D' E'⟩) κ) v))
    (hu : SectorObj.upperFunctor.map k ≫ SectorObj.upperFunctor.map i' =
      SectorObj.upperFunctor.map i ≫ SectorObj.upperFunctor.map l)
    (hl : SectorObj.lowerFunctor.map k ≫ SectorObj.lowerFunctor.map i' =
      SectorObj.lowerFunctor.map i ≫ SectorObj.lowerFunctor.map l) : k ≫ i' = i ≫ l :=
  SectorHom.ext (congrArg DefectHom.src hu :) (congrArg DefectHom.tgt hu :)
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hu :))
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hl :))
    (hW.natural hW' ha ha' hp hm h₁ h₂)

end Natural

end FieldTheoryResults.ConformalNets

end
