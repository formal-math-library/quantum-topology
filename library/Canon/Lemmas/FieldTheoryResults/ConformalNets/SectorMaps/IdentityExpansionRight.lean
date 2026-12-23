/-
The right identity expansion.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusionTransfer
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityTwistRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerComposite

/-!
# The right identity expansion

The right identity sector of a defect, whiskered on the left by a second one, is the right
identity sector of their composite, over the inverse associator of the three defects. With twists
through one mirrored collapse the isomorphism needs only the presentation of the fused vacuum
sector.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsRightIdentityExpansion`: its defining property.

## Main results

* `FieldTheoryResults.ConformalNets.exists_rightIdentityExpansion`: the isomorphism.
* `FieldTheoryResults.ConformalNets.IsRightIdentityExpansion.comm`: it is natural.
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

/-- `W` carries `ξ ⊠ b x` to the twist of the image of `ξ ⊠ x` in the fused vacuum sector. -/
def IsRightIdentityExpansion (p : O.VacuumPresentation D E)
    (b : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.rightUnit E).sector.space)
    (b₂ : (O.vacuum (O.comp D E)).sector.space ≃ₗᵢ[ℂ] (O.rightUnit (O.comp D E)).sector.space)
    (W : (O.whiskerLeft D (O.rightUnit E)).sector.space →L[ℂ]
      (O.rightUnit (O.comp D E)).sector.space) : Prop :=
  ∀ (ξ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule) x,
    W ((O.leftFusion D (O.rightUnit E)).iso
      ((O.leftFusion D (O.rightUnit E)).product.tmul ξ (b x))) =
      b₂ (p.iso (p.product.tmul ξ x))

/-- **The right identity expansion.** -/
theorem exists_rightIdentityExpansion (p : O.VacuumPresentation D E)
    {b : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.rightUnit E).sector.space} (hb : IsRightTwist O hc b)
    {b₂ : (O.vacuum (O.comp D E)).sector.space ≃ₗᵢ[ℂ] (O.rightUnit (O.comp D E)).sector.space}
    (hb₂ : IsRightTwist O hc b₂) :
    ∃ e : (⟨A, C, _, _, O.whiskerLeft D (O.rightUnit E)⟩ : SectorObj) ≅
        ⟨A, C, _, _, O.rightUnit (O.comp D E)⟩,
      SectorObj.upperFunctor.map e.hom = (O.compAssociator D E (Defect.identity C)).inv ∧
      SectorObj.lowerFunctor.map e.hom = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
      IsRightIdentityExpansion p b b₂ (SectorHom.toCLM e.hom) := by
  have hb' := hb.comp_left
  obtain ⟨α, hα, hu, hl⟩ := hb
  obtain ⟨α₂, hα₂, hu₂, hl₂⟩ := hb₂
  let hm := hc.1.mirror
  obtain ⟨η, hη, -, hfix⟩ := hc.2
  have hfix' : ∀ t : ℝ, t < η → -c (-t) = t := fun t ht => by
    rw [hfix (-t) (by linarith), neg_neg]
  let l := O.leftFusion D (O.rightUnit E)
  let χ := O.fusion E (Defect.identity C)
  let ψ := O.fusion D E
  let H := (O.vacuum E).sector
  let K := (O.rightUnit E).sector
  let X := (O.whiskerLeft D (O.rightUnit E)).sector
  let V := (O.vacuum (O.comp D E)).sector
  have ha : ∀ n v, LinearIsometryEquiv.refl ℂ (O.vacuum D).sector.space
      (((O.vacuum D).sector.firstBimodule.right n).unop v) =
      ((O.vacuum D).sector.firstBimodule.right n).unop
        (LinearIsometryEquiv.refl ℂ (O.vacuum D).sector.space v) := fun _ _ => rfl
  obtain ⟨T, hT⟩ := exists_fusionTransfer l p ha hb'
  let Tc : X.space →L[ℂ] V.space := T.toContinuousLinearEquiv
  obtain ⟨h₁, h₂, h₃, h₄⟩ := l.isHorizontalFusionUnitary.halves
  obtain ⟨g₁, g₂, g₃, g₄⟩ := p.isHorizontalFusionUnitary.halves
  let θ := (O.exists_compAssociator D E (Defect.identity C)).choose
  have hθ : BicolouredNet.IsAssociator _ _ _ _ θ :=
    (O.exists_compAssociator D E (Defect.identity C)).choose_spec
  -- the twist on a right part
  let f₀ : Emb standard.rightPart standard :=
    Emb.incl (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl
  have part : ∀ y w, α ((O.comp E (Defect.identity C)).net.map f₀ w) = E.net.map f₀ y →
      ∀ v, b (H.upper _ BiInterval.isUpper_rightPart y v) =
        K.upper _ BiInterval.isUpper_rightPart w (b v) := fun y w e v => by
    rw [← H.upper_incl BiInterval.isUpper_rightPart isUpper_standard
        (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl,
      ← K.upper_incl BiInterval.isUpper_rightPart isUpper_standard
        (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl]
    exact (congrArg (fun z => b (H.upper _ isUpper_standard z v)) e).symm.trans (hu _ v)
  let f : Emb standard.leftPart standard := hm.standardEmb.comp standard.leftIncl
  have hup : ∀ z, Tc ∘L X.upper _ isUpper_standard (θ.hom standard z) =
      V.upper _ isUpper_standard (α₂ z) ∘L Tc := by
    refine comp_eq_of_iterated ψ (O.fusion (O.comp D E) (Defect.identity C)) standard
      (π := (X.upper _ isUpper_standard).comp (θ.hom standard).toStarAlgHom)
      (π' := (V.upper _ isUpper_standard).comp α₂.toStarAlgHom)
      (isNormalMap_comp (φ := fun x => (θ.hom standard).toStarAlgHom x)
        (θ.hom standard).isNormal (X.upper_normal _ _))
      (isNormalMap_comp (φ := fun x => α₂.toStarAlgHom x) α₂.isNormal (V.upper_normal _ _)) Tc
      (fun x => ?_) (fun x => ?_) (fun x => ?_)
    · -- the first defect
      have hf : IsLeftContinuation f (Emb.id standard.leftPart) := fun t =>
        ⟨fun _ => rfl, fun s hs h => hs.symm.trans (hfix' (s : ℝ) (by linarith)).symm⟩
      have e₂ : α₂ ((O.fusion (O.comp D E) (Defect.identity C)).left standard
          (ψ.left standard.leftPart x)) = ψ.left standard x :=
        (hα₂.2.1 _).trans ((ψ.left_natural f (Emb.id _) hf x).symm.trans
          (congrArg (ψ.left standard) (D.net.map_id _ x)))
      refine (congrArg (fun t => Tc ∘L X.upper _ isUpper_standard t) ((hθ standard).1 x)).trans
        ((hT.comp_first ha
          (upper_leftPart_comp_right (O.vacuum D).sector isUpper_standard x) (fun _ => rfl)
          (h₁ x) (g₁ x)).trans ?_)
      exact congrArg (fun t => V.upper _ isUpper_standard t ∘L Tc) e₂.symm
    · -- the second defect
      let f' : Emb standard.leftPart.rightPart standard.rightPart :=
        ⟨Interval.Emb.ofFun (fun t => -c (-t)) hm.contDiff (fun t _ => (hm.deriv_pos t).ne')
            fun t ht =>
              ⟨(hfix' (-(1 / 3) : ℝ) (by linarith)).symm.le.trans (hm.strictMono.monotone ht.1),
                (f.toFun ⟨t, le_trans (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) ht.1, ht.2⟩).2.2⟩,
          η, hη, fun t ht => hfix' _ (abs_lt.1 ht).2⟩
      have hf : IsRightContinuation f f' := fun t =>
        ⟨fun h => hfix' _ (by linarith), fun s hs _ =>
          congrArg (fun r : ℝ => -c (-r)) hs.symm⟩
      let y := E.net.map f' x
      have e₂ : α₂ ((O.fusion (O.comp D E) (Defect.identity C)).left standard
          (ψ.right standard.leftPart x)) = ψ.right standard y :=
        (hα₂.2.1 _).trans (ψ.right_natural f f' hf x).symm
      have e₁ : α ((O.comp E (Defect.identity C)).net.map f₀ (χ.left standard.rightPart x)) =
          E.net.map f₀ y := by
        let f₁ : Emb standard.rightPart.leftPart standard.leftPart :=
          Emb.incl (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl
        refine (congrArg α (χ.left_natural f₀ f₁
            (fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩) x).symm).trans
          ((hα.2.1 _).trans ((E.net.map_comp _ _ x).symm.trans (Eq.trans ?_
            (E.net.map_comp f₀ f' x))))
        exact congrArg (fun k => E.net.map k x) (Emb.ext (funext fun t => Subtype.ext rfl))
      refine (congrArg (fun t => Tc ∘L X.upper _ isUpper_standard t) ((hθ standard).2.1 x)).trans
        ((hT.comp_second ha (part y _ e₁) (h₂ _) (g₂ y)).trans ?_)
      exact congrArg (fun t => V.upper _ isUpper_standard t ∘L Tc) e₂.symm
    · -- the identity defect
      let g := hm.standardEmb.compBlack standard.rightUnit
      let y := E.net.black (FusionAxioms.inRightPart g) x
      have e₂ : α₂ ((O.fusion (O.comp D E) (Defect.identity C)).right standard x) =
          ψ.right standard y :=
        (hα₂.2.2 x).trans (FusionAxioms.black_eq ψ g x)
      have e₁ : α ((O.comp E (Defect.identity C)).net.map f₀ (χ.right standard.rightPart x)) =
          E.net.map f₀ y := by
        refine (congrArg α (χ.right_natural f₀ (Emb.id _)
            (fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩) x).symm).trans
          ((congrArg (fun t => α (χ.right standard t))
            ((Defect.identity C).net.map_id _ x)).trans ((hα.2.2 x).trans ?_))
        exact (congrArg (fun k => E.net.black k x)
          (BiInterval.BlackEmb.ext (funext fun t => Subtype.ext rfl))).trans
            (E.net.map_black f₀ (FusionAxioms.inRightPart g) x)
      refine (congrArg (fun t => Tc ∘L X.upper _ isUpper_standard t) ((hθ standard).2.2 x)).trans
        ((hT.comp_second ha (part y _ e₁) (h₂ _) (g₂ y)).trans ?_)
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
      (fun y => hT.comp_first ha (lower_leftPart_comp_right (O.vacuum D).sector y)
        (fun _ => rfl) (h₃ y) (g₃ y))
      fun y => hT.comp_second ha
        (fun v => by
          rw [← H.lower_incl BiInterval.isLower_rightPart isLower_standard_reverse
              (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl,
            ← K.lower_incl BiInterval.isLower_rightPart isLower_standard_reverse
              (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl]
          exact hl _ v)
        (h₄ y) (g₄ y)
  let W : X.space ≃ₗᵢ[ℂ] (O.rightUnit (O.comp D E)).sector.space := T.trans b₂
  have hWu : ∀ z v, W (X.upper _ isUpper_standard (θ.hom standard z) v) =
      (O.rightUnit (O.comp D E)).sector.upper _ isUpper_standard z (W v) := fun z v =>
    (congrArg b₂ (DFunLike.congr_fun (hup z) v)).trans (hu₂ _ _)
  have hWl : ∀ z v, W (X.lower _ isLower_standard_reverse z v) =
      (O.rightUnit (O.comp D E)).sector.lower _ isLower_standard_reverse z (W v) := fun z v =>
    (congrArg b₂ (DFunLike.congr_fun (hlow z) v)).trans (hl₂ _ _)
  obtain ⟨e, he₁, he₂, he₃⟩ := exists_sectorIso_of_halves
    (H := O.rightUnit (O.comp D E)) (K := O.whiskerLeft D (O.rightUnit E))
    ⟨θ.hom, θ.bijective, θ.natural, θ.natural_white, θ.natural_black⟩
    (DefectIsoOver.id (O.comp D E).net) W.symm
    (fun z v => W.injective ((W.apply_symm_apply _).trans
      ((congrArg _ (W.apply_symm_apply v)).symm.trans (hWu z (W.symm v)).symm)))
    (fun z v => W.injective ((W.apply_symm_apply _).trans
      ((congrArg _ (W.apply_symm_apply v)).symm.trans (hWl z (W.symm v)).symm)))
  have hi : SectorObj.upperFunctor.mapIso e = O.compAssociator D E (Defect.identity C) :=
    Iso.ext he₁
  have hj : SectorObj.lowerFunctor.mapIso e = Iso.refl (⟨A, C, O.comp D E⟩ : DefectObj) :=
    Iso.ext he₂
  refine ⟨e.symm, congrArg Iso.inv hi, congrArg Iso.inv hj, fun ξ x => ?_⟩
  have hid := DFunLike.congr_fun (congrArg SectorHom.toCLM e.hom_inv_id)
    (W (l.iso (l.product.tmul ξ (b x))))
  refine ((congrArg (SectorHom.toCLM e.inv)
    ((he₃ _).trans (W.symm_apply_apply _))).symm.trans hid).trans ?_
  exact congrArg b₂ (hT ξ ξ x fun _ => rfl)

section Natural

variable {A' B' C' : FiniteNet} {D' : Defect A' B'} {E' : Defect B' C'}
  {p : O.VacuumPresentation D E} {p' : O.VacuumPresentation D' E'}
  {b : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.rightUnit E).sector.space}
  {b' : (O.vacuum E').sector.space ≃ₗᵢ[ℂ] (O.rightUnit E').sector.space}
  {b₂ : (O.vacuum (O.comp D E)).sector.space ≃ₗᵢ[ℂ] (O.rightUnit (O.comp D E)).sector.space}
  {b₂' : (O.vacuum (O.comp D' E')).sector.space ≃ₗᵢ[ℂ] (O.rightUnit (O.comp D' E')).sector.space}
  {d : DefectHom ⟨A, B, D⟩ ⟨A', B', D'⟩} {e : DefectHom ⟨B, C, E⟩ ⟨B', C', E'⟩}
  {κ : DefectHom ⟨A, C, O.comp D E⟩ ⟨A', C', O.comp D' E'⟩}
  {m : SectorHom ⟨B, C, _, _, O.rightUnit E⟩ ⟨B', C', _, _, O.rightUnit E'⟩}

/-- **The right identity expansion is natural** for the values of the operations on morphisms. -/
theorem IsRightIdentityExpansion.natural
    {W : (O.whiskerLeft D (O.rightUnit E)).sector.space →L[ℂ]
      (O.rightUnit (O.comp D E)).sector.space}
    (hW : IsRightIdentityExpansion p b b₂ W)
    {W' : (O.whiskerLeft D' (O.rightUnit E')).sector.space →L[ℂ]
      (O.rightUnit (O.comp D' E')).sector.space}
    (hW' : IsRightIdentityExpansion p' b' b₂' W') (hms : m.src = e.src)
    (hp : Operations.RespectsVacuumMaps p p' d e κ)
    (hm : ∀ v, m.toCLM (b v) =
      b' (SectorHom.toCLM (O.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e) v))
    {T₁ : (O.whiskerLeft D (O.rightUnit E)).sector.space →L[ℂ]
      (O.whiskerLeft D' (O.rightUnit E')).sector.space}
    (h₁ : IsHorizontalValue (O.leftFusion D (O.rightUnit E)) (O.leftFusion D' (O.rightUnit E'))
      (O.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d) m T₁)
    {T₂ : (O.rightUnit (O.comp D E)).sector.space →L[ℂ]
      (O.rightUnit (O.comp D' E')).sector.space}
    (h₂ : ∀ v, T₂ (b₂ v) = b₂' (SectorHom.toCLM (O.vacuumFunctor.map
      (X := ⟨A, C, O.comp D E⟩) (Y := ⟨A', C', O.comp D' E'⟩) κ) v)) :
    W' ∘L T₁ = T₂ ∘L W := by
  let l := O.leftFusion D (O.rightUnit E)
  let l' := O.leftFusion D' (O.rightUnit E')
  let g := O.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e
  have hgs : SectorHom.src g = e.src := congrArg DefectHom.src (O.vacuumFunctor_map_boundary
    (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e).1
  obtain ⟨WB, v₁⟩ := h₁
  obtain ⟨WB', v₂⟩ := hp
  obtain rfl : WB' = WB := by
    have h := v₂.isCanonicalUnitary
    rw [show SectorHom.src g = m.src from hgs.trans hms.symm] at h
    exact h.unique (m.src.bijective gluingInterval) v₁.isCanonicalUnitary
  let L : l.product.toBimodule.space →L[ℂ] (O.whiskerLeft D (O.rightUnit E)).sector.space :=
    l.iso.toContinuousLinearEquiv
  have key : (W' ∘L T₁) ∘L L = (T₂ ∘L W) ∘L L := l.product.ext_tmul fun ξ y => by
    obtain ⟨x, rfl⟩ : ∃ x, b x = y := b.surjective y
    obtain ⟨ξ', hξ⟩ := v₁.exists_boundedVector ξ
    have e₁ : T₁ (l.iso (l.product.tmul ξ (b x))) =
        l'.iso (l'.product.tmul ξ' (b' (SectorHom.toCLM g x))) :=
      ((l'.iso.apply_symm_apply _).symm.trans (congrArg l'.iso (v₁.map_tmul ξ ξ' (b x) hξ))).trans
        (congrArg (fun z => l'.iso (l'.product.tmul ξ' z)) (hm x))
    show W' (T₁ (l.iso (l.product.tmul ξ (b x)))) = T₂ (W (l.iso (l.product.tmul ξ (b x))))
    refine (congrArg W' e₁).trans ((hW' ξ' _).trans
      (Eq.trans ?_ ((congrArg T₂ (hW ξ x)).trans (h₂ _)).symm))
    exact congrArg b₂' ((congrArg p'.iso (v₂.map_tmul ξ ξ' x hξ)).symm.trans
      (p'.iso.apply_symm_apply _))
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := l.iso.surjective v
  exact DFunLike.congr_fun key w

/-- **A square of the right identity expansion commutes** as soon as its values on the two defects
do and its sides are the values of the operations on morphisms. -/
theorem IsRightIdentityExpansion.comm
    {i : (⟨A, C, _, _, O.whiskerLeft D (O.rightUnit E)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.rightUnit (O.comp D E)⟩}
    (hW : IsRightIdentityExpansion p b b₂ (SectorHom.toCLM i))
    {i' : (⟨A', C', _, _, O.whiskerLeft D' (O.rightUnit E')⟩ : SectorObj) ⟶
      ⟨A', C', _, _, O.rightUnit (O.comp D' E')⟩}
    (hW' : IsRightIdentityExpansion p' b' b₂' (SectorHom.toCLM i')) (hms : m.src = e.src)
    (hp : Operations.RespectsVacuumMaps p p' d e κ)
    (hm : ∀ v, m.toCLM (b v) =
      b' (SectorHom.toCLM (O.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e) v))
    {k : (⟨A, C, _, _, O.whiskerLeft D (O.rightUnit E)⟩ : SectorObj) ⟶
      ⟨A', C', _, _, O.whiskerLeft D' (O.rightUnit E')⟩}
    {l : (⟨A, C, _, _, O.rightUnit (O.comp D E)⟩ : SectorObj) ⟶
      ⟨A', C', _, _, O.rightUnit (O.comp D' E')⟩}
    (h₁ : IsHorizontalValue (O.leftFusion D (O.rightUnit E)) (O.leftFusion D' (O.rightUnit E'))
      (O.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d) m (SectorHom.toCLM k))
    (h₂ : ∀ v, SectorHom.toCLM l (b₂ v) = b₂' (SectorHom.toCLM (O.vacuumFunctor.map
      (X := ⟨A, C, O.comp D E⟩) (Y := ⟨A', C', O.comp D' E'⟩) κ) v))
    (hu : SectorObj.upperFunctor.map k ≫ SectorObj.upperFunctor.map i' =
      SectorObj.upperFunctor.map i ≫ SectorObj.upperFunctor.map l)
    (hl : SectorObj.lowerFunctor.map k ≫ SectorObj.lowerFunctor.map i' =
      SectorObj.lowerFunctor.map i ≫ SectorObj.lowerFunctor.map l) : k ≫ i' = i ≫ l :=
  SectorHom.ext (congrArg DefectHom.src hu :) (congrArg DefectHom.tgt hu :)
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hu :))
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hl :))
    (hW.natural hW' hms hp hm h₁ h₂)

end Natural

end FieldTheoryResults.ConformalNets

end
