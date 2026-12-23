/-
The flip of a gap shift as an isomorphism of whiskered identity sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionTriangle
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FlipBracket
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FlipParts
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TransferNatural

/-!
# The flip

Read on the fused vacuum sector, a right identity sector whiskered on the right and a left identity
sector whiskered on the left differ in where the gap is collapsed. The flip operator of the gap
shift carries the one to the other, over the associator of the two defects and the identity defect.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsFlipMap`: its defining property.

## Main results

* `FieldTheoryResults.ConformalNets.exists_flip`: the isomorphism.
* `FieldTheoryResults.ConformalNets.IsFlipMap.unique`, `FieldTheoryResults.ConformalNets.IsFlipMap.natural`,
  `FieldTheoryResults.ConformalNets.IsFlipMap.comm`: it is unique and natural.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse Emb BlackEmb WhiteEmb)

variable {O : Operations} {A B C : FiniteNet} {D : Defect A B} {E : Defect B C}

/-- `W` is the flip: read through the transfers to the fused vacuum sector along the twists `b`
and `a`, it is the flip operator of the gap shift. -/
def IsFlipMap (G : GapShift) (p : O.VacuumPresentation D E)
    (b : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space)
    (a : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space)
    (W : (O.whiskerRight (O.rightUnit D) E).sector.space →L[ℂ]
      (O.whiskerLeft D (O.leftUnit E)).sector.space) : Prop :=
  ∃ F T₁ T₂, IsFlipOperator G (O.firstPartRep D E) (O.secondPartRep D E) F ∧
    IsFusionTransfer (O.rightFusion (O.rightUnit D) E) p b (LinearIsometryEquiv.refl ℂ _) T₁ ∧
    IsFusionTransfer (O.leftFusion D (O.leftUnit E)) p (LinearIsometryEquiv.refl ℂ _) a T₂ ∧
    ∀ v, T₂ (W v) = F (T₁ v)

/-- Conjugates of intertwined operators. -/
theorem conjStarAlgEquiv_eq_of_comp_eq {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {T : X ≃ₗᵢ[ℂ] Y} {s : X →L[ℂ] X} {t : Y →L[ℂ] Y}
    (h : (T.toContinuousLinearEquiv : X →L[ℂ] Y) ∘L s =
      t ∘L (T.toContinuousLinearEquiv : X →L[ℂ] Y)) : T.conjStarAlgEquiv s = t :=
  ContinuousLinearMap.ext fun v =>
    (DFunLike.congr_fun h (T.symm v)).trans (congrArg t (T.apply_symm_apply v))

/-- **The flip exists.** -/
theorem exists_flip (G : GapShift) (p : O.VacuumPresentation D E)
    {b : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
    (hb : IsRightTwist O G.isGapCollapse_right b)
    {a : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space}
    (ha : IsLeftTwist O G.isGapCollapse_left a) :
    ∃ e : (⟨A, C, _, _, O.whiskerRight (O.rightUnit D) E⟩ : SectorObj) ≅
        ⟨A, C, _, _, O.whiskerLeft D (O.leftUnit E)⟩,
      SectorObj.upperFunctor.map e.hom = (O.compAssociator D (Defect.identity B) E).hom ∧
      SectorObj.lowerFunctor.map e.hom = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
      IsFlipMap G p b a (SectorHom.toCLM e.hom) := by
  obtain ⟨T₁, hT₁, X₁, X₂, X₃, hlow₁⟩ := exists_rightUnitTransfer G p hb
  obtain ⟨T₂, hT₂, Y₁, Y₂, Y₃, hlow₂⟩ := exists_leftUnitTransfer G p ha
  obtain ⟨l, q, q', p', hl, hq, hq', hp'⟩ := G.exists_junctionEmbs
  let θ := (O.exists_compAssociator D (Defect.identity B) E).choose
  have hθ : BicolouredNet.IsAssociator _ _ _ _ θ :=
    (O.exists_compAssociator D (Defect.identity B) E).choose_spec
  let V := (O.vacuum (O.comp D E)).sector
  let X := (O.whiskerRight (O.rightUnit D) E).sector
  let Y := (O.whiskerLeft D (O.leftUnit E)).sector
  let ℓ := O.firstPartRep D E
  let r := O.secondPartRep D E
  obtain ⟨F, hF, hup⟩ := exists_flipOperator_bracket
    (πX := T₁.conjStarAlgEquiv.toStarAlgHom.comp (X.upper _ isUpper_standard))
    (πY := T₂.conjStarAlgEquiv.toStarAlgHom.comp (Y.upper _ isUpper_standard))
    (ℓ := ℓ) (r := r) G B.isConformal D.isDefect E.isDefect hθ
    (O.isNormalMap_firstPartRep D E) (O.isNormalMap_secondPartRep D E) (O.commute_partRep D E)
    (isNormalMap_conj (X.upper_normal _ isUpper_standard) T₁)
    (isNormalMap_conj (Y.upper_normal _ isUpper_standard) T₂) l hl q hq q' hq' p' hp'
    (fun x => conjStarAlgEquiv_eq_of_comp_eq (X₁ l hl x))
    (fun m => conjStarAlgEquiv_eq_of_comp_eq (X₂ q hq m))
    (fun z => conjStarAlgEquiv_eq_of_comp_eq (X₃ z))
    (fun x => conjStarAlgEquiv_eq_of_comp_eq (Y₁ x))
    (fun m => conjStarAlgEquiv_eq_of_comp_eq (Y₂ q' hq' m))
    (fun z => conjStarAlgEquiv_eq_of_comp_eq (Y₃ p' hp' z))
  have hlow : ∀ z, Commute (V.lower _ isLower_standard_reverse z) F := fun z =>
    hF.commute B.isConformal
      (fun x => (V.upper_lower_comm isUpper_standard isLower_standard_reverse
        (by norm_num [standard, BiInterval.reverse]) (by norm_num [standard, BiInterval.reverse])
        _ _).symm)
      fun y => (V.upper_lower_comm isUpper_standard isLower_standard_reverse
        (by norm_num [standard, BiInterval.reverse]) (by norm_num [standard, BiInterval.reverse])
        _ _).symm
  let U : X.space ≃ₗᵢ[ℂ] Y.space :=
    (T₁.trans (Unitary.linearIsometryEquiv ⟨F, hF.mem_unitary⟩)).trans T₂.symm
  have hu : ∀ z v, U (X.upper _ isUpper_standard z v) =
      Y.upper _ isUpper_standard (θ.hom standard z) (U v) := fun z v => T₂.injective (by
    show T₂ (T₂.symm (F (T₁ (X.upper _ isUpper_standard z v)))) =
      T₂ (Y.upper _ isUpper_standard (θ.hom standard z) (T₂.symm (F (T₁ v))))
    rw [T₂.apply_symm_apply]
    refine Eq.trans ?_ (DFunLike.congr_fun (hup z) (T₁ v))
    show F (T₁ (X.upper _ isUpper_standard z v)) =
      F (T₁ (X.upper _ isUpper_standard z (T₁.symm (T₁ v))))
    rw [T₁.symm_apply_apply])
  have hd : ∀ z v, U (X.lower _ isLower_standard_reverse z v) =
      Y.lower _ isLower_standard_reverse z (U v) := fun z v => T₂.injective (by
    show T₂ (T₂.symm (F (T₁ (X.lower _ isLower_standard_reverse z v)))) =
      T₂ (Y.lower _ isLower_standard_reverse z (T₂.symm (F (T₁ v))))
    refine (T₂.apply_symm_apply _).trans ?_
    refine Eq.trans ?_ ((DFunLike.congr_fun (hlow₂ z) _).trans
      (congrArg (fun w => V.lower _ isLower_standard_reverse z w)
        (T₂.apply_symm_apply (F (T₁ v))))).symm
    exact (congrArg F (DFunLike.congr_fun (hlow₁ z) v)).trans
      (DFunLike.congr_fun (hlow z).eq (T₁ v)).symm)
  obtain ⟨e, he₁, he₂, he₃⟩ := exists_sectorIso_of_halves
    (H := O.whiskerRight (O.rightUnit D) E) (K := O.whiskerLeft D (O.leftUnit E))
    ⟨θ.hom, θ.bijective, θ.natural, θ.natural_white, θ.natural_black⟩
    (DefectIsoOver.id (O.comp D E).net) U hu hd
  exact ⟨e, he₁, he₂, F, T₁, T₂, hF, hT₁, hT₂, fun v =>
    (congrArg T₂ (he₃ v)).trans (T₂.apply_symm_apply _)⟩

/-- **The flip is unique.** -/
theorem IsFlipMap.unique {G : GapShift} {p : O.VacuumPresentation D E}
    {b : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
    (hb : IsRightTwist O G.isGapCollapse_right b)
    {a : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space}
    {W W' : (O.whiskerRight (O.rightUnit D) E).sector.space →L[ℂ]
      (O.whiskerLeft D (O.leftUnit E)).sector.space}
    (h : IsFlipMap G p b a W) (h' : IsFlipMap G p b a W') : W = W' := by
  obtain ⟨F, T₁, T₂, hF, h₁, h₂, hW⟩ := h
  obtain ⟨F', T₁', T₂', hF', h₁', h₂', hW'⟩ := h'
  obtain rfl : T₁ = T₁' := h₁.unique (hb.comp_right fun _ hy => G.right_translation hy) h₁'
  obtain rfl : T₂ = T₂' := h₂.unique (fun _ _ => rfl) h₂'
  obtain rfl : F = F' := hF.eq B.isConformal hF'
  exact ContinuousLinearMap.ext fun v => T₂.injective ((hW v).trans (hW' v).symm)

section Natural

variable {A' B' C' : FiniteNet} {D' : Defect A' B'} {E' : Defect B' C'} {G : GapShift}
  {p : O.VacuumPresentation D E} {p' : O.VacuumPresentation D' E'}
  {b : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
  {a : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space}
  {b' : (O.vacuum D').sector.space ≃ₗᵢ[ℂ] (O.rightUnit D').sector.space}
  {a' : (O.vacuum E').sector.space ≃ₗᵢ[ℂ] (O.leftUnit E').sector.space}
  {d : DefectHom ⟨A, B, D⟩ ⟨A', B', D'⟩} {e : DefectHom ⟨B, C, E⟩ ⟨B', C', E'⟩}
  {κ : DefectHom ⟨A, C, O.comp D E⟩ ⟨A', C', O.comp D' E'⟩}
  {m₁ : SectorHom ⟨A, B, _, _, O.rightUnit D⟩ ⟨A', B', _, _, O.rightUnit D'⟩}
  {m₂ : SectorHom ⟨B, C, _, _, O.leftUnit E⟩ ⟨B', C', _, _, O.leftUnit E'⟩}

/-- **The flip is natural** for the values of the operations on morphisms. -/
theorem IsFlipMap.natural
    {W : (O.whiskerRight (O.rightUnit D) E).sector.space →L[ℂ]
      (O.whiskerLeft D (O.leftUnit E)).sector.space}
    (hW : IsFlipMap G p b a W)
    {W' : (O.whiskerRight (O.rightUnit D') E').sector.space →L[ℂ]
      (O.whiskerLeft D' (O.leftUnit E')).sector.space}
    (hW' : IsFlipMap G p' b' a' W') (hb : IsRightTwist O G.isGapCollapse_right b)
    (hb' : IsRightTwist O G.isGapCollapse_right b') (hde : d.tgt = e.src) (hms : m₂.src = e.src)
    (hp : Operations.RespectsVacuumMaps p p' d e κ)
    (hκl : ∀ x, κ.iso.hom standard ((O.fusion D E).left standard x) =
      (O.fusion D' E').left standard (d.iso.hom standard.leftPart x))
    (hκr : ∀ z, κ.iso.hom standard ((O.fusion D E).right standard z) =
      (O.fusion D' E').right standard (e.iso.hom standard.rightPart z))
    (hm₁ : ∀ v, m₁.toCLM (b v) =
      b' (SectorHom.toCLM (O.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d) v))
    (hm₂ : ∀ v, m₂.toCLM (a v) =
      a' (SectorHom.toCLM (O.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e) v))
    {S₁ : (O.whiskerRight (O.rightUnit D) E).sector.space →L[ℂ]
      (O.whiskerRight (O.rightUnit D') E').sector.space}
    (h₁ : IsHorizontalValue (O.rightFusion (O.rightUnit D) E) (O.rightFusion (O.rightUnit D') E')
      m₁ (O.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e) S₁)
    {S₂ : (O.whiskerLeft D (O.leftUnit E)).sector.space →L[ℂ]
      (O.whiskerLeft D' (O.leftUnit E')).sector.space}
    (h₂ : IsHorizontalValue (O.leftFusion D (O.leftUnit E)) (O.leftFusion D' (O.leftUnit E'))
      (O.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d) m₂ S₂) :
    W' ∘L S₁ = S₂ ∘L W := by
  obtain ⟨F, T₁, T₂, hF, hT₁, hT₂, hW⟩ := hW
  obtain ⟨F', T₁', T₂', hF', hT₁', hT₂', hW'⟩ := hW'
  let g := O.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e
  let k := O.vacuumFunctor.map (X := ⟨A, C, O.comp D E⟩) (Y := ⟨A', C', O.comp D' E'⟩) κ
  have hgs : SectorHom.src g = e.src := congrArg DefectHom.src (O.vacuumFunctor_map_boundary
    (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e).1
  have e₁ : ∀ v, T₁' (S₁ v) = SectorHom.toCLM k (T₁ v) :=
    hT₁.natural hT₁' (hb.comp_right fun _ hy => G.right_translation hy)
      (hb'.comp_right fun _ hy => G.right_translation hy) hm₁ (fun _ => rfl) h₁ hp
  have hs : SectorHom.src g = m₂.src := hgs.trans hms.symm
  have e₂ : ∀ v, T₂' (S₂ v) = SectorHom.toCLM k (T₂ v) :=
    hT₂.natural hT₂' (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) hm₂
      (by unfold IsHorizontalValue at h₂; rw [hs]; exact h₂) hp
  obtain ⟨ε, hε⟩ : ∃ ε : DefectIsoOver d.tgt e.tgt E.net E'.net,
      ∀ I x, ε.hom I x = e.iso.hom I x := by rw [hde]; exact ⟨e.iso, fun _ _ => rfl⟩
  have hk : ∀ z, SectorHom.toCLM k ∘L (O.vacuum (O.comp D E)).sector.upper _ isUpper_standard z =
      (O.vacuum (O.comp D' E')).sector.upper _ isUpper_standard (κ.iso.hom standard z) ∘L
        SectorHom.toCLM k := fun z =>
    ((SectorHom.comm_upper k _ isUpper_standard z).trans (congrArg
      (fun q : DefectHom _ _ => (O.vacuum (O.comp D' E')).sector.upper _ isUpper_standard
        (q.iso.hom standard z) ∘L SectorHom.toCLM k)
      (O.vacuumFunctor_map_boundary (X := ⟨A, C, O.comp D E⟩)
        (Y := ⟨A', C', O.comp D' E'⟩) κ).1))
  have e₀ : SectorHom.toCLM k ∘L F = F' ∘L SectorHom.toCLM k :=
    hF.natural B.isConformal hF' d.iso ε (SectorHom.toCLM k)
      (fun x => (hk _).trans (congrArg (fun w => (O.vacuum (O.comp D' E')).sector.upper _
        isUpper_standard w ∘L SectorHom.toCLM k) (hκl x)))
      fun z => (hk _).trans (congrArg (fun w => (O.vacuum (O.comp D' E')).sector.upper _
        isUpper_standard w ∘L SectorHom.toCLM k)
        ((hκr z).trans (congrArg _ (hε _ z).symm)))
  refine ContinuousLinearMap.ext fun v => T₂'.injective ?_
  show T₂' (W' (S₁ v)) = T₂' (S₂ (W v))
  rw [hW', e₁, e₂, hW]
  exact (DFunLike.congr_fun e₀ _).symm

/-- **A square of flips commutes** as soon as its values on the two defects do and its sides are
the values of the operations on morphisms. -/
theorem IsFlipMap.comm
    {i : (⟨A, C, _, _, O.whiskerRight (O.rightUnit D) E⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.whiskerLeft D (O.leftUnit E)⟩}
    (hW : IsFlipMap G p b a (SectorHom.toCLM i))
    {i' : (⟨A', C', _, _, O.whiskerRight (O.rightUnit D') E'⟩ : SectorObj) ⟶
      ⟨A', C', _, _, O.whiskerLeft D' (O.leftUnit E')⟩}
    (hW' : IsFlipMap G p' b' a' (SectorHom.toCLM i'))
    (hb : IsRightTwist O G.isGapCollapse_right b) (hb' : IsRightTwist O G.isGapCollapse_right b')
    (hde : d.tgt = e.src) (hms : m₂.src = e.src)
    (hp : Operations.RespectsVacuumMaps p p' d e κ)
    (hκl : ∀ x, κ.iso.hom standard ((O.fusion D E).left standard x) =
      (O.fusion D' E').left standard (d.iso.hom standard.leftPart x))
    (hκr : ∀ z, κ.iso.hom standard ((O.fusion D E).right standard z) =
      (O.fusion D' E').right standard (e.iso.hom standard.rightPart z))
    (hm₁ : ∀ v, m₁.toCLM (b v) =
      b' (SectorHom.toCLM (O.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d) v))
    (hm₂ : ∀ v, m₂.toCLM (a v) =
      a' (SectorHom.toCLM (O.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e) v))
    {k : (⟨A, C, _, _, O.whiskerRight (O.rightUnit D) E⟩ : SectorObj) ⟶
      ⟨A', C', _, _, O.whiskerRight (O.rightUnit D') E'⟩}
    {l : (⟨A, C, _, _, O.whiskerLeft D (O.leftUnit E)⟩ : SectorObj) ⟶
      ⟨A', C', _, _, O.whiskerLeft D' (O.leftUnit E')⟩}
    (h₁ : IsHorizontalValue (O.rightFusion (O.rightUnit D) E) (O.rightFusion (O.rightUnit D') E')
      m₁ (O.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e) (SectorHom.toCLM k))
    (h₂ : IsHorizontalValue (O.leftFusion D (O.leftUnit E)) (O.leftFusion D' (O.leftUnit E'))
      (O.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d) m₂ (SectorHom.toCLM l))
    (hu : SectorObj.upperFunctor.map k ≫ SectorObj.upperFunctor.map i' =
      SectorObj.upperFunctor.map i ≫ SectorObj.upperFunctor.map l)
    (hl : SectorObj.lowerFunctor.map k ≫ SectorObj.lowerFunctor.map i' =
      SectorObj.lowerFunctor.map i ≫ SectorObj.lowerFunctor.map l) : k ≫ i' = i ≫ l :=
  SectorHom.ext (congrArg DefectHom.src hu :) (congrArg DefectHom.tgt hu :)
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hu :))
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hl :))
    (hW.natural hW' hb hb' hde hms hp hκl hκr hm₁ hm₂ h₁ h₂)

end Natural

end FieldTheoryResults.ConformalNets

end
