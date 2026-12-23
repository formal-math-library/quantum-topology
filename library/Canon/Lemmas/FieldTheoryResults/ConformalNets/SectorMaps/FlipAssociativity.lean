/-
The flip commutes with identity expansions and associators.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Flip
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FlipExtension
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityExpansion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityExpansionRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TripleTransfer

/-!
# Flips and associators

For associative presentations of fused vacuum sectors a flip whiskered by a third defect, followed
by the associator and an identity expansion, is the flip in which the third defect is composed
with its neighbour: read on the vacuum sector of the three defects both are the flip operator of
one junction.

## Main results

* `FieldTheoryResults.ConformalNets.flip_assoc_left`: the third defect on the right.
* `FieldTheoryResults.ConformalNets.flip_assoc_right`: the third defect on the left.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {O : Operations} {A B C N : FiniteNet} {D : Defect A B} {E : Defect B C}
  {F : Defect C N} {cDE : O.VacuumPresentation D E} {cEF : O.VacuumPresentation E F}
  {c₁ : O.VacuumPresentation (O.comp D E) F} {c₂ : O.VacuumPresentation D (O.comp E F)}

/-- The identity is a transfer of a fusion to itself. -/
theorem isFusionTransfer_refl {A B C : Net} {D₁ E₁ : BicolouredNet A B}
    {D₂ E₂ : BicolouredNet B C} {F₁ F₂ : BicolouredNet A C}
    {S : StandardForm (B.alg gluingInterval).alg} {φ : BicolouredNet.Fusion D₁ D₂ F₁}
    {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {H : Sector D₁ E₁} {K : Sector D₂ E₂}
    {L : Sector F₁ F₂} (c : HorizontalFusion S φ ψ H K L) :
    IsFusionTransfer c c (LinearIsometryEquiv.refl ℂ _) (LinearIsometryEquiv.refl ℂ _)
      (LinearIsometryEquiv.refl ℂ _) := fun η ξ x h => by
  obtain rfl : ξ = η := Subtype.ext (ContinuousLinearMap.ext h)
  rfl

/-- The transfer of a left identity whisker is the identity expansion without its last twist. -/
theorem IsLeftIdentityExpansion.eq_transfer {c : ℝ → ℝ} {hc : IsGapCollapse c}
    {p : O.VacuumPresentation D E}
    {a : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space} (ha : IsLeftTwist O hc a)
    {a₂ : (O.vacuum (O.comp D E)).sector.space ≃ₗᵢ[ℂ] (O.leftUnit (O.comp D E)).sector.space}
    {W : (O.whiskerRight (O.leftUnit D) E).sector.space →L[ℂ]
      (O.leftUnit (O.comp D E)).sector.space}
    (hW : IsLeftIdentityExpansion p a a₂ W) {T}
    (hT : IsFusionTransfer (O.rightFusion (O.leftUnit D) E) p a (LinearIsometryEquiv.refl ℂ _) T)
    (v : (O.whiskerRight (O.leftUnit D) E).sector.space) : W v = a₂ (T v) := by
  let r := O.rightFusion (O.leftUnit D) E
  let L : r.product.toBimodule.space →L[ℂ] (O.whiskerRight (O.leftUnit D) E).sector.space :=
    r.iso.toContinuousLinearEquiv
  have key : W ∘L L = ((a₂.toContinuousLinearEquiv : (O.vacuum (O.comp D E)).sector.space →L[ℂ]
      (O.leftUnit (O.comp D E)).sector.space) ∘L (T.toContinuousLinearEquiv :
        (O.whiskerRight (O.leftUnit D) E).sector.space →L[ℂ] _)) ∘L L :=
    r.product.ext_tmul fun ξ x => by
      obtain ⟨η, hη⟩ := exists_boundedVector_transfer (a := a.symm)
        (fun n w => a.injective ((a.apply_symm_apply _).trans
          ((congrArg ((O.leftUnit D).sector.firstBimodule.right n).unop
            (a.apply_symm_apply w)).symm.trans (ha.comp_right n (a.symm w)).symm))) ξ
      have hξ : ∀ w, ξ.1 w = a (η.1 w) := fun w =>
        ((congrArg a (hη w)).trans (a.apply_symm_apply _)).symm
      exact (hW η ξ x hξ).trans (congrArg a₂ (hT η ξ x hξ)).symm
  obtain ⟨w, rfl⟩ := r.iso.surjective v
  exact DFunLike.congr_fun key w

/-- The transfer of a right identity whisker is the identity expansion without its last twist. -/
theorem IsRightIdentityExpansion.eq_transfer {p : O.VacuumPresentation D E}
    {b : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.rightUnit E).sector.space}
    {b₂ : (O.vacuum (O.comp D E)).sector.space ≃ₗᵢ[ℂ] (O.rightUnit (O.comp D E)).sector.space}
    {W : (O.whiskerLeft D (O.rightUnit E)).sector.space →L[ℂ]
      (O.rightUnit (O.comp D E)).sector.space}
    (hW : IsRightIdentityExpansion p b b₂ W) {T}
    (hT : IsFusionTransfer (O.leftFusion D (O.rightUnit E)) p (LinearIsometryEquiv.refl ℂ _) b T)
    (v : (O.whiskerLeft D (O.rightUnit E)).sector.space) : W v = b₂ (T v) := by
  let l := O.leftFusion D (O.rightUnit E)
  let L : l.product.toBimodule.space →L[ℂ] (O.whiskerLeft D (O.rightUnit E)).sector.space :=
    l.iso.toContinuousLinearEquiv
  have key : W ∘L L = ((b₂.toContinuousLinearEquiv : (O.vacuum (O.comp D E)).sector.space →L[ℂ]
      (O.rightUnit (O.comp D E)).sector.space) ∘L (T.toContinuousLinearEquiv :
        (O.whiskerLeft D (O.rightUnit E)).sector.space →L[ℂ] _)) ∘L L :=
    l.product.ext_tmul fun ξ y => by
      obtain ⟨x, rfl⟩ := b.surjective y
      exact (hW ξ x).trans (congrArg b₂ (hT ξ ξ x fun _ => rfl)).symm
  obtain ⟨w, rfl⟩ := l.iso.surjective v
  exact DFunLike.congr_fun key w

/-- **[D3-26]: a flip and a defect on the right.** -/
theorem flip_assoc_left (G : GapShift) (hc : Operations.IsAssociativeTriple cDE cEF c₁ c₂)
    {b : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
    (hb : IsRightTwist O G.isGapCollapse_right b)
    {a : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space}
    (ha : IsLeftTwist O G.isGapCollapse_left a)
    {a₂ : (O.vacuum (O.comp E F)).sector.space ≃ₗᵢ[ℂ] (O.leftUnit (O.comp E F)).sector.space}
    {i : (⟨A, C, _, _, O.whiskerRight (O.rightUnit D) E⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.whiskerLeft D (O.leftUnit E)⟩}
    (hi : IsFlipMap G cDE b a (SectorHom.toCLM i))
    {i' : (⟨A, N, _, _, O.whiskerRight (O.rightUnit D) (O.comp E F)⟩ : SectorObj) ⟶
      ⟨A, N, _, _, O.whiskerLeft D (O.leftUnit (O.comp E F))⟩}
    (hi₁ : SectorObj.upperFunctor.map i' =
      (O.compAssociator D (Defect.identity B) (O.comp E F)).hom)
    (hi₂ : SectorObj.lowerFunctor.map i' = 𝟙 (⟨A, N, O.comp D (O.comp E F)⟩ : DefectObj))
    (hi' : IsFlipMap G c₂ b a₂ (SectorHom.toCLM i'))
    {x : (⟨B, N, _, _, O.whiskerRight (O.leftUnit E) F⟩ : SectorObj) ⟶
      ⟨B, N, _, _, O.leftUnit (O.comp E F)⟩}
    (hxs : SectorHom.src x = NetIso.id B.net)
    (hx : IsLeftIdentityExpansion cEF a a₂ (SectorHom.toCLM x))
    {k : (⟨A, N, _, _, O.whiskerRight (O.whiskerRight (O.rightUnit D) E) F⟩ : SectorObj) ⟶
      ⟨A, N, _, _, O.whiskerRight (O.whiskerLeft D (O.leftUnit E)) F⟩}
    (hk₁ : Operations.IsFusedFirst O (O.compAssociator D (Defect.identity B) E).hom F
      (SectorObj.upperFunctor.map k))
    (hk₂ : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, N, O.comp (O.comp D E) F⟩ : DefectObj))
    (hk : IsHorizontalValue (O.rightFusion (O.whiskerRight (O.rightUnit D) E) F)
      (O.rightFusion (O.whiskerLeft D (O.leftUnit E)) F) i
      (SectorHom.id ⟨C, N, F, F, O.vacuum F⟩) (SectorHom.toCLM k))
    {l : (⟨A, N, _, _, O.whiskerLeft D (O.whiskerRight (O.leftUnit E) F)⟩ : SectorObj) ⟶
      ⟨A, N, _, _, O.whiskerLeft D (O.leftUnit (O.comp E F))⟩}
    (hl₁ : Operations.IsFusedSecond O D (O.compAssociator (Defect.identity B) E F).hom
      (SectorObj.upperFunctor.map l))
    (hl₂ : SectorObj.lowerFunctor.map l = 𝟙 (⟨A, N, O.comp D (O.comp E F)⟩ : DefectObj))
    (hl : IsHorizontalValue (O.leftFusion D (O.whiskerRight (O.leftUnit E) F))
      (O.leftFusion D (O.leftUnit (O.comp E F))) (SectorHom.id ⟨A, B, D, D, O.vacuum D⟩) x
      (SectorHom.toCLM l)) :
    k ≫ (O.whiskerAssociator D (O.leftUnit E) F).hom ≫ l =
      (Operations.whiskerCompositeRight (O.rightUnit D) cEF).hom ≫ i' := by
  obtain ⟨w₁, w₂, hW⟩ := (O.exists_whiskerAssociator D (O.leftUnit E) F).choose_spec
  obtain ⟨u₁, u₂, hU⟩ :=
    (Operations.exists_whiskerCompositeRight (O.rightUnit D) cEF).choose_spec
  obtain ⟨T, T₁, T₂, hT, hT₁, hT₂, hiv⟩ := hi
  obtain ⟨T', T₁', T₂', hT', hT₁', hT₂', hiv'⟩ := hi'
  have hb₀ := hb.comp_right fun _ hy => G.right_translation hy
  have ha₀ := ha.comp_left fun _ hy => G.left_translation hy
  have hB₁ := hT₁.comp_gluingBlack hb₀ C.isConformal fun _ _ => rfl
  have hB₂ := hT₂.comp_gluingBlack (fun _ _ => rfl) C.isConformal ha.comp_right
  obtain ⟨Γ₁, hΓ₁⟩ := exists_fusionTransfer (O.rightFusion (O.whiskerRight (O.rightUnit D) E) F)
    c₁ (a := T₁.symm) (b := LinearIsometryEquiv.refl ℂ (O.vacuum F).sector.space) hB₁
    fun _ _ => rfl
  obtain ⟨Γ₂, hΓ₂⟩ := exists_fusionTransfer (O.rightFusion (O.whiskerLeft D (O.leftUnit E)) F)
    c₁ (a := T₂.symm) (b := LinearIsometryEquiv.refl ℂ (O.vacuum F).sector.space) hB₂
    fun _ _ => rfl
  obtain ⟨T₃, hT₃⟩ := exists_fusionTransfer (O.rightFusion (O.leftUnit E) F) cEF ha.comp_right
    (b := LinearIsometryEquiv.refl ℂ (O.vacuum F).sector.space) fun _ _ => rfl
  obtain ⟨Γ₃, hΓ₃⟩ := exists_fusionTransfer (O.leftFusion D (O.whiskerRight (O.leftUnit E) F))
    c₂ (a := LinearIsometryEquiv.refl ℂ (O.vacuum D).sector.space) (fun _ _ => rfl)
    (hT₃.comp_gluingWhite ha.comp_right B.isConformal ha₀)
  obtain ⟨K, hK, hext⟩ := exists_flipExtension_right G hT c₁
  -- the whiskered flip is the extended flip operator
  have ek : ∀ v, Γ₂ (SectorHom.toCLM k v) = K (Γ₁ v) :=
    hΓ₁.natural hΓ₂ hB₁ hB₂
      (fun v => T₂.injective (((hiv _).trans (congrArg T (T₁.apply_symm_apply v))).trans
        (T₂.apply_symm_apply _).symm))
      (fun _ => rfl) hk hK
  -- the whiskered expansion is the transfer
  have el : ∀ v, T₂' (SectorHom.toCLM l v) = Γ₃ v :=
    hΓ₃.natural hT₂' (fun _ _ => rfl) (fun _ _ => rfl)
      (f₀ := ContinuousLinearMap.id ℂ _) (fun _ => rfl) (g₀ := ContinuousLinearMap.id ℂ _)
      (fun v => (hx.eq_transfer ha hT₃ _).trans (congrArg a₂ (T₃.apply_symm_apply v)))
      (by unfold IsHorizontalValue at hl; rw [hxs] at hl; exact hl)
      (isConnesFusionMap_id c₂.product c₂.iso)
  have ew := hW.transfer hc (fun _ _ => rfl) ha.comp_right hT₂ hT₃ hΓ₂ hΓ₃
  have eu := hU.transfer hc hb₀ (fun _ _ => rfl) hT₁ (isFusionTransfer_refl cEF) hΓ₁ hT₁'
  have hu : SectorObj.upperFunctor.map k ≫
      SectorObj.upperFunctor.map (O.whiskerAssociator D (O.leftUnit E) F).hom ≫
        SectorObj.upperFunctor.map l =
      SectorObj.upperFunctor.map (Operations.whiskerCompositeRight (O.rightUnit D) cEF).hom ≫
        SectorObj.upperFunctor.map i' :=
    (congrArg (fun q => _ ≫ q ≫ _) w₁).trans
      ((Operations.compAssociator_pentagon hk₁ hl₁).symm.trans
        (congrArg₂ (· ≫ ·) u₁ hi₁).symm)
  have hd : SectorObj.lowerFunctor.map k ≫
      SectorObj.lowerFunctor.map (O.whiskerAssociator D (O.leftUnit E) F).hom ≫
        SectorObj.lowerFunctor.map l =
      SectorObj.lowerFunctor.map (Operations.whiskerCompositeRight (O.rightUnit D) cEF).hom ≫
        SectorObj.lowerFunctor.map i' :=
    (congrArg₂ (· ≫ ·) hk₂ (congrArg₂ (· ≫ ·) w₂ hl₂)).trans
      (((Category.id_comp _).trans (Category.comp_id _)).trans
        ((congrArg₂ (· ≫ ·) u₂ hi₂).trans (Category.comp_id _)).symm)
  refine SectorHom.ext (congrArg DefectHom.src hu :) (congrArg DefectHom.tgt hu :)
    (fun I y => (congrArg (fun q : DefectHom _ _ => q.iso.hom I y) hu :))
    (fun I y => (congrArg (fun q : DefectHom _ _ => q.iso.hom I y) hd :))
    (ContinuousLinearMap.ext fun v => T₂'.injective ?_)
  exact ((el _).trans (ew _)).trans ((congrArg (SectorHom.toCLM (O.vacuumFunctor.map
      (O.compAssociator D E F).hom)) (ek v)).trans
    ((hext hT' _).trans ((congrArg T' (eu v).symm).trans (hiv' _).symm)))

/-- **The variant of [D3-26]: a flip and a defect on the left.** -/
theorem flip_assoc_right (G : GapShift) (hc : Operations.IsAssociativeTriple cDE cEF c₁ c₂)
    {b : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.rightUnit E).sector.space}
    (hb : IsRightTwist O G.isGapCollapse_right b)
    {b₂ : (O.vacuum (O.comp D E)).sector.space ≃ₗᵢ[ℂ] (O.rightUnit (O.comp D E)).sector.space}
    (hb₂ : IsRightTwist O G.isGapCollapse_right b₂)
    {a : (O.vacuum F).sector.space ≃ₗᵢ[ℂ] (O.leftUnit F).sector.space}
    {i : (⟨B, N, _, _, O.whiskerRight (O.rightUnit E) F⟩ : SectorObj) ⟶
      ⟨B, N, _, _, O.whiskerLeft E (O.leftUnit F)⟩}
    (his : SectorHom.src i = NetIso.id B.net)
    (hi : IsFlipMap G cEF b a (SectorHom.toCLM i))
    {i' : (⟨A, N, _, _, O.whiskerRight (O.rightUnit (O.comp D E)) F⟩ : SectorObj) ⟶
      ⟨A, N, _, _, O.whiskerLeft (O.comp D E) (O.leftUnit F)⟩}
    (hi₁ : SectorObj.upperFunctor.map i' =
      (O.compAssociator (O.comp D E) (Defect.identity C) F).hom)
    (hi₂ : SectorObj.lowerFunctor.map i' = 𝟙 (⟨A, N, O.comp (O.comp D E) F⟩ : DefectObj))
    (hi' : IsFlipMap G c₁ b₂ a (SectorHom.toCLM i'))
    {x : (⟨A, C, _, _, O.whiskerLeft D (O.rightUnit E)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.rightUnit (O.comp D E)⟩}
    (hx : IsRightIdentityExpansion cDE b b₂ (SectorHom.toCLM x))
    {k : (⟨A, N, _, _, O.whiskerRight (O.whiskerLeft D (O.rightUnit E)) F⟩ : SectorObj) ≅
      ⟨A, N, _, _, O.whiskerRight (O.rightUnit (O.comp D E)) F⟩}
    (hk₁ : Operations.IsFusedFirst O (O.compAssociator D E (Defect.identity C)).hom F
      (SectorObj.upperFunctor.map k.inv))
    (hk₂ : SectorObj.lowerFunctor.map k.hom = 𝟙 (⟨A, N, O.comp (O.comp D E) F⟩ : DefectObj))
    (hk : IsHorizontalValue (O.rightFusion (O.whiskerLeft D (O.rightUnit E)) F)
      (O.rightFusion (O.rightUnit (O.comp D E)) F) x (SectorHom.id ⟨C, N, F, F, O.vacuum F⟩)
      (SectorHom.toCLM k.hom))
    {l : (⟨A, N, _, _, O.whiskerLeft D (O.whiskerRight (O.rightUnit E) F)⟩ : SectorObj) ⟶
      ⟨A, N, _, _, O.whiskerLeft D (O.whiskerLeft E (O.leftUnit F))⟩}
    (hl₁ : Operations.IsFusedSecond O D (O.compAssociator E (Defect.identity C) F).hom
      (SectorObj.upperFunctor.map l))
    (hl₂ : SectorObj.lowerFunctor.map l = 𝟙 (⟨A, N, O.comp D (O.comp E F)⟩ : DefectObj))
    (hl : IsHorizontalValue (O.leftFusion D (O.whiskerRight (O.rightUnit E) F))
      (O.leftFusion D (O.whiskerLeft E (O.leftUnit F))) (SectorHom.id ⟨A, B, D, D, O.vacuum D⟩) i
      (SectorHom.toCLM l)) :
    k.hom ≫ i' ≫ (Operations.whiskerCompositeLeft cDE (O.leftUnit F)).hom =
      (O.whiskerAssociator D (O.rightUnit E) F).hom ≫ l := by
  obtain ⟨w₁, w₂, hW⟩ := (O.exists_whiskerAssociator D (O.rightUnit E) F).choose_spec
  obtain ⟨u₁, u₂, hU⟩ := (Operations.exists_whiskerCompositeLeft cDE (O.leftUnit F)).choose_spec
  obtain ⟨T, T₁, T₂, hT, hT₁, hT₂, hiv⟩ := hi
  obtain ⟨T', T₁', T₂', hT', hT₁', hT₂', hiv'⟩ := hi'
  have hb₀ := hb.comp_right fun _ hy => G.right_translation hy
  have hb₂' := hb₂.comp_right fun _ hy => G.right_translation hy
  have hW₁ := hT₁.comp_gluingWhite hb₀ B.isConformal hb.comp_left
  have hW₂ := hT₂.comp_gluingWhite (fun _ _ => rfl) B.isConformal fun _ _ => rfl
  obtain ⟨T₃, hT₃⟩ := exists_fusionTransfer (O.leftFusion D (O.rightUnit E)) cDE
    (a := LinearIsometryEquiv.refl ℂ (O.vacuum D).sector.space) (fun _ _ => rfl) hb.comp_left
  have hB₃ := hT₃.comp_gluingBlack (fun _ _ => rfl) C.isConformal hb₀
  obtain ⟨Γ₁, hΓ₁⟩ := exists_fusionTransfer (O.rightFusion (O.whiskerLeft D (O.rightUnit E)) F)
    c₁ (a := T₃.symm) (b := LinearIsometryEquiv.refl ℂ (O.vacuum F).sector.space) hB₃
    fun _ _ => rfl
  obtain ⟨Γ₂, hΓ₂⟩ := exists_fusionTransfer (O.leftFusion D (O.whiskerRight (O.rightUnit E) F))
    c₂ (a := LinearIsometryEquiv.refl ℂ (O.vacuum D).sector.space) (fun _ _ => rfl) hW₁
  obtain ⟨Γ₃, hΓ₃⟩ := exists_fusionTransfer (O.leftFusion D (O.whiskerLeft E (O.leftUnit F)))
    c₂ (a := LinearIsometryEquiv.refl ℂ (O.vacuum D).sector.space) (fun _ _ => rfl) hW₂
  obtain ⟨K, hK, hext⟩ := exists_flipExtension_left G hT c₂
  -- the whiskered flip is the extended flip operator
  have el : ∀ v, Γ₃ (SectorHom.toCLM l v) = K (Γ₂ v) :=
    hΓ₂.natural hΓ₃ (fun _ _ => rfl) (fun _ _ => rfl)
      (f₀ := ContinuousLinearMap.id ℂ _) (fun _ => rfl)
      (fun v => T₂.injective (((hiv _).trans (congrArg T (T₁.apply_symm_apply v))).trans
        (T₂.apply_symm_apply _).symm))
      (by unfold IsHorizontalValue at hl; rw [his] at hl; exact hl) hK
  -- the whiskered expansion is the transfer
  have ek : ∀ v, T₁' (SectorHom.toCLM k.hom v) = Γ₁ v :=
    hΓ₁.natural hT₁' hB₃ hb₂' (f₀ := ContinuousLinearMap.id ℂ _)
      (fun v => (hx.eq_transfer hT₃ _).trans (congrArg b₂ (T₃.apply_symm_apply v)))
      (g₀ := ContinuousLinearMap.id ℂ _) (fun _ => rfl) hk
      (isConnesFusionMap_id c₁.product c₁.iso)
  have ew := hW.transfer hc (fun _ _ => rfl) hb₀ hT₃ hT₁ hΓ₁ hΓ₂
  have eu := hU.transfer hc (fun _ _ => rfl) (fun _ _ => rfl) (isFusionTransfer_refl cDE) hT₂
    hT₂' hΓ₃
  have hu : SectorObj.upperFunctor.map k.hom ≫ SectorObj.upperFunctor.map i' ≫
      SectorObj.upperFunctor.map (Operations.whiskerCompositeLeft cDE (O.leftUnit F)).hom =
      SectorObj.upperFunctor.map (O.whiskerAssociator D (O.rightUnit E) F).hom ≫
        SectorObj.upperFunctor.map l := by
    have h : SectorObj.upperFunctor.map i' ≫
        SectorObj.upperFunctor.map (Operations.whiskerCompositeLeft cDE (O.leftUnit F)).hom =
        (SectorObj.upperFunctor.mapIso k).inv ≫
          SectorObj.upperFunctor.map (O.whiskerAssociator D (O.rightUnit E) F).hom ≫
            SectorObj.upperFunctor.map l :=
      (congrArg₂ (· ≫ ·) hi₁ u₁).trans ((Operations.compAssociator_pentagon hk₁ hl₁).trans
        (congrArg (fun q => _ ≫ q ≫ _) w₁).symm)
    exact (congrArg ((SectorObj.upperFunctor.mapIso k).hom ≫ ·) h).trans
      ((SectorObj.upperFunctor.mapIso k).hom_inv_id_assoc _)
  have hd : SectorObj.lowerFunctor.map k.hom ≫ SectorObj.lowerFunctor.map i' ≫
      SectorObj.lowerFunctor.map (Operations.whiskerCompositeLeft cDE (O.leftUnit F)).hom =
      SectorObj.lowerFunctor.map (O.whiskerAssociator D (O.rightUnit E) F).hom ≫
        SectorObj.lowerFunctor.map l :=
    (congrArg₂ (· ≫ ·) hk₂ (congrArg₂ (· ≫ ·) hi₂ u₂)).trans
      (((Category.id_comp _).trans (Category.id_comp _)).trans
        ((congrArg₂ (· ≫ ·) w₂ hl₂).trans (Category.comp_id _)).symm)
  refine SectorHom.ext (congrArg DefectHom.src hu :) (congrArg DefectHom.tgt hu :)
    (fun I y => (congrArg (fun q : DefectHom _ _ => q.iso.hom I y) hu :))
    (fun I y => (congrArg (fun q : DefectHom _ _ => q.iso.hom I y) hd :))
    (ContinuousLinearMap.ext fun v => Γ₃.injective ?_)
  exact (eu _).trans ((congrArg (SectorHom.toCLM (O.vacuumFunctor.map
      (O.compAssociator D E F).hom)) ((hiv' _).trans (congrArg T' (ek v)))).trans
    ((hext hT' _).trans ((congrArg K (ew v).symm).trans (el _).symm)))

end FieldTheoryResults.ConformalNets

end
