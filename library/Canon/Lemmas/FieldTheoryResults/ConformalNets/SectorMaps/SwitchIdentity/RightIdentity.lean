/-
The switch with a right identity sector.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.UnitLaws
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Flip
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.LeftIdentity
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.Slices
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.SquareWhite
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.Twist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerDewhisker

/-!
# The switch, the left pass and the flips

The switch of a right identity sector with a sector is the left pass of that sector, whiskered and
dewhiskered, between two flips. The inverse of the switch carries slices to slices, and there the
flip operator cancels against the one that the moved quasi-identity leaves behind.

## Main results

* `FieldTheoryResults.ConformalNets.switchIso_rightIdentity`: the compatibility (the variant of [D3-20]).
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard WhiteEmb isUpper_standard)
open SectorObj (upperFunctor lowerFunctor)

variable {op : Operations} {A B C : FiniteNet} {D : Defect A B} {E E' : Defect B C}

/-- **The switch with an upper right identity is made of the left pass and flips.** -/
theorem switchIso_rightIdentity {K : DefectSector E E'} {G : GapShift} {c d e : ℝ → ℝ}
    {hc : IsGapCollapse c} {hd : IsGapCollapse d} {he : IsGapCollapse e}
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hshift : ∀ y ≤ (-1 : ℝ), d y = y + 2 / 3)
    (heshift : ∀ y ≤ (-1 : ℝ), e y = y + 2 / 3)
    {U₀ : (op.middle B).space ≃ₗᵢ[ℂ] (op.vacuum (Defect.identity B)).sector.space}
    (hU₀ : IsGapUnit c c (op.middle B) U₀)
    {ut tt : ∀ {A B : FiniteNet} (D : Defect A B),
      (op.standard D).space ≃ₗᵢ[ℂ] (op.leftUnit D).sector.space}
    (hu : op.IsLeftTwist hc ut) (ht : op.IsLeftTwist hd tt)
    {J : Interval} (j : WhiteEmb J standard) (hj : ∀ t, (j.toFun t : ℝ) = t)
    {m : (B.net.alg J).Elements}
    (hx : ∀ w, ut E w = tt E ((op.standard E).rep (E.net.white j m) w))
    (hx' : ∀ w, ut E' w = tt E' ((op.standard E').rep (E'.net.white j m) w))
    {b : (op.vacuum D).sector.space ≃ₗᵢ[ℂ] (op.rightUnit D).sector.space}
    (hb : IsRightTwist op he b)
    {pI : op.VacuumPresentation D (Defect.identity B)}
    {pJ : op.VacuumPresentation (Defect.identity B) E'}
    {p₁ : op.VacuumPresentation (op.comp D (Defect.identity B)) E'}
    {p₂ : op.VacuumPresentation D (op.comp (Defect.identity B) E')}
    (hp : Operations.IsAssociativeTriple pI pJ p₁ p₂)
    {pD : op.VacuumPresentation D E} {pD' : op.VacuumPresentation D E'}
    {P : (⟨B, C, op.comp (Defect.identity B) E, E',
        op.vertical (op.whiskerLeft (Defect.identity B) K) (op.leftUnit E')⟩ : SectorObj) ≅
      ⟨B, C, op.comp (Defect.identity B) E, E', op.vertical (op.leftUnit E) K⟩}
    (hP : IsLeftPassIso op K U₀ pJ (ut E) (ut E') P)
    {i : (⟨A, C, _, _, op.whiskerRight (op.rightUnit D) E⟩ : SectorObj) ≅
      ⟨A, C, _, _, op.whiskerLeft D (op.leftUnit E)⟩}
    (hi : IsFlipMap G pD b ((op.vacuumIso E).symm.trans (tt E)) (SectorHom.toCLM i.hom))
    {i' : (⟨A, C, _, _, op.whiskerRight (op.rightUnit D) E'⟩ : SectorObj) ≅
      ⟨A, C, _, _, op.whiskerLeft D (op.leftUnit E')⟩}
    (hiu' : upperFunctor.map i'.hom = (op.compAssociator D (Defect.identity B) E').hom)
    (hi' : IsFlipMap G pD' b ((op.vacuumIso E').symm.trans (tt E')) (SectorHom.toCLM i'.hom))
    {m₁ : (⟨A, C, _, _, op.vertical (op.whiskerRight (op.rightUnit D) E)
        (op.whiskerLeft D K)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.whiskerLeft D (op.leftUnit E)) (op.whiskerLeft D K)⟩}
    (hm₁u : upperFunctor.map m₁ = (op.compAssociator D (Defect.identity B) E).hom)
    (hm₁l : lowerFunctor.map m₁ = 𝟙 (⟨A, C, op.comp D E'⟩ : DefectObj))
    (hm₁ : op.IsVerticalValue i.hom (SectorHom.id ⟨A, C, _, _, op.whiskerLeft D K⟩)
      (SectorHom.toCLM m₁))
    {k : (⟨A, C, _, _, op.whiskerLeft D (op.vertical (op.leftUnit E) K)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.whiskerLeft D
        (op.vertical (op.whiskerLeft (Defect.identity B) K) (op.leftUnit E'))⟩}
    (hku : upperFunctor.map k =
      𝟙 (⟨A, C, op.comp D (op.comp (Defect.identity B) E)⟩ : DefectObj))
    (hkl : lowerFunctor.map k = 𝟙 (⟨A, C, op.comp D E'⟩ : DefectObj))
    (hk : IsHorizontalValue (op.leftFusion D (op.vertical (op.leftUnit E) K))
      (op.leftFusion D (op.vertical (op.whiskerLeft (Defect.identity B) K) (op.leftUnit E')))
      (SectorHom.id ⟨A, B, D, D, op.vacuum D⟩) P.inv (SectorHom.toCLM k))
    {m₂ : (⟨A, C, _, _, op.vertical (op.whiskerLeft D (op.whiskerLeft (Defect.identity B) K))
        (op.whiskerLeft D (op.leftUnit E'))⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.whiskerLeft (op.comp D (Defect.identity B)) K)
        (op.whiskerRight (op.rightUnit D) E')⟩}
    (hm₂u : upperFunctor.map m₂ = (op.compAssociator D (Defect.identity B) E).inv)
    (hm₂l : lowerFunctor.map m₂ = 𝟙 (⟨A, C, op.comp D E'⟩ : DefectObj))
    (hm₂ : op.IsVerticalValue (Operations.whiskerCompositeLeft pI K).inv i'.inv
      (SectorHom.toCLM m₂)) :
    m₁ ≫ (Operations.dewhiskerLeft (op.leftUnit E) K pD).inv ≫ k ≫
        (Operations.dewhiskerLeft (op.whiskerLeft (Defect.identity B) K) (op.leftUnit E')
          p₂).hom ≫ m₂ =
      (Operations.switchIso (op.rightUnit D) K pD p₁).hom := by
  obtain ⟨d₁, d₂⟩ := Operations.dewhiskerLeft_boundary (D := D) (op.leftUnit E) K pD
  obtain ⟨d₁, d₂⟩ := map_inv_boundary _ d₁ d₂
  obtain ⟨d₃, d₄⟩ := Operations.dewhiskerLeft_boundary (D := D)
    (op.whiskerLeft (Defect.identity B) K) (op.leftUnit E') p₂
  obtain ⟨s₁, s₂⟩ := Operations.switchIso_boundary (op.rightUnit D) K pD p₁
  refine Operations.sectorHom_eq ?_ ?_ (DFunLike.congr_fun ?_)
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hm₁u, d₁, hku,
      d₃, hm₂u, s₁]
    refine Eq.trans ?_ (op.compAssociator D (Defect.identity B) E).hom_inv_id
    exact congrArg (_ ≫ ·) ((Category.id_comp _).trans ((Category.id_comp _).trans
      (Category.id_comp _)))
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hm₁l, d₂, hkl,
      d₄, hm₂l, s₂]
    exact ((Category.id_comp _).trans ((Category.id_comp _).trans ((Category.id_comp _).trans
      (Category.id_comp _))))
  obtain ⟨α, hα, huα, hur⟩ := hu E
  obtain ⟨β, hβ, huβ, hur'⟩ := hu E'
  obtain ⟨γ, hγ, htγ, -⟩ := ht E
  obtain ⟨δ, hδ, htδ, htr'⟩ := ht E'
  obtain ⟨hxu, hxα⟩ := conversion_of_twists huα htγ hx
  obtain ⟨hxu', hxβ⟩ := conversion_of_twists huβ htδ hx'
  have ha' : IsLeftTwist op hd ((op.vacuumIso E').symm.trans (tt E')) :=
    isLeftTwist_of_standard hδ htδ htr'
  obtain ⟨Ψ, hΨ⟩ := exists_translatedQuasiLeft hU₀.1 hxu hxu' K
  have hΨs := hΨ.commutesSecond hid hU₀ hα hβ hγ hδ hshift hxα hxu' hxβ
  obtain ⟨Ψ₀, R₀, bl, hΨ₀, hR₀, hbl, hblinv, hslice⟩ :=
    exists_leftPassSlice hid hU₀ hur hx hx' hβ huβ hur' hδ hshift htδ ha' hP hΨ
  have hΨ₀s := hΨ₀.commutesSecond hid hU₀ hβ hβ hδ hδ hshift hxβ hxu' hxβ
  have hR₀s := hR₀.comp_gluingWhite B.isConformal (commutesFirst_id _) fun _ => rfl
  obtain ⟨Z, hZf, hbR⟩ := exists_collapseUnitaryRight heshift hb
  obtain ⟨F, T₁, T₂, hF, hT₁, hT₂, hW⟩ := hi
  obtain ⟨F', T₁', T₂', hF', hT₁', hT₂', hW'⟩ := hi'
  obtain ⟨f, rfl, hf⟩ := exists_flipElement hF
  have hbf : CommutesFirst (op.rightUnit D).sector (op.vacuum D).sector
      (b.symm : (op.rightUnit D).sector.space →L[ℂ] (op.vacuum D).sector.space) :=
    commutesFirst_symm (hb.comp_right heshift)
  have hbZ : CommutesFirst (op.vacuum (op.comp D (Defect.identity B))).sector
      (op.rightUnit D).sector ((b : _ →L[ℂ] (op.rightUnit D).sector.space) ∘L
        (Z : _ →L[ℂ] (op.vacuum D).sector.space)) := fun n =>
    ContinuousLinearMap.ext fun v => (congrArg b (DFunLike.congr_fun (hZf n) v)).trans
      (hb.comp_right heshift n (Z v))
  have hZbb : ((b : _ →L[ℂ] (op.rightUnit D).sector.space) ∘L
      (Z : _ →L[ℂ] (op.vacuum D).sector.space)) ∘L
        ((Z.symm : (op.vacuum D).sector.space →L[ℂ]
          (op.vacuum (op.comp D (Defect.identity B))).sector.space) ∘L
          (b.symm : (op.rightUnit D).sector.space →L[ℂ] (op.vacuum D).sector.space)) =
      ContinuousLinearMap.id ℂ (op.rightUnit D).sector.space :=
    ContinuousLinearMap.ext fun v =>
      (congrArg b (Z.apply_symm_apply (b.symm v))).trans (b.apply_symm_apply v)
  -- the maps on the vacuum sectors
  obtain ⟨N, hN⟩ := exists_isPairMap (op.rightFusion (op.rightUnit D) E') p₁ hbR.commutesFirst
    (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  obtain ⟨N₂, hN₂⟩ := exists_isPairMap (op.leftFusion D (op.leftUnit E')) p₂
    (a := ContinuousLinearMap.id ℂ (op.vacuum D).sector.space) (fun _ => rfl) hbl.commutesSecond
  have hΨRs : CommutesSecond (op.vacuum (op.comp (Defect.identity B) E')).sector
      (op.vacuum E').sector ((Ψ₀ : _ →L[ℂ] (op.vacuum E').sector.space) ∘L
        (R₀ : _ →L[ℂ] (op.whiskerLeft (Defect.identity B) (op.vacuum E')).sector.space)) :=
    fun n => ContinuousLinearMap.ext fun v =>
      (congrArg Ψ₀ (DFunLike.congr_fun (hR₀s n) v)).trans (DFunLike.congr_fun (hΨ₀s n) (R₀ v))
  obtain ⟨Pv, hPv⟩ := exists_isPairMap p₂ pD'
    (a := ContinuousLinearMap.id ℂ (op.vacuum D).sector.space) (fun _ => rfl) hΨRs
  obtain ⟨Rv, hRv⟩ := exists_isPairMap p₁ pD' hZf (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  let V₂ := SectorHom.toCLM (op.vacuumFunctor.map
    (op.compAssociator D (Defect.identity B) E').inv)
  let X := V₂ ∘L N₂ ∘L SectorHom.toCLM i'.hom
  have eX : X ∘L SectorHom.toCLM i'.inv = V₂ ∘L N₂ :=
    ContinuousLinearMap.ext fun v => congrArg (fun w => V₂ (N₂ w))
      (DFunLike.congr_fun (congrArg SectorHom.toCLM i'.inv_hom_id) v)
  have hV₂u := (op.vacuumFunctor_map_boundary
    (op.compAssociator D (Defect.identity B) E').inv).1
  have hiu'' : upperFunctor.map i'.inv = (op.compAssociator D (Defect.identity B) E').inv :=
    congrArg Iso.inv (Iso.ext hiu' :
      upperFunctor.mapIso i' = op.compAssociator D (Defect.identity B) E')
  have hXu : ∀ z, X ∘L (op.whiskerRight (op.rightUnit D) E').sector.upper _ isUpper_standard z =
      (op.vacuum (op.comp (op.comp D (Defect.identity B)) E')).sector.upper _ isUpper_standard z
        ∘L X := fun z => ContinuousLinearMap.ext fun v => by
    refine (congrArg (fun w => V₂ (N₂ w))
      (DFunLike.congr_fun (SectorHom.comm_upper i'.hom _ isUpper_standard z) v)).trans ?_
    refine (congrArg V₂ (DFunLike.congr_fun (hN₂.comp_upper (commutesFirst_id _) (fun _ => rfl)
      hbl.comp_rightPart _) _)).trans ?_
    refine (DFunLike.congr_fun (SectorHom.comm_upper (op.vacuumFunctor.map
      (op.compAssociator D (Defect.identity B) E').inv) _ isUpper_standard _) _).trans ?_
    refine congrArg (fun y => (op.vacuum (op.comp (op.comp D (Defect.identity B)) E')).sector.upper
      _ isUpper_standard y (X v)) ?_
    refine (congrArg (fun q : DefectHom _ _ => q.iso.hom standard _) hV₂u).trans ?_
    refine (congrArg (fun q : DefectHom _ _ =>
      (op.compAssociator D (Defect.identity B) E').inv.iso.hom standard (q.iso.hom standard z))
      hiu').trans ?_
    exact congrArg (fun q : DefectHom _ _ => q.iso.hom standard z)
      (op.compAssociator D (Defect.identity B) E').hom_inv_id
  have hNu := hN.comp_upper hbR.commutesFirst hbR.comp_leftPart fun _ => rfl
  have hXY : ∀ v, Pv (SectorHom.toCLM (op.vacuumFunctor.map
      (op.compAssociator D (Defect.identity B) E').hom) (X v)) = F' (Rv (N v)) := fun v => by
    have e₁ : Pv ∘L N₂ = (T₂' : (op.whiskerLeft D (op.leftUnit E')).sector.space →L[ℂ] _) := by
      have h := hPv.comp (commutesFirst_id _) hN₂
      have e : ((Ψ₀ : _ →L[ℂ] (op.vacuum E').sector.space) ∘L
          (R₀ : _ →L[ℂ] (op.whiskerLeft (Defect.identity B) (op.vacuum E')).sector.space)) ∘L bl =
          (((op.vacuumIso E').symm.trans (tt E')).symm :
            (op.leftUnit E').sector.space →L[ℂ] (op.vacuum E').sector.space) :=
        ContinuousLinearMap.ext fun r => by
          obtain ⟨w, rfl⟩ := ((op.vacuumIso E').symm.trans (tt E')).surjective r
          obtain ⟨w, rfl⟩ := Ψ₀.surjective w
          obtain ⟨w, rfl⟩ := R₀.surjective w
          exact (congrArg (fun u => Ψ₀ (R₀ u)) (hblinv w)).trans
            (((op.vacuumIso E').symm.trans (tt E')).symm_apply_apply _).symm
      rw [e, ContinuousLinearMap.id_comp] at h
      exact h.unique (commutesFirst_id _) hT₂'.isPairMap
    have e₂ : Rv ∘L N = (T₁' : (op.whiskerRight (op.rightUnit D) E').sector.space →L[ℂ] _) := by
      have h := hRv.comp hbR.commutesFirst hN
      have e : (Z : _ →L[ℂ] (op.vacuum D).sector.space) ∘L
          ((Z.symm : (op.vacuum D).sector.space →L[ℂ]
          (op.vacuum (op.comp D (Defect.identity B))).sector.space) ∘L
            (b.symm : (op.rightUnit D).sector.space →L[ℂ] (op.vacuum D).sector.space)) =
          (b.symm : (op.rightUnit D).sector.space →L[ℂ] (op.vacuum D).sector.space) :=
        ContinuousLinearMap.ext fun r => Z.apply_symm_apply (b.symm r)
      rw [e, ContinuousLinearMap.id_comp] at h
      exact h.unique hbf hT₁'.isPairMap
    refine (congrArg Pv (DFunLike.congr_fun (congrArg SectorHom.toCLM (op.vacuumFunctor.mapIso
      (op.compAssociator D (Defect.identity B) E')).inv_hom_id)
      (N₂ (SectorHom.toCLM i'.hom v)))).trans ?_
    exact ((DFunLike.congr_fun e₁ _).trans (hW' v)).trans
      (congrArg F' (DFunLike.congr_fun e₂ v).symm)
  -- the test
  obtain ⟨ι, T, hT, hTw⟩ := exists_resolution_whiteEnd K.sector (op.isVacuum_vacuum E)
    B.isConformal E.isDefect isUpper_toWhiteEnd_standard
  have hTs : ∀ n, CommutesSecond K.sector (op.vacuum E).sector (T n) := fun n =>
    IsWhiteEndMap.commutesSecond (hTw n)
  obtain ⟨M, hM, hMres⟩ := exists_isPairMap_resolution (op.leftFusion D K) pD
    (T := fun _ : Unit => ContinuousLinearMap.id ℂ _) (fun _ _ => rfl) hTs
  have hMu := fun n => (hM n).comp_upper (commutesFirst_id _) (fun _ => rfl)
    (IsWhiteEndMap.comp_rightPart (hTw n.2))
  obtain ⟨Q, hQ, hQres⟩ := exists_isSlice_resolution (c := op.verticalFusion
    (op.whiskerRight (op.rightUnit D) E) (op.whiskerLeft D K))
    (op.isBimoduleUnitary_vacuumIso _) hMu
  let d₀ := Operations.dewhiskerLeft (D := D) (op.leftUnit E) K pD
  let d₅ := Operations.dewhiskerLeft (D := D) (op.whiskerLeft (Defect.identity B) K)
    (op.leftUnit E') p₂
  let S := Operations.switchIso (op.rightUnit D) K pD p₁
  refine ContinuousLinearMap.ext fun v => ?_
  let x := SectorHom.toCLM d₀.inv (SectorHom.toCLM m₁ v)
  let r := SectorHom.toCLM d₅.hom (SectorHom.toCLM k x)
  let u := SectorHom.toCLM m₂ r
  suffices h : SectorHom.toCLM S.inv u = v from
    (DFunLike.congr_fun (congrArg SectorHom.toCLM S.inv_hom_id) u).symm.trans
      (congrArg (SectorHom.toCLM S.hom) h)
  refine (hQres (hMres isResolution_one hT)).ext fun n => ?_
  obtain ⟨Vb, hVb⟩ := exists_isSlice (c := op.verticalFusion (op.leftUnit E) K)
    (op.isBimoduleUnitary_vacuumIso E) (IsWhiteEndMap.comp_upper (hTw n.2))
  have hVbs : CommutesSecond (op.vertical (op.leftUnit E) K).sector (op.leftUnit E).sector Vb :=
    fun y => hVb.comp_whiteEnd B.isConformal (op.isBimoduleUnitary_vacuumIso E)
      isUpper_toWhiteEnd_standard (hTw n.2) (B.net.map toGluingWhite y)
  obtain ⟨W, hWb⟩ := exists_isSlice (c := op.verticalFusion
    (op.whiskerLeft (Defect.identity B) K) (op.leftUnit E'))
    (op.isBimoduleUnitary_vacuumIso _) hbl.comp_upper
  have hWs : CommutesSecond (op.vertical (op.whiskerLeft (Defect.identity B) K)
      (op.leftUnit E')).sector (op.whiskerLeft (Defect.identity B) K).sector W := fun y =>
    hWb.comp_whiteEnd B.isConformal (op.isBimoduleUnitary_vacuumIso _)
      isUpper_toWhiteEnd_standard hbl (B.net.map toGluingWhite y)
  obtain ⟨Qa, hQa⟩ := exists_isSlice (c := op.verticalFusion (op.whiskerLeft D (op.leftUnit E))
    (op.whiskerLeft D K)) (op.isBimoduleUnitary_vacuumIso _) (hMu n)
  obtain ⟨PV, hPV⟩ := exists_isPairMap (op.leftFusion D (op.vertical (op.leftUnit E) K))
    (op.leftFusion D (op.leftUnit E)) (a := ContinuousLinearMap.id ℂ (op.vacuum D).sector.space)
    (fun _ => rfl) hVbs
  obtain ⟨PW, hPW⟩ := exists_isPairMap (op.leftFusion D
    (op.vertical (op.whiskerLeft (Defect.identity B) K) (op.leftUnit E')))
    (op.leftFusion D (op.whiskerLeft (Defect.identity B) K))
    (a := ContinuousLinearMap.id ℂ (op.vacuum D).sector.space) (fun _ => rfl) hWs
  obtain ⟨PΨ, hPΨ⟩ := exists_isPairMap (op.leftFusion D (op.whiskerLeft (Defect.identity B) K))
    (op.leftFusion D K) (a := ContinuousLinearMap.id ℂ (op.vacuum D).sector.space) (fun _ => rfl)
    hΨs
  obtain ⟨RK, hRK⟩ := exists_isPairMap (op.leftFusion (op.comp D (Defect.identity B)) K)
    (op.leftFusion D K) hZf (b := ContinuousLinearMap.id ℂ K.sector.space) fun _ => rfl
  obtain ⟨P₂, hP₂⟩ := exists_isPairMap (op.leftFusion (op.comp D (Defect.identity B)) K)
    (op.rightFusion (op.rightUnit D) E) hbZ (hTs n.2)
  obtain ⟨QY, hQY⟩ := exists_isSlice (c := op.verticalFusion
    (op.whiskerLeft (op.comp D (Defect.identity B)) K) (op.whiskerRight (op.rightUnit D) E'))
    (op.isBimoduleUnitary_vacuumIso _) hNu
  obtain ⟨QX, hQX⟩ := exists_isSlice (c := op.verticalFusion
    (op.whiskerLeft (op.comp D (Defect.identity B)) K) (op.whiskerRight (op.rightUnit D) E'))
    (op.isBimoduleUnitary_vacuumIso _) hXu
  obtain ⟨Q₂, hQ₂⟩ := exists_isSlice (c := op.verticalFusion
    (op.whiskerLeft D (op.whiskerLeft (Defect.identity B) K))
    (op.whiskerLeft D (op.leftUnit E'))) (op.isBimoduleUnitary_vacuumIso _)
    (hN₂.comp_upper (commutesFirst_id _) (fun _ => rfl) hbl.comp_rightPart)
  obtain ⟨-, hA₂, -⟩ := (Operations.exists_whiskerCompositeLeft pI K).choose_spec
  have hA₂' : lowerFunctor.map (Operations.whiskerCompositeLeft pI K).inv =
      (op.compAssociator D (Defect.identity B) E').inv :=
    congrArg Iso.inv (Iso.ext hA₂ :
      lowerFunctor.mapIso (Operations.whiskerCompositeLeft pI K) =
        op.compAssociator D (Defect.identity B) E')
  -- the two sides
  have eS : Q n ∘L SectorHom.toCLM S.inv = P₂ ∘L QY :=
    Operations.switchIso_slice_inv hbR (hTw n.2) hZbb (hM n) (hQ n) hN hQY hP₂
  have eQ₁ : Qa ∘L SectorHom.toCLM m₁ = SectorHom.toCLM i.hom ∘L Q n :=
    hm₁.comp_slice rfl (ContinuousLinearMap.ext fun v => (DFunLike.congr_fun
      (congrArg SectorHom.toCLM (op.vacuumFunctor.map_id (⟨A, C, op.comp D E⟩ : DefectObj)))
      (M n v)).symm) (hQ n) hQa
  have eQ₂ : QX ∘L SectorHom.toCLM m₂ =
      SectorHom.toCLM (Operations.whiskerCompositeLeft pI K).inv ∘L Q₂ :=
    hm₂.comp_slice hiu'' eX hQ₂ hQX
  have ek : T₂ (PV x) = M n (PΨ (PW (SectorHom.toCLM k x))) := by
    have hks : SectorHom.src P.inv = NetIso.id B.net :=
      congrArg DefectHom.src (map_inv_boundary P hP.1 hP.2.1).1
    have h := hT₂.isPairMap.comp (commutesFirst_id _) hPV
    have h' := (((hM n).comp (commutesFirst_id _) hPΨ).comp (commutesFirst_id _) hPW).comp
      (commutesFirst_id _) (hk.isPairMap hks)
    have e : (((op.vacuumIso E).symm.trans (tt E)).symm :
          (op.leftUnit E).sector.space →L[ℂ] (op.vacuum E).sector.space) ∘L Vb =
        ((T n.2 ∘L (Ψ : _ →L[ℂ] K.sector.space)) ∘L W) ∘L SectorHom.toCLM P.inv :=
      ContinuousLinearMap.ext fun z =>
        (congrArg (fun w => ((op.vacuumIso E).symm.trans (tt E)).symm (Vb w))
          (DFunLike.congr_fun (congrArg SectorHom.toCLM P.inv_hom_id) z).symm).trans
        ((congrArg ((op.vacuumIso E).symm.trans (tt E)).symm
          (hslice (hTw n.2) hVb hWb (SectorHom.toCLM P.inv z))).trans
          (((op.vacuumIso E).symm.trans (tt E)).symm_apply_apply _))
    rw [e] at h
    simp only [ContinuousLinearMap.comp_id] at h h'
    exact DFunLike.congr_fun (h.unique (commutesFirst_id _) h') x
  have eR : ∀ w, T₁ (P₂ w) = M n (RK w) := fun w => by
    have h := hT₁.isPairMap.comp hbZ hP₂
    have h' := (hM n).comp hZf hRK
    have e : (b.symm : (op.rightUnit D).sector.space →L[ℂ] (op.vacuum D).sector.space) ∘L
        ((b : _ →L[ℂ] (op.rightUnit D).sector.space) ∘L
          (Z : (op.vacuum (op.comp D (Defect.identity B))).sector.space →L[ℂ]
            (op.vacuum D).sector.space)) =
        (Z : (op.vacuum (op.comp D (Defect.identity B))).sector.space →L[ℂ]
            (op.vacuum D).sector.space) :=
      ContinuousLinearMap.ext fun v => b.symm_apply_apply (Z v)
    rw [e] at h
    simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at h'
    exact DFunLike.congr_fun (h.unique hZf h') w
  have key : ∀ z, PΨ (SectorHom.toCLM (Operations.whiskerCompositeLeft pI K).hom (QX z)) =
      (op.whiskerLeft D K).sector.upper _ isUpper_standard f (RK (QY z)) := fun z =>
    DFunLike.congr_fun
    ((op.verticalFusion (op.whiskerLeft (op.comp D (Defect.identity B)) K)
      (op.whiskerRight (op.rightUnit D) E')).ext_tmul
      (P := PΨ ∘L SectorHom.toCLM (Operations.whiskerCompositeLeft pI K).hom ∘L QX)
      (Q := (op.whiskerLeft D K).sector.upper _ isUpper_standard f ∘L RK ∘L QY) fun ξ η =>
      (congrArg (fun w => PΨ (SectorHom.toCLM (Operations.whiskerCompositeLeft pI K).hom w))
        (hQX ξ η)).trans
      ((flipQuasiLeft_eq hp hU₀ j hj hΨ hΨ₀ hR₀ hF' (hf _) hPΨ hPv hZf hRK hRv hXu hNu hXY
        ξ η).trans (congrArg (fun w => (op.whiskerLeft D K).sector.upper _ isUpper_standard f
          (RK w)) (hQY ξ η)).symm)) z
  have er : PW (SectorHom.toCLM k x) =
      SectorHom.toCLM (Operations.whiskerCompositeLeft pI K).hom (QX u) :=
    (DFunLike.congr_fun (Operations.dewhiskerLeft_slice hbl hWb hN₂ hPW hQ₂) _).symm.trans
      (((congrArg (SectorHom.toCLM (Operations.whiskerCompositeLeft pI K).hom)
        (DFunLike.congr_fun eQ₂ r)).trans (DFunLike.congr_fun (congrArg SectorHom.toCLM
          (Operations.whiskerCompositeLeft pI K).inv_hom_id) (Q₂ r))).symm)
  have ev : SectorHom.toCLM i.hom (Q n v) = PV x :=
    (DFunLike.congr_fun eQ₁ v).symm.trans ((congrArg Qa
      (DFunLike.congr_fun (congrArg SectorHom.toCLM d₀.inv_hom_id)
        (SectorHom.toCLM m₁ v)).symm).trans
      (DFunLike.congr_fun (Operations.dewhiskerLeft_slice (hTw n.2) hVb (hM n) hPV hQa) x))
  refine (DFunLike.congr_fun eS u).trans (T₁.injective ((eR _).trans
    ((Unitary.linearIsometryEquiv ⟨_, hF.mem_unitary⟩).injective ?_)))
  refine ((DFunLike.congr_fun (hMu n f) _).symm.trans ?_).trans (hW (Q n v))
  exact ((congrArg (M n) (key u)).symm.trans ((congrArg (fun w => M n (PΨ w)) er).symm.trans
    ek.symm)).trans (congrArg T₂ ev.symm)

end FieldTheoryResults.ConformalNets

end
