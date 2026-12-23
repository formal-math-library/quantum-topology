/-
The switch with a left identity sector.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.UnitLaws
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Flip
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.Slices
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.Square
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.Twist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerDewhisker

/-!
# The switch and the flips

The switch of a sector with a left identity sector is the right pass of that sector, whiskered and
dewhiskered, between two flips. Tested by a slice, both are fused maps of the test with maps of
the vacuum sectors: the pass gives the moved quasi-identity, the flips the flip operator, and on
the vacuum sectors the two sides are the transfers along the twists.

## Main results

* `FieldTheoryResults.ConformalNets.IsFusionTransfer.isPairMap`: a transfer is a fused map.
* `FieldTheoryResults.ConformalNets.switchIso_leftIdentity`: the compatibility ([D3-20]).
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

section

variable {A B C : Net} {D₁ E₁ D₁' E₁' : BicolouredNet A B} {D₂ E₂ D₂' E₂' : BicolouredNet B C}
  {F₁ F₂ F₁' F₂' : BicolouredNet A C} {S : StandardForm (B.alg gluingInterval).alg}
  {φ : BicolouredNet.Fusion D₁ D₂ F₁} {ψ : BicolouredNet.Fusion E₁ E₂ F₂}
  {φ' : BicolouredNet.Fusion D₁' D₂' F₁'} {ψ' : BicolouredNet.Fusion E₁' E₂' F₂'}
  {H : Sector D₁ E₁} {K : Sector D₂ E₂} {L : Sector F₁ F₂} {H' : Sector D₁' E₁'}
  {K' : Sector D₂' E₂'} {L' : Sector F₁' F₂'} {c : HorizontalFusion S φ ψ H K L}
  {p : HorizontalFusion S φ' ψ' H' K' L'} {a : H'.space ≃ₗᵢ[ℂ] H.space}
  {b : K'.space ≃ₗᵢ[ℂ] K.space} {T : L.space ≃ₗᵢ[ℂ] L'.space}

/-- A transfer is the fused map of the inverses of its unitaries. -/
theorem IsFusionTransfer.isPairMap (hT : IsFusionTransfer c p a b T) :
    IsPairMap c p (a.symm : H.space →L[ℂ] H'.space) (b.symm : K.space →L[ℂ] K'.space)
      (T : L.space →L[ℂ] L'.space) := fun ξ ξ' η e => by
  refine p.iso.symm_apply_eq.2 ?_
  refine Eq.trans ?_ (hT ξ' ξ (b.symm η) fun v => ?_)
  · exact congrArg (fun w => T (c.iso (c.product.tmul ξ w))) (b.apply_symm_apply η).symm
  · exact (a.apply_symm_apply (ξ.1 v)).symm.trans (congrArg a (DFunLike.congr_fun e v).symm)

/-- A left inverse of a map that respects the gluing interval respects it. -/
theorem commutesFirst_symm
    (ha : ∀ n v, a ((H'.firstBimodule.right n).unop v) = (H.firstBimodule.right n).unop (a v)) :
    CommutesFirst H H' (a.symm : H.space →L[ℂ] H'.space) := fun n =>
  ContinuousLinearMap.ext fun v => a.injective ((a.apply_symm_apply _).trans
    ((congrArg ((H.firstBimodule.right n).unop) (a.apply_symm_apply v)).symm.trans
      (ha n (a.symm v)).symm))

end

open BiInterval (standard BlackEmb isUpper_standard)
open SectorObj (upperFunctor lowerFunctor)

variable {op : Operations} {A B C : FiniteNet} {D D' : Defect A B} {E : Defect B C}

/-- **The switch with an upper left identity is made of the right pass and flips.** -/
theorem switchIso_leftIdentity {H : DefectSector D D'} {G : GapShift} {c d e : ℝ → ℝ}
    {hc : IsGapCollapse c} {hd : IsGapCollapse d} {he : IsGapCollapse e}
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hshift : ∀ y ≤ (-1 : ℝ), d y = y + 2 / 3)
    (heshift : ∀ y ≤ (-1 : ℝ), e y = y + 2 / 3)
    {U₀ : (op.middle B).space ≃ₗᵢ[ℂ] (op.vacuum (Defect.identity B)).sector.space}
    (hU₀ : IsGapUnitRight c c (op.middle B) U₀)
    {ut tt : ∀ {A B : FiniteNet} (D : Defect A B),
      (op.standard D).space ≃ₗᵢ[ℂ] (op.rightUnit D).sector.space}
    (hu : op.IsRightTwist hc ut) (ht : op.IsRightTwist hd tt)
    {J : Interval} (j : BlackEmb J standard) (hj : ∀ t, (j.toFun t : ℝ) = t)
    {m : (B.net.alg J).Elements}
    (hx : ∀ w, ut D w = tt D ((op.standard D).rep (D.net.black j m) w))
    (hx' : ∀ w, ut D' w = tt D' ((op.standard D').rep (D'.net.black j m) w))
    {a : (op.vacuum E).sector.space ≃ₗᵢ[ℂ] (op.leftUnit E).sector.space}
    (ha : IsLeftTwist op he a)
    {pI : op.VacuumPresentation D' (Defect.identity B)}
    {pJ : op.VacuumPresentation (Defect.identity B) E}
    {p₁ : op.VacuumPresentation (op.comp D' (Defect.identity B)) E}
    {p₂ : op.VacuumPresentation D' (op.comp (Defect.identity B) E)}
    (hp : Operations.IsAssociativeTriple pI pJ p₁ p₂)
    {pD : op.VacuumPresentation D E} {pD' : op.VacuumPresentation D' E}
    {P : (⟨A, B, op.comp D (Defect.identity B), D',
        op.vertical (op.whiskerRight H (Defect.identity B)) (op.rightUnit D')⟩ : SectorObj) ≅
      ⟨A, B, op.comp D (Defect.identity B), D', op.vertical (op.rightUnit D) H⟩}
    (hP : IsRightPassIso op H U₀ pI (ut D) (ut D') P)
    {i : (⟨A, C, _, _, op.whiskerRight (op.rightUnit D) E⟩ : SectorObj) ≅
      ⟨A, C, _, _, op.whiskerLeft D (op.leftUnit E)⟩}
    (hi : IsFlipMap G pD ((op.vacuumIso D).symm.trans (tt D)) a (SectorHom.toCLM i.hom))
    {i' : (⟨A, C, _, _, op.whiskerRight (op.rightUnit D') E⟩ : SectorObj) ≅
      ⟨A, C, _, _, op.whiskerLeft D' (op.leftUnit E)⟩}
    (hiu' : upperFunctor.map i'.hom = (op.compAssociator D' (Defect.identity B) E).hom)
    (hi' : IsFlipMap G pD' ((op.vacuumIso D').symm.trans (tt D')) a (SectorHom.toCLM i'.hom))
    {m₁ : (⟨A, C, _, _, op.vertical (op.whiskerRight H (op.comp (Defect.identity B) E))
        (op.whiskerLeft D' (op.leftUnit E))⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.whiskerRight (op.whiskerRight H (Defect.identity B)) E)
        (op.whiskerRight (op.rightUnit D') E)⟩}
    (hm₁u : upperFunctor.map m₁ = (op.compAssociator D (Defect.identity B) E).inv)
    (hm₁l : lowerFunctor.map m₁ = 𝟙 (⟨A, C, op.comp D' E⟩ : DefectObj))
    (hm₁ : op.IsVerticalValue (Operations.whiskerCompositeRight H pJ).inv i'.inv
      (SectorHom.toCLM m₁))
    {k : (⟨A, C, _, _, op.whiskerRight (op.vertical (op.whiskerRight H (Defect.identity B))
        (op.rightUnit D')) E⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.whiskerRight (op.vertical (op.rightUnit D) H) E⟩}
    (hku : upperFunctor.map k =
      𝟙 (⟨A, C, op.comp (op.comp D (Defect.identity B)) E⟩ : DefectObj))
    (hkl : lowerFunctor.map k = 𝟙 (⟨A, C, op.comp D' E⟩ : DefectObj))
    (hk : IsHorizontalValue
      (op.rightFusion (op.vertical (op.whiskerRight H (Defect.identity B)) (op.rightUnit D')) E)
      (op.rightFusion (op.vertical (op.rightUnit D) H) E) P.hom
      (SectorHom.id ⟨B, C, E, E, op.vacuum E⟩) (SectorHom.toCLM k))
    {m₂ : (⟨A, C, _, _, op.vertical (op.whiskerRight (op.rightUnit D) E)
        (op.whiskerRight H E)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.whiskerLeft D (op.leftUnit E)) (op.whiskerRight H E)⟩}
    (hm₂u : upperFunctor.map m₂ = (op.compAssociator D (Defect.identity B) E).hom)
    (hm₂l : lowerFunctor.map m₂ = 𝟙 (⟨A, C, op.comp D' E⟩ : DefectObj))
    (hm₂ : op.IsVerticalValue i.hom (SectorHom.id ⟨A, C, _, _, op.whiskerRight H E⟩)
      (SectorHom.toCLM m₂)) :
    m₁ ≫ (Operations.dewhiskerRight (op.whiskerRight H (Defect.identity B)) (op.rightUnit D')
        p₁).inv ≫ k ≫ (Operations.dewhiskerRight (op.rightUnit D) H pD).hom ≫ m₂ =
      (Operations.switchIso H (op.leftUnit E) p₂ pD).hom := by
  obtain ⟨d₁, d₂⟩ := Operations.dewhiskerRight_boundary (op.whiskerRight H (Defect.identity B))
    (op.rightUnit D') p₁
  obtain ⟨d₁, d₂⟩ := map_inv_boundary _ d₁ d₂
  obtain ⟨d₃, d₄⟩ := Operations.dewhiskerRight_boundary (op.rightUnit D) H pD
  obtain ⟨s₁, s₂⟩ := Operations.switchIso_boundary H (op.leftUnit E) p₂ pD
  refine Operations.sectorHom_eq ?_ ?_ (DFunLike.congr_fun ?_)
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hm₁u, d₁, hku,
      d₃, hm₂u, s₁]
    refine Eq.trans ?_ (op.compAssociator D (Defect.identity B) E).inv_hom_id
    exact congrArg (_ ≫ ·) ((Category.id_comp _).trans ((Category.id_comp _).trans
      (Category.id_comp _)))
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hm₁l, d₂, hkl,
      d₄, hm₂l, s₂]
    exact ((Category.id_comp _).trans ((Category.id_comp _).trans ((Category.id_comp _).trans
      (Category.id_comp _))))
  obtain ⟨α, hα, huα, hur⟩ := hu D
  obtain ⟨β, hβ, huβ, hur'⟩ := hu D'
  obtain ⟨γ, hγ, htγ, htr⟩ := ht D
  obtain ⟨δ, hδ, htδ, htr'⟩ := ht D'
  obtain ⟨hxu, hxα⟩ := conversion_of_twists huα htγ hx
  obtain ⟨hxu', hxβ⟩ := conversion_of_twists huβ htδ hx'
  have hb : IsRightTwist op hd ((op.vacuumIso D).symm.trans (tt D)) :=
    isRightTwist_of_standard hγ htγ htr
  have hb' : IsRightTwist op hd ((op.vacuumIso D').symm.trans (tt D')) :=
    isRightTwist_of_standard hδ htδ htr'
  obtain ⟨Ψ, hΨ⟩ := exists_translatedQuasi hU₀.1 hxu hxu' H
  have hΨf := hΨ.commutesFirst hid hU₀ hα hβ hγ hδ hshift hxα hxu' hxβ
  obtain ⟨Ψ₀, R₀, b, hΨ₀, hR₀, hbb, hbinv, hslice⟩ :=
    exists_passSlice hid hU₀ hur hx hx' hβ huβ hur' hδ hshift htδ hb' hP hΨ
  have hΨ₀f := hΨ₀.commutesFirst hid hU₀ hβ hβ hδ hδ hshift hxβ hxu' hxβ
  have hR₀f := hR₀.comp_gluingBlack B.isConformal (commutesFirst_id _) fun _ => rfl
  obtain ⟨Z, hZs, hbL⟩ := exists_collapseUnitary heshift ha
  obtain ⟨F, T₁, T₂, hF, hT₁, hT₂, hW⟩ := hi
  obtain ⟨F', T₁', T₂', hF', hT₁', hT₂', hW'⟩ := hi'
  obtain ⟨f, rfl, hf⟩ := exists_flipElement hF
  have hbZ : CommutesSecond (op.vacuum (op.comp (Defect.identity B) E)).sector
      (op.leftUnit E).sector ((a : _ →L[ℂ] (op.leftUnit E).sector.space) ∘L
        (Z : _ →L[ℂ] (op.vacuum E).sector.space)) := fun n =>
    ContinuousLinearMap.ext fun v => (congrArg a (DFunLike.congr_fun (hZs n) v)).trans
      (ha.comp_left heshift n (Z v))
  have hZbb : ((a : _ →L[ℂ] (op.leftUnit E).sector.space) ∘L
      (Z : _ →L[ℂ] (op.vacuum E).sector.space)) ∘L
        ((Z.symm : (op.vacuum E).sector.space →L[ℂ]
          (op.vacuum (op.comp (Defect.identity B) E)).sector.space) ∘L
          (a.symm : (op.leftUnit E).sector.space →L[ℂ] (op.vacuum E).sector.space)) =
      ContinuousLinearMap.id ℂ (op.leftUnit E).sector.space :=
    ContinuousLinearMap.ext fun v =>
      (congrArg a (Z.apply_symm_apply (a.symm v))).trans (a.apply_symm_apply v)
  -- the maps on the vacuum sectors
  obtain ⟨M', hM'⟩ := exists_isPairMap (op.leftFusion D' (op.leftUnit E)) p₂
    (a := ContinuousLinearMap.id ℂ (op.vacuum D').sector.space) (fun _ => rfl) hbL.commutesSecond
  obtain ⟨M₀, hM₀⟩ := exists_isPairMap (op.rightFusion (op.rightUnit D') E) p₁ hbb.commutesFirst
    (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  have hΨRf : CommutesFirst (op.vacuum (op.comp D' (Defect.identity B))).sector
      (op.vacuum D').sector ((Ψ₀ : _ →L[ℂ] (op.vacuum D').sector.space) ∘L
        (R₀ : _ →L[ℂ] (op.whiskerRight (op.vacuum D') (Defect.identity B)).sector.space)) :=
    CommutesFirst.comp hΨ₀f hR₀f
  obtain ⟨Pv, hPv⟩ := exists_isPairMap p₁ pD' hΨRf (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  obtain ⟨Rv, hRv⟩ := exists_isPairMap p₂ pD'
    (a := ContinuousLinearMap.id ℂ (op.vacuum D').sector.space) (fun _ => rfl) hZs
  let V₁ := SectorHom.toCLM (op.vacuumFunctor.map
    (op.compAssociator D' (Defect.identity B) E).hom)
  let M₁ := V₁ ∘L M₀ ∘L SectorHom.toCLM i'.inv
  have eM₁ : M₀ ∘L SectorHom.toCLM i'.inv = SectorHom.toCLM (op.vacuumFunctor.map
      (op.compAssociator D' (Defect.identity B) E).inv) ∘L M₁ :=
    ContinuousLinearMap.ext fun v => (DFunLike.congr_fun (congrArg SectorHom.toCLM
      (op.vacuumFunctor.mapIso (op.compAssociator D' (Defect.identity B) E)).hom_inv_id)
      (M₀ (SectorHom.toCLM i'.inv v))).symm
  have hV₁u := (op.vacuumFunctor_map_boundary
    (op.compAssociator D' (Defect.identity B) E).hom).1
  have hiu'' : upperFunctor.map i'.inv = (op.compAssociator D' (Defect.identity B) E).inv :=
    congrArg Iso.inv (Iso.ext hiu' :
      upperFunctor.mapIso i' = op.compAssociator D' (Defect.identity B) E)
  have hM₁u : ∀ z, M₁ ∘L (op.whiskerLeft D' (op.leftUnit E)).sector.upper _ isUpper_standard z =
      (op.vacuum (op.comp D' (op.comp (Defect.identity B) E))).sector.upper _ isUpper_standard z
        ∘L M₁ := fun z => ContinuousLinearMap.ext fun v => by
    refine (congrArg (fun w => V₁ (M₀ w))
      (DFunLike.congr_fun (SectorHom.comm_upper i'.inv _ isUpper_standard z) v)).trans ?_
    refine (congrArg V₁ (DFunLike.congr_fun (hM₀.comp_upper hbb.commutesFirst hbb.comp_leftPart
      (fun _ => rfl) _) _)).trans ?_
    refine (DFunLike.congr_fun (SectorHom.comm_upper (op.vacuumFunctor.map
      (op.compAssociator D' (Defect.identity B) E).hom) _ isUpper_standard _) _).trans ?_
    refine congrArg (fun y => (op.vacuum (op.comp D' (op.comp (Defect.identity B) E))).sector.upper
      _ isUpper_standard y (M₁ v)) ?_
    refine (congrArg (fun q : DefectHom _ _ => q.iso.hom standard _) hV₁u).trans ?_
    refine (congrArg (fun q : DefectHom _ _ =>
      (op.compAssociator D' (Defect.identity B) E).hom.iso.hom standard (q.iso.hom standard z))
      hiu'').trans ?_
    exact congrArg (fun q : DefectHom _ _ => q.iso.hom standard z)
      (op.compAssociator D' (Defect.identity B) E).inv_hom_id
  have hM'u := hM'.comp_upper (commutesFirst_id _) (fun _ => rfl) hbL.comp_rightPart
  have hXY : ∀ v, F' (Pv (SectorHom.toCLM (op.vacuumFunctor.map
      (op.compAssociator D' (Defect.identity B) E).inv) (M₁ v))) = Rv (M' v) := fun v => by
    have e₁ : Pv ∘L M₀ =
        (T₁' : (op.whiskerRight (op.rightUnit D') E).sector.space →L[ℂ] _) := by
      have h := hPv.comp hbb.commutesFirst hM₀
      have e : ((Ψ₀ : _ →L[ℂ] (op.vacuum D').sector.space) ∘L
          (R₀ : _ →L[ℂ] (op.whiskerRight (op.vacuum D') (Defect.identity B)).sector.space)) ∘L b =
          (((op.vacuumIso D').symm.trans (tt D')).symm :
            (op.rightUnit D').sector.space →L[ℂ] (op.vacuum D').sector.space) :=
        ContinuousLinearMap.ext fun r => by
          obtain ⟨w, rfl⟩ := ((op.vacuumIso D').symm.trans (tt D')).surjective r
          obtain ⟨w, rfl⟩ := Ψ₀.surjective w
          obtain ⟨w, rfl⟩ := R₀.surjective w
          exact (congrArg (fun u => Ψ₀ (R₀ u)) (hbinv w)).trans
            (((op.vacuumIso D').symm.trans (tt D')).symm_apply_apply _).symm
      rw [e, ContinuousLinearMap.id_comp] at h
      exact h.unique (commutesFirst_symm (hb'.comp_right hshift)) hT₁'.isPairMap
    have e₂ : Rv ∘L M' =
        (T₂' : (op.whiskerLeft D' (op.leftUnit E)).sector.space →L[ℂ] _) := by
      have h := hRv.comp (commutesFirst_id _) hM'
      have e : (Z : _ →L[ℂ] (op.vacuum E).sector.space) ∘L
          ((Z.symm : (op.vacuum E).sector.space →L[ℂ]
          (op.vacuum (op.comp (Defect.identity B) E)).sector.space) ∘L
            (a.symm : (op.leftUnit E).sector.space →L[ℂ] (op.vacuum E).sector.space)) =
          (a.symm : (op.leftUnit E).sector.space →L[ℂ] (op.vacuum E).sector.space) :=
        ContinuousLinearMap.ext fun r => Z.apply_symm_apply (a.symm r)
      rw [e, ContinuousLinearMap.id_comp] at h
      exact h.unique (commutesFirst_id _) hT₂'.isPairMap
    refine ((congrArg (fun w => F' (Pv w)) (DFunLike.congr_fun eM₁ v).symm).trans
      (congrArg F' (DFunLike.congr_fun e₁ _))).trans ?_
    refine (hW' _).symm.trans ((congrArg T₂' ?_).trans (DFunLike.congr_fun e₂ v).symm)
    exact DFunLike.congr_fun (congrArg SectorHom.toCLM i'.inv_hom_id) v
  -- the test
  obtain ⟨ι, T, hT, hTb⟩ := exists_resolution_blackEnd H.sector (op.isVacuum_vacuum D)
    B.isConformal D.isDefect isUpper_toBlackEnd_standard
  have hTf : ∀ n, CommutesFirst H.sector (op.vacuum D).sector (T n) := fun n =>
    IsBlackEndMap.commutesFirst (hTb n)
  obtain ⟨M, hM, hMres⟩ := exists_isPairMap_resolution (op.rightFusion H E) pD
    (T' := fun _ : Unit => ContinuousLinearMap.id ℂ _) hTf fun _ _ => rfl
  have hMu := fun n => (hM n).comp_upper (hTf n.1)
    (IsBlackEndMap.comp_leftPart (hTb n.1)) fun _ => rfl
  obtain ⟨Q, hQ, hQres⟩ := exists_isSlice_resolution (c := op.verticalFusion
    (op.whiskerLeft D (op.leftUnit E)) (op.whiskerRight H E))
    (op.isBimoduleUnitary_vacuumIso _) hMu
  refine ContinuousLinearMap.ext fun v => (hQres (hMres hT isResolution_one)).ext fun n => ?_
  obtain ⟨Va, hVa⟩ := exists_isSlice (c := op.verticalFusion (op.rightUnit D) H)
    (op.isBimoduleUnitary_vacuumIso D) (IsBlackEndMap.comp_upper (hTb n.1))
  have hVaf : CommutesFirst (op.vertical (op.rightUnit D) H).sector (op.rightUnit D).sector Va :=
    fun y => hVa.comp_blackEnd B.isConformal (op.isBimoduleUnitary_vacuumIso D)
      isUpper_toBlackEnd_standard (hTb n.1) (B.net.map toGluingBlack y)
  obtain ⟨W, hWb⟩ := exists_isSlice (c := op.verticalFusion
    (op.whiskerRight H (Defect.identity B)) (op.rightUnit D'))
    (op.isBimoduleUnitary_vacuumIso _) hbb.comp_upper
  have hWf : CommutesFirst (op.vertical (op.whiskerRight H (Defect.identity B))
      (op.rightUnit D')).sector (op.whiskerRight H (Defect.identity B)).sector W := fun y =>
    hWb.comp_blackEnd B.isConformal (op.isBimoduleUnitary_vacuumIso _)
      isUpper_toBlackEnd_standard hbb (B.net.map toGluingBlack y)
  obtain ⟨Qf, hQf⟩ := exists_isSlice (c := op.verticalFusion (op.whiskerRight (op.rightUnit D) E)
    (op.whiskerRight H E)) (op.isBimoduleUnitary_vacuumIso _) (hMu n)
  obtain ⟨PV, hPV⟩ := exists_isPairMap (op.rightFusion (op.vertical (op.rightUnit D) H) E)
    (op.rightFusion (op.rightUnit D) E) hVaf (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  obtain ⟨PW, hPW⟩ := exists_isPairMap (op.rightFusion
    (op.vertical (op.whiskerRight H (Defect.identity B)) (op.rightUnit D')) E)
    (op.rightFusion (op.whiskerRight H (Defect.identity B)) E) hWf
    (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  obtain ⟨PΨ, hPΨ⟩ := exists_isPairMap (op.rightFusion (op.whiskerRight H (Defect.identity B)) E)
    (op.rightFusion H E) hΨf (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  obtain ⟨RH, hRH⟩ := exists_isPairMap (op.rightFusion H (op.comp (Defect.identity B) E))
    (op.rightFusion H E) (a := ContinuousLinearMap.id ℂ H.sector.space) (fun _ => rfl) hZs
  obtain ⟨P₂, hP₂⟩ := exists_isPairMap (op.rightFusion H (op.comp (Defect.identity B) E))
    (op.leftFusion D (op.leftUnit E)) (hTf n.1) hbZ
  obtain ⟨Q', hQ'⟩ := exists_isSlice (c := op.verticalFusion
    (op.whiskerRight H (op.comp (Defect.identity B) E)) (op.whiskerLeft D' (op.leftUnit E)))
    (op.isBimoduleUnitary_vacuumIso _) hM'u
  obtain ⟨Q₁, hQ₁⟩ := exists_isSlice (c := op.verticalFusion
    (op.whiskerRight H (op.comp (Defect.identity B) E)) (op.whiskerLeft D' (op.leftUnit E)))
    (op.isBimoduleUnitary_vacuumIso _) hM₁u
  obtain ⟨Q₀, hQ₀⟩ := exists_isSlice (c := op.verticalFusion
    (op.whiskerRight (op.whiskerRight H (Defect.identity B)) E)
    (op.whiskerRight (op.rightUnit D') E)) (op.isBimoduleUnitary_vacuumIso _)
    (hM₀.comp_upper hbb.commutesFirst hbb.comp_leftPart fun _ => rfl)
  obtain ⟨-, hA₂, -⟩ := (Operations.exists_whiskerCompositeRight H pJ).choose_spec
  have hA₂' : lowerFunctor.map (Operations.whiskerCompositeRight H pJ).inv =
      (op.compAssociator D' (Defect.identity B) E).inv :=
    congrArg Iso.inv (Iso.ext hA₂ :
      lowerFunctor.mapIso (Operations.whiskerCompositeRight H pJ) =
        op.compAssociator D' (Defect.identity B) E)
  -- the two sides
  have eS : Q n ∘L SectorHom.toCLM (Operations.switchIso H (op.leftUnit E) p₂ pD).hom = P₂ ∘L Q' :=
    Operations.switchIso_slice (hTb n.1) hbL hZbb hM' hQ' (hM n) (hQ n) hP₂
  have eQ₂ : Q n ∘L SectorHom.toCLM m₂ = SectorHom.toCLM i.hom ∘L Qf :=
    hm₂.comp_slice rfl (ContinuousLinearMap.ext fun v => (DFunLike.congr_fun
      (congrArg SectorHom.toCLM (op.vacuumFunctor.map_id (⟨A, C, op.comp D E⟩ : DefectObj)))
      (M n v)).symm) hQf (hQ n)
  have eQ₁ : Q₀ ∘L SectorHom.toCLM m₁ =
      SectorHom.toCLM (Operations.whiskerCompositeRight H pJ).inv ∘L Q₁ :=
    hm₁.comp_slice hiu'' eM₁ hQ₁ hQ₀
  have ek : ∀ w, T₁ (PV (SectorHom.toCLM k w)) = M n (PΨ (PW w)) := fun w => by
    have hPf : CommutesFirst (op.vertical (op.whiskerRight H (Defect.identity B))
        (op.rightUnit D')).sector (op.vertical (op.rightUnit D) H).sector
        (SectorHom.toCLM P.hom) :=
      SectorHom.commutesFirst P.hom (congrArg DefectHom.tgt hP.1 :)
    have hbf := commutesFirst_symm (hb.comp_right hshift)
    have h := hT₁.isPairMap.comp (CommutesFirst.comp hVaf hPf) (hPV.comp hPf (hk.isPairMap rfl))
    have h' := ((hM n).comp hΨf hPΨ).comp hWf hPW
    have e : (((op.vacuumIso D).symm.trans (tt D)).symm :
          (op.rightUnit D).sector.space →L[ℂ] (op.vacuum D).sector.space) ∘L
          (Va ∘L SectorHom.toCLM P.hom) =
        (T n.1 ∘L (Ψ : _ →L[ℂ] H.sector.space)) ∘L W :=
      ContinuousLinearMap.ext fun v =>
        (congrArg ((op.vacuumIso D).symm.trans (tt D)).symm (hslice (hTb n.1) hVa hWb v)).trans
          (((op.vacuumIso D).symm.trans (tt D)).symm_apply_apply _)
    rw [e] at h
    simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at h h'
    exact DFunLike.congr_fun
      (h.unique (CommutesFirst.comp (CommutesFirst.comp (hTf n.1) hΨf) hWf) h') w
  have eR : ∀ w, T₂ (P₂ w) = M n (RH w) := fun w => by
    have h := hT₂.isPairMap.comp (hTf n.1) hP₂
    have h' := (hM n).comp (commutesFirst_id _) hRH
    have e : (a.symm : (op.leftUnit E).sector.space →L[ℂ] (op.vacuum E).sector.space) ∘L
        ((a : _ →L[ℂ] (op.leftUnit E).sector.space) ∘L
          (Z : (op.vacuum (op.comp (Defect.identity B) E)).sector.space →L[ℂ]
            (op.vacuum E).sector.space)) =
        (Z : (op.vacuum (op.comp (Defect.identity B) E)).sector.space →L[ℂ]
            (op.vacuum E).sector.space) :=
      ContinuousLinearMap.ext fun v => a.symm_apply_apply (Z v)
    rw [e] at h
    simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at h'
    exact DFunLike.congr_fun (h.unique (hTf n.1) h') w
  have key : ∀ v, (op.whiskerRight H E).sector.upper _ isUpper_standard f
      (PΨ (SectorHom.toCLM (Operations.whiskerCompositeRight H pJ).inv (Q₁ v))) =
      RH (Q' v) := fun v => DFunLike.congr_fun
    ((op.verticalFusion (op.whiskerRight H (op.comp (Defect.identity B) E))
      (op.whiskerLeft D' (op.leftUnit E))).ext_tmul
      (P := (op.whiskerRight H E).sector.upper _ isUpper_standard f ∘L PΨ ∘L
        SectorHom.toCLM (Operations.whiskerCompositeRight H pJ).inv ∘L Q₁)
      (Q := RH ∘L Q') fun ξ η =>
      (congrArg (fun w => (op.whiskerRight H E).sector.upper _ isUpper_standard f
        (PΨ (SectorHom.toCLM (Operations.whiskerCompositeRight H pJ).inv w))) (hQ₁ ξ η)).trans
      ((flipQuasi_eq hp hid hU₀ hα hβ hγ hδ hshift j hj hxα hxu' hxβ hΨ hΨ₀ hR₀ hF' (hf _) hPΨ
        hPv hRH hRv hM₁u hM'u hXY ξ η).trans (congrArg RH (hQ' ξ η)).symm)) v
  refine Eq.trans ?_ (DFunLike.congr_fun eS v).symm
  let d₀ := Operations.dewhiskerRight (op.whiskerRight H (Defect.identity B)) (op.rightUnit D') p₁
  let d₅ := Operations.dewhiskerRight (op.rightUnit D) H pD
  let w := SectorHom.toCLM d₀.inv (SectorHom.toCLM m₁ v)
  have ew : PW w = SectorHom.toCLM (Operations.whiskerCompositeRight H pJ).inv (Q₁ v) :=
    (DFunLike.congr_fun (Operations.dewhiskerRight_slice hbb hWb hM₀ hPW hQ₀) w).symm.trans
      ((congrArg Q₀ (DFunLike.congr_fun (congrArg SectorHom.toCLM d₀.inv_hom_id)
        (SectorHom.toCLM m₁ v))).trans (DFunLike.congr_fun eQ₁ v))
  show Q n (SectorHom.toCLM m₂ (SectorHom.toCLM d₅.hom (SectorHom.toCLM k w))) = P₂ (Q' v)
  refine (DFunLike.congr_fun eQ₂ _).trans ((congrArg (SectorHom.toCLM i.hom)
    (DFunLike.congr_fun (Operations.dewhiskerRight_slice (hTb n.1) hVa (hM n) hPV hQf) _)).trans
    (T₂.injective ?_))
  refine (hW _).trans ?_
  refine (congrArg _ ((ek w).trans (congrArg (fun r => M n (PΨ r)) ew))).trans ?_
  refine (DFunLike.congr_fun (hMu n f) _).symm.trans ?_
  exact (congrArg (M n) (key v)).trans (eR (Q' v)).symm

end FieldTheoryResults.ConformalNets

end
