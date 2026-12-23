/-
The slices of a switch, when one of the two test maps has a left inverse.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchWhiskerRight

/-!
# The slices of a switch

The two halves of a switch are read by slices. When the test map of one sector has a left inverse,
as the maps of identity sectors into vacuum sectors do, the switch itself carries the slices of one
order of whiskers to the other: in between is a fused map of a test map and the inverse.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.switchIso_slice`,
  `FieldTheoryResults.ConformalNets.Operations.switchIso_slice_inv`: the switch and its inverse.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

namespace Operations

variable {op : Operations} {A B C : FiniteNet} {D D' : Defect A B} {E E' : Defect B C}
  {H : DefectSector D D'} {K : DefectSector E E'} {c₀ : op.VacuumPresentation D' E}
  {c₁ : op.VacuumPresentation D E'}
  {a : H.sector.space →L[ℂ] (op.vacuum D).sector.space}
  {b : K.sector.space →L[ℂ] (op.vacuum E).sector.space}
  {M' : (op.whiskerLeft D' K).sector.space →L[ℂ] (op.vacuum (op.comp D' E)).sector.space}
  {Q' : (op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K)).sector.space →L[ℂ]
    (op.whiskerRight H E).sector.space}
  {M : (op.whiskerRight H E').sector.space →L[ℂ] (op.vacuum (op.comp D E')).sector.space}
  {Q : (op.vertical (op.whiskerLeft D K) (op.whiskerRight H E')).sector.space →L[ℂ]
    (op.whiskerLeft D K).sector.space}

/-- **The slices of a switch**, when the map of the second sector has a left inverse. -/
theorem switchIso_slice (ha : IsBlackEndMap H.sector (op.vacuum D).sector a)
    (hb : IsWhiteEndMap K.sector (op.vacuum E).sector b)
    {b' : (op.vacuum E).sector.space →L[ℂ] K.sector.space}
    (hbb : b' ∘L b = ContinuousLinearMap.id ℂ K.sector.space)
    (hM' : IsPairMap (op.leftFusion D' K) c₀ (ContinuousLinearMap.id ℂ _) b M')
    (hQ' : IsSlice (op.verticalFusion (op.whiskerRight H E) (op.whiskerLeft D' K))
      (op.vacuumIso (op.comp D' E)) M' Q')
    (hM : IsPairMap (op.rightFusion H E') c₁ a (ContinuousLinearMap.id ℂ _) M)
    (hQ : IsSlice (op.verticalFusion (op.whiskerLeft D K) (op.whiskerRight H E'))
      (op.vacuumIso (op.comp D E')) M Q)
    {P : (op.whiskerRight H E).sector.space →L[ℂ] (op.whiskerLeft D K).sector.space}
    (hP : IsPairMap (op.rightFusion H E) (op.leftFusion D K) a b' P) :
    Q ∘L SectorHom.toCLM (switchIso H K c₀ c₁).hom = P ∘L Q' := by
  let hY := exists_horizontalFusion_over (op.middle B) (op.fusion D E) (op.fusion D' E') H K
  let c := hY.choose_spec.some
  obtain ⟨P₁, hP₁⟩ := exists_isPairMap c (op.rightFusion H E)
    (a := ContinuousLinearMap.id ℂ H.sector.space) (fun _ => rfl) hb.commutesSecond
  obtain ⟨P₂, hP₂⟩ := exists_isPairMap c (op.leftFusion D K) ha.commutesFirst
    (b := ContinuousLinearMap.id ℂ K.sector.space) fun _ => rfl
  have h₁₂ : P ∘L P₁ = P₂ := by
    have h := hP.comp (commutesFirst_id _) hP₁
    rw [hbb, ContinuousLinearMap.comp_id] at h
    exact h.unique ha.commutesFirst hP₂
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ : ∃ u, SectorHom.toCLM (switchFirst c c₀).hom u = v :=
    ⟨SectorHom.toCLM (switchFirst c c₀).inv v,
      DFunLike.congr_fun (congrArg SectorHom.toCLM (switchFirst c c₀).inv_hom_id) v⟩
  show Q (SectorHom.toCLM (switchIso H K c₀ c₁).hom (SectorHom.toCLM (switchFirst c c₀).hom u)) =
    P (Q' (SectorHom.toCLM (switchFirst c c₀).hom u))
  rw [switchIso_comp H K c₀ c₁ u]
  refine (DFunLike.congr_fun (switchSecond_slice ha hM hP₂ hQ) u).trans ?_
  exact (DFunLike.congr_fun h₁₂ u).symm.trans
    (congrArg P (DFunLike.congr_fun (switchFirst_slice hb hM' hP₁ hQ') u).symm)

/-- **The slices of the inverse of a switch**, when the map of the first sector has a left
inverse. -/
theorem switchIso_slice_inv (ha : IsBlackEndMap H.sector (op.vacuum D).sector a)
    (hb : IsWhiteEndMap K.sector (op.vacuum E).sector b)
    {a' : (op.vacuum D).sector.space →L[ℂ] H.sector.space}
    (haa : a' ∘L a = ContinuousLinearMap.id ℂ H.sector.space)
    (hM' : IsPairMap (op.leftFusion D' K) c₀ (ContinuousLinearMap.id ℂ _) b M')
    (hQ' : IsSlice (op.verticalFusion (op.whiskerRight H E) (op.whiskerLeft D' K))
      (op.vacuumIso (op.comp D' E)) M' Q')
    (hM : IsPairMap (op.rightFusion H E') c₁ a (ContinuousLinearMap.id ℂ _) M)
    (hQ : IsSlice (op.verticalFusion (op.whiskerLeft D K) (op.whiskerRight H E'))
      (op.vacuumIso (op.comp D E')) M Q)
    {P : (op.whiskerLeft D K).sector.space →L[ℂ] (op.whiskerRight H E).sector.space}
    (hP : IsPairMap (op.leftFusion D K) (op.rightFusion H E) a' b P) :
    Q' ∘L SectorHom.toCLM (switchIso H K c₀ c₁).inv = P ∘L Q := by
  let hY := exists_horizontalFusion_over (op.middle B) (op.fusion D E) (op.fusion D' E') H K
  let c := hY.choose_spec.some
  obtain ⟨P₁, hP₁⟩ := exists_isPairMap c (op.rightFusion H E)
    (a := ContinuousLinearMap.id ℂ H.sector.space) (fun _ => rfl) hb.commutesSecond
  obtain ⟨P₂, hP₂⟩ := exists_isPairMap c (op.leftFusion D K) ha.commutesFirst
    (b := ContinuousLinearMap.id ℂ K.sector.space) fun _ => rfl
  have h₂₁ : P ∘L P₂ = P₁ := by
    have h := hP.comp ha.commutesFirst hP₂
    rw [haa, ContinuousLinearMap.comp_id] at h
    exact h.unique (commutesFirst_id _) hP₁
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ : ∃ u, SectorHom.toCLM (switchSecond c c₁).hom u = v :=
    ⟨SectorHom.toCLM (switchSecond c c₁).inv v,
      DFunLike.congr_fun (congrArg SectorHom.toCLM (switchSecond c c₁).inv_hom_id) v⟩
  show Q' (SectorHom.toCLM (switchIso H K c₀ c₁).inv
      (SectorHom.toCLM (switchSecond c c₁).hom u)) =
    P (Q (SectorHom.toCLM (switchSecond c c₁).hom u))
  rw [← switchIso_comp H K c₀ c₁ u]
  refine (congrArg Q' (DFunLike.congr_fun (congrArg SectorHom.toCLM
    (switchIso H K c₀ c₁).hom_inv_id) _)).trans ?_
  refine (DFunLike.congr_fun (switchFirst_slice hb hM' hP₁ hQ') u).trans ?_
  refine (DFunLike.congr_fun h₂₁ u).symm.trans (congrArg P ?_)
  rw [switchIso_comp H K c₀ c₁ u]
  exact (DFunLike.congr_fun (switchSecond_slice ha hM hP₂ hQ) u).symm

end Operations

end FieldTheoryResults.ConformalNets

end
