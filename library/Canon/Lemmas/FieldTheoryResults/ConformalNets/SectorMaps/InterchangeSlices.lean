/-
The slices that determine dewhiskers and switches.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.UnitLaws
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Switch

/-!
# The slices that determine dewhiskers and switches

The interchange is read by slices. Where one of the two lower sectors is a vacuum sector its test
map can be the identity, and the slice by the identity is the unitor. So the dewhiskers and the two
halves of a switch carry every slice to a fused map of a slice, or of a map, with an identity.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.dewhiskerRight_slice`,
  `FieldTheoryResults.ConformalNets.Operations.dewhiskerLeft_slice`: the slices of the dewhiskers.
* `FieldTheoryResults.ConformalNets.Operations.switchFirst_slice`,
  `FieldTheoryResults.ConformalNets.Operations.switchSecond_slice`: the slices of the halves of a switch.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

section

variable {A B C : Net} {D D' D'' E E' E'' : BicolouredNet A B}
  {P P' P'' Q Q' Q'' : BicolouredNet B C} {R R' R'' O O' O'' : BicolouredNet A C}
  {S : StandardForm (B.alg gluingInterval).alg}
  {φ : BicolouredNet.Fusion D P R} {φ' : BicolouredNet.Fusion D' P' R'}
  {φ'' : BicolouredNet.Fusion D'' P'' R''} {ψ : BicolouredNet.Fusion E Q O}
  {ψ' : BicolouredNet.Fusion E' Q' O'} {ψ'' : BicolouredNet.Fusion E'' Q'' O''}
  {H : Sector D E} {K : Sector P Q} {L : Sector R O}
  {H' : Sector D' E'} {K' : Sector P' Q'} {L' : Sector R' O'}
  {H'' : Sector D'' E''} {K'' : Sector P'' Q''} {L'' : Sector R'' O''}
  {c : HorizontalFusion S φ ψ H K L} {c' : HorizontalFusion S φ' ψ' H' K' L'}
  {c'' : HorizontalFusion S φ'' ψ'' H'' K'' L''}

/-- Fused maps compose. -/
theorem IsPairMap.comp {a : H.space →L[ℂ] H'.space} {b : K.space →L[ℂ] K'.space}
    {M : L.space →L[ℂ] L'.space} {a' : H'.space →L[ℂ] H''.space}
    {b' : K'.space →L[ℂ] K''.space} {M' : L'.space →L[ℂ] L''.space}
    (h' : IsPairMap c' c'' a' b' M') (ha : CommutesFirst H H' a) (h : IsPairMap c c' a b M) :
    IsPairMap c c'' (a' ∘L a) (b' ∘L b) (M' ∘L M) := fun ξ ξ' η e => by
  let ξ₁ := S.boundedVectorsComp (X := H.firstBimodule) (X' := H'.firstBimodule) a ha ξ
  refine c''.iso.symm_apply_eq.2 ((congrArg M' (h.apply ξ ξ₁ η rfl)).trans ?_)
  exact h'.apply ξ₁ ξ' (b η) (e.trans (ContinuousLinearMap.comp_assoc _ _ _))

/-- The identity is the fused map of two identities. -/
theorem isPairMap_id (c : HorizontalFusion S φ ψ H K L) :
    IsPairMap c c (ContinuousLinearMap.id ℂ H.space) (ContinuousLinearMap.id ℂ K.space)
      (ContinuousLinearMap.id ℂ L.space) := fun ξ ξ' η e => by
  rw [show ξ' = ξ from Subtype.ext (e.trans (ContinuousLinearMap.id_comp _))]
  exact c.iso.symm_apply_apply _

/-- The identity commutes with the gluing interval seen from the first sector. -/
theorem commutesFirst_id (H : Sector D E) :
    CommutesFirst H H (ContinuousLinearMap.id ℂ H.space) := fun _ => rfl

end

namespace Operations

variable {op : Operations} {A B C : FiniteNet}

/-- A lower unitor is the slice by the identity. -/
theorem IsBottomUnit.isSlice {D E : Defect A B} {H : DefectSector D E} {t}
    (ht : op.IsBottomUnit H t) :
    IsSlice (op.verticalFusion H (op.vacuum E)) (op.vacuumIso E) (ContinuousLinearMap.id ℂ _)
      (SectorHom.toCLM t.hom) := fun ξ η => by
  obtain ⟨w, rfl⟩ := (op.vacuumIso E).surjective η
  exact (ht.2.2.map_tmul ξ w).trans (congrArg ξ.1 ((op.vacuumIso E).symm_apply_apply w).symm)

/-- An upper unitor followed by a map that commutes with the upper half is the slice by it. -/
theorem IsTopUnit.isSlice_comp {D E : Defect A B} {K : DefectSector D E} {t}
    (ht : op.IsTopUnit K t) {b : K.sector.space →L[ℂ] (op.vacuum D).sector.space}
    (hb : ∀ x, b ∘L K.sector.upper _ BiInterval.isUpper_standard x =
      (op.vacuum D).sector.upper _ BiInterval.isUpper_standard x ∘L b) :
    IsSlice (op.verticalFusion (op.vacuum D) K) (op.vacuumIso D) b
      (b ∘L SectorHom.toCLM t.hom) := fun ξ η => by
  obtain ⟨n, hn⟩ := exists_vacuum_coord ξ
  exact (congrArg b (ht.2.2.map_tmul ξ n η hn)).trans ((DFunLike.congr_fun (hb n) η).trans
    ((congrArg ((op.vacuum D).sector.upper _ BiInterval.isUpper_standard n)
      ((op.vacuumIso D).apply_symm_apply (b η)).symm).trans
        (((op.isBimoduleUnitary_vacuumIso D).1 n _).symm.trans (hn _).symm)))

section

variable {D₁ E₁ G₁ : Defect A B} {D₂ E₂ G₂ : Defect B C}
  {H : DefectSector D₁ E₁} {H' : DefectSector E₁ G₁} {K : DefectSector D₂ E₂}
  {K' : DefectSector E₂ G₂} {L : DefectSector (op.comp D₁ D₂) (op.comp E₁ E₂)}
  {L' : DefectSector (op.comp E₁ E₂) (op.comp G₁ G₂)}
  {Y : DefectSector (op.comp D₁ D₂) (op.comp G₁ G₂)}
  {cL : HorizontalFusion (op.middle B) (op.fusion D₁ D₂) (op.fusion E₁ E₂) H.sector K.sector
    L.sector}
  {cL' : HorizontalFusion (op.middle B) (op.fusion E₁ E₂) (op.fusion G₁ G₂) H'.sector K'.sector
    L'.sector}
  {cY : HorizontalFusion (op.middle B) (op.fusion D₁ D₂) (op.fusion G₁ G₂)
    (op.vertical H H').sector (op.vertical K K').sector Y.sector}
  {c₀ : op.VacuumPresentation E₁ E₂}

/-- The interchange carries slices to fused maps of slices. -/
theorem IsInterchangeIso.slice {e} (he : IsInterchangeIso cL cL' cY c₀ e)
    {a : H'.sector.space →L[ℂ] (op.vacuum E₁).sector.space}
    (ha : IsBlackEndMap H'.sector (op.vacuum E₁).sector a)
    {b : K'.sector.space →L[ℂ] (op.vacuum E₂).sector.space}
    (hb : IsWhiteEndMap K'.sector (op.vacuum E₂).sector b)
    {Va : (op.vertical H H').sector.space →L[ℂ] H.sector.space}
    (hVa : IsSlice (op.verticalFusion H H') (op.vacuumIso E₁) a Va)
    {Wb : (op.vertical K K').sector.space →L[ℂ] K.sector.space}
    (hWb : IsSlice (op.verticalFusion K K') (op.vacuumIso E₂) b Wb)
    {M : L'.sector.space →L[ℂ] (op.vacuum (op.comp E₁ E₂)).sector.space}
    (hM : IsPairMap cL' c₀ a b M) {P : Y.sector.space →L[ℂ] L.sector.space}
    (hP : IsPairMap cY cL Va Wb P) {Q : (op.vertical L L').sector.space →L[ℂ] L.sector.space}
    (hQ : IsSlice (op.verticalFusion L L') (op.vacuumIso (op.comp E₁ E₂)) M Q) :
    Q ∘L SectorHom.toCLM e.hom = P := by
  obtain ⟨-, -, U, hU, hv⟩ := he
  exact ContinuousLinearMap.ext fun v => (congrArg Q (hv v)).trans
    (hU ⟨a, b, Va, Wb, M, P, Q, ha, hb, hVa, hWb, hM, hP, hQ⟩ v)

end

/-- **The slices of a right dewhisker.** -/
theorem dewhiskerRight_slice {D D₂ D₃ : Defect A B} {H : DefectSector D D₂}
    {H' : DefectSector D₂ D₃} {E : Defect B C} {c₀ : op.VacuumPresentation D₂ E}
    {a : H'.sector.space →L[ℂ] (op.vacuum D₂).sector.space}
    (ha : IsBlackEndMap H'.sector (op.vacuum D₂).sector a)
    {Va : (op.vertical H H').sector.space →L[ℂ] H.sector.space}
    (hVa : IsSlice (op.verticalFusion H H') (op.vacuumIso D₂) a Va)
    {M : (op.whiskerRight H' E).sector.space →L[ℂ] (op.vacuum (op.comp D₂ E)).sector.space}
    (hM : IsPairMap (op.rightFusion H' E) c₀ a (ContinuousLinearMap.id ℂ _) M)
    {P : (op.whiskerRight (op.vertical H H') E).sector.space →L[ℂ]
      (op.whiskerRight H E).sector.space}
    (hP : IsPairMap (op.rightFusion (op.vertical H H') E) (op.rightFusion H E) Va
      (ContinuousLinearMap.id ℂ _) P)
    {Q : (op.vertical (op.whiskerRight H E) (op.whiskerRight H' E)).sector.space →L[ℂ]
      (op.whiskerRight H E).sector.space}
    (hQ : IsSlice (op.verticalFusion (op.whiskerRight H E) (op.whiskerRight H' E))
      (op.vacuumIso (op.comp D₂ E)) M Q) :
    Q ∘L SectorHom.toCLM (dewhiskerRight H H' c₀).hom = P := by
  have ht := (op.exists_isTopUnit (op.vacuum E)).choose_spec
  obtain ⟨h₁, -⟩ := (exists_dewhiskerRightFusion H H' E).choose_spec
  have he := ht.eq_bottomUnit (op.exists_isBottomUnit (op.vacuum E)).choose_spec
  refine (exists_isInterchangeIso _ _ _ c₀).choose_spec.slice ha (isWhiteEndMap_id _) hVa
    (he ▸ (op.exists_isBottomUnit (op.vacuum E)).choose_spec.isSlice) hM ?_ hQ
  have h := hP.comp (commutesFirst_id _) (h₁.isPairMap (congrArg DefectHom.src ht.1 :))
  simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at h
  exact h

/-- **The slices of a left dewhisker.** -/
theorem dewhiskerLeft_slice {D : Defect A B} {E E₂ E₃ : Defect B C} {K : DefectSector E E₂}
    {K' : DefectSector E₂ E₃} {c₀ : op.VacuumPresentation D E₂}
    {b : K'.sector.space →L[ℂ] (op.vacuum E₂).sector.space}
    (hb : IsWhiteEndMap K'.sector (op.vacuum E₂).sector b)
    {Wb : (op.vertical K K').sector.space →L[ℂ] K.sector.space}
    (hWb : IsSlice (op.verticalFusion K K') (op.vacuumIso E₂) b Wb)
    {M : (op.whiskerLeft D K').sector.space →L[ℂ] (op.vacuum (op.comp D E₂)).sector.space}
    (hM : IsPairMap (op.leftFusion D K') c₀ (ContinuousLinearMap.id ℂ _) b M)
    {P : (op.whiskerLeft D (op.vertical K K')).sector.space →L[ℂ]
      (op.whiskerLeft D K).sector.space}
    (hP : IsPairMap (op.leftFusion D (op.vertical K K')) (op.leftFusion D K)
      (ContinuousLinearMap.id ℂ _) Wb P)
    {Q : (op.vertical (op.whiskerLeft D K) (op.whiskerLeft D K')).sector.space →L[ℂ]
      (op.whiskerLeft D K).sector.space}
    (hQ : IsSlice (op.verticalFusion (op.whiskerLeft D K) (op.whiskerLeft D K'))
      (op.vacuumIso (op.comp D E₂)) M Q) :
    Q ∘L SectorHom.toCLM (dewhiskerLeft K K' c₀).hom = P := by
  have ht := (op.exists_isTopUnit (op.vacuum D)).choose_spec
  obtain ⟨h₁, -⟩ := (exists_dewhiskerLeftFusion D K K').choose_spec
  have he := ht.eq_bottomUnit (op.exists_isBottomUnit (op.vacuum D)).choose_spec
  refine (exists_isInterchangeIso _ _ _ c₀).choose_spec.slice (isBlackEndMap_id _) hb
    (he ▸ (op.exists_isBottomUnit (op.vacuum D)).choose_spec.isSlice) hWb hM ?_ hQ
  have h := hP.comp (SectorHom.commutesFirst (op.exists_isTopUnit (op.vacuum D)).choose.hom
    (congrArg DefectHom.tgt ht.1 :)) (h₁.isPairMap rfl)
  simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at h
  exact h

section

variable {D D' : Defect A B} {E E' : Defect B C} {H : DefectSector D D'} {K : DefectSector E E'}
  {Y : DefectSector (op.comp D E) (op.comp D' E')}
  {c : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D' E') H.sector K.sector
    Y.sector}

/-- **The slices of the first half of a switch.** -/
theorem switchFirst_slice {c₀ : op.VacuumPresentation D' E}
    {b : K.sector.space →L[ℂ] (op.vacuum E).sector.space}
    (hb : IsWhiteEndMap K.sector (op.vacuum E).sector b)
    {M : (op.whiskerLeft D' K).sector.space →L[ℂ] (op.vacuum (op.comp D' E)).sector.space}
    (hM : IsPairMap (op.leftFusion D' K) c₀ (ContinuousLinearMap.id ℂ _) b M)
    {P : Y.sector.space →L[ℂ] (op.whiskerRight H E).sector.space}
    (hP : IsPairMap c (op.rightFusion H E) (ContinuousLinearMap.id ℂ _) b P)
    {Q : (op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K)).sector.space →L[ℂ]
      (op.whiskerRight H E).sector.space}
    (hQ : IsSlice (op.verticalFusion (op.whiskerRight H E) (op.whiskerLeft D' K))
      (op.vacuumIso (op.comp D' E)) M Q) :
    Q ∘L SectorHom.toCLM (switchFirst c c₀).hom = P := by
  have hbu := (op.exists_isBottomUnit H).choose_spec
  have htu := (op.exists_isTopUnit K).choose_spec
  obtain ⟨h₁, -⟩ := (exists_switchFusionFirst c).choose_spec
  refine (exists_isInterchangeIso _ _ _ c₀).choose_spec.slice (isBlackEndMap_id _) hb
    hbu.isSlice (htu.isSlice_comp hb.comp_upper) hM ?_ hQ
  have h := hP.comp (SectorHom.commutesFirst (op.exists_isBottomUnit H).choose.hom
    (congrArg DefectHom.tgt hbu.1 :)) (h₁.isPairMap (congrArg DefectHom.src htu.1 :))
  simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at h
  exact h

/-- **The slices of the second half of a switch.** -/
theorem switchSecond_slice {c₀ : op.VacuumPresentation D E'}
    {a : H.sector.space →L[ℂ] (op.vacuum D).sector.space}
    (ha : IsBlackEndMap H.sector (op.vacuum D).sector a)
    {M : (op.whiskerRight H E').sector.space →L[ℂ] (op.vacuum (op.comp D E')).sector.space}
    (hM : IsPairMap (op.rightFusion H E') c₀ a (ContinuousLinearMap.id ℂ _) M)
    {P : Y.sector.space →L[ℂ] (op.whiskerLeft D K).sector.space}
    (hP : IsPairMap c (op.leftFusion D K) a (ContinuousLinearMap.id ℂ _) P)
    {Q : (op.vertical (op.whiskerLeft D K) (op.whiskerRight H E')).sector.space →L[ℂ]
      (op.whiskerLeft D K).sector.space}
    (hQ : IsSlice (op.verticalFusion (op.whiskerLeft D K) (op.whiskerRight H E'))
      (op.vacuumIso (op.comp D E')) M Q) :
    Q ∘L SectorHom.toCLM (switchSecond c c₀).hom = P := by
  have htu := (op.exists_isTopUnit H).choose_spec
  have hbu := (op.exists_isBottomUnit K).choose_spec
  obtain ⟨h₁, -⟩ := (exists_switchFusionSecond c).choose_spec
  refine (exists_isInterchangeIso _ _ _ c₀).choose_spec.slice ha (isWhiteEndMap_id _)
    (htu.isSlice_comp ha.comp_upper) hbu.isSlice hM ?_ hQ
  have h := hP.comp (SectorHom.commutesFirst (op.exists_isTopUnit H).choose.hom
    (congrArg DefectHom.tgt htu.1 :)) (h₁.isPairMap (congrArg DefectHom.src hbu.1 :))
  simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at h
  exact h

end

end Operations

end FieldTheoryResults.ConformalNets

end
