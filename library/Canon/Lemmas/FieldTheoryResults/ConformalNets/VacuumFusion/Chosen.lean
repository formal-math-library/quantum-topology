/-
The positive presentations for chosen operations.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerComposite
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.CentralTurn
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.PositiveVector
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Vacuum

/-!
# Positive presentations for chosen operations

For chosen operations and real gap units every two composable defects have a positive
presentation of the vacuum sector of their composite. It is the `1 ⊠ 1` isomorphism, and positive
presentations respect the maps of vacuum sectors.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.IsPositive`: positive presentations for chosen units.
* `FieldTheoryResults.ConformalNets.Operations.IsRealUnit`: units carrying a reflection to the conjugation,
  up to a central unitary.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.exists_isPositive`: existence.
* `FieldTheoryResults.ConformalNets.Operations.isVacuum_of_isHorizontalFusion`: fusions of vacuum sectors
  of defects of finite nets are vacuum sectors.
* `FieldTheoryResults.ConformalNets.Operations.respectsVacuumMaps_of_isPositive`: naturality.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

namespace Operations

variable (O : Operations)

/-- The space of the middle standard form as that of the standard form of the identity defect. -/
abbrev middleRead (B : FiniteNet)
    (U : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space) :
    (O.middle B).space ≃ₗᵢ[ℂ] (O.standard (Defect.identity B)).space :=
  U.trans (O.vacuumIso (Defect.identity B)).symm

/-- The presentation is positive for the unit `U` of the middle net. -/
abbrev IsPositive {A B C : FiniteNet}
    (U : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space) {D : Defect A B}
    {E : Defect B C} (p : O.VacuumPresentation D E) : Prop :=
  IsPositivePresentation (O.middleRead B U) (O.vacuumIso D) (O.vacuumIso E)
    (O.vacuumIso (O.comp D E)) p

/-- `U`, after a unitary of the standard bimodule, is a gap unit with a collapse that fixes the
junction and carries a conjugation over the reflection of the gluing interval to the modular
conjugation. -/
def IsRealUnit (B : FiniteNet)
    (U : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space) : Prop :=
  ∃ Q : (O.middle B).space ≃ₗᵢ[ℂ] (O.middle B).space,
    IsBimoduleUnitary (O.middle B).toBimodule (O.middle B).toBimodule Q ∧
    ∃ c d : ℝ → ℝ, IsGapCollapse c ∧ (∀ y, -(2 / 3) ≤ y → c y = y) ∧
      IsGapUnit c d (O.middle B) (Q.trans U) ∧
        ∃ (r : Interval.Emb gluingInterval gluingInterval)
          (Θ : (O.middle B).space ≃ₗᵢ⋆[ℂ] (O.middle B).space),
          (∀ t, (r t : ℝ) = -(t : ℝ)) ∧
            (∀ v, v ∈ (O.middle B).cone ↔ Θ v ∈ (O.middle B).cone) ∧
            (∀ x v, Θ ((O.middle B).rep x v) =
              (O.middle B).rep (B.net.map r (star x)) (Θ v)) ∧
            ∀ v, O.middleRead B U (Q (Θ v)) =
              (O.standard (Defect.identity B)).J (O.middleRead B U (Q v))

variable {O}

/-- A positive presentation is positive on a total set for its own product, and completely
positive in the second vector. -/
theorem dense_positiveTensors {A B C : FiniteNet}
    {U : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space}
    (hU : O.IsRealUnit B U) {D : Defect A B} {E : Defect B C}
    (R : RelativeTensorProduct (O.middle B) (O.vacuum D).sector.firstBimodule
      (O.vacuum E).sector.secondBimodule) :
    ∃ (p : R.toBimodule.space ≃ₗᵢ[ℂ] (O.vacuum (O.comp D E)).sector.space)
      (hp : IsHorizontalFusionUnitary (O.fusion D E) (O.fusion D E)
        (O.vacuum (O.comp D E)).sector
        (⟨O.middle B, R⟩ : Sector.Gluing (O.vacuum D).sector (O.vacuum E).sector) p),
      O.IsPositive U (⟨R, p, hp⟩ : O.VacuumPresentation D E) ∧
        Dense (Submodule.span ℂ (positiveTensors (O.middleRead B U) (O.vacuumIso D)
          (O.vacuumIso E) R) : Set R.toBimodule.space) ∧
        (∀ (ξ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule)
          (L : (O.standard E).space →L[ℂ] (O.standard (O.comp D E)).space),
          IsPositiveVector (O.middleRead B U) (O.vacuumIso D) ξ →
            (∀ k, L k = (O.vacuumIso (O.comp D E)).symm (p (R.tmul ξ (O.vacuumIso E k)))) →
              IsConeMap (O.standard E) (O.standard (O.comp D E)) L) ∧
          FusesConjugations (O.middleRead B U) (O.vacuumIso D) (O.vacuumIso E)
            (O.vacuumIso (O.comp D E)) (⟨R, p, hp⟩ : O.VacuumPresentation D E) := by
  obtain ⟨Q, hQ, c, d, hc, hci, hU, r, Θ, hr, hΘC, hΘ, hUΘ⟩ := hU
  have : TopologicalSpace.SeparableSpace
      ((BicolouredNet.identity B.net).alg BiInterval.standard).space :=
    (Defect.identity B).separable BiInterval.standard
  have := D.separable BiInterval.standard
  have := E.separable BiInterval.standard
  have hQ' := isBimoduleUnitary_symm hQ
  obtain ⟨p, hp, hpos, hd, hcp, hJ⟩ := exists_positivePresentation (O.fusion D E) A.isConformal
    B.isConformal C.isConformal
    B.isFinite D.isDefect E.isDefect B.isConformal.isDefect_identity
    (O.isBimoduleUnitary_vacuumIso D) (O.isBimoduleUnitary_vacuumIso E)
    (O.isBimoduleUnitary_vacuumIso (O.comp D E))
    (O.vacuumIso (Defect.identity B)) (O.isBimoduleUnitary_vacuumIso (Defect.identity B)) hc hci
    hU hr hΘC hΘ hUΘ (turnedProduct hQ' R)
  have hξ := isPositiveVector_turnedVector hQ (O.middleRead B U) (O.vacuumIso D)
  have ht : ∀ ξ η, R.tmul (turnedVector hQ' (turnedVector hQ ξ)) η = R.tmul ξ η := fun ξ η =>
    congrArg (R.tmul · η) (turnedVector_symm_turnedVector hQ ξ)
  refine ⟨p, isHorizontalFusionUnitary_turnedProduct hQ' hp, fun ξ k h h' => ?_, ?_,
    fun ξ L h hL => hcp _ L ((hξ ξ).2 h) fun k => (hL k).trans ?_, fun ξ η => ?_⟩
  · exact (congrArg (fun w => (O.vacuumIso (O.comp D E)).symm (p w) ∈
      (O.standard (O.comp D E)).cone) (ht ξ k)).mp (hpos _ k ((hξ ξ).2 h) h')
  · refine hd.mono (Submodule.span_mono ?_)
    rintro _ ⟨ξ, k, h, h', rfl⟩
    refine ⟨turnedVector hQ' ξ, k, (hξ _).1 ?_, h', rfl⟩
    rwa [turnedVector_turnedVector_symm]
  · exact congrArg (fun w => (O.vacuumIso (O.comp D E)).symm (p w)) (ht ξ _).symm
  · obtain ⟨ξ', h, h'⟩ := hJ (turnedVector hQ ξ) η
    refine ⟨turnedVector hQ' ξ', fun v => ?_, h'.trans ?_⟩
    · obtain ⟨v, rfl⟩ := Q.surjective v
      exact h v
    · exact congrArg (fun w => O.vacuumIso (O.comp D E) ((O.standard (O.comp D E)).J
        ((O.vacuumIso (O.comp D E)).symm (p w)))) (ht ξ η)

/-- **A positive presentation exists.** -/
theorem exists_isPositive {A B C : FiniteNet}
    {U : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space}
    (hU : O.IsRealUnit B U) (D : Defect A B) (E : Defect B C) :
    ∃ p : O.VacuumPresentation D E, O.IsPositive U p := by
  obtain ⟨p, hp, h, -⟩ :=
    dense_positiveTensors hU (O.horizontalFusion (O.vacuum D) (O.vacuum E)).product
  exact ⟨⟨_, p, hp⟩, h⟩

/-- **Fusions of vacuum sectors of defects of finite nets are vacuum sectors.** -/
theorem isVacuum_of_isHorizontalFusion {A B C : FiniteNet} {D : Defect A B} {E : Defect B C}
    {F : Defect A C} (φ : BicolouredNet.Fusion D.net E.net F.net) {H : Sector D.net D.net}
    {K : Sector E.net E.net} {L : Sector F.net F.net} (hH : H.IsVacuum) (hK : K.IsVacuum)
    (hL : Sector.IsHorizontalFusion φ φ H K L) : L.IsVacuum := by
  have := D.separable BiInterval.standard
  have := E.separable BiInterval.standard
  exact FieldTheoryResults.ConformalNets.isVacuum_of_isHorizontalFusion φ B.isConformal B.isFinite
    D.isDefect E.isDefect hH hK hL

set_option maxHeartbeats 400000 in
-- the Connes fusion makes the unification of instances slow
/-- **Positive presentations respect the maps of vacuum sectors.** -/
theorem respectsVacuumMaps_of_isPositive {A A' B B' C C' : FiniteNet}
    {U : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space}
    {U' : (O.middle B').space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B')).sector.space}
    (hU : O.IsRealUnit B U) {D : Defect A B} {D' : Defect A' B'} {E : Defect B C}
    {E' : Defect B' C'} {p : O.VacuumPresentation D E} {p' : O.VacuumPresentation D' E'}
    (hp : O.IsPositive U p) (hp' : O.IsPositive U' p')
    (d : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A', B', D'⟩)
    (hnat : ∀ {W₀ : (O.middle B).space ≃ₗᵢ[ℂ] (O.middle B').space}
      {e : (O.vacuum (Defect.identity B)).sector.space →L[ℂ]
        (O.vacuum (Defect.identity B')).sector.space},
      IsCanonicalUnitary (O.middle B) (O.middle B') (d.tgt.hom gluingInterval) W₀ →
        IsVacuumMap (X := (O.vacuum (Defect.identity B)).sector.toBimodule)
          (X' := (O.vacuum (Defect.identity B')).sector.toBimodule)
          (d.tgt.hom BiInterval.standard.oriented) (O.vacuumIso (Defect.identity B))
          (O.vacuumIso (Defect.identity B')) e → ∀ w, e (U w) = U' (W₀ w))
    (γ : NetIso C.net C'.net) (ε : DefectIsoOver d.tgt γ E.net E'.net)
    (κ : DefectIsoOver d.src γ (O.comp D E).net (O.comp D' E').net)
    (hκ : IsFusedIso (O.fusion D E) (O.fusion D' E') d.iso ε κ) :
    RespectsVacuumMaps p p' d ⟨d.tgt, γ, ε⟩ ⟨d.src, γ, κ⟩ := by
  let e : DefectHom ⟨B, C, E⟩ ⟨B', C', E'⟩ := ⟨d.tgt, γ, ε⟩
  let k₀ : DefectHom ⟨A, C, O.comp D E⟩ ⟨A', C', O.comp D' E'⟩ := ⟨d.src, γ, κ⟩
  obtain ⟨hdu, hdl⟩ := O.vacuumFunctor_map_boundary (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d
  obtain ⟨heu, hel⟩ := O.vacuumFunctor_map_boundary (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e
  let f := O.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d
  let g := O.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e
  have hm : (f : SectorHom _ _).tgt = (g : SectorHom _ _).src :=
    (congrArg DefectHom.tgt hdu).trans (congrArg DefectHom.src heu).symm
  have hfu : ∀ I x, (f : SectorHom _ _).upper.hom I x = d.iso.hom I x := fun I x =>
    (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hdu :)
  have hgu : ∀ I x, (g : SectorHom _ _).upper.hom I x = ε.hom I x := fun I x =>
    (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) heu :)
  -- the three maps of vacuum sectors
  obtain ⟨Wd, hWd, hf⟩ := (O.isVacuumMap_vacuumFunctor (X := ⟨A, B, D⟩)
    (Y := ⟨A', B', D'⟩) d).exists_isCanonicalUnitary
  obtain ⟨We, hWe, hg⟩ := (O.isVacuumMap_vacuumFunctor (X := ⟨B, C, E⟩)
    (Y := ⟨B', C', E'⟩) e).exists_isCanonicalUnitary
  obtain ⟨Wk, hWk, hk⟩ := (O.isVacuumMap_vacuumFunctor (X := ⟨A, C, O.comp D E⟩)
    (Y := ⟨A', C', O.comp D' E'⟩) k₀).exists_isCanonicalUnitary
  let T := SectorHom.toCLM (O.vacuumFunctor.map (X := ⟨A, C, O.comp D E⟩)
    (Y := ⟨A', C', O.comp D' E'⟩) k₀)
  -- the fused operator
  let σ : NormalStarAlgHom (B.net.alg gluingInterval).alg (B'.net.alg gluingInterval).alg :=
    (g : SectorHom _ _).src.hom gluingInterval
  have hσ : Function.Bijective σ.toStarAlgHom := (g : SectorHom _ _).src.bijective _
  obtain ⟨W₀, hW₀⟩ := exists_isCanonicalUnitary (O.middle B) (O.middle B') σ hσ
  have hf₁ := SectorHom.comm_first f (g : SectorHom _ _).src hm
  have hg₁ := SectorHom.comm_second g
  obtain ⟨Q, hQ⟩ := exists_isFusedOperator (W := W₀) p.product p'.product
    ((f : SectorHom _ _).upper.hom BiInterval.standard.leftPart)
    ((g : SectorHom _ _).lower.hom BiInterval.standard.rightPart) hσ hW₀ hf₁ hg₁
  have hfi : ∀ u v, ⟪SectorHom.toCLM f u, SectorHom.toCLM f v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v => by
    obtain ⟨u, rfl⟩ := (O.vacuumIso D).surjective u
    obtain ⟨v, rfl⟩ := (O.vacuumIso D).surjective v
    exact (congrArg₂ (fun a b => ⟪a, b⟫_ℂ) (hf u) (hf v)).trans
      (((O.vacuumIso D').inner_map_map _ _).trans ((Wd.inner_map_map _ _).trans
        ((O.vacuumIso D).inner_map_map _ _).symm))
  have hgi : ∀ u v, ⟪SectorHom.toCLM g u, SectorHom.toCLM g v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v => by
    obtain ⟨u, rfl⟩ := (O.vacuumIso E).surjective u
    obtain ⟨v, rfl⟩ := (O.vacuumIso E).surjective v
    exact (congrArg₂ (fun a b => ⟪a, b⟫_ℂ) (hg u) (hg v)).trans
      (((O.vacuumIso E').inner_map_map _ _).trans ((We.inner_map_map _ _).trans
        ((O.vacuumIso E).inner_map_map _ _).symm))
  have hQi : ∀ w, ‖Q w‖ = ‖w‖ := hQ.norm_apply hfi hgi
  refine ⟨W₀, hσ, hW₀, hf₁, hg₁, fun ξ ξ' η he => ?_⟩
  show p'.iso.symm (T (p.iso (p.product.tmul ξ η))) =
    p'.product.tmul ξ' (SectorHom.toCLM g η)
  -- the middle unit is natural
  let α := d.tgt
  have hα : (g : SectorHom _ _).src = α := congrArg DefectHom.src heu
  obtain ⟨W₁, hW₁⟩ := exists_isCanonicalUnitary (O.standard (Defect.identity B))
    (O.standard (Defect.identity B')) (α.hom BiInterval.standard.oriented) (α.bijective _)
  let eI : (O.vacuum (Defect.identity B)).sector.space →L[ℂ]
      (O.vacuum (Defect.identity B')).sector.space :=
    (((O.vacuumIso (Defect.identity B)).symm.trans W₁).trans
      (O.vacuumIso (Defect.identity B'))).toContinuousLinearEquiv
  have hW₀' : IsCanonicalUnitary (O.middle B) (O.middle B') (α.hom gluingInterval) W₀ :=
    ⟨fun x v => (hW₀.1 x v).trans
      (congrArg (fun q : NetIso _ _ => (O.middle B').rep (q.hom gluingInterval x) (W₀ v)) hα),
      hW₀.2⟩
  have hUnit : ∀ w, O.middleRead B' U' (W₀ w) = W₁ (O.middleRead B U w) := fun w => by
    have h := hnat hW₀' ⟨α.bijective _, O.isBimoduleUnitary_vacuumIso _,
      O.isBimoduleUnitary_vacuumIso _, W₁, hW₁, fun v =>
      congrArg (fun z => O.vacuumIso (Defect.identity B') (W₁ z))
        ((O.vacuumIso (Defect.identity B)).symm_apply_apply v)⟩ (e := eI) w
    show (O.vacuumIso (Defect.identity B')).symm (U' (W₀ w)) = _
    rw [← h]
    exact (O.vacuumIso (Defect.identity B')).symm_apply_apply _
  -- the two maps agree
  obtain ⟨h₁, h₂, -⟩ := p.isHorizontalFusionUnitary.halves
  obtain ⟨h₁', h₂', -⟩ := p'.isHorizontalFusionUnitary.halves
  let Qc : (O.vacuum (O.comp D E)).sector.space →L[ℂ] (O.vacuum (O.comp D' E')).sector.space :=
    (p'.iso.toContinuousLinearEquiv :
        p'.product.toBimodule.space →L[ℂ] (O.vacuum (O.comp D' E')).sector.space) ∘L Q ∘L
      (p.iso.symm.toContinuousLinearEquiv :
        (O.vacuum (O.comp D E)).sector.space →L[ℂ] p.product.toBimodule.space)
  have hQc : ∀ ξ η ξ', (∀ v, ξ'.1 (W₀ v) = SectorHom.toCLM f (ξ.1 v)) →
      Qc (p.iso (p.product.tmul ξ η)) = p'.iso (p'.product.tmul ξ' (SectorHom.toCLM g η)) :=
    fun ξ η ξ' he => by
      show p'.iso (Q (p.iso.symm (p.iso (p.product.tmul ξ η)))) = _
      rw [p.iso.symm_apply_apply]
      exact congrArg p'.iso (hQ.map_tmul ξ ξ' η he)
  let P := transportSector rfl rfl κ κ (O.vacuum (O.comp D' E')).sector
  have hQu : ∀ x, Qc ∘L (O.vacuum (O.comp D E)).sector.upper _ BiInterval.isUpper_standard x =
      P.upper _ BiInterval.isUpper_standard x ∘L Qc :=
    Sector.comp_eq_of_generated
      (f₁ := (O.fusion D E).left BiInterval.standard)
      (f₂ := (O.fusion D E).right BiInterval.standard)
      ((O.vacuum (O.comp D E)).sector.upper_normal _ _) (P.upper_normal _ _)
      (fun x => map_star ((O.fusion D E).left BiInterval.standard).toStarAlgHom x)
      (fun y => map_star ((O.fusion D E).right BiInterval.standard).toStarAlgHom y)
      ((O.fusion D E).generate BiInterval.standard) Qc
      (fun x => by
        refine ContinuousLinearMap.ext fun w => ?_
        obtain ⟨w, rfl⟩ := p.iso.surjective w
        refine DFunLike.congr_fun (p.product.ext_tmul (A := (Qc ∘L _) ∘L
          (p.iso.toContinuousLinearEquiv :
            p.product.toBimodule.space →L[ℂ] (O.vacuum (O.comp D E)).sector.space))
          (B := (_ ∘L Qc) ∘L
          (p.iso.toContinuousLinearEquiv :
            p.product.toBimodule.space →L[ℂ] (O.vacuum (O.comp D E)).sector.space)) fun ξ η => ?_) w
        obtain ⟨ξ', hξ⟩ := hQ.exists_boundedVector ξ
        let G : Sector.Gluing (O.vacuum D).sector (O.vacuum E).sector := ⟨O.middle B, p.product⟩
        let G' : Sector.Gluing (O.vacuum D').sector (O.vacuum E').sector :=
          ⟨O.middle B', p'.product⟩
        let ξa : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule :=
          ⟨_, comp_mem_boundedVectors G
            (upper_leftPart_comp_right (O.vacuum D).sector BiInterval.isUpper_standard x) ξ⟩
        let ξa' : (O.middle B').boundedVectors (O.vacuum D').sector.firstBimodule :=
          ⟨_, comp_mem_boundedVectors G'
            (upper_leftPart_comp_right (O.vacuum D').sector BiInterval.isUpper_standard
              ((f : SectorHom _ _).upper.hom BiInterval.standard.leftPart x)) ξ'⟩
        refine (congrArg Qc ((p.iso.apply_symm_apply _).symm.trans
          (congrArg p.iso (h₁ x ξ ξa η rfl)))).trans ?_
        refine (hQc ξa η ξa' fun v => ((congrArg _ (hξ v)).trans
          (DFunLike.congr_fun ((f : SectorHom _ _).comm_upper _ BiInterval.isUpper_leftPart x)
            (ξ.1 v)).symm)).trans ?_
        refine ((p'.iso.apply_symm_apply _).symm.trans (congrArg p'.iso
          (h₁' _ ξ' ξa' (SectorHom.toCLM g η) rfl))).symm.trans ?_
        exact congrArg₂ (fun z q => (O.vacuum (O.comp D' E')).sector.upper _
          BiInterval.isUpper_standard z q)
          ((congrArg ((O.fusion D' E').left BiInterval.standard) (hfu _ x)).trans
            ((hκ BiInterval.standard).1 x).symm)
          (hQc ξ η ξ' hξ).symm)
      fun y => by
        refine ContinuousLinearMap.ext fun w => ?_
        obtain ⟨w, rfl⟩ := p.iso.surjective w
        refine DFunLike.congr_fun (p.product.ext_tmul (A := (Qc ∘L _) ∘L
          (p.iso.toContinuousLinearEquiv :
            p.product.toBimodule.space →L[ℂ] (O.vacuum (O.comp D E)).sector.space))
          (B := (_ ∘L Qc) ∘L
          (p.iso.toContinuousLinearEquiv :
            p.product.toBimodule.space →L[ℂ] (O.vacuum (O.comp D E)).sector.space)) fun ξ η => ?_) w
        obtain ⟨ξ', hξ⟩ := hQ.exists_boundedVector ξ
        refine (congrArg Qc ((p.iso.apply_symm_apply _).symm.trans
          (congrArg p.iso (h₂ y ξ η)))).trans ?_
        refine (hQc ξ _ ξ' hξ).trans ?_
        refine (congrArg (fun q => p'.iso (p'.product.tmul ξ' q))
          (DFunLike.congr_fun ((g : SectorHom _ _).comm_upper _ BiInterval.isUpper_rightPart y)
            η)).trans ?_
        refine ((p'.iso.apply_symm_apply _).symm.trans (congrArg p'.iso
          (h₂' _ ξ' (SectorHom.toCLM g η)))).symm.trans ?_
        exact congrArg₂ (fun z q => (O.vacuum (O.comp D' E')).sector.upper _
          BiInterval.isUpper_standard z q)
          ((congrArg ((O.fusion D' E').right BiInterval.standard) (hgu _ y)).trans
            ((hκ BiInterval.standard).2 y).symm)
          (hQc ξ η ξ' hξ).symm
  let u := O.vacuumIso (O.comp D E)
  let u' := O.vacuumIso (O.comp D' E')
  let z : (O.standard (O.comp D E)).space →ₗᵢ[ℂ] (O.standard (O.comp D E)).space :=
    { toLinearMap := ((Wk.symm.toContinuousLinearEquiv :
          (O.standard (O.comp D' E')).space →L[ℂ] (O.standard (O.comp D E)).space) ∘L
        (u'.symm.toContinuousLinearEquiv :
          (O.vacuum (O.comp D' E')).sector.space →L[ℂ] (O.standard (O.comp D' E')).space) ∘L
        Qc ∘L (u.toContinuousLinearEquiv :
          (O.standard (O.comp D E)).space →L[ℂ] (O.vacuum (O.comp D E)).sector.space))
      norm_map' := fun v => by
        show ‖Wk.symm (u'.symm (p'.iso (Q (p.iso.symm (u v)))))‖ = ‖v‖
        rw [Wk.symm.norm_map, u'.symm.norm_map, p'.iso.norm_map, hQi, p.iso.symm.norm_map,
          u.norm_map] }
  obtain ⟨hul, -⟩ := O.isBimoduleUnitary_vacuumIso (O.comp D E)
  obtain ⟨hul', -⟩ := O.isBimoduleUnitary_vacuumIso (O.comp D' E')
  obtain ⟨q, hq, hpos₀, hd, -⟩ := dense_positiveTensors hU (D := D) (E := E) p.product
  let j : p.product.toBimodule.space ≃ₗᵢ[ℂ] (O.standard (O.comp D E)).space := p.iso.trans u.symm
  have hz : ∀ v, z v = v := eq_self_of_commute_of_mem_cone _ z (fun x v => Wk.injective (by
      refine (Wk.apply_symm_apply _).trans ?_
      refine Eq.trans ?_ (hWk.1 x _).symm
      refine u'.injective (Eq.trans ?_ (hul' _ _).symm)
      refine (u'.apply_symm_apply _).trans ?_
      refine (congrArg Qc (hul x v)).trans ((DFunLike.congr_fun (hQu x) (u v)).trans ?_)
      refine congrArg (fun w => (O.vacuum (O.comp D' E')).sector.upper _
        BiInterval.isUpper_standard (κ.hom BiInterval.standard x) w) ?_
      exact ((congrArg u' (Wk.apply_symm_apply _)).trans (u'.apply_symm_apply _)).symm))
    (P := j '' positiveTensors (O.middleRead B U) (O.vacuumIso D) (O.vacuumIso E) p.product) (by
      rintro _ ⟨_, ⟨ξ, η, h, h', rfl⟩, rfl⟩
      refine ⟨hp ξ η h h', ?_⟩
      obtain ⟨ξ', hξ⟩ := exists_boundedVector_over
          (X := (O.vacuum D).sector.firstBimodule) (X' := (O.vacuum D').sector.firstBimodule)
          (f := SectorHom.toCLM f) hσ hW₀.right hf₁ ξ
      refine (hWk.2 _).2 ?_
      show Wk (Wk.symm (u'.symm (Qc (u (u.symm (p.iso (p.product.tmul ξ η))))))) ∈ _
      rw [Wk.apply_symm_apply, u.apply_symm_apply, hQc ξ η ξ' hξ]
      refine hp' ξ' _ (IsPositiveVector.map (α.bijective _) (d.iso.bijective _) hW₁ hWd hUnit hf h
        hξ) ?_
      obtain ⟨k, rfl⟩ := (O.vacuumIso E).surjective η
      rw [(O.vacuumIso E).symm_apply_apply] at h'
      have e' : SectorHom.toCLM g (O.vacuumIso E k) = O.vacuumIso E' (We k) := hg k
      refine (congrArg (fun q => (O.vacuumIso E').symm q ∈ (O.standard E').cone) e').mpr ?_
      exact ((O.vacuumIso E').symm_apply_apply (We k)).symm ▸ (hWe.2 k).1 h') (by
    refine (j.surjective.denseRange.dense_image j.continuous hd).mono ?_
    exact fun _ hw => (Submodule.map_span_le j.toLinearEquiv.toLinearMap _ _).2
      (fun x hx => Submodule.subset_span (Set.mem_image_of_mem j hx))
      (Set.mem_image _ _ _ |>.2 hw))
  refine p'.iso.injective ((p'.iso.apply_symm_apply _).trans ((hQc ξ η ξ' he).symm.trans ?_).symm)
  obtain ⟨v, hv⟩ := u.surjective (p.iso (p.product.tmul ξ η))
  rw [← hv]
  refine Eq.trans ?_ (hk v).symm
  exact ((congrArg u' (Wk.apply_symm_apply _)).trans (u'.apply_symm_apply _)).symm.trans
    (congrArg (fun w => u' (Wk w)) (hz v))

end Operations

end FieldTheoryResults.ConformalNets
