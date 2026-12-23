/-
The left identity pass as a natural isomorphism of sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.Pass
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentitySectors

/-!
# The left identity pass of the 3-category of conformal nets

For a gap unit, twists of the left identities through one collapse and a presentation of the fused
vacuum sector, the left identity pass is an isomorphism of sectors over identities. It is natural
for the values of the operations on morphisms.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsLeftPassIso`: the left identity pass of chosen operations.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isLeftPassIso`: it exists.
* `FieldTheoryResults.ConformalNets.IsLeftPassIso.unique`: it is unique.
* `FieldTheoryResults.ConformalNets.IsLeftPassIso.natural`: it is natural.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {O : Operations} {A A' B B' : FiniteNet}

variable {D E : Defect A B} {D' E' : Defect A' B'} {H : DefectSector D E}
  {H' : DefectSector D' E'}

/-- `e` is the left identity pass at `H` for a gap unit, a presentation of the fused vacuum sector
of the lower defect and the twists of the two left identities: over the identities, the pass
through the lower twist expanded by the presentation. -/
def IsLeftPassIso (O : Operations) (H : DefectSector D E)
    (U₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space)
    (p : O.VacuumPresentation (Defect.identity A) E)
    (u : (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space)
    (w : (O.standard E).space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space)
    (e : (⟨A, B, O.comp (Defect.identity A) D, E,
        O.vertical (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)⟩ : SectorObj) ≅
      ⟨A, B, O.comp (Defect.identity A) D, E, O.vertical (O.leftUnit D) H⟩) : Prop :=
  SectorObj.upperFunctor.map e.hom = 𝟙 (⟨A, B, O.comp (Defect.identity A) D⟩ : DefectObj) ∧
    SectorObj.lowerFunctor.map e.hom = 𝟙 (⟨A, B, E⟩ : DefectObj) ∧
    ∃ v P, IsExpandedTwist O U₀ p w v ∧ IsLeftPass O H U₀ u v P ∧
      ∀ z, SectorHom.toCLM e.hom z = P z

variable {U₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space}
  {p : O.VacuumPresentation (Defect.identity A) E}
  {u : (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
  {w : (O.standard E).space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space}

/-- **The left identity pass exists**, for a gap unit of two collapses and twists through the
upper one. -/
theorem exists_isLeftPassIso {c d : ℝ → ℝ} {hc : IsGapCollapse c} (hd : IsGapCollapse d)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hid' : ∀ y, -(2 / 3) ≤ y → d y = y)
    (hU₀ : IsGapUnit c d (O.middle A) U₀)
    {ut : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    (hu : O.IsLeftTwist hc ut) (H : DefectSector D E)
    (p : O.VacuumPresentation (Defect.identity A) E) :
    ∃ e, IsLeftPassIso O H U₀ p (ut D) (ut E) e := by
  obtain ⟨αD, hαD, hD, hD₁⟩ := hu D
  obtain ⟨αE, hαE, hE, hE₁⟩ := hu E
  obtain ⟨β, hβ⟩ := exists_isCollapseHom A.isConformal E.isDefect (exists_isVacuum E)
    (O.fusion (Defect.identity A) E) hd
  obtain ⟨v, hv, hvl, hvr⟩ := exists_isExpandedTwist hid hid' hU₀ p hαE hβ hE₁ hE
  obtain ⟨P, hP⟩ := exists_isLeftPass (u := ut D) (v := v) H hU₀.1 hD₁ hvl
  obtain ⟨e, he₁, he₂, he₃, -⟩ := exists_sectorIso P
    (hP.isBimoduleUnitary hid hid' hU₀ hαD hβ hD₁ hD hvr)
  exact ⟨e, he₁, he₂, v, P, hv, hP, he₃⟩

/-- The left identity pass is unique. -/
theorem IsLeftPassIso.unique {e e'} (h : IsLeftPassIso O H U₀ p u w e)
    (h' : IsLeftPassIso O H U₀ p u w e')
    (hU₀ : ∀ y z, U₀ (((O.middle A).right y).unop z) =
      ((O.vacuum (Defect.identity A)).sector.firstBimodule.right y).unop (U₀ z))
    (hu : ∀ y z, u (((O.standard D).right y).unop z) =
      ((O.leftUnit D).sector.toBimodule.right y).unop (u z)) : e = e' := by
  obtain ⟨h₁, h₂, v, P, hv, hP, he⟩ := h
  obtain ⟨h₁', h₂', v', P', hv', hP', he'⟩ := h'
  obtain rfl := hv.unique hv' hU₀
  obtain rfl := hP.unique hP' hU₀ hu
  exact Iso.ext (Operations.sectorHom_eq (h₁.trans h₁'.symm) (h₂.trans h₂'.symm)
    fun z => (he z).trans (he' z).symm)

/-- **The left identity pass is natural** for the values of the operations on morphisms, when the
gap units and the presentations are and the identities act through the twists. -/
theorem IsLeftPassIso.natural
    {U₀' : (O.middle A').space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A')).sector.space}
    {p' : O.VacuumPresentation (Defect.identity A') E'}
    {u' : (O.standard D').space ≃ₗᵢ[ℂ] (O.leftUnit D').sector.space}
    {w' : (O.standard E').space ≃ₗᵢ[ℂ] (O.leftUnit E').sector.space}
    {e e'} (h : IsLeftPassIso O H U₀ p u w e) (h' : IsLeftPassIso O H' U₀' p' u' w' e')
    (hU₀ : ∀ y z, U₀ (((O.middle A).right y).unop z) =
      ((O.vacuum (Defect.identity A)).sector.firstBimodule.right y).unop (U₀ z))
    (hU₀' : ∀ y z, U₀' (((O.middle A').right y).unop z) =
      ((O.vacuum (Defect.identity A')).sector.firstBimodule.right y).unop (U₀' z))
    (hu : ∀ y z, u (((O.standard D).right y).unop z) =
      ((O.leftUnit D).sector.toBimodule.right y).unop (u z))
    (hu' : ∀ y z, u' (((O.standard D').right y).unop z) =
      ((O.leftUnit D').sector.toBimodule.right y).unop (u' z))
    (f : SectorHom ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
    (hgap : ∀ {W₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.middle A').space}
        {g : (O.vacuum (Defect.identity A)).sector.space →L[ℂ]
          (O.vacuum (Defect.identity A')).sector.space},
      IsCanonicalUnitary (O.middle A) (O.middle A') (f.src.hom gluingInterval) W₀ →
        IsVacuumMap (X := (O.vacuum (Defect.identity A)).sector.toBimodule)
          (X' := (O.vacuum (Defect.identity A')).sector.toBimodule)
          (f.src.hom standard.oriented) (O.vacuumIso (Defect.identity A))
          (O.vacuumIso (Defect.identity A')) g →
        ∀ z, g (U₀ z) = U₀' (W₀ z))
    (m : SectorHom ⟨A, B, O.comp (Defect.identity A) D, O.comp (Defect.identity A) E,
        O.whiskerLeft (Defect.identity A) H⟩
      ⟨A', B', O.comp (Defect.identity A') D', O.comp (Defect.identity A') E',
        O.whiskerLeft (Defect.identity A') H'⟩)
    {a : (O.leftUnit D).sector.space →L[ℂ] (O.leftUnit D').sector.space}
    {b : (O.leftUnit E).sector.space →L[ℂ] (O.leftUnit E').sector.space}
    {k : (⟨A, B, O.comp (Defect.identity A) D, E,
        O.vertical (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)⟩ : SectorObj) ⟶
      ⟨A', B', O.comp (Defect.identity A') D', E',
        O.vertical (O.whiskerLeft (Defect.identity A') H') (O.leftUnit E')⟩}
    {l : (⟨A, B, O.comp (Defect.identity A) D, E, O.vertical (O.leftUnit D) H⟩ : SectorObj) ⟶
      ⟨A', B', O.comp (Defect.identity A') D', E', O.vertical (O.leftUnit D') H'⟩}
    (hp : Operations.RespectsVacuumMaps p p' (identityFunctor.map (X := A) (Y := A') f.src)
      (SectorObj.lowerFunctor.map f) (SectorObj.lowerFunctor.map m))
    (hm : IsHorizontalValue (O.leftFusion (Defect.identity A) H)
      (O.leftFusion (Defect.identity A') H')
      (O.vacuumFunctor.map (X := ⟨A, A, Defect.identity A⟩)
        (Y := ⟨A', A', Defect.identity A'⟩) (identityFunctor.map (X := A) (Y := A') f.src))
      f m.toCLM)
    (ha : IsTwistMap (f.upper.hom standard) u u' a) (hb : IsTwistMap (f.lower.hom standard) w w' b)
    (hl : IsConnesFusionMap (f.upper.hom standard) (O.verticalFusion (O.leftUnit D) H).product
      (O.verticalFusion (O.leftUnit D) H).iso (O.verticalFusion (O.leftUnit D') H').product
      (O.verticalFusion (O.leftUnit D') H').iso a f.toCLM (SectorHom.toCLM l))
    (hk : IsConnesFusionMap (m.lower.hom standard)
      (O.verticalFusion (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).product
      (O.verticalFusion (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).iso
      (O.verticalFusion (O.whiskerLeft (Defect.identity A') H') (O.leftUnit E')).product
      (O.verticalFusion (O.whiskerLeft (Defect.identity A') H') (O.leftUnit E')).iso
      m.toCLM b (SectorHom.toCLM k))
    (hu₂ : SectorObj.upperFunctor.map k = SectorObj.upperFunctor.map l)
    (hl₂ : SectorObj.lowerFunctor.map k = SectorObj.lowerFunctor.map l) :
    k ≫ e'.hom = e.hom ≫ l := by
  obtain ⟨h₁, h₂, v, P, hv, hP, he⟩ := h
  obtain ⟨h₁', h₂', v', P', hv', hP', he'⟩ := h'
  refine Operations.sectorHom_eq ?_ ?_ fun z => ?_
  · rw [Functor.map_comp, Functor.map_comp, h₁, h₁', hu₂]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Functor.map_comp, Functor.map_comp, h₂, h₂', hl₂]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  obtain ⟨W₁, hT₁⟩ := hl
  obtain ⟨W₂, hT₂⟩ := hk
  obtain ⟨W₀, hT₀⟩ := hm
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (O.standard E) (O.standard E')
    (f.lower.hom standard) (f.lower.bijective standard)
  have hbv := hv.natural hv' hU₀ hU₀' hp (fun h₁ h₂ => hgap h₁ h₂) hW hT₂.isCanonicalUnitary (hb hW)
  have hnat := hP.natural hP' hU₀ hU₀' hu hu'
    (fun y => hgap hT₀.isCanonicalUnitary (O.isVacuumMap_vacuumFunctor
      (X := ⟨A, A, Defect.identity A⟩) (Y := ⟨A', A', Defect.identity A'⟩)
      (identityFunctor.map (X := A) (Y := A') f.src)) y)
    (ha hT₁.isCanonicalUnitary) hbv hT₀ hT₁ hT₂ z
  exact (he' _).trans (hnat.symm.trans (congrArg (SectorHom.toCLM l) (he z).symm))

end FieldTheoryResults.ConformalNets
