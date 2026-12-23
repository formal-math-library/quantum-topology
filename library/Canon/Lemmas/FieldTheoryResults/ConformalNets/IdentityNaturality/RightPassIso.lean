/-
The right identity pass as a natural isomorphism of sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.PassRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentitySectors

/-!
# The right identity pass of the 3-category of conformal nets

For a gap unit, twists of the right identities through one collapse and a presentation of the fused
vacuum sector, the right identity pass is an isomorphism of sectors over identities. It is natural
for the values of the operations on morphisms.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsRightPassIso`: the right identity pass of chosen operations.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isRightPassIso`: it exists.
* `FieldTheoryResults.ConformalNets.IsRightPassIso.unique`: it is unique.
* `FieldTheoryResults.ConformalNets.IsRightPassIso.natural`: it is natural.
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

/-- `e` is the right identity pass at `H` for a gap unit, a presentation of the fused vacuum sector
of the lower defect and the twists of the two right identities: over the identities, the pass
through the lower twist expanded by the presentation. -/
def IsRightPassIso (O : Operations) (H : DefectSector D E)
    (U₀ : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space)
    (p : O.VacuumPresentation E (Defect.identity B))
    (u : (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space)
    (w : (O.standard E).space ≃ₗᵢ[ℂ] (O.rightUnit E).sector.space)
    (e : (⟨A, B, O.comp D (Defect.identity B), E,
        O.vertical (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)⟩ : SectorObj) ≅
      ⟨A, B, O.comp D (Defect.identity B), E, O.vertical (O.rightUnit D) H⟩) : Prop :=
  SectorObj.upperFunctor.map e.hom = 𝟙 (⟨A, B, O.comp D (Defect.identity B)⟩ : DefectObj) ∧
    SectorObj.lowerFunctor.map e.hom = 𝟙 (⟨A, B, E⟩ : DefectObj) ∧
    ∃ v P, IsRightExpandedTwist O U₀ p w v ∧ IsRightPass O H U₀ u v P ∧
      ∀ z, SectorHom.toCLM e.hom z = P z

variable {U₀ : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space}
  {p : O.VacuumPresentation E (Defect.identity B)}
  {u : (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
  {w : (O.standard E).space ≃ₗᵢ[ℂ] (O.rightUnit E).sector.space}

/-- **The right identity pass exists**, for a gap unit of two collapses and twists through the
upper one. -/
theorem exists_isRightPassIso {c d : ℝ → ℝ} {hc : IsGapCollapse c} (hd : IsGapCollapse d)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hid' : ∀ y, -(2 / 3) ≤ y → d y = y)
    (hU₀ : IsGapUnitRight c d (O.middle B) U₀)
    {ut : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
    (hu : O.IsRightTwist hc ut) (H : DefectSector D E)
    (p : O.VacuumPresentation E (Defect.identity B)) :
    ∃ e, IsRightPassIso O H U₀ p (ut D) (ut E) e := by
  obtain ⟨αD, hαD, hD, hD₁⟩ := hu D
  obtain ⟨αE, hαE, hE, hE₁⟩ := hu E
  obtain ⟨β, hβ⟩ := exists_isMirroredCollapseHom B.isConformal E.isDefect (exists_isVacuum E)
    (O.fusion E (Defect.identity B)) hd
  obtain ⟨v, hv, hvl, hvr⟩ := exists_isRightExpandedTwist hid hid' hU₀ p hαE hβ hE₁ hE
  obtain ⟨P, hP⟩ := exists_isRightPass (u := ut D) (v := v) H hU₀.1 hD₁ hvl
  obtain ⟨e, he₁, he₂, he₃, -⟩ := exists_sectorIso P
    (hP.isBimoduleUnitary hid hid' hU₀ hαD hβ hD₁ hD hvr)
  exact ⟨e, he₁, he₂, v, P, hv, hP, he₃⟩

/-- The right identity pass is unique. -/
theorem IsRightPassIso.unique {e e'} (h : IsRightPassIso O H U₀ p u w e)
    (h' : IsRightPassIso O H U₀ p u w e')
    (hu : ∀ y z, u (((O.standard D).right y).unop z) =
      ((O.rightUnit D).sector.toBimodule.right y).unop (u z)) : e = e' := by
  obtain ⟨h₁, h₂, v, P, hv, hP, he⟩ := h
  obtain ⟨h₁', h₂', v', P', hv', hP', he'⟩ := h'
  obtain rfl := hv.unique hv'
  obtain rfl := hP.unique hP' hu
  exact Iso.ext (Operations.sectorHom_eq (h₁.trans h₁'.symm) (h₂.trans h₂'.symm)
    fun z => (he z).trans (he' z).symm)

/-- **The right identity pass is natural** for the values of the operations on morphisms, when the
gap units and the presentations are and the identities act through the twists. -/
theorem IsRightPassIso.natural
    {U₀' : (O.middle B').space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B')).sector.space}
    {p' : O.VacuumPresentation E' (Defect.identity B')}
    {u' : (O.standard D').space ≃ₗᵢ[ℂ] (O.rightUnit D').sector.space}
    {w' : (O.standard E').space ≃ₗᵢ[ℂ] (O.rightUnit E').sector.space}
    {e e'} (h : IsRightPassIso O H U₀ p u w e) (h' : IsRightPassIso O H' U₀' p' u' w' e')
    (hu : ∀ y z, u (((O.standard D).right y).unop z) =
      ((O.rightUnit D).sector.toBimodule.right y).unop (u z))
    (hu' : ∀ y z, u' (((O.standard D').right y).unop z) =
      ((O.rightUnit D').sector.toBimodule.right y).unop (u' z))
    (f : SectorHom ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
    (hgap : ∀ {W₀ : (O.middle B).space ≃ₗᵢ[ℂ] (O.middle B').space}
        {g : (O.vacuum (Defect.identity B)).sector.space →L[ℂ]
          (O.vacuum (Defect.identity B')).sector.space},
      IsCanonicalUnitary (O.middle B) (O.middle B') (f.tgt.hom gluingInterval) W₀ →
        IsVacuumMap (X := (O.vacuum (Defect.identity B)).sector.toBimodule)
          (X' := (O.vacuum (Defect.identity B')).sector.toBimodule)
          (f.tgt.hom standard.oriented) (O.vacuumIso (Defect.identity B))
          (O.vacuumIso (Defect.identity B')) g →
        ∀ z, g (U₀ z) = U₀' (W₀ z))
    (m : SectorHom ⟨A, B, O.comp D (Defect.identity B), O.comp E (Defect.identity B),
        O.whiskerRight H (Defect.identity B)⟩
      ⟨A', B', O.comp D' (Defect.identity B'), O.comp E' (Defect.identity B'),
        O.whiskerRight H' (Defect.identity B')⟩)
    {a : (O.rightUnit D).sector.space →L[ℂ] (O.rightUnit D').sector.space}
    {b : (O.rightUnit E).sector.space →L[ℂ] (O.rightUnit E').sector.space}
    {k : (⟨A, B, O.comp D (Defect.identity B), E,
        O.vertical (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)⟩ : SectorObj) ⟶
      ⟨A', B', O.comp D' (Defect.identity B'), E',
        O.vertical (O.whiskerRight H' (Defect.identity B')) (O.rightUnit E')⟩}
    {l : (⟨A, B, O.comp D (Defect.identity B), E, O.vertical (O.rightUnit D) H⟩ : SectorObj) ⟶
      ⟨A', B', O.comp D' (Defect.identity B'), E', O.vertical (O.rightUnit D') H'⟩}
    (hp : Operations.RespectsVacuumMaps p p' (SectorObj.lowerFunctor.map f)
      (identityFunctor.map (X := B) (Y := B') f.tgt) (SectorObj.lowerFunctor.map m))
    (hm : IsHorizontalValue (O.rightFusion H (Defect.identity B))
      (O.rightFusion H' (Defect.identity B'))
      f (O.vacuumFunctor.map (X := ⟨B, B, Defect.identity B⟩)
        (Y := ⟨B', B', Defect.identity B'⟩) (identityFunctor.map (X := B) (Y := B') f.tgt))
      m.toCLM)
    (ha : IsTwistMap (f.upper.hom standard) u u' a) (hb : IsTwistMap (f.lower.hom standard) w w' b)
    (hl : IsConnesFusionMap (f.upper.hom standard) (O.verticalFusion (O.rightUnit D) H).product
      (O.verticalFusion (O.rightUnit D) H).iso (O.verticalFusion (O.rightUnit D') H').product
      (O.verticalFusion (O.rightUnit D') H').iso a f.toCLM (SectorHom.toCLM l))
    (hk : IsConnesFusionMap (m.lower.hom standard)
      (O.verticalFusion (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).product
      (O.verticalFusion (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).iso
      (O.verticalFusion (O.whiskerRight H' (Defect.identity B')) (O.rightUnit E')).product
      (O.verticalFusion (O.whiskerRight H' (Defect.identity B')) (O.rightUnit E')).iso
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
  have hbv := hv.natural hv' hp (fun h₁ h₂ => hgap h₁ h₂) hW hT₂.isCanonicalUnitary (hb hW)
  let ι : DefectHom ⟨B, B, Defect.identity B⟩ ⟨B', B', Defect.identity B'⟩ :=
    identityFunctor.map (X := B) (Y := B') f.tgt
  have hs : (O.vacuumFunctor.map (X := ⟨B, B, Defect.identity B⟩)
      (Y := ⟨B', B', Defect.identity B'⟩) ι).src = f.tgt :=
    congrArg DefectHom.src (O.vacuumFunctor_map_boundary (X := ⟨B, B, Defect.identity B⟩)
      (Y := ⟨B', B', Defect.identity B'⟩) ι).1
  have hW₀ := hT₀.isCanonicalUnitary
  rw [hs] at hW₀
  have hnat := hP.natural hP' hu hu'
    (fun y => hgap hW₀ (O.isVacuumMap_vacuumFunctor
      (X := ⟨B, B, Defect.identity B⟩) (Y := ⟨B', B', Defect.identity B'⟩) ι) y)
    (ha hT₁.isCanonicalUnitary) hbv hT₀ hT₁ hT₂ z
  exact (he' _).trans (hnat.symm.trans (congrArg (SectorHom.toCLM l) (he z).symm))

end FieldTheoryResults.ConformalNets
