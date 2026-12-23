/-
The cells and the morphisms of the 3-category of conformal nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Base
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalTensor
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory

/-!
# Morphisms of the 3-category of conformal nets

The objects of cells of nets are built from the chosen tensor products. In objects of cells that are
those of nets, defects and sectors, the morphisms of the associated tricategory are defects, sectors
and intertwiners.

## Main results

* `FieldTheoryResults.ConformalNets.hasNetTensorCells`: `netCells` are the cells of `spatialTensor`.
* `FieldTheoryResults.ConformalNets.HasNetCells.hasNetMorphisms`: the morphisms in cells of nets.
-/

noncomputable section

open CategoryTheory ConformalNet VonNeumannAlgebra

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

/-- The cells of nets, defects and sectors are those of their spatial tensor products. -/
theorem hasNetTensorCells : HasNetTensorCells spatialTensor netCells :=
  ⟨⟨⟨rfl, rfl, rfl⟩, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩⟩

/-- A morphism of sectors over the identities of both defects is over those of both nets, and its
isomorphisms of defects are identities. -/
theorem sectorHom_vertical {A B : FiniteNet} {D E : Defect A B} {H K : DefectSector D E}
    {m : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, K⟩}
    (hu : IsEqToHom (upperFunctor.map m)) (hl : IsEqToHom (lowerFunctor.map m)) :
    m.src = NetIso.id A.net ∧ m.tgt = NetIso.id B.net ∧ (∀ I y, m.upper.hom I y = y) ∧
      ∀ I y, m.lower.hom I y = y := by
  obtain ⟨e, he⟩ := hu
  obtain ⟨e', he'⟩ := hl
  have hu : upperFunctor.map m = 𝟙 (⟨A, B, D⟩ : DefectObj) := he.trans (eqToHom_refl _ e)
  have hl : lowerFunctor.map m = 𝟙 (⟨A, B, E⟩ : DefectObj) := he'.trans (eqToHom_refl _ e')
  exact ⟨congrArg DefectHom.src hu, congrArg DefectHom.tgt hu,
    fun I y => congrArg (fun f : DefectHom ⟨A, B, D⟩ ⟨A, B, D⟩ => f.iso.hom I y) hu,
    fun I y => congrArg (fun f : DefectHom ⟨A, B, E⟩ ⟨A, B, E⟩ => f.iso.hom I y) hl⟩

/-- Morphisms of sectors over the identities of both defects are intertwiners. -/
def verticalHomEquiv {A B : FiniteNet} {D E : Defect A B} (H K : DefectSector D E) :
    { m : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, K⟩ //
      IsEqToHom (upperFunctor.map m) ∧ IsEqToHom (lowerFunctor.map m) } ≃
      Sector.Hom H.sector K.sector where
  toFun x :=
    { toCLM := x.1.toCLM
      comm_white := fun J h y => (x.1.comm_white J h y).trans (by
        rw [(sectorHom_vertical x.2.1 x.2.2).1]; rfl)
      comm_black := fun J h y => (x.1.comm_black J h y).trans (by
        rw [(sectorHom_vertical x.2.1 x.2.2).2.1]; rfl)
      comm_upper := fun I h y => (x.1.comm_upper I h y).trans (by
        rw [(sectorHom_vertical x.2.1 x.2.2).2.2.1])
      comm_lower := fun I h y => (x.1.comm_lower I h y).trans (by
        rw [(sectorHom_vertical x.2.1 x.2.2).2.2.2]) }
  invFun f :=
    ⟨({ src := NetIso.id A.net
        tgt := NetIso.id B.net
        upper := DefectIsoOver.id D.net
        lower := DefectIsoOver.id E.net
        toCLM := f.toCLM
        comm_white := f.comm_white
        comm_black := f.comm_black
        comm_upper := f.comm_upper
        comm_lower := f.comm_lower } : SectorHom ⟨A, B, D, E, H⟩ ⟨A, B, D, E, K⟩),
      ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  left_inv x := Subtype.ext <| SectorHom.ext (sectorHom_vertical x.2.1 x.2.2).1.symm
    (sectorHom_vertical x.2.1 x.2.2).2.1.symm
    (fun I y => ((sectorHom_vertical x.2.1 x.2.2).2.2.1 I y).symm)
    (fun I y => ((sectorHom_vertical x.2.1 x.2.2).2.2.2 I y).symm) rfl
  right_inv _ := rfl

set_option maxHeartbeats 800000 in
/-- In objects of cells that are those of nets, defects and sectors, the morphisms of the
associated tricategory are defects, sectors and intertwiners. -/
theorem HasNetCells.hasNetMorphisms {K : ConcreteTwoCategory.{1, 0}} {C : Dicategory.Cells K}
    (h : HasNetCells C.forget) : HasNetMorphisms C := by
  obtain ⟨⟨U₀, S₀⟩, ⟨U₁, S₁⟩, ⟨U₂, S₂⟩, s₀, t₀, s₁, t₁, _, _, _, _, _, _⟩ := C
  obtain ⟨⟨h₀, h₁, h₂⟩, a, b, c, d⟩ := h
  cases h₀; cases h₁; cases h₂
  obtain ⟨s₀, _⟩ := s₀
  obtain ⟨t₀, _⟩ := t₀
  obtain ⟨s₁, _⟩ := s₁
  obtain ⟨t₁, _⟩ := t₁
  obtain rfl := eq_of_heq a
  obtain rfl := eq_of_heq b
  obtain rfl := eq_of_heq c
  obtain rfl := eq_of_heq d
  refine ⟨⟨⟨⟨rfl, rfl, rfl⟩, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩⟩, ?_, ?_, ?_⟩
  · intro A B x y hx hy
    cases hx; cases hy
    exact ⟨{ toFun := fun ⟨⟨_, _, D⟩, h₁, h₂⟩ => h₂ ▸ h₁ ▸ D
             invFun := fun D => ⟨⟨A, B, D⟩, rfl, rfl⟩
             left_inv := fun ⟨⟨_, _, D⟩, h₁, h₂⟩ => by cases h₁; cases h₂; rfl
             right_inv := fun _ => rfl },
      fun ⟨⟨_, _, D⟩, h₁, h₂⟩ => by cases h₁; cases h₂; rfl⟩
  · intro A B D E x y hx hy
    cases hx; cases hy
    exact ⟨{ toFun := fun ⟨⟨_, _, _, _, H⟩, h₁, h₂⟩ => by cases h₁; cases h₂; exact H
             invFun := fun H => ⟨⟨A, B, D, E, H⟩, rfl, rfl⟩
             left_inv := fun ⟨⟨_, _, _, _, H⟩, h₁, h₂⟩ => by cases h₁; cases h₂; rfl
             right_inv := fun _ => rfl },
      fun ⟨⟨_, _, _, _, H⟩, h₁, h₂⟩ => by cases h₁; cases h₂; rfl⟩
  · refine ⟨fun H K x y hx hy => eq_of_heq hx ▸ eq_of_heq hy ▸ verticalHomEquiv H K, ?_, ?_⟩
    · intro A B D E H K x y hx hy f
      obtain rfl := eq_of_heq hx
      obtain rfl := eq_of_heq hy
      exact ⟨f.1, HEq.rfl, rfl⟩
    · intro A B D E H K L x y z hx hy hz f g
      obtain rfl := eq_of_heq hx
      obtain rfl := eq_of_heq hy
      obtain rfl := eq_of_heq hz
      rfl

end FieldTheoryResults.ConformalNets

end
