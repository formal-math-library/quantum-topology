import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.ComparisonGeneric
import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.FreeFactsProof
import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.ModEquivalence
import Mathlib.CategoryTheory.Monoidal.Transport

noncomputable section

universe v₁ u₁

open CategoryTheory MonoidalCategory CategoryTheory.MonObj CategoryTheory.Limits
  CategoryTheory.Idempotents

namespace CategoryTheory.CentralCommAlgebra

open FreeModules FiberComparison

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (𝔸 : CentralCommAlgebra D)

/-- The module isomorphism `A ≅ A ⊗ 𝟙` (`ρ⁻¹`) from the regular module to the free one on `𝟙`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
def regularIsoFree : Mod.regular 𝔸.obj.1 ≅ (toMod 𝔸).obj (𝟙_ (FreeModules 𝔸)) where
  hom := Mod.Hom.mk' (ρ_ 𝔸.obj.1).inv (by
    change μ[𝔸.obj.1] ≫ (ρ_ _).inv = 𝔸.obj.1 ◁ (ρ_ _).inv ≫ (α_ _ _ _).inv ≫
      μ[𝔸.obj.1] ▷ 𝟙_ D
    monoidal)
  inv := Mod.Hom.mk' (ρ_ 𝔸.obj.1).hom (by
    change ((α_ _ _ _).inv ≫ μ[𝔸.obj.1] ▷ 𝟙_ D) ≫ (ρ_ _).hom = 𝔸.obj.1 ◁ (ρ_ _).hom ≫
      μ[𝔸.obj.1]
    monoidal)
  hom_inv_id := Mod.hom_ext _ _ (Iso.inv_hom_id _)
  inv_hom_id := Mod.hom_ext _ _ (Iso.hom_inv_id _)

variable {𝔸}

/-- `toMod` is full (`fullyFaithfulToMod`).
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
instance toMod_full : (toMod 𝔸).Full := fullyFaithfulToMod.full

/-- Every module `M` is a retract of the free module on the object of `e.inverse M`, through the
Karoubi envelope and the pin `φ` (no separability).
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
def karoubiRetraction (e : Karoubi (FreeModules 𝔸) ≌ Mod D 𝔸.obj.1)
    (φ : toKaroubi _ ⋙ e.functor ≅ toMod 𝔸) (M : Mod D 𝔸.obj.1) : Retraction (toMod 𝔸) M where
  X := (e.inverse.obj M).X
  j := e.counitIso.inv.app M ≫ e.functor.map (e.inverse.obj M).decompId_i ≫ φ.hom.app _
  s := φ.inv.app _ ≫ e.functor.map (e.inverse.obj M).decompId_p ≫ e.counitIso.hom.app M
  js := by
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
    rw [← e.functor.map_comp_assoc, ← Karoubi.decompId, e.functor.map_id, Category.id_comp,
      Iso.inv_hom_id_app]
    rfl

/-- The transported structure makes `toMod` strong monoidal: the pin `φ` carries the monoidal
structure of `toKaroubi ⋙ e.functor`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
@[instance_reducible]
def toModMonoidal (e : Karoubi (FreeModules 𝔸) ≌ Mod D 𝔸.obj.1)
    (φ : toKaroubi _ ⋙ e.functor ≅ toMod 𝔸) :
    letI := Monoidal.transport e
    (toMod 𝔸).Monoidal :=
  letI := Monoidal.transport e
  letI : e.functor.Monoidal :=
    (inferInstance : (Monoidal.equivalenceTransported e).functor.Monoidal)
  Functor.Monoidal.transport φ

end CategoryTheory.CentralCommAlgebra
