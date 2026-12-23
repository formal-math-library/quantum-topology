import Canon.CategoryTheory.Abelian.LocallyFinite.ProjectiveCover
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.RingTheory.Artinian.Ring

namespace CategoryTheory.InjectiveHullWidening

open Limits

/-- `ℤ` is not an object of finite length in `ModuleCat ℤ`: its subobjects, which are the ideals
of `ℤ`, do not satisfy the descending chain condition. -/
theorem not_isFiniteLengthObject_int : ¬ IsFiniteLengthObject (ModuleCat.of ℤ ℤ) := fun h => by
  have := h.isArtinianObject
  have hw : WellFoundedLT (Subobject (ModuleCat.of ℤ ℤ)) := inferInstance
  have : IsArtinianRing ℤ :=
    (ModuleCat.subobjectModule (ModuleCat.of ℤ ℤ)).symm.toOrderEmbedding.wellFoundedLT
  exact Int.not_isField (IsArtinianRing.isField_of_isDomain ℤ)

/-- The inclusion `ℤ ↪ ℚ` is an injective hull of `ℤ` in `ModuleCat ℤ`, a category in which `ℤ`
is not of finite length (`not_isFiniteLengthObject_int`). -/
theorem isInjectiveHull_int_rat :
    IsInjectiveHull (ModuleCat.ofHom (Int.castAddHom ℚ).toIntLinearMap :
      ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℚ) := by
  have hinj : Injective (ModuleCat.of ℤ ℚ) :=
    Module.injective_object_of_injective_module (inj := (Module.Baer.of_divisible ℚ).injective)
  let incl : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℚ :=
    ModuleCat.ofHom (Int.castAddHom ℚ).toIntLinearMap
  have hmono : Mono incl := (ModuleCat.mono_iff_injective _).mpr Int.cast_injective
  refine ⟨hinj, hmono, fun {J} g _ hg => ?_⟩
  have hfac := Injective.comp_factorThru g incl
  refine ⟨Injective.factorThru g incl, (ModuleCat.mono_iff_injective _).mpr ?_, hfac⟩
  have hg' := (ModuleCat.mono_iff_injective g).mp hg
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hden : ((x.den : ℤ) • x : ℚ) = ((x.num : ℤ) : ℚ) := by
    rw [zsmul_eq_mul, Int.cast_natCast, Rat.den_mul_eq_num]
  have e2 : (Injective.factorThru g incl).hom ((x.num : ℤ) : ℚ) = g.hom x.num :=
    congrArg (fun k => k.hom x.num) hfac
  have e3 : g.hom x.num = 0 := by
    rw [← e2, ← hden, map_zsmul, hx, zsmul_zero]
  have e4 : x.num = 0 := hg' (by rw [e3, map_zero])
  exact Rat.num_eq_zero.mp e4

/-- The witness and the failed assumption at one instance: `ℤ ↪ ℚ` is an injective hull in
`ModuleCat ℤ`, and the object `ℤ` it is a hull of is not of finite length. -/
theorem isInjectiveHull_int_rat_outside :
    IsInjectiveHull (ModuleCat.ofHom (Int.castAddHom ℚ).toIntLinearMap :
        ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℚ) ∧
      ¬ IsFiniteLengthObject (ModuleCat.of ℤ ℤ) :=
  ⟨isInjectiveHull_int_rat, not_isFiniteLengthObject_int⟩

end CategoryTheory.InjectiveHullWidening
