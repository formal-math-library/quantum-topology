/-
Simple objects along an equivalence of preadditive categories.
-/
import Mathlib.CategoryTheory.Simple

/-!
# Simple objects along an equivalence

* `BraidRep.simple_map_iff`: an equivalence that preserves zero morphisms preserves and reflects
  simple objects.
-/

namespace BraidRep

open CategoryTheory Limits

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]

/-- An equivalence of preadditive categories that preserves zero morphisms preserves and
reflects simple objects. -/
theorem simple_map_iff (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.IsEquivalence] (Y : C) :
    Simple (F.obj Y) ↔ Simple Y := by
  constructor
  · intro h
    refine ⟨fun {Z} f _ => ?_⟩
    rw [← isIso_iff_of_reflects_iso f F, Simple.mono_isIso_iff_nonzero (F.map f), Ne,
      F.map_eq_zero_iff]
  · intro h
    refine ⟨fun {Z} g _ => ?_⟩
    let e : F.obj (F.objPreimage Z) ≅ Z := F.objObjPreimageIso Z
    have hg : F.map (F.preimage (e.hom ≫ g)) = e.hom ≫ g := F.map_preimage _
    have hmono : Mono (F.preimage (e.hom ≫ g)) := by
      apply F.mono_of_mono_map
      rw [hg]
      infer_instance
    have h1 : IsIso g ↔ IsIso (e.hom ≫ g) :=
      ⟨fun _ => inferInstance, fun _ => IsIso.of_isIso_comp_left e.hom g⟩
    have h2 : g ≠ 0 ↔ e.hom ≫ g ≠ 0 := by
      rw [Ne, Ne, Preadditive.IsIso.comp_left_eq_zero]
    rw [h1, h2, ← hg, isIso_iff_of_reflects_iso _ F, Simple.mono_isIso_iff_nonzero, Ne, Ne,
      F.map_eq_zero_iff]

end BraidRep
