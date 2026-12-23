import Canon.CategoryTheory.Monoidal.Center.Unitary
import Mathlib.Algebra.Category.ModuleCat.EpiMono

namespace SemisimpleInAbelianGroups

open CategoryTheory Limits

/-- The abelian groups killed by `2`: `x + x = 0` for every element `x`.
See more: none printed.
Catalogue: qt-def-semisimple-subcategory. -/
def twoTorsion : ObjectProperty (ModuleCat.{0} ℤ) := fun X => ∀ x : X, x + x = 0

/-- A retract of a group killed by `2` is killed by `2`.
See more: none printed.
Catalogue: qt-def-semisimple-subcategory. -/
instance isStableUnderRetracts_twoTorsion : twoTorsion.IsStableUnderRetracts where
  of_retract {X Y} h hY x := by
    have hY' : ∀ y : Y, y + y = 0 := hY
    have hx : h.r.hom (h.i.hom x) = x := congrArg (fun g : X ⟶ X => g.hom x) h.retract
    rw [← hx, ← map_add, hY', map_zero]

/-- A direct sum of two groups killed by `2` is killed by `2`.
See more: none printed.
Catalogue: qt-def-semisimple-subcategory. -/
theorem twoTorsion_biprod {X Y : ModuleCat.{0} ℤ} [HasBinaryBiproduct X Y] (hX : twoTorsion X)
    (hY : twoTorsion Y) : twoTorsion (X ⊞ Y) := by
  have hX' : ∀ x : X, x + x = 0 := hX
  have hY' : ∀ y : Y, y + y = 0 := hY
  intro z
  have hz : (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr : X ⊞ Y ⟶ X ⊞ Y).hom
      (z + z) = z + z := by
    rw [biprod.total]
    rfl
  rw [← hz, ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply]
  simp only [map_add, hX', hY', map_zero, add_zero]

/-- The declaration holds at this instance: the groups killed by `2` form a semisimple
subcategory of `ModuleCat ℤ`.
See more: none printed.
Catalogue: qt-def-semisimple-subcategory. -/
theorem isSemisimpleSubcategory_twoTorsion : twoTorsion.IsSemisimpleSubcategory where
  isStableUnderRetracts := inferInstance
  prop_biprod := twoTorsion_biprod

/-- The class is not made of zero objects alone: it holds of `ℤ/2`, which has an element `≠ 0`.
See more: none printed.
Catalogue: qt-def-semisimple-subcategory. -/
theorem twoTorsion_zmod_two :
    twoTorsion (ModuleCat.of ℤ (ZMod 2)) ∧ ∃ x : ZMod 2, x ≠ 0 := by
  refine ⟨fun x => ?_, ⟨1, by decide⟩⟩
  obtain ⟨y, rfl⟩ : ∃ y : ZMod 2, y = x := ⟨x, rfl⟩
  revert y
  decide

/-- The class is not everything: it fails of `ℤ`.
See more: none printed.
Catalogue: qt-def-semisimple-subcategory. -/
theorem not_twoTorsion_int : ¬ twoTorsion (ModuleCat.of ℤ ℤ) := fun h => by
  obtain ⟨n, hn1, hn⟩ : ∃ n : ℤ, n = 1 ∧ n + n = 0 := ⟨1, rfl, h (1 : ℤ)⟩
  omega

/-- Multiplication by `2` on `ℤ`, as a morphism of `ModuleCat ℤ`.
See more: none printed.
Catalogue: qt-def-semisimple-subcategory. -/
def double : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)

/-- Multiplication by `2` on `ℤ` is a monomorphism.
See more: none printed.
Catalogue: qt-def-semisimple-subcategory. -/
theorem mono_double : Mono double := by
  rw [ModuleCat.mono_iff_injective]
  intro a b h
  obtain ⟨m, n, hm, hn, h'⟩ : ∃ m n : ℤ, m = a ∧ n = b ∧ 2 * m = 2 * n := ⟨a, b, rfl, rfl, h⟩
  have hmn : m = n := by omega
  exact hm.symm.trans (hmn.trans hn)

/-- The assumption of the source fails at this instance: the monomorphism `2 : ℤ → ℤ` has no
retraction (a retraction `r` would give `2 · r(1) = 1` in `ℤ`), while in a semisimple abelian
category every monomorphism splits.
See more: none printed.
Catalogue: qt-def-semisimple-subcategory. -/
theorem not_every_mono_splits :
    ¬ ∀ {X Y : ModuleCat.{0} ℤ} (f : X ⟶ Y), Mono f → IsSplitMono f := fun h => by
  obtain ⟨⟨s⟩⟩ := h double mono_double
  have h1 := congrArg (fun g : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => g.hom (1 : ℤ)) s.id
  change s.retraction.hom ((2 : ℤ) • (1 : ℤ)) = (1 : ℤ) at h1
  rw [map_zsmul] at h1
  obtain ⟨n, hn⟩ : ∃ n : ℤ, 2 * n = 1 := ⟨s.retraction.hom (1 : ℤ), h1⟩
  omega

end SemisimpleInAbelianGroups
