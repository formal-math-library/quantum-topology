import Canon.Lemmas.Algebra.Homology.DerivedCategory.FreeGenerator
import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# Compact modules have finite projective dimension

A module that is compact in the derived category has finite projective dimension, as the objects
with arrows to boundedly many translates of modules form a triangulated class with retracts.

## Main results

* `DerivedCategory.exists_hasProjectiveDimensionLT`
-/

universe w u

open CategoryTheory Limits Triangulated Pretriangulated CompactThick Abelian
open scoped ZeroObject

noncomputable section

namespace DerivedCategory

variable {R : Type u} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

variable (R) in
/-- The objects without arrows to the high translates of modules. -/
def boundedArrows : ObjectProperty (DerivedCategory (ModuleCat.{u} R)) := fun X =>
  ∃ n : ℤ, ∀ m, n ≤ m → ∀ (N : ModuleCat.{u} R) (f : X ⟶ ((singleFunctor _ 0).obj N)⟦m⟧), f = 0

instance : (boundedArrows R).IsStableUnderRetracts where
  of_retract r := fun ⟨n, hn⟩ => ⟨n, fun m hm N f => by
    rw [← Category.id_comp f, ← r.retract, Category.assoc, hn m hm N (r.r ≫ f), comp_zero]⟩

instance : (boundedArrows R).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun X ⟨n, hn⟩ => ⟨n + a, fun m hm N f => by
    let e := (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} R)) m (-a) (m - a) (by omega)).app
      ((singleFunctor _ 0).obj N)
    have h := hn (m - a) (by omega) N ((shiftShiftNeg X a).inv ≫ f⟦-a⟧' ≫ e.inv)
    refine (shiftFunctor _ (-a)).map_injective ?_
    rw [Functor.map_zero]
    exact (cancel_mono e.inv).1 ((cancel_epi (shiftShiftNeg X a).inv).1
      (h.trans (by rw [zero_comp, comp_zero])))⟩⟩

instance : (boundedArrows R).IsTriangulatedClosed₂ :=
  .mk' fun T hT ⟨n, hn⟩ ⟨n', hn'⟩ => ⟨max n n', fun m hm N f => by
    obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ T hT f (hn m (le_of_max_le_left hm) N _)
    rw [hn' m (le_of_max_le_right hm) N g, comp_zero]⟩

instance : (boundedArrows R).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, 0, fun _ _ _ _ => (isZero_zero _).eq_of_src _ _⟩

/-- **A module that is compact in the derived category has finite projective dimension.** -/
theorem exists_hasProjectiveDimensionLT {M : ModuleCat.{u} R}
    (h : factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} R)) ((singleFunctor _ 0).obj M)) :
    ∃ n, HasProjectiveDimensionLT M n := by
  have := HasExt.standard (ModuleCat.{u} R)
  have hR : boundedArrows R ((singleFunctor _ 0).obj (ModuleCat.of R R)) := ⟨1, fun m hm N f => by
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by omega)
    obtain ⟨e, rfl⟩ := Ext.homEquiv.surjective f
    rw [e.eq_zero_of_hasProjectiveDimensionLT 1 (by omega)]
    exact Ext.zero_hom _ _ _⟩
  obtain ⟨n, hn⟩ := prop_of_factorsFiniteSums
    (fun _ : PUnit.{u + 1} => (singleFunctor _ 0).obj (ModuleCat.of R R)) (boundedArrows R)
    (fun _ => factorsFiniteSums_free) (fun _ => hR) (fun X hX => isZero_of_free_shift (hX ⟨⟩)) h
  exact ⟨n.toNat, HasProjectiveDimensionLT.mk fun i hi N e =>
    Ext.ext ((hn i (by omega) N e.hom).trans (Ext.zero_hom _ _ _).symm)⟩

end DerivedCategory

end
