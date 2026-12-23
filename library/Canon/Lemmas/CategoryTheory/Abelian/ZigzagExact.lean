/-
Composites through the middle of an exact sequence.
-/
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Composites through the middle of an exact sequence

For an exact sequence `X ⟶ Y ⟶ Z` and a map `g : Y ⟶ W` with a section that dies in `Z`, the
composite `X ⟶ W` is an epimorphism; dually for a map into `Y` with a retraction that kills the
image of `X`.  These are the two zigzags of a would-be adjunction, read off in cohomology.

## Main results

* `CategoryTheory.ShortComplex.Exact.epi_f_comp_of_section`
* `CategoryTheory.ShortComplex.Exact.mono_comp_g_of_retraction`
* `CategoryTheory.ShortComplex.Exact.isSplitMono_comp_g_of_retraction`
* `CategoryTheory.NatTrans.app_eq_zero_of_epi`
-/

universe v v' u u'

namespace CategoryTheory

open Limits

namespace ShortComplex.Exact

variable {A : Type u} [Category.{v} A] [Abelian A] {S : ShortComplex A} (hS : S.Exact)
include hS

/-- A section that dies in the third object makes the composite from the first an
epimorphism. -/
theorem epi_f_comp_of_section {W : A} (g : S.X₂ ⟶ W) (s : W ⟶ S.X₂) (hg : s ≫ g = 𝟙 W)
    (hs : s ≫ S.g = 0) : Epi (S.f ≫ g) := by
  obtain ⟨B, π, _, x, hx⟩ := hS.exact_up_to_refinements s hs
  have : π = x ≫ S.f ≫ g := by
    rw [← Category.assoc, ← hx, Category.assoc, hg, Category.comp_id]
  have : Epi (x ≫ S.f ≫ g) := this ▸ inferInstance
  exact epi_of_epi x _

/-- A retraction that kills the first object makes the composite into the third a
monomorphism. -/
theorem mono_comp_g_of_retraction {W : A} (g : W ⟶ S.X₂) (r : S.X₂ ⟶ W) (hg : g ≫ r = 𝟙 W)
    (hr : S.f ≫ r = 0) : Mono (g ≫ S.g) := by
  refine Preadditive.mono_of_cancel_zero _ fun {B} y hy => ?_
  obtain ⟨B', π, _, x, hx⟩ := hS.exact_up_to_refinements (y ≫ g) ((Category.assoc _ _ _).trans hy)
  rw [← cancel_epi π, comp_zero]
  calc π ≫ y = (π ≫ y ≫ g) ≫ r := by simp [hg]
    _ = 0 := by rw [hx, Category.assoc, hr, comp_zero]

/-- A retraction that kills the first object makes the composite into the third a split
monomorphism when the second map is an epimorphism. -/
theorem isSplitMono_comp_g_of_retraction [Epi S.g] {W : A} (g : W ⟶ S.X₂) (r : S.X₂ ⟶ W)
    (hg : g ≫ r = 𝟙 W) (hr : S.f ≫ r = 0) : IsSplitMono (g ≫ S.g) :=
  IsSplitMono.mk' ⟨hS.desc r hr, by rw [Category.assoc, hS.g_desc r hr, hg]⟩

end ShortComplex.Exact

/-- A natural transformation vanishes where an epimorphism comes from an object at which the
target vanishes. -/
theorem NatTrans.app_eq_zero_of_epi {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A]
    [HasZeroMorphisms A] {F G : C ⥤ A} (σ : F ⟶ G) {X Y : C} (δ : X ⟶ Y) [Epi (F.map δ)]
    (h : IsZero (G.obj X)) : σ.app Y = 0 := by
  rw [← cancel_epi (F.map δ), σ.naturality, h.eq_of_tgt (σ.app X) 0, zero_comp, comp_zero]

end CategoryTheory
