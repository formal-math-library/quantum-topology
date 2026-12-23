/-
A functor with the K-groups of rings as values that is not the functor of the K-groups.
-/
import Canon.Lemmas.ComplementaryLemmas.KTheory.Trace
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# The K-groups of rings do not determine their maps

A functor can be changed to be zero on the maps that enter a class of objects closed under maps out
of it.  For the K-groups of degree zero and the rings in which two is invertible, this gives a
functor with the same groups that is not isomorphic to the functor of the K-groups.

## Main results

All names are in `ComplementaryLemmas.RingKTheory`.

* `cutFunctor G P`: the changed functor.
* `isEmpty_iso_cutFunctor`: it is not isomorphic to the functor of the K-groups of degree zero.
-/

universe v v' u u'

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas.RingKTheory

section Cut

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]
  (G : C ⥤ D) {P : C → Prop} (hP : ∀ {A B : C}, (A ⟶ B) → P A → P B)

open Classical in
/-- **The functor changed to be zero on the maps that enter a class of objects**. -/
def cutFunctor : C ⥤ D where
  obj := G.obj
  map {A B} f := if P B ∧ ¬ P A then 0 else G.map f
  map_id A := (if_neg fun h => h.2 h.1).trans (G.map_id A)
  map_comp {A B E} f g := by
    have hf := hP f
    have hg := hP g
    by_cases hA : P A <;> by_cases hB : P B <;> by_cases hE : P E <;>
      simp_all only [not_true_eq_false, and_false, if_false, not_false_eq_true, and_self, if_true,
        false_and, G.map_comp, zero_comp, comp_zero, forall_const]

/-- The changed functor is zero on the maps that enter the class. -/
theorem cutFunctor_map_eq_zero {A B : C} (f : A ⟶ B) (hA : ¬ P A) (hB : P B) :
    (cutFunctor G hP).map f = 0 := if_pos ⟨hB, hA⟩

/-- If the functor is not zero on a map that enters the class, it is not isomorphic to the changed
functor. -/
theorem isEmpty_iso_cutFunctor_of_ne {A B : C} (f : A ⟶ B) (hA : ¬ P A) (hB : P B)
    (hf : G.map f ≠ 0) : IsEmpty (cutFunctor G hP ≅ G) where
  false e := hf (by
    rw [← cancel_epi (e.hom.app A), ← e.hom.naturality f, cutFunctor_map_eq_zero G hP f hA hB,
      zero_comp, comp_zero])

end Cut

/-- Ring homomorphisms keep the rings in which two is invertible. -/
theorem isUnit_two_of_hom {A B : CommRingCat.{0}} (f : A ⟶ B) (h : IsUnit (2 : A)) :
    IsUnit (2 : B) := by
  have := h.map f.hom
  rwa [map_ofNat] at this

/-- **The functor of the K-groups of degree zero, changed to be zero on the homomorphisms to rings
in which two is invertible from rings in which it is not, is not isomorphic to it**. -/
theorem isEmpty_iso_cutFunctor :
    IsEmpty (cutFunctor (groupFunctor 0) isUnit_two_of_hom ≅ groupFunctor 0) := by
  refine isEmpty_iso_cutFunctor_of_ne (A := .of ℤ) (B := .of ℚ) _ _
    (CommRingCat.ofHom (Int.castRingHom ℚ)) ?_ ?_ fun h => ?_
  · exact fun h => absurd (Int.isUnit_iff.1 h) (by decide)
  · exact isUnit_iff_ne_zero.2 two_ne_zero
  · refine groupMap_unitClass_ne_one (Int.castRingHom ℚ) ?_
    exact congrArg (fun g : (groupFunctor 0).obj (.of ℤ) ⟶ (groupFunctor 0).obj (.of ℚ) =>
      g.hom (Additive.ofMul (unitClass ℤ))) h

end ComplementaryLemmas.RingKTheory
