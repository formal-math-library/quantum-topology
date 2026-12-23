/-
The only axis of the simplex category.
-/
import Canon.InfinityCat.CompositeAlgebra
import Canon.Lemmas.SatakeTheory.NerveCartesian

/-!
# One direction

For one direction the inclusion of the only axis is the identity, so a pullback along it is an
isomorphism over the base.

## Main results

* `ComparisonTheorems.CompositeAlgebra.incl_eq_id`
* `ComparisonTheorems.CompositeAlgebra.exists_iso_of_isPullback_incl`
-/

namespace ComparisonTheorems.CompositeAlgebra

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

/-- The inclusion of the only axis is the identity. -/
theorem incl_eq_id (k : Fin 1) : NDelta.incl.{u} k = 𝟙 (NDelta.{u} 1) := by
  have hid : ∀ j : Fin 1, DeltaN.inclFactor k j = 𝟭 SimplexCategory := fun j =>
    if_pos (Subsingleton.elim j k)
  have key : DeltaN.incl.{u} k = 𝟭 (DeltaN.{u} 1) := by
    refine Functor.hext (fun X => ULift.ext _ _ (funext fun j => ?_)) fun X Y f =>
      Function.hfunext rfl fun j j' h => ?_
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact congrArg (fun F : SimplexCategory ⥤ SimplexCategory => F.obj (X.shape 0)) (hid 0)
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      obtain rfl : j' = 0 := Subsingleton.elim _ _
      exact congr_arg_heq (fun F : SimplexCategory ⥤ SimplexCategory => F.map (f 0)) (hid 0)
  unfold NDelta.incl
  rw [key]
  rfl

variable {C D : SSet.{u}} {p : C ⟶ NDelta.{u} 1} {r : D ⟶ NDelta.{u} 1} {t : D ⟶ C} {k : Fin 1}

/-- A pullback along the inclusion of the only axis is an isomorphism over the base, and coCartesian
edges correspond under it. -/
theorem exists_iso_of_isPullback_incl (sq : IsPullback t r p (NDelta.incl k)) :
    ∃ i : D ≅ C, i.hom = t ∧ t ≫ p = r ∧
      ∀ e, IsCoCartesianEdge r e → IsCoCartesianEdge p (t.app _ e) := by
  rw [incl_eq_id] at sq
  have : IsIso t := sq.isIso_fst_of_isIso
  refine ⟨asIso t, rfl, sq.w.trans (Category.comp_id r), fun e he => ?_⟩
  exact (SatakeTheory.isCoCartesianEdge_iff_of_iso (asIso t) (.refl _) sq.w e).2 he

end ComparisonTheorems.CompositeAlgebra
