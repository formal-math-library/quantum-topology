import Canon.Lemmas.Algebra.Homology.ExtAlgebraFunctorial

/-!
# Adjunctions of exact functors on `Ext`

For an adjunction `L ⊣ R` of exact functors, the unit followed by the map induced by `R` is a
bijection `Ext (L X) Y n ≃ Ext X (R Y) n`.

## Main results

* `CategoryTheory.Abelian.Ext.bijective_unit_comp_map`
-/

universe w w' v v' u u'

namespace CategoryTheory.Abelian.Ext

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughProjectives C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D] [EnoughProjectives D]

/-- For an adjunction `L ⊣ R` of exact functors, the unit followed by the image under `R` is a
bijection `Ext (L X) Y n → Ext X (R Y) n`. -/
theorem bijective_unit_comp_map {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (X : C) (Y : D) (n : ℕ) :
    Function.Bijective fun e : Ext (L.obj X) Y n =>
      (mk₀ (adj.unit.app X)).comp (e.mapExactFunctor R) (zero_add n) := by
  have := comp_preservesFiniteLimits L R
  have := comp_preservesFiniteColimits L R
  have := comp_preservesFiniteLimits R L
  have := comp_preservesFiniteColimits R L
  refine Function.bijective_iff_has_inverse.2
    ⟨fun y => (y.mapExactFunctor L).comp (mk₀ (adj.counit.app Y)) (add_zero n), fun e => ?_,
      fun y => ?_⟩
  · have h : ((e.mapExactFunctor R).mapExactFunctor L).comp (mk₀ (adj.counit.app Y)) (add_zero n) =
        (mk₀ (adj.counit.app (L.obj X))).comp e (zero_add n) := by
      have h' := mapExactFunctor_natTrans adj.counit e
      rw [mapExactFunctor_comp_functor R L e, mapExactFunctor_id e] at h'
      exact h'
    change ((((mk₀ (adj.unit.app X)).comp (e.mapExactFunctor R) _).mapExactFunctor L).comp
      (mk₀ (adj.counit.app Y)) _) = e
    rw [mapExactFunctor_comp, mapExactFunctor_mk₀, comp_assoc_of_third_deg_zero, h,
      mk₀_comp_mk₀_assoc]
    erw [adj.left_triangle_components, mk₀_id_comp]
  · have h : (mk₀ (adj.unit.app X)).comp ((y.mapExactFunctor L).mapExactFunctor R) (zero_add n) =
        y.comp (mk₀ (adj.unit.app (R.obj Y))) (add_zero n) := by
      have h' := mapExactFunctor_natTrans adj.unit y
      rw [mapExactFunctor_comp_functor L R y, mapExactFunctor_id y] at h'
      exact h'.symm
    change (mk₀ (adj.unit.app X)).comp
      ((((y.mapExactFunctor L).comp (mk₀ (adj.counit.app Y)) _)).mapExactFunctor R) _ = y
    rw [mapExactFunctor_comp, mapExactFunctor_mk₀, ← comp_assoc_of_third_deg_zero, h,
      comp_assoc_of_second_deg_zero, mk₀_comp_mk₀]
    erw [adj.right_triangle_components, comp_mk₀_id]

end CategoryTheory.Abelian.Ext
