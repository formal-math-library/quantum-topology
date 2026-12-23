/-
The quadratic forms written multiplicatively are Mathlib's quadratic maps.
-/
import Canon.Algebra.QuadraticForm.MetricGroup
import Canon.Algebra.QuadraticForm.MulQuadraticForms

/-!
# Multiplicative quadratic forms and quadratic maps

A quadratic form on an abelian group, written multiplicatively, is the same as a quadratic map of
modules over the integers, and the product of two forms corresponds to the sum of two maps.

## Main results

* `QuadraticMap.exists_mulQuadraticForms_addEquiv`: the group `Quad(A)` is that of quadratic maps.
-/

namespace QuadraticMap

/-- **The group `Quad(A)` is that of the quadratic maps over the integers**, written
multiplicatively: a form corresponds to the map with the same values. -/
theorem exists_mulQuadraticForms_addEquiv (A M : Type*) [CommGroup A] [CommGroup M] :
    ∃ e : Additive (mulQuadraticForms A M) ≃+ QuadraticMap ℤ (Additive A) (Additive M),
      ∀ (q : mulQuadraticForms A M) (a : A), e (.ofMul q) (.ofMul a) = .ofMul (q.1 a) := by
  let f (q : Additive (mulQuadraticForms A M)) : QuadraticMap ℤ (Additive A) (Additive M) :=
    ofMul (G := Additive A) (fun a => q.toMul.1 a.toMul) (fun a => q.toMul.2.1 a.toMul)
      fun a b d => q.toMul.2.2 a.toMul b.toMul d.toMul
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' f fun _ _ => QuadraticMap.ext fun _ => rfl)
    ⟨fun q r h => ?_, fun Q => ?_⟩, fun _ _ => rfl⟩
  · exact Additive.toMul.injective (Subtype.ext (funext fun a =>
      Additive.ofMul.injective (DFunLike.congr_fun h (Additive.ofMul a))))
  · refine ⟨.ofMul ⟨fun a => (Q (.ofMul a)).toMul,
      fun a => congrArg Additive.toMul (Q.map_neg (.ofMul a)), fun a b d => ?_⟩,
      QuadraticMap.ext fun _ => rfl⟩
    have h := polar_add_left Q (.ofMul a) (.ofMul b) (.ofMul d)
    simp only [polar, ← ofMul_mul, sub_sub] at h
    exact congrArg Additive.toMul h

end QuadraticMap
