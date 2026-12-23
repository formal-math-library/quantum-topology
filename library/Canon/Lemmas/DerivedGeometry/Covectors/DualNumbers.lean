import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Mathlib.Algebra.DualNumber

/-!
# Constant deformations of points over the dual numbers

## Main result

* `DerivedGeometry.ClassicalPrestack.exists_dualNumber`: each point has a constant deformation.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

/-- The constant deformation of a point over the dual numbers. -/
theorem exists_dualNumber (y : X.obj) :
    ∃ (t : X.obj) (i : y ⟶ t) (r : t ⟶ y) (e : DualNumber (X.p.obj y) ≃ₐ[k] X.p.obj t),
      i ≫ r = 𝟙 y ∧ (∀ a, (X.p.map i).hom a = e (.inl a)) ∧ ∀ x, (X.p.map r).hom (e x) = x.fst := by
  let K := X.p.obj y
  obtain ⟨t, i, e, hi⟩ := X.exists_lift_iso y (S := .of k (DualNumber K))
    (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k K K))
  have he : e.hom ≫ e.inv = 𝟙 _ := e.hom_inv_id
  obtain ⟨r, hr, hir⟩ := X.exists_factor i (𝟙 y)
    (e.inv ≫ CommAlgCat.ofHom (TrivSqZeroExt.fstHom k K K)) (by
      rw [hi, Category.assoc, reassoc_of% he, CategoryTheory.Functor.map_id]
      rfl)
  refine ⟨t, i, r, CommAlgCat.algEquivOfIso e, hir, fun a => by rw [hi]; rfl, fun x => ?_⟩
  rw [hr]
  exact congrArg (fun h => (h.hom x).fst) he

end DerivedGeometry.ClassicalPrestack
