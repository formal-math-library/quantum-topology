/-
Homogeneous schemes over algebraically closed fields.
-/
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smoothness of homogeneous schemes

A reduced scheme, locally of finite type over an algebraically closed field, whose automorphisms
over the field carry any rational point to any other, is smooth: it is smooth at some closed
point and so at every one.

## Main results

* `AlgebraicGeometry.smooth_of_forall_exists_iso`.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- A reduced scheme of finite type with transitive automorphisms on closed points is smooth. -/
theorem smooth_of_forall_exists_iso {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [IsReduced X]
    (h : ∀ x y : X, IsClosed {x} → IsClosed {y} → ∃ a : X ≅ X, a.hom ≫ f = f ∧ a.hom x = y) :
    Smooth f := by
  have := LocallyOfFiniteType.jacobsonSpace f
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← TopologicalSpace.Opens.coe_eq_univ,
    Set.eq_univ_iff_forall]
  by_contra! H
  obtain ⟨z, hz⟩ := H
  obtain ⟨x, hx, hxc⟩ :=
    nonempty_inter_closedPoints ⟨z, hz⟩ f.smoothLocus.2.isClosed_compl.isLocallyClosed
  have : Nonempty X := ⟨z⟩
  obtain ⟨y, hy : y ∈ f.smoothLocus, hyc⟩ := nonempty_inter_closedPoints
    f.dense_smoothLocus_of_perfectField.nonempty f.smoothLocus.2.isLocallyClosed
  obtain ⟨a, ha, haxy⟩ := h x y hxc hyc
  rw [← haxy, ← a.hom.mem_preimage, Scheme.Hom.preimage_smoothLocus_eq] at hy
  have key : ∀ (g : X ⟶ Spec (.of K)) [LocallyOfFiniteType g], g = f →
      x ∈ g.smoothLocus → x ∈ f.smoothLocus := by
    rintro g _ rfl hg
    exact hg
  exact hx (key _ ha hy)

end AlgebraicGeometry
