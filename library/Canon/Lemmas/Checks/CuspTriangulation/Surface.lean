/-
The vertices of the cusp triangulation as points of the boundary surface.
-/
import Canon.Lemmas.SpineCalculus.Peripheral.Dots

/-!
# The vertices of the cusp triangulation

Truncating the vertices of the tetrahedra gives triangles on the boundary surface.  The vertices of
the cusp triangulation are the points of the surface at the corners of these triangles.

## Main results

* `Checks.CuspTriangulation.exists_injective_vertexPoint`: the vertices as points of the surface.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra SpineCalculus

namespace Checks.CuspTriangulation

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- **The vertices of the cusp triangulation are points of the surface**: two corners of truncation
triangles are one point of the space exactly when they are one vertex. -/
theorem exists_injective_vertexPoint : ∃ p : T.CuspVertex → M, Function.Injective p ∧
    ∀ x : T.Corner, p (T.vertexAt x) =
      surfaceMap T ⟨(x.1.1, x.1.2.1), cornerDot x.1.2.1 x.1.2.2⟩ := by
  refine ⟨Quot.lift (fun x : T.Corner =>
    surfaceMap T ⟨(x.1.1, x.1.2.1), cornerDot x.1.2.1 x.1.2.2⟩) ?_, ?_, fun _ => rfl⟩
  · rintro ⟨⟨t, a, c⟩, hac⟩ ⟨⟨t', a', c'⟩, hac'⟩ ⟨f, ht, ha, hc, hy⟩
    simp only [Prod.mk.injEq] at ht ha hc hy
    obtain ⟨rfl, rfl, rfl⟩ := hy
    subst ht
    exact surfaceMap_glue f a _ _ (cornerDot_apply_other hac.symm ha.symm hc.symm)
      (cornerDot_map _ a c)
  · intro v w
    induction v using Quot.ind
    induction w using Quot.ind
    exact vertexAt_eq_of_surfaceMap_cornerDot_eq

end Checks.CuspTriangulation

end
