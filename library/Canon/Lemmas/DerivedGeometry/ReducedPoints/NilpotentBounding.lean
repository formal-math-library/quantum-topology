import Canon.Lemmas.DerivedGeometry.EtaleLift.CycleBounding

/-!
# Bounding powers of elements that are nilpotent up to homotopy

Let `X` be a simplicial algebra with bounding data and `x` a simplex of `X` some power of a vertex
of which bounds. Then, whatever bounding elements of the `n`th powers of the faces of `x` are
given, some higher power of `x` has a bounding element whose faces are those multiplied by the
powers of the faces. For the cycles of `S ⊗ Ω(Δ^•)` of a commutative dg algebra `S` this says that
the spaces of null-homotopies of the powers of an element that is nilpotent in `H₀(S)` have a
contractible colimit: it is the homotopical content of a formal completion along an equation.

## Main results

* `DerivedGeometry.BoundingData.pow_mem_bounded_of_vertex`: the power that bounds.
* `DerivedGeometry.BoundingData.exists_fill_raised`: spheres of bounding elements fill after
  raising the exponent.
-/

universe u v

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry.BoundingData

variable {C : Type u} [CommRing C] {X : SimplicialObject (CommAlgCat.{v} C)} (D : BoundingData X)

/-- A power of a simplex bounds if the power of one of its vertices does. -/
theorem pow_mem_bounded_of_vertex {d : SimplexCategoryᵒᵖ} (θ : d ⟶ op ⦋0⦌) {x : X.obj d} {N : ℕ}
    (hx : (X.map θ x) ^ N ∈ D.bounded (op ⦋0⦌)) : x ^ N ∈ D.bounded d := by
  obtain ⟨y, hy⟩ := hx
  exact D.mem_range θ (x ^ N) ⟨y, hy.trans (map_pow (X.map θ).hom x N).symm⟩

/-- A sphere of bounding elements of the `n`th powers of the faces has a filler after raising the
exponent, when a power of a vertex bounds. -/
theorem exists_fill_raised {m : ℕ} {x : X _⦋m + 1⦌} (θ : op ⦋m + 1⦌ ⟶ op ⦋0⦌) {N : ℕ}
    (hx : (X.map θ x) ^ N ∈ D.bounded (op ⦋0⦌)) {n : ℕ} (y : Fin (m + 2) → D.Y _⦋m⦌)
    (hy : IsSphere y) (hyx : ∀ j, D.dX _ (y j) = (X.δ j x) ^ n) :
    ∃ z : D.Y _⦋m + 1⦌, D.dX _ z = x ^ (N + n) ∧
      ∀ j, SimplicialObject.δ D.Y j z = D.act _ ((X.δ j x) ^ N) (y j) := by
  obtain ⟨g, hg⟩ := D.pow_mem_bounded_of_vertex θ hx
  obtain ⟨w, hw⟩ := D.fill y hy
  refine ⟨D.act _ (x ^ N) w + D.act _ (x ^ n - D.dX _ w) g, ?_, fun j => ?_⟩
  · rw [map_add, D.dX_act, D.dX_act, hg, pow_add]
    ring
  · have hc : X.δ j (x ^ n - D.dX _ w) = 0 := by
      rw [map_sub, map_pow, ← hyx j, ← hw j, sub_eq_zero]
      exact (D.dX_map (SimplexCategory.δ j).op w).symm
    have hact : ∀ (c : X _⦋m + 1⦌) (v : D.Y _⦋m + 1⦌), SimplicialObject.δ D.Y j (D.act _ c v) =
        D.act _ (X.δ j c) (SimplicialObject.δ D.Y j v) := fun c v => D.act_map _ c v
    rw [map_add, hact, hact, hc, map_zero, AddMonoidHom.zero_apply, add_zero, map_pow, hw]

end DerivedGeometry.BoundingData
