/-
The Dijkgraaf–Witten phase of a bundle over a triangulated lens space.
-/
import Canon.Lemmas.FiniteGauge.ColouringExistence
import Canon.Lemmas.FiniteGauge.Evaluation
import Canon.Lemmas.Triangulation.LensSpace

/-!
# A principal bundle with a non-trivial phase

On the triangulated lens space of `Canon.Lemmas.Triangulation.LensSpace` the table of colours is a
flat colouring by the cyclic group of order three (`LensThreeOne.colouring`).  Its
Dijkgraaf–Witten weight for the cocycle `LensThreeOne.cocycle` is the primitive third root of
unity `ZMod.toCircle 1 = exp (2 * π * I / 3)` (`LensThreeOne.prod_cocycle_colouring`), and so
there is a principal bundle whose characteristic class takes this value on the fundamental class
(`LensThreeOne.exists_toMul_kronecker_charClass_eq`).
-/

namespace LensThreeOne

open FiniteGauge AlgebraicTopology TriangulationB

/-- The flat colouring of the triangulation by the cyclic group of order three given by the table
of colours: the edge with vertices `a < b` has the colour `colour a b`. -/
noncomputable def colouring : triangulation.FlatColouring (Multiplicative (ZMod 3)) where
  val e := Multiplicative.ofAdd (colour (e.vertex 0) (e.vertex 1))
  property s := by
    beta_reduce
    obtain ⟨i, e, he, hv⟩ := ofFacets.exists_vertex_eq facet_strictMono s
    rw [Simplex.edge_vertex_zero, Simplex.edge_vertex_one, Simplex.edge_vertex_zero,
      Simplex.edge_vertex_one, Simplex.edge_vertex_zero, Simplex.edge_vertex_one, ← ofAdd_add,
      hv 0, hv 1, hv 2,
      colour_add_colour i (e 0) (e 1) (e 2) (he (by decide)) (he (by decide))]

/-- The colour of an edge of a tetrahedron of the table. -/
theorem colouring_facet_edge (i : Fin 54) (a b : Fin 4) (h : a < b) :
    colouring ((ofFacets.facet facet_strictMono i).edge a b h) =
      Multiplicative.ofAdd (colour (facet i a) (facet i b)) := by
  change Multiplicative.ofAdd (colour _ _) = _
  rw [Simplex.edge_vertex_zero, Simplex.edge_vertex_one, ofFacets.facet_vertex,
    ofFacets.facet_vertex]

/-- The Dijkgraaf–Witten weight of the colouring for the cocycle of the cyclic group of order
three, with the signs of the orientation, is the third root of unity `exp (2 * π * I / 3)`. -/
theorem prod_cocycle_colouring :
    ∏ s : triangulation.Simplex 3,
      cocycle (colouring (s.edge 0 1 (by decide))) (colouring (s.edge 1 2 (by decide)))
        (colouring (s.edge 2 3 (by decide))) ^ ((orientation.sign s : ℤˣ) : ℤ) =
      ZMod.toCircle (1 : ZMod 3) := by
  have key : ∀ f : Fin 54 → ZMod 3, ZMod.toCircle (∑ i, f i) = ∏ i, ZMod.toCircle (f i) := by
    intro f
    have h := map_prod (ZMod.toCircle (N := 3)).toMonoidHom (fun i => Multiplicative.ofAdd (f i))
      Finset.univ
    rwa [← ofAdd_sum] at h
  rw [← (ofFacets.facetEquiv facet_strictMono facet_injective).prod_comp,
    ← sum_sign_smul_exponent, key]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [AddChar.map_zsmul_eq_zpow, ofFacets.facetEquiv_apply, colouring_facet_edge,
    colouring_facet_edge, colouring_facet_edge]
  exact congrArg (fun u : ℤˣ => cocycle _ _ _ ^ (u : ℤ))
    (ofFacets.orientation_sign facet_strictMono facet_injective sign sum_sign_eq_zero i)

/-- There is a principal bundle with the cyclic group of order three over the triangulated lens
space whose characteristic class for the cocycle takes the value `exp (2 * π * I / 3)` on the
fundamental class. -/
theorem exists_toMul_kronecker_charClass_eq :
    ∃ P : PrincipalBundleB (Multiplicative (ZMod 3)) complex.stdRealization,
      Additive.toMul (singularCohomologyB.kronecker ℤ complex.stdRealization (Additive Circle) 3
        (P.charClass fun g : Fin 3 → Multiplicative (ZMod 3) => cocycle (g 0) (g 1) (g 2))
        (triangulation.fundamentalClass orientation)) =
        ZMod.toCircle (1 : ZMod 3) := by
  obtain ⟨P, t, h⟩ := PrincipalBundleB.exists_colouring_eq triangulation colouring
  refine ⟨P, ?_⟩
  rw [PrincipalBundleB.toMul_kronecker_charClass_fundamentalClass₃ triangulation orientation P
    isMulCocycle₃_cocycle t, h]
  exact prod_cocycle_colouring

end LensThreeOne
