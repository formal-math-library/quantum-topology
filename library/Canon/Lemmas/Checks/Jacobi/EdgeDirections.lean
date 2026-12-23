/-
Directions of the edges of a uni-trivalent graph as lists of its half-edges.
-/
import Canon.Jacobi.KnotIntegral

/-!
# Directions of the edges of a uni-trivalent graph

Page 58 of Ohtsuki's problem list fixes an orientation for the edges of a uni-trivalent graph.  With
an order on the edges it lists the half-edges as the origin of the first edge, the endpoint of the
first edge, the origin of the second edge, and so on, and it gives a map from the configurations to
a product of spheres, one for each edge, between manifolds of the same dimension.  Both are shown
for `Jacobi.Diagram.IsEdgeDirection`.

## Main statements

* `Checks.EdgeDirection.isEdgeDirection_iff_exists_listing`: the directions of the edges are the
  lists of half-edges in which every origin is followed by the endpoint of its edge.
* `Checks.EdgeDirection.two_mul_card`: the two dimensions agree.
-/

namespace Checks.EdgeDirection

open Jacobi Jacobi.Diagram

variable {V L : Type*} {D : Diagram V L} {T : Finset (HalfEdge V L)}

/-- **Origins and endpoints.** A set of half-edges is a choice of directions, given by the origins,
exactly when all half-edges can be listed as pairs of an origin in the set and the endpoint of the
same edge, as many pairs as the set has elements. -/
theorem isEdgeDirection_iff_exists_listing :
    D.IsEdgeDirection T ↔ ∃ a : Fin T.card × Fin 2 ≃ HalfEdge V L,
      ∀ e, a (e, 0) ∈ T ∧ D.pair (a (e, 0)) = a (e, 1) := by
  classical
  constructor
  · intro hT
    let t (e : Fin T.card) : T := T.equivFin.symm e
    have hne (e e' : Fin T.card) : (t e : HalfEdge V L) ≠ D.pair (t e') :=
      fun h => (hT _).1 (t e').2 (h ▸ (t e).2)
    refine ⟨Equiv.ofBijective (fun x => if x.2 = 0 then t x.1 else D.pair (t x.1))
      ⟨?_, fun h => ?_⟩, fun e => ⟨(t e).2, rfl⟩⟩
    · rintro ⟨e, i⟩ ⟨e', i'⟩ h
      have ht : (t e : HalfEdge V L) = t e' → e = e' := fun h =>
        T.equivFin.symm.injective (Subtype.ext h)
      fin_cases i <;> fin_cases i'
      · exact Prod.ext (ht h) rfl
      · exact (hne e e' h).elim
      · exact (hne e' e h.symm).elim
      · exact Prod.ext (ht (D.pair.injective h)) rfl
    · by_cases hh : h ∈ T
      · exact ⟨(T.equivFin ⟨h, hh⟩, 0), by simp [t]⟩
      · have hp : D.pair h ∈ T := not_not.1 fun hp => hh ((hT h).2 hp)
        exact ⟨(T.equivFin ⟨D.pair h, hp⟩, 1), by simp [t, D.pair_pair]⟩
  · rintro ⟨a, ha⟩
    have hT : Finset.univ.image (fun e => a (e, 0)) = T := by
      refine Finset.eq_of_subset_of_card_le (fun h hh => ?_) (le_of_eq ?_)
      · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hh
        exact (ha e).1
      · rw [Finset.card_image_of_injective _ fun e e' h => congrArg Prod.fst (a.injective h),
          Finset.card_univ, Fintype.card_fin]
    have h1 (e) : a (e, 1) ∉ T := fun h => by
      obtain ⟨e', -, h'⟩ := Finset.mem_image.1 ((Finset.ext_iff.1 hT _).2 h)
      exact zero_ne_one (congrArg Prod.snd (a.injective h'))
    intro h
    obtain ⟨⟨e, i⟩, rfl⟩ := a.surjective h
    fin_cases i
    · exact iff_of_true (ha e).1 ((ha e).2 ▸ h1 e)
    · exact iff_of_false (h1 e) (not_not.2 ((ha e).2 ▸ (D.pair_pair _).symm ▸ (ha e).1))

/-- **The two dimensions agree.** The configurations of a graph on a knot have one dimension for
each univalent vertex and three for each trivalent vertex; the product of one sphere for each
directed edge has the same dimension. -/
theorem two_mul_card [Fintype V] [Fintype L] (hT : D.IsEdgeDirection T) :
    2 * T.card = Fintype.card L + 3 * Fintype.card V := by
  obtain ⟨a, -⟩ := isEdgeDirection_iff_exists_listing.1 hT
  have h := Fintype.card_congr a
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at h
  omega

end Checks.EdgeDirection
