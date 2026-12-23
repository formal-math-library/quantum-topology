import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.MTriangulation

/-!
# The exchange matrix of an `m`-triangulation counts internal edges

The edges of an `m`-triangulated triangle that do not lie on its sides are internal.  Each is
parallel to a side and is oriented like it.  The entry of the exchange matrix at two vertices of
the surface is the number of internal edges from the first to the second less the number of those
from the second to the first.
-/

open Cluster GarsideBaxter.DonaldsonThomas

namespace Checks.InternalEdgeCount

variable {S F E : Type*} [TopologicalSpace S] {m : ℕ}

/-- The internal edges of the `m`-triangulation that run from the vertex `u` of the surface to the
vertex `w`.  An edge `(f, p, r, k)` lies in the face `f`, from the point `p` to the point `r`, is
parallel to the side `k` of the face, which runs from the corner `k` to the corner `k + 1`, and
does not lie on this side. -/
def internalEdges (T : Surface.IdealTriangulation S F E) (u w : InnerVertex T.side m) :
    Set (F × TriangleVertex m × TriangleVertex m × Fin 3) :=
  {e | Quot.mk _ (e.1, e.2.1) = u.1 ∧ Quot.mk _ (e.1, e.2.2.1) = w.1 ∧
    faceWeight e.2.1 e.2.2.2 = faceWeight e.2.2.1 e.2.2.2 + 1 ∧
    faceWeight e.2.2.1 (e.2.2.2 + 1) = faceWeight e.2.1 (e.2.2.2 + 1) + 1 ∧
    faceWeight e.2.1 (e.2.2.2 + 2) = faceWeight e.2.2.1 (e.2.2.2 + 2) ∧
    faceWeight e.2.1 (e.2.2.2 + 2) ≠ 0}

/-- The exchange matrix counts the internal edges from `u` to `w` less those from `w` to `u`. -/
theorem mTriangulationExchange_eq_ncard_sub_ncard [Fintype F]
    (T : Surface.IdealTriangulation S F E) (u w : InnerVertex T.side m) :
    mTriangulationExchange T m u w =
      ((internalEdges T u w).ncard : ℤ) - (internalEdges T w u).ncard := by
  classical
  have hcard (u w : InnerVertex T.side m) : ((internalEdges T u w).ncard : ℤ) =
      ∑ f, ∑ p : TriangleVertex m, ∑ r : TriangleVertex m, ∑ k,
        if (f, p, r, k) ∈ internalEdges T u w then 1 else 0 := by
    have e : internalEdges T u w =
        ((Finset.univ.filter (· ∈ internalEdges T u w) :
          Finset (F × TriangleVertex m × TriangleVertex m × Fin 3)) : Set _) := by
      simp
    rw [e, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    simp only [Fintype.sum_prod_type, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    simp
  have hw (q : TriangleVertex m) (k : Fin 3) : (q.toSmallVertex.1 k : ℕ) = faceWeight q k := by
    fin_cases k <;> rfl
  have hmem (u w : InnerVertex T.side m) (f p r k) : (f, p, r, k) ∈ internalEdges T u w ↔
      (Quot.mk _ (f, p) = u.1 ∧ Quot.mk _ (f, r) = w.1) ∧
        p.toSmallVertex.IsArrow k r.toSmallVertex ∧ (p.toSmallVertex.1 (k + 2) : ℕ) ≠ 0 := by
    simp only [internalEdges, Set.mem_ofPred_eq, Surface.SmallVertex.IsArrow, hw]
    grind
  have key (u w : InnerVertex T.side m) (f p r k) :
      (if (f, p, r, k) ∈ internalEdges T u w then (1 : ℤ) else 0) =
        if Quot.mk _ (f, p) = u.1 ∧ Quot.mk _ (f, r) = w.1 then
          if p.toSmallVertex.IsArrow k r.toSmallVertex ∧
            (p.toSmallVertex.1 (k + 2) : ℕ) ≠ 0 then 1 else 0
        else 0 := by
    have := hmem u w f p r k
    split_ifs <;> tauto
  rw [mTriangulationExchange_apply, hcard u w, hcard w u, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm (f := fun p r => ∑ k, if (f, p, r, k) ∈ internalEdges T w u then (1 : ℤ)
    else 0), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_sub_distrib, Surface.triangleExchange]
  simp only [key, and_comm (a := Quot.mk _ (f, r) = w.1)]
  split_ifs
  · rfl
  · simp

end Checks.InternalEdgeCount
