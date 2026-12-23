/-
The exchange matrix of an m-triangulation counts its oriented edges.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.MTriangulation

/-!
# Oriented edges of an `m`-triangulation

An edge of the `m`-triangulation that does not lie on a side of a face is parallel to one of the
sides of its face, and the orientation of the surface directs it like this side.  The exchange
matrix counts these edges.

## Main definitions

* `Cluster.orientedEdges T u w`: the oriented edges from `u` to `w`.

## Main results

* `Cluster.mTriangulationExchange_eq_ncard_sub_ncard`: the matrix as a number of edges.
-/

open GarsideBaxter.DonaldsonThomas

namespace Cluster

variable {S F E : Type*} [TopologicalSpace S] (T : Surface.IdealTriangulation S F E) {m : ℕ}

/-- The oriented edges of the `m`-triangulation from the vertex `u` to the vertex `w`.  Such an edge
joins two vertices of a face.  It does not lie on a side of the face and runs like the side that it
is parallel to, from the corner `k` to the corner `k + 1`. -/
def orientedEdges (u w : InnerVertex T.side m) : Set (F × TriangleVertex m × TriangleVertex m) :=
  {e | Quot.mk _ (e.1, e.2.1) = u.1 ∧ Quot.mk _ (e.1, e.2.2) = w.1 ∧
    ∃ k : Fin 3, faceWeight e.2.1 (k + 2) ≠ 0 ∧
      faceWeight e.2.2 + Pi.single k 1 = faceWeight e.2.1 + Pi.single (k + 1) 1}

private theorem isArrow_iff (p r : TriangleVertex m) (k : Fin 3) :
    Surface.SmallVertex.IsArrow k p.toSmallVertex r.toSmallVertex ∧
        (p.toSmallVertex.1 (k + 2) : ℕ) ≠ 0 ↔ faceWeight p (k + 2) ≠ 0 ∧
      faceWeight r + Pi.single k 1 = faceWeight p + Pi.single (k + 1) 1 := by
  have h (q : TriangleVertex m) (j : Fin 3) : (q.toSmallVertex.1 j : ℕ) = faceWeight q j := by
    fin_cases j <;> rfl
  rw [and_comm, Surface.SmallVertex.IsArrow, funext_iff]
  simp only [h]
  refine and_congr_right' ⟨fun h j => ?_, fun h => ?_⟩
  · obtain rfl | rfl | rfl : j = k ∨ j = k + 1 ∨ j = k + 2 := by omega
    · simp [h.1]
    · simp [h.2.1]
    · simp [h.2.2]
  · exact ⟨by simpa using h k, by simpa using h (k + 1), by simpa using h (k + 2)⟩

open Classical in
private theorem triangleExchange_eq (p r : TriangleVertex m) :
    Surface.triangleExchange p.toSmallVertex r.toSmallVertex =
      (if ∃ k : Fin 3, faceWeight p (k + 2) ≠ 0 ∧
        faceWeight r + Pi.single k 1 = faceWeight p + Pi.single (k + 1) 1 then 1 else 0) -
      if ∃ k : Fin 3, faceWeight r (k + 2) ≠ 0 ∧
        faceWeight p + Pi.single k 1 = faceWeight r + Pi.single (k + 1) 1 then 1 else 0 := by
  have key (p r : TriangleVertex m) : ∑ k : Fin 3, (if faceWeight p (k + 2) ≠ 0 ∧
      faceWeight r + Pi.single k 1 = faceWeight p + Pi.single (k + 1) 1 then (1 : ℤ) else 0) =
        if ∃ k : Fin 3, faceWeight p (k + 2) ≠ 0 ∧
          faceWeight r + Pi.single k 1 = faceWeight p + Pi.single (k + 1) 1 then 1 else 0 := by
    split_ifs with hk
    · obtain ⟨k, hk⟩ := hk
      rw [Finset.sum_eq_single k, if_pos hk]
      · refine fun j _ hj => if_neg fun h => ?_
        have h₁ := congrFun h.2 j
        have h₂ := congrFun hk.2 j
        simp only [Pi.add_apply, Pi.single_apply] at h₁ h₂
        split_ifs at h₁ h₂ <;> omega
      · simp
    · exact Finset.sum_eq_zero fun k _ => if_neg fun h => hk ⟨k, h⟩
  simp only [Surface.triangleExchange, isArrow_iff, Finset.sum_sub_distrib, key]

/-- **The exchange matrix counts oriented edges**: those from the first vertex to the second, less
those from the second to the first. -/
theorem mTriangulationExchange_eq_ncard_sub_ncard [Fintype F] (u w : InnerVertex T.side m) :
    mTriangulationExchange T m u w =
      (orientedEdges T u w).ncard - ((orientedEdges T w u).ncard : ℤ) := by
  classical
  have h (u w : InnerVertex T.side m) : ((orientedEdges T u w).ncard : ℤ) =
      ∑ f, ∑ p : TriangleVertex m, ∑ r : TriangleVertex m,
        if (f, p, r) ∈ orientedEdges T u w then 1 else 0 := by
    calc _ = ∑ e, if e ∈ orientedEdges T u w then (1 : ℤ) else 0 := by
          rw [Set.ncard_eq_toFinset_card', Finset.sum_boole]
          congr
          ext
          simp
      _ = _ := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun f _ => Fintype.sum_prod_type _
  rw [mTriangulationExchange_apply, h, h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun p r => if (f, p, r) ∈ orientedEdges T w u then (1 : ℤ) else 0),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [triangleExchange_eq]
  by_cases h : Quot.mk (VertexGlued T.side m) (f, p) = u.1 ∧
    Quot.mk (VertexGlued T.side m) (f, r) = w.1
  · simp [orientedEdges, h]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1, h'.2.1⟩, if_neg fun h' => h ⟨h'.2.1, h'.1⟩, sub_self]

end Cluster
