import Canon.Lemmas.NormalSurfaces.Tube.Parallel

/-!
# The special tetrahedron of an almost normal surface

An almost normal surface differs from a normal one in a single tetrahedron, in which one octagon or
one tubed piece lies beside the usual triangles and squares.  Here it is shown that the surface
determines this tetrahedron and this piece.
-/

open Set NormalSurface NormalSurfaces

namespace TetrahedralGluing.Checks

variable {A A' B B' : Set (stdSimplex ℝ (Fin 4))}

/-- An octagon and a tubed piece are connected and meet some edge twice. -/
theorem isPreconnected_and_exists_edge_twice (h : IsOctagon A ∨ IsTubedPiece A) :
    IsPreconnected A ∧ ∃ a b : Fin 4, a ≠ b ∧ ¬ (A ∩ edgeOf a b).Subsingleton := by
  rcases h with h | h
  · obtain ⟨π, hπ⟩ := id h
    exact ⟨h.isPreconnected, π 0, π 1, π.injective.ne (by decide), hπ.two_le_edge.1⟩
  · exact ⟨IsTubedPiece.isPreconnected h, h.exists_edge_twice⟩

/-- With an octagon or a tubed piece a set is no disjoint union of triangles and squares. -/
theorem not_isNormalPieces_union (hA : IsOctagon A ∨ IsTubedPiece A) :
    ¬ IsNormalPieces (A ∪ B) := by
  obtain ⟨hc, a, b, hab, h⟩ := isPreconnected_and_exists_edge_twice hA
  exact fun hn => not_subset_of_isNormalPieces hn hc hab h subset_union_left

/-- The octagon or tubed piece is a whole component, so it lies in that of any other
decomposition. -/
theorem subset_of_subset_union (hA : IsOctagon A ∨ IsTubedPiece A)
    (hA' : IsOctagon A' ∨ IsTubedPiece A') (hB' : IsNormalPieces B') (hAB' : Disjoint A' B')
    (h : A ⊆ A' ∪ B') : A ⊆ A' := by
  obtain ⟨hc, a, b, hab, htwice⟩ := isPreconnected_and_exists_edge_twice hA
  exact subset_piece hc hab htwice (hA'.elim IsOctagon.isClosed IsTubedPiece.isClosed) hB' hAB' h

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- **Precisely one tetrahedron, exactly one piece.**  A surface is almost normal if and only if its
parts in the tetrahedra are normal with a single exception, and the exceptional part has a unique
octagon or tubed piece whose removal leaves a normal one. -/
theorem isAlmostNormalSurface_iff (S : Set g.space) :
    g.IsAlmostNormalSurface S ↔ (∃! t, ¬ IsNormalPieces (g.tetrahedronPart t S)) ∧
      ∀ t, ¬ IsNormalPieces (g.tetrahedronPart t S) →
        ∃! A, (IsOctagon A ∨ IsTubedPiece A) ∧
          ∃ B, IsNormalPieces B ∧ Disjoint A B ∧ g.tetrahedronPart t S = A ∪ B := by
  constructor
  · rintro ⟨t₀, A, B, hA, hB, hAB, hU, hrest⟩
    have ht₀ : ¬ IsNormalPieces (g.tetrahedronPart t₀ S) := hU ▸ not_isNormalPieces_union hA
    refine ⟨⟨t₀, ht₀, fun t ht => ?_⟩, fun t ht => ?_⟩
    · by_contra hne
      exact ht (hrest t hne)
    · obtain rfl : t = t₀ := by
        by_contra hne
        exact ht (hrest t hne)
      exact ⟨A, ⟨hA, B, hB, hAB, hU⟩, fun A' ⟨hA', B', hB', hAB', hU'⟩ => Subset.antisymm
        (subset_of_subset_union hA' hA hB hAB (hU ▸ hU' ▸ subset_union_left))
        (subset_of_subset_union hA hA' hB' hAB' (hU' ▸ hU ▸ subset_union_left))⟩
  · rintro ⟨⟨t₀, ht₀, huniq⟩, h⟩
    obtain ⟨A, ⟨hA, B, hB, hAB, hU⟩, -⟩ := h t₀ ht₀
    exact ⟨t₀, A, B, hA, hB, hAB, hU, fun t ht => by_contra fun hn => ht (huniq t hn)⟩

end TetrahedralGluing.Checks
