/-
A disoriented surface cut open along its seams as a marked surface.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Cut
import Canon.Lemmas.Checks.DisorientedCobordism.EndPieces
import Canon.Lemmas.Checks.DisorientedCobordism.SeamPieces

/-!
# The marked surface of a disoriented surface

Cut open along its seams, a disoriented surface is a marked surface: the marks are the sides of the
seams and the circles of the ends.

## Main definitions

* `ClarkMorrisonWalker.SmoothCobordism.SeamCollars.markedSurface`: the marked surface.
-/

open Set Filter Function Topology Module Manifold Sum Checks TwistedIBundle OpenClosedTFT
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism.SeamCollars

variable {S T : DisorientedSmoothing} {M : SmoothCobordism S T} (C : M.SeamCollars)
  (E : M.EndCollars) (harc : ∀ i p c q, C.arc i p ≠ E.circle c q)
  (hloop : ∀ i p c q, C.loop i p ≠ E.circle c q)

/-- The marked surface of a disoriented surface with collars of its seams and ends. -/
def markedSurface : MarkedSurface (C.Loop × Bool ⊕ (S.Circle ⊕ T.Circle)) (C.Arc × Bool) where
  carrier := OverQuarterPlane M.piece.Surface
  orientation := ModelChange.orientation (contMDiffOn_toQuadrant_symm.of_le (by simp))
    (contMDiffOn_toQuadrant.of_le (by simp)) (M.piece.orientation Cover.orientation)
  circleCollar k p := overQuarterPlane M.piece.Surface (Sum.elim C.loop E.circle k p)
  intervalCollar k p := overQuarterPlane M.piece.Surface (C.arc k p)
  isLocalDiffeomorph_circleCollar k p := by
    refine IsLocalDiffeomorphAt.comp quarterPlane _ ?_
      ((overQuarterPlane M.piece.Surface).isLocalDiffeomorph _)
    rcases k with k | k
    exacts [C.isLocalDiffeomorph_loop k p, E.isLocalDiffeomorph_circle k p]
  isLocalDiffeomorph_intervalCollar k p :=
    (C.isLocalDiffeomorph_arc k p).comp quarterPlane _
      ((overQuarterPlane M.piece.Surface).isLocalDiffeomorph _)
  injective_circleCollar k := by
    refine (overQuarterPlane M.piece.Surface).injective.comp ?_
    rcases k with k | k
    · exact fun p q h => (Prod.mk.inj (inr_injective (C.injective (a₁ := inr (k, p))
        (a₂ := inr (k, q)) h))).2
    · exact fun p q h => (Prod.mk.inj (inr_injective (E.injective (a₁ := inr (k, p))
        (a₂ := inr (k, q)) h))).2
  injective_intervalCollar k := (overQuarterPlane M.piece.Surface).injective.comp fun p q h =>
    (Prod.mk.inj (inl_injective (C.injective (a₁ := inl (k, p)) (a₂ := inl (k, q)) h))).2
  preserves_circleCollar k := by
    refine (ModelChange.preserves_equiv_comp_iff _ _ ?_).2 ?_
    · rcases k with k | k
      exacts [(C.isLocalDiffeomorph_loop k).mdifferentiable (by simp),
        (E.isLocalDiffeomorph_circle k).mdifferentiable (by simp)]
    · rcases k with k | k
      exacts [C.preserves_loop k, E.preserves_circle k]
  preserves_intervalCollar k := (ModelChange.preserves_equiv_comp_iff _ _
    ((C.isLocalDiffeomorph_arc k).mdifferentiable (by simp))).2 (C.preserves_arc k)
  disjoint_circle k k' hk := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h := (overQuarterPlane M.piece.Surface).injective hq
    rcases k with k | k <;> rcases k' with k' | k'
    · exact hk (congrArg inl (Prod.mk.inj (inr_injective (C.injective (a₁ := inr (k, p))
        (a₂ := inr (k', q)) h.symm))).1)
    · exact hloop _ _ _ _ h.symm
    · exact hloop _ _ _ _ h
    · exact hk (congrArg inr (Prod.mk.inj (inr_injective (E.injective (a₁ := inr (k, p))
        (a₂ := inr (k', q)) h.symm))).1)
  disjoint_interval k k' hk := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hk (Prod.mk.inj (inl_injective (C.injective (a₁ := inl (k, p)) (a₂ := inl (k', q))
      ((overQuarterPlane M.piece.Surface).injective hq.symm)))).1
  disjoint_circle_interval k k' := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h := (overQuarterPlane M.piece.Surface).injective hq
    rcases k with k | k
    · exact inl_ne_inr (C.injective (a₁ := inl (k', q)) (a₂ := inr (k, p)) h)
    · exact harc _ _ _ _ h
  corner_mem w hw := by
    obtain ⟨v, rfl⟩ := (overQuarterPlane M.piece.Surface).surjective w
    have hv := (isCornerPoint_overQuarterPlane_iff v).1 hw
    rcases C.exists_eq v (NeatPiece.mem_faces_of_cornerIndex_eq_two hv).1 with
      ⟨i, s, rfl⟩ | ⟨i, z, rfl⟩
    · have hs := ((cornerIndex_collar_eq_two_iff (C.isLocalDiffeomorph_arc i) _ s).1 hv).2
      rw [boundary_Icc] at hs
      have h0 : (halfLineMk 0).1 0 = 0 := halfLineCoord_mk_of_nonneg le_rfl
      refine ⟨i, (halfLineMk 0, s), ?_, rfl⟩
      rcases hs with rfl | rfl
      exacts [.inl (Complex.ext rfl h0), .inr (Complex.ext rfl h0)]
    · exact (OneManifold.not_isBoundaryPoint_circle z
        ((cornerIndex_collar_eq_two_iff (C.isLocalDiffeomorph_loop i) _ z).1 hv).2).elim

end ClarkMorrisonWalker.SmoothCobordism.SeamCollars
