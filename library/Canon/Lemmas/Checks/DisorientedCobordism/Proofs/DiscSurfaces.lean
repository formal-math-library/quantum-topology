/-
Smooth disoriented surfaces with a disc component attached to a circle.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Proofs.Discs
import Canon.Lemmas.Checks.DisorientedCobordism.Proofs.Realisation

/-!
# Surfaces with a disc component attached to a circle

The entries of the chain map of a third Reidemeister move which are no multiples of a cylinder are
multiples of surfaces with a disc component attached to a circle in the source or the target.  These
are the classes of smooth disoriented surfaces between the two smoothed diagrams of which one
component is a closed disc.

## Main definitions

* `ClarkMorrisonWalker.SmoothCobordism.curve`: the circles and the intervals of the ends.

## Main results

* `ClarkMorrisonWalker.isDiscSurface_iff_exists_smoothCobordism`: the surfaces with a disc component
  attached to a circle, as smooth surfaces.
-/

open BarNatan Set Sum

namespace ClarkMorrisonWalker

section Curve

variable {S T : DisorientedSmoothing} (M : SmoothCobordism S T)

/-- The curve on the boundary of a smooth disoriented surface which is a given circle or a given
interval of one of its ends. -/
def SmoothCobordism.curve : Piece S ⊕ Piece T → Set M.carrier :=
  Sum.elim (Sum.elim (fun c => range (M.circle (inl c))) fun x => M.interval (inl x) '' Icc 0 1)
    (Sum.elim (fun c => range (M.circle (inr c))) fun x => M.interval (inr x) '' Icc 0 1)

variable {M} {Y : DisorientedSurface S T}

/-- Points of two curves of the ends lie on one component of a smooth disoriented surface exactly
when the two curves lie on one component of its type. -/
theorem SmoothCobordism.HasType.lowerPoint_eq_upperPoint_iff (h : M.HasType Y) (p : Piece S)
    (q : Piece T) : Y.lowerPoint (p.map id (inl ·.1)) = Y.upperPoint (q.map id (inl ·.1)) ↔
      ∀ x ∈ M.curve (inl p), M.curve (inr q) ⊆ connectedComponent x := by
  obtain ⟨e, hm, hc, -⟩ := h.exists_componentEquiv
  have hi (i) (t : Icc (0 : ℝ) 1) : e (.mk (M.interval i t)) = e (.mk (M.mark i.start.1)) := by
    have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    rw [← M.interval_zero]
    exact congrArg e (ConnectedComponents.coe_eq_coe'.2
      ((isPreconnected_range (M.contMDiffOn_interval i).continuousOn.domRestrict)
        |>.subset_connectedComponent ⟨⟨0, by simp⟩, rfl⟩ ⟨t, rfl⟩))
  have hp : ∀ x ∈ M.curve (inl p), e (.mk x) = Y.lowerPoint (p.map id (inl ·.1)) := by
    rcases p with c | i
    · rintro _ ⟨z, rfl⟩
      exact hc (inl c) z
    · rintro _ ⟨t, ht, rfl⟩
      exact (hi (inl i) ⟨t, ht⟩).trans (hm _)
  have hq : ∀ x ∈ M.curve (inr q), e (.mk x) = Y.upperPoint (q.map id (inl ·.1)) := by
    rcases q with c | i
    · rintro _ ⟨z, rfl⟩
      exact hc (inr c) z
    · rintro _ ⟨t, ht, rfl⟩
      exact (hi (inr i) ⟨t, ht⟩).trans (hm _)
  have hne (r) : (M.curve r).Nonempty := by
    rcases r with (c | i) | (c | i)
    exacts [range_nonempty _, (nonempty_Icc.2 zero_le_one).image _, range_nonempty _,
      (nonempty_Icc.2 zero_le_one).image _]
  constructor
  · intro h x hx y hy
    exact ConnectedComponents.coe_eq_coe'.1
      (e.injective ((hq y hy).trans (h.symm.trans (hp x hx).symm)))
  · intro h
    obtain ⟨x, hx⟩ := hne (inl p)
    obtain ⟨y, hy⟩ := hne (inr q)
    rw [← hp x hx, ← hq y hy, ConnectedComponents.coe_eq_coe'.2 (h x hx hy)]

end Curve

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {ss : Fin d → List Bool} {s₀ : List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}
  {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
  {y : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
    stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a'}

/-- **Surfaces with a disc component attached to a circle.**  A morphism between two smoothings of a
third Reidemeister move is a surface with a disc component attached to a circle exactly when the
smoothings agree outside the hole of the move and the morphism is the class of a smooth disoriented
surface without dots of which a component is a closed disc, and which joins every curve of the
smoothed diagram outside the hole to its copy. -/
theorem isDiscSurface_iff_exists_smoothCobordism :
    IsDiscSurface D T J ν hJ J' ν' hJ' a a' y ↔ AgreesOutside L L' T a a' ∧
      ∃ (M : SmoothCobordism _ _) (Y : _), M.HasType Y ∧ y = DisCob.ofSurface Y ∧
        (∀ r, M.dots r = 0) ∧
        (∃ x : M.carrier, Nonempty (connectedComponent x ≃ₜ Metric.closedBall (0 : ℂ) 1)) ∧
        ∀ u v p q, ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) (inl u) (inr v) →
          Diagram.PD.LiesOnPiece _ _ a u p → Diagram.PD.LiesOnPiece _ _ a' v q →
            ∀ x ∈ M.curve (inl p), M.curve (inr q) ⊆ connectedComponent x := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨Y, hY, hj, hd, hy⟩
    obtain ⟨M, hM⟩ := SmoothCobordism.exists_smoothCobordism Y
    obtain ⟨-, r, -, -, -, hr⟩ := id hM
    exact ⟨M, Y, hM, hy, fun R => (hr R).2.symm.trans (hY _), hM.hasDiscOnCircle_iff.1 hd,
      fun u v p q h hu hv => (hM.lowerPoint_eq_upperPoint_iff p q).1 (hj u v p q h hu hv)⟩
  · rintro ⟨M, Y, hM, hy, h0, hd, hj⟩
    obtain ⟨-, r, -, -, -, hr⟩ := id hM
    exact ⟨Y, fun R => by rw [← r.apply_symm_apply R, (hr _).2, h0],
      fun u v p q h hu hv => (hM.lowerPoint_eq_upperPoint_iff p q).2 (hj u v p q h hu hv),
      hM.hasDiscOnCircle_iff.2 hd, hy⟩

end ClarkMorrisonWalker
