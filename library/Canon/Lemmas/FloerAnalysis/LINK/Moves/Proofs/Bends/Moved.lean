/-
The sides which a numbered diagram reaches, and their moves by flows.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Axes
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.PlacedMoves
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SurfaceFlow
import Canon.Lemmas.FloerAnalysis.Stab.Proofs.RegionInduction

/-!
# Reaching a side

A numbered diagram reaches a side for a link when a chain of steps leads from it to a diagram with
at least two pairs which is placed there for an isotopic link.  Flows move the sides reached, as
they carry the link by an isotopy.

## Main definitions

* `FloerAnalysis.Link.Reaches st L U`: the side `U` is reached from the state `st`.

## Main results

* `FloerAnalysis.Link.Reaches.of_isFlowMovable`: flows keep reaching.
* `FloerAnalysis.Link.Reaches.trans`: reaching follows chains of steps and isotopies.
-/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r} {U V : Set M.carrier}
  {e : P.D.Surface → M.carrier}

/-- The steps from `st` lead to a diagram with at least two pairs placed at `U` for a link
isotopic to `L`. -/
def Reaches (st : OnComponents r) (L : Knot.Link (𝓡 3) M.carrier r) (U : Set M.carrier) : Prop :=
  ∃ (k' : ℕ) (Q : LinkPointed k') (comp' : Fin k' → Fin r)
    (L' : Knot.Link (𝓡 3) M.carrier r) (e' : Q.D.Surface → M.carrier),
    2 ≤ k' ∧ LeadsTo st ⟨k', Q, comp'⟩ ∧ L.IsotopicB L' ∧ Q.IsPlacedFor L' comp' U e'

/-- Steps never lose pairs. -/
theorem LeadsTo.le {st st' : OnComponents r} (h : LeadsTo st st') : st.1 ≤ st'.1 := by
  induction h with
  | refl => exact le_rfl
  | @tail a b _ hs ih =>
    cases hs with
    | move => exact ih
    | free => exact ih.trans (Nat.le_succ _)

/-- Steps keep pairs on every component. -/
theorem LeadsTo.surjective {st st' : OnComponents r} (h : LeadsTo st st')
    (hs : Surjective st.2.2) : Surjective st'.2.2 := by
  induction h with
  | refl => exact hs
  | @tail a b _ hstep ih =>
    cases hstep with
    | move => exact ih
    | free => exact fun c => (ih c).elim fun j hj => ⟨j.castSucc, by simpa using hj⟩

/-- What is reached from a state and link reached is reached. -/
theorem Reaches.trans {st : OnComponents r} {k' : ℕ} {Q : LinkPointed k'}
    {comp' : Fin k' → Fin r} {L' : Knot.Link (𝓡 3) M.carrier r}
    (hs : LeadsTo st ⟨k', Q, comp'⟩) (hL : L.IsotopicB L')
    (h : Reaches ⟨k', Q, comp'⟩ L' U) : Reaches st L U :=
  let ⟨n, R, c, L'', e'', hn, hs', hL', hR⟩ := h
  ⟨n, R, c, L'', e'', hn, Relation.ReflTransGen.trans hs hs', hL.trans hL', hR⟩

/-- A placed diagram follows a flow, the link by an isotopy. -/
theorem LinkPointed.IsPlacedFor.exists_flow (h : P.IsPlacedFor L comp U e)
    {φ : ℝ → M.carrier → M.carrier} {Y : M.carrier → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsFlowOf φ Y) :
    ∃ L', L.IsotopicB L' ∧ P.IsPlacedFor L' comp (φ 1 '' U) (φ 1 ∘ e) :=
  ⟨L.mapDiffeo (hφ.timeDiffeo 1),
    isotopicB_mapDiffeo_of_family L (Φ := fun t => hφ.timeDiffeo t) hφ.contMDiff hφ.map_zero,
    h.mapDiffeo (hφ.timeDiffeo 1) fun x => preservesOrientation_time hφ x⟩

/-- **Flows.**  A side to which flows move a side reached is reached. -/
theorem Reaches.of_isFlowMovable {st : OnComponents r} (h : Reaches st L U)
    (hUV : IsFlowMovable 3 U V) : Reaches st L V := by
  induction hUV with
  | refl => exact h
  | tail _ hs ih =>
    obtain ⟨k', Q, comp', L', e', hk, hst, hL, hQ⟩ := ih
    obtain ⟨φ, Y, -, hφ, rfl⟩ := hs
    obtain ⟨L'', hL', hQ'⟩ := hQ.exists_flow hφ
    exact ⟨k', Q, comp', L'', _, hk, hst, hL.trans hL', hQ'⟩

/-- A placed diagram has a pair, and its further points are off all circles. -/
theorem LinkPointed.IsPlacedFor.pos_and_notMem (h : P.IsPlacedFor L comp U e) :
    0 < k ∧ ∀ i, P.z i ∉ (⋃ j, range (P.D.lower j)) ∪ ⋃ j, range (P.D.upper j) := by
  refine ⟨?_, fun i => ?_⟩
  · obtain ⟨x, hx⟩ := (Stab.dense_compl_avoided (D := P.D) (z := ∅)).nonempty
    obtain ⟨m, -, -⟩ := P.D.lower_component x fun hm => hx (.inl (.inl (.inl hm)))
    exact P.k_eq ▸ m.pos
  · have hz : e (P.z i) ∈ L.carrier :=
      (h.preimage_carrier.ge (.inr (mem_range_self i)) : P.z i ∈ e ⁻¹' L.carrier)
    rintro (hm | hm) <;> obtain ⟨j, u, hj⟩ := mem_iUnion.1 hm
    · obtain ⟨F, hF, hFc⟩ := h.lower_null j
      exact (hF (mem_range_self ⟨u, circle_mem_closedBall u⟩)).2
        (by rwa [hFc ⟨u, circle_mem_closedBall u⟩ u rfl, hj])
    · obtain ⟨F, hF, hFc⟩ := h.upper_null j
      exact (hF (mem_range_self ⟨u, circle_mem_closedBall u⟩)).2
        (by rwa [hFc ⟨u, circle_mem_closedBall u⟩ u rfl, hj])

end FloerAnalysis.Link

end
