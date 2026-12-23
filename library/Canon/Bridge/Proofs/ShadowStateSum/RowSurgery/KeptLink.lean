import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.Components
import Canon.Bridge.Proofs.ShadowStateSum.Picture.UsedLink
import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.SelectComponents

/-!
# The link of the used strands of the full row

The components of the labels and the meridians of the pairs of the first copy make the link of
the used strands, when every pair has a used strand.

## Main results

* `Canon.ShadowRow.RowData.mem_sideUsed_iff`: a strand is used if it is on such a component;
* `Canon.ShadowRow.RowData.isUsedLink_kept`
-/

open Function Set
open scoped Real

noncomputable section

namespace Canon.ShadowRow.RowData

open CraneYetter Link Link.IsOpenTubeFamily ChainMail

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {ν σ τ : Type} [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ]
  (R : RowData ν σ τ) {K : Link} {tube : Fin K.numComponents → ℝ × ℂ → E}
  {ring : R.FullPair → Fin K.numComponents}
  {comp : (R.FullPair × Bool) × Fin 4 → Fin K.numComponents}
  (T : IsPicturedTubes R.fullBlocks R.fullCaps R.fullDir (fun ξ => fullPlaces.idxOf ξ)
    (fun ξ => (R.fullPattern ξ).arcs) R.fullSide K tube ring comp)
  (hK : R.isBlockRow_full.rowArcs.IsRowLink K)
include T hK

/-- A strand is used exactly if it is on the component of a label. -/
theorem mem_sideUsed_iff (z : (R.FullPair × Bool) × Fin 4) :
    z.2 ∈ sideUsed R.keptSlots z.1 ↔ ∃ Δ, comp z = R.keptComp comp Δ := by
  rw [mem_sideUsed]
  refine ⟨fun h => ?_, fun ⟨Δ, h⟩ => ?_⟩
  · obtain ⟨⟨⟨c, _ | _⟩ | p, b⟩, m⟩ := z
    · have hm : (pairSlot ((.inl (c, false) : R.FullPair), b) m).2 ∈ R.slots c := h
      exact ⟨_, (R.comp_pairSlot T _ m).trans (R.slotComp_eq T (a := (c, _)) hm)⟩
    all_goals simp [keptSlots] at h
  · have hl := R.keptLabel_eq_some T hK h
    obtain ⟨⟨p | p, b⟩, m⟩ := z
    · by_contra hm
      simp only [keptLabel, Sum.elim_inl] at hl
      rw [if_neg hm] at hl
      simp at hl
    · simp [keptLabel] at hl

variable [Fintype τ]

/-- **The link of the used strands** is the link of the components of the labels and of the
meridians of the pairs of the first copy. -/
theorem isUsedLink_kept (hKs : ∀ i t, deriv (K.shadow i) t ≠ 0)
    (hring : ∀ c, K.curve (ring c) =
      fun s => pairMeridian R.fullCaps (R.fullCaps.idxOf (c, true)) (-(2 * π * s)))
    (hne : ∀ c, (R.slots c).Nonempty) :
    R.isBlockRow_full.rowArcs.IsUsedLink R.keptSlots
      ((K.blackboard hKs).selectComponents (R.keptIndex T hK)).toLink := by
  obtain ⟨hleg, harch, harc, -⟩ := R.pieces_subset T hK
  set Φ := R.keptIndex T hK
  have hinl : ∀ Δ, Φ (Fintype.equivFin _ (.inl Δ)) = R.keptComp comp Δ := fun Δ => by
    show Sum.elim _ _ ((Fintype.equivFin (τ ⊕ σ)).symm _) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hinr : ∀ c, Φ (Fintype.equivFin _ (.inr c)) = ring (.inl (c, false)) := fun c => by
    show Sum.elim _ _ ((Fintype.equivFin (τ ⊕ σ)).symm _) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hpair : ∀ p : R.FullPair, (R.keptSlots p).Nonempty ↔ ∃ c, p = .inl (c, false) := by
    rintro (⟨c, _ | _⟩ | p) <;> simp [keptSlots, hne]
  have hmer : ∀ p, range (pairMeridian R.fullCaps (R.fullCaps.idxOf (p, true))) =
      range (K.curve (ring p)) := fun p => by
    have hsurj : Surjective fun s : ℝ => -(2 * π * s) := fun θ =>
      ⟨-(θ / (2 * π)), by field_simp⟩
    rw [hring, ← hsurj.range_comp]
    rfl
  have hzmem : ∀ z : (R.FullPair × Bool) × Fin 4, z.2 ∈ sideUsed R.keptSlots z.1 →
      range (K.curve (comp z)) ⊆ ⋃ k, range (K.curve (Φ k)) := fun z hz => by
    obtain ⟨Δ, h⟩ := (R.mem_sideUsed_iff T hK z).1 hz
    rw [h, ← hinl]
    exact subset_iUnion (fun k => range (K.curve (Φ k))) _
  have hback : ∀ {q : E} {Δ : τ} {z : (R.FullPair × Bool) × Fin 4},
      q ∈ range (K.curve (R.keptComp comp Δ)) → q ∈ range (K.curve (comp z)) →
        z.2 ∈ sideUsed R.keptSlots z.1 := by
    rintro q Δ z ⟨u, rfl⟩ ⟨v, hv⟩
    exact (R.mem_sideUsed_iff T hK z).2 ⟨Δ, (K.eq_imp _ _ _ _ hv).1⟩
  constructor
  · intro a
    rw [R.mem_sideUsed_iff T hK, R.mem_sideUsed_iff T hK]
    show (∃ Δ, comp (R.fullSide a.1 ((R.fullPattern a.1).arcs.endAt a.2 false).1,
        ((R.fullPattern a.1).arcs.endAt a.2 false).2) = _) ↔
      ∃ Δ, comp (R.fullSide a.1 ((R.fullPattern a.1).arcs.endAt a.2 true).1,
        ((R.fullPattern a.1).arcs.endAt a.2 true).2) = _
    rw [R.isBlockRow_full.comp_endAt T a.1 a.2]
  · refine Subset.antisymm ?_ ?_
    · intro q hq
      obtain ⟨k, hk⟩ := mem_iUnion.1 hq
      change q ∈ range (K.curve (Φ k)) at hk
      obtain ⟨x, rfl⟩ := (Fintype.equivFin (τ ⊕ σ)).surjective k
      obtain Δ | c := x
      · rw [hinl] at hk
        have hq' : q ∈ K.image := mem_iUnion.2 ⟨_, hk⟩
        rw [hK.image_eq] at hq'
        simp only [mem_union, mem_iUnion] at hq'
        rcases hq' with ((⟨z, hz⟩ | ⟨z, hz⟩) | ⟨p, hp⟩) | ⟨a, ha⟩
        · exact .inl (.inl (.inl (mem_iUnion₂.2 ⟨z, hback hk (hleg _ _ hz), hz⟩)))
        · have h := hback (z := ((z.1, true), z.2)) hk (harch _ _ hz)
          rw [sideUsed_true] at h
          exact .inl (.inl (.inr (mem_iUnion₂.2 ⟨z, h, hz⟩)))
        · rw [hmer] at hp
          obtain ⟨u, rfl⟩ := hk
          obtain ⟨v, hv⟩ := hp
          exact absurd ⟨p, (K.eq_imp _ _ _ _ hv).1⟩ (T.comp_notMem _)
        · exact .inr (mem_iUnion₂.2 ⟨a, hback hk (harc _ ha), ha⟩)
      · rw [hinr, ← hmer] at hk
        exact .inl (.inr (mem_iUnion₂.2 ⟨_, (hpair _).2 ⟨c, rfl⟩, hk⟩))
    · refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_
      · exact iUnion₂_subset fun z hz => (hleg _ _).trans (hzmem z hz)
      · exact iUnion₂_subset fun z hz => (harch _ _).trans
          (hzmem ((z.1, true), z.2) (by rw [sideUsed_true]; exact hz))
      · refine iUnion₂_subset fun p hp => ?_
        obtain ⟨c, rfl⟩ := (hpair p).1 hp
        rw [hmer, ← hinr]
        exact subset_iUnion (fun k => range (K.curve (Φ k))) _
      · exact iUnion₂_subset fun a ha => (harc a).trans (hzmem _ ha)
  · exact fun x m _ i => hK.runsAlong_leg x m (Φ i)
  · exact fun c m _ i => hK.runsAlong_arch c m (Φ i)
  · exact fun c _ i => hK.runsAlong_meridian c (Φ i)
  · exact fun a _ i => hK.runsAlong_arc a (Φ i)

end Canon.ShadowRow.RowData

end
