/-
Tracks at the ends of a band.
-/
import Canon.Knot.StateSurface.Proofs.FibreBandStrips
import Canon.Knot.StateSurface.Proofs.FibreDiscTracks
import Canon.Knot.StateSurface.Proofs.FibreSeam

/-!
# Tracks at the ends of a band

On one side of a band the two slots at its ends have tracks which start on their discs into their
regions below the plane.  Both are joined to one track with its end above the plane by tracks
whose ends in the plane are on the two faces of that side.

## Main definitions

* `SkeinStructure.StateSurface.pairSlot`: the slot at an end of a band on one of its sides.

## Main results

* `SkeinStructure.StateSurface.Drawing.exists_crossingTracks`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold unitInterval

namespace SkeinStructure.StateSurface

/-- The slot at the end `τ` of a band on its side `h`, the side of the slots `1` and `2` being
`true`. -/
def pairSlot (h τ : Bool) : Fin 4 := if h then (if τ then 1 else 2) else (if τ then 0 else 3)

namespace Drawing

variable {n : ℕ} {D : Diagram.PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}

/-- On each side of a band there are tracks at both ends into the regions of the slots there,
joined to one track with end above the plane by tracks with ends off the other faces. -/
theorem exists_crossingTracks (hF : D.IsAllAStateSurface L F) (d : Drawing L F V)
    {e : Fin C.numCrossings → Bool → Fin d.numDiscs} (he : d.IsEndDisc e)
    {U U' : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hU' : IsOpen U')
    (hUU : Disjoint U U') (hN : ∀ x ∈ F \ L.carrier, ∃ N ∈ 𝓝 x, N \ F ⊆ U ∪ U')
    (c : Fin C.numCrossings) (h : Bool)
    (hband : ∀ p ∈ d.bandDomain c, p ∈ d.band c →
      ∀ᶠ q in 𝓝 p, q ∉ F → (if h then 1 else -1) * d.bandForm c q < 0 → q ∈ U) :
    ∃ (M : Track F L.carrier U) (T : Bool → Track F L.carrier U), 0 < M.1 1 2 ∧ ∀ τ,
      (T τ).1 0 ∈ range (d.disc (e c τ)) ∧ (T τ).1 0 2 < 0 ∧
      (∀ t, t ≠ 0 → d.IsUnder (c, pairSlot h τ) ((T τ).1 t)) ∧
      (T τ).1 0 ∈ closure {q | d.IsUnder (c, pairSlot (!h) τ) q} ∧
      JoinedIn {b : Track F L.carrier U | b.1 1 2 = 0 →
        b.1 1 ∈ d.whiteFace (c, pairSlot h true) ∪ d.whiteFace (c, pairSlot h false)} M (T τ) := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = if h then 1 else -1 := ⟨_, rfl⟩
  have hε' : ε = 1 ∨ ε = -1 := by cases h <;> simp [hε]
  have hε0 : ε ≠ 0 := by rcases hε' with rfl | rfl <;> norm_num
  rw [← hε] at hband
  -- a seam chart at each end, with a point of the disc and one of the band
  choose g hr hconv hK hflat hform hplane hunder hex hex' using
    fun τ => d.exists_seamChart hF c τ (u := 1 / 2) ⟨by norm_num, by norm_num⟩
  choose pd hpd hpdz hpdj using hex
  choose pb hpb hpbband hpbdom using hex'
  have hpdF : ∀ τ, pd τ ∈ range (d.disc (e c τ)) := fun τ =>
    hpdj τ _ (he c τ _ ⟨by norm_num, by norm_num⟩)
  have hdiscF : ∀ τ, pd τ ∈ F := fun τ =>
    d.surface_eq.symm.subset (.inl (mem_iUnion.2 ⟨_, hpdF τ⟩))
  have hbandF : ∀ {q}, q ∈ d.band c → q ∈ F := fun hq =>
    d.surface_eq.symm.subset (.inr (mem_iUnion.2 ⟨c, hq⟩))
  have hK' : ∀ τ, ∀ q ∈ (g τ).source, q ∉ L.carrier := fun τ q hq =>
    disjoint_left.1 (hK τ) hq
  have hoff : ∀ τ, chartHalf (g τ) ε ⊆ Fᶜ := fun τ q hq hF =>
    absurd hq.2 (by simp [(hflat τ q hq.1).1 hF])
  -- near the band the half is the side of the form
  have hhalf : ∀ τ, ∀ᶠ q in 𝓝 (pb τ), q ∈ (g τ).source ∧ q ∈ d.bandDomain c ∧ (q ∉ F →
      (q ∈ chartHalf (g τ) ε ↔ ε * d.bandForm c q < 0)) := fun τ => by
    filter_upwards [(g τ).open_source.mem_nhds (hpb τ),
      isOpen_bandDomain.mem_nhds (hpbdom τ), hform τ _ ⟨hpb τ, hpbdom τ⟩ (hpbband τ)]
      with q hq hqd hiff
    refine ⟨hq, hqd, fun hqF => ?_⟩
    have h1 : ((g τ) q).2 ≠ 0 := fun h0 => hqF ((hflat τ q hq).2 h0)
    have h2 : d.bandForm c q ≠ 0 := fun h0 =>
      hqF (hbandF ((mem_band_iff_bandForm_eq_zero hqd).2 h0))
    constructor
    · rintro ⟨-, hs⟩
      cases h <;> subst hε <;> simp only [if_true, Bool.false_eq_true, if_false, one_mul,
        neg_one_mul, neg_pos, neg_neg_iff_pos] at hs ⊢
      · exact lt_of_le_of_ne (not_lt.1 fun hlt => hs.not_gt ((hiff hqF).2 hlt)) h2.symm
      · exact (hiff hqF).1 hs
    · intro hs
      refine ⟨hq, ?_⟩
      cases h <;> subst hε <;> simp only [if_true, Bool.false_eq_true, if_false, one_mul,
        neg_one_mul, neg_pos, neg_neg_iff_pos] at hs ⊢
      · exact lt_of_le_of_ne (not_lt.1 fun hlt => hs.not_gt ((hiff hqF).1 hlt)) h1
      · exact (hiff hqF).2 hs
  -- so along the whole chart the half starts into the side
  have hgU : ∀ τ, ∀ q ∈ (g τ).source, q ∈ F →
      ∀ᶠ r in 𝓝 q, r ∈ chartHalf (g τ) ε → r ∈ U := fun τ q hq hqF =>
    eventually_half_mem (hconv τ) (hflat τ) (hK' τ) hU hU' hUU hN hε0 (hpb τ) (hbandF (hpbband τ))
      (by
        filter_upwards [hhalf τ, hband _ (hpbdom τ) (hpbband τ)] with r hr hrU hrh
        exact hrU (hoff τ hrh) ((hr.2.2 (hoff τ hrh)).1 hrh)) hq hqF
  -- the tracks at the discs
  have hslot : ∀ τ b, (c, pairSlot b τ) =
      if b then (c, if τ then 1 else 2) else (c, if τ then 0 else 3) := fun τ b => by
    cases b <;> rfl
  have hgerm : ∀ τ b, ∀ᶠ q in 𝓝 (pd τ), q ∈ chartHalf (g τ) (if b then 1 else -1) →
      d.IsUnder (c, pairSlot b τ) q := fun τ b => by
    filter_upwards [hunder τ _ (hpd τ) (hdiscF τ) (hpdz τ)
      (d.notMem_band_of_mem_disc (hpdF τ) (hpdz τ))] with q hq hqh
    have hqF : q ∉ F := fun hqF => absurd hqh.2 (by simp [(hflat τ q hqh.1).1 hqF])
    have hs := hqh.2
    rw [hslot]
    cases b <;> simp only [if_true, Bool.false_eq_true, if_false, one_mul,
      neg_one_mul, neg_pos] at hs ⊢
    exacts [(hq hqF).2 hs, (hq hqF).1 hs]
  have hT : ∀ τ, ∃ β : Track F L.carrier U, β.1 0 = pd τ ∧
      (∀ t, t ≠ 0 → d.IsUnder (c, pairSlot h τ) (β.1 t)) ∧
      ∀ t, t ≠ 0 → β.1 t ∈ chartHalf (g τ) ε := fun τ => by
    obtain ⟨β, h0, hO, hh⟩ := exists_chartTrack (hflat τ) hε0 (hpd τ) (hdiscF τ)
      (hK' τ _ (hpd τ)) (hgU τ _ (hpd τ) (hdiscF τ)) (hgerm τ h)
    exact ⟨β, h0, fun t ht => hO t (hε ▸ hh t ht), hh⟩
  choose T hT0 hTu hTh using hT
  obtain ⟨M, hM, hβ⟩ := exists_bandTracks hε' hband pb (fun τ => ⟨hpbdom τ, hpbband τ⟩) _ hhalf
  refine ⟨M, T, hM, fun τ => ⟨hT0 τ ▸ hpdF τ, hT0 τ ▸ hpdz τ, hTu τ, ?_, ?_⟩⟩
  · rw [hT0 τ]
    have hcl : pd τ ∈ closure (chartHalf (g τ) (if !h then 1 else -1)) :=
      mem_closure_chartHalf (by cases h <;> norm_num) (hpd τ) ((hflat τ _ (hpd τ)).1 (hdiscF τ))
    refine mem_closure_iff_nhds.2 fun O hO => ?_
    obtain ⟨q, ⟨hqO, hq⟩, hqh⟩ := mem_closure_iff_nhds.1 hcl _ (inter_mem hO (hgerm τ (!h)))
    exact ⟨q, hqO, hq hqh⟩
  obtain ⟨β, hβ0, hβO, hβh, hj⟩ := hβ τ
  have hβc : ∀ t, t ≠ 0 → β.1 t ∈ chartHalf (g τ) ε := fun t ht =>
    ((hβO t).2.2 (β.2.2.1 t ht)).2 (hβh t ht).2
  have hj' := joinedIn_track_of_chart (hconv τ) (hflat τ) (hK' τ) (hgU τ) β (T τ)
    (hβ0 ▸ hpb τ) (hT0 τ ▸ hpd τ) hβc (hTh τ)
  refine (hj.mono ?_).trans (hj'.mono ?_)
  · rintro b ⟨⟨hd, -⟩, hbf⟩ hz
    cases h <;> subst hε
    · exact .inr (mem_whiteFace_of_bandForm (.inr rfl) (i := 3) (by simp [cornerCoord]) hd hz
        hbf)
    · exact .inl (mem_whiteFace_of_bandForm (.inl rfl) (i := 1) (by simp [cornerCoord]) hd hz
        hbf)
  · intro b hb hz
    have hs := hb.2
    have hbp := hplane τ _ hb.1 (hoff τ hb) hz
    cases h <;> subst hε <;> simp only [if_true, Bool.false_eq_true, if_false, one_mul,
      neg_one_mul, neg_pos] at hs
    exacts [hbp.2 hs, hbp.1 hs]

end Drawing

end SkeinStructure.StateSurface
