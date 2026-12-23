/-
Straightened stubs of diagrams that agree outside a disc.
-/
import Canon.FoamCategories.Ball.Proofs.RoundMoves.StubPiece
import Canon.FoamCategories.Ball.Proofs.RoundMoveArcs

/-!
# Straightened stubs of agreeing diagrams

Diagrams that agree outside a disc have the same stubs, so a homeomorphism that straightens those
of one straightens those of the other, into the same segments.

## Main results

* `FloerLinks.RoundMoves.Straightened.of_agreeOutside`: the straightening passes over.
* `FloerLinks.RoundMoves.Straightened.exists_ends_eq`: the segments are the same.
-/

open Set GlFoam FoamCat

noncomputable section

namespace FloerLinks.RoundMoves

variable {D D' : DrawnDiagram} {U V : Set (ℝ × ℝ)} {m : ℕ}

/-- A stub of the one of two agreeing diagrams is one of the other. -/
theorem Stub.exists_eq (h : AgreeOutside D D' U m) (x : Stub D' U) :
    ∃ x' : Stub D U, x'.near = x.near ∧ x'.far = x.far ∧ x'.forwards = x.forwards := by
  obtain ⟨e, he, hx⟩ := h.2.2.2.2.2.2.2.1.symm.subset ⟨x.edge, x.not_inDisc, rfl⟩
  obtain ⟨ht, hh⟩ : D'.tail x.edge = D.tail e ∧ D'.head x.edge = D.head e := Prod.mk.inj hx
  refine ⟨⟨(e, x.forwards), he, ?_, ?_⟩, ?_, ?_, rfl⟩
  · exact ⟨x.near, show x.near ∈ segment ℝ (D.tail e) (D.head e) from ht ▸ hh ▸ x.near_mem_segment,
      x.near_mem⟩
  · simpa [← ht, ← hh, Stub.far] using x.far_notMem
  · refine (Stub.eq_near h.1 h.2.2.2.2.2.1 ?_ x.near_mem).symm
    exact show x.near ∈ segment ℝ (D.tail e) (D.head e) from ht ▸ hh ▸ x.near_mem_segment
  · show (bif x.forwards then D.head e else D.tail e) = _
    rw [← ht, ← hh]
    rfl

/-- What avoids the vertices and crossings of a diagram off a disc avoids those of one that agrees
with it outside. -/
theorem Avoids.of_agreeOutside (hV : Avoids D U V) (h : AgreeOutside D D' U m) :
    Avoids D' U V where
  vertex_notMem e he := by
    obtain ⟨e', ht, he'⟩ := EventValues.tail_eq_of_agreeOutside h he
    exact ht ▸ hV.vertex_notMem e' he'
  crossing_notMem i p hp hpU := by
    by_cases hi : (i : ℕ) < m
    · obtain ⟨e₁, e₂, e₃, e₄⟩ := h.2.2.2.2.2.2.2.2 ⟨i, hi.trans_le h.2.2.2.2.2.1.1⟩ i rfl hi
      refine hV.crossing_notMem ⟨i, hi.trans_le h.2.2.2.2.2.1.1⟩ p ?_ hpU
      unfold Placement.IsCrossPoint at hp ⊢
      rwa [e₁, e₂, e₃, e₄]
    · obtain ⟨⟨h₁, h₂⟩, -⟩ := h.2.2.2.2.2.2.1.2.2.2 i (not_lt.1 hi)
      exact absurd (h.1.convex.segment_subset h₁ h₂ hp.1) hpU

/-- A body round the disc of one diagram is one round that of the other. -/
theorem IsBody.of_agreeOutside {Q : Set (ℝ × ℝ)} (hb : IsBody D U Q)
    (h : AgreeOutside D D' U m) : IsBody D' U Q :=
  ⟨hb.toAvoids.of_agreeOutside h, hb.compact, hb.convex, hb.subset⟩

theorem IsBody.exit_congr {Q : Set (ℝ × ℝ)} (hb : IsBody D U Q) (hb' : IsBody D' U Q)
    {x : Stub D U} {y : Stub D' U} (hn : x.near = y.near) (hf : x.far = y.far) :
    hb.exit x = hb'.exit y := by
  unfold IsBody.exit
  congr 1 <;> simp [hn, hf]

namespace Straightened

variable {Q : Set (ℝ × ℝ)} {o : ℝ × ℝ} {ρ : ℝ} {k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- A homeomorphism straightens the stubs of two agreeing diagrams together. -/
theorem of_agreeOutside (hs : Straightened D m U Q V o ρ k) (h : AgreeOutside D D' U m) :
    Straightened D' m U Q V o ρ k where
  strictConvex := hs.strictConvex
  fit := h.2.2.2.2.2.2.1
  center_mem := hs.center_mem
  body := hs.body.of_agreeOutside h
  radius_pos := hs.radius_pos
  body_subset := hs.body_subset
  avoids := hs.avoids.of_agreeOutside h
  stub e hne := by
    by_cases he : InDisc D' U e
    · exact ⟨D'.tail e, left_mem_segment ℝ _ _, he.1⟩
    obtain ⟨e', -, hx⟩ := h.2.2.2.2.2.2.2.1.symm.subset ⟨e, he, rfl⟩
    obtain ⟨ht, hh⟩ : D'.tail e = D.tail e' ∧ D'.head e = D.head e' := Prod.mk.inj hx
    rw [ht, hh] at hne ⊢
    exact hs.stub e' hne
  image_disc := hs.image_disc
  fixed := hs.fixed
  radial x := by
    obtain ⟨x', hn, hf, -⟩ := Stub.exists_eq h x
    rw [← hs.body.exit_congr (hs.body.of_agreeOutside h) hn hf, ← hf]
    exact hs.radial x'

/-- Agreeing diagrams have the same segments along stubs. -/
theorem exists_ends_eq (hs : Straightened D m U Q V o ρ k) (hs' : Straightened D' m U Q V o ρ k)
    (h : AgreeOutside D D' U m) (p : Stub D' U × Bool) :
    ∃ p' : Stub D U × Bool, hs.ends p' = hs'.ends p := by
  obtain ⟨x', hn, hf, hw⟩ := Stub.exists_eq h p.1
  exact ⟨(x', p.2), by
    simp [ends, pts, rimPoint, hn, hw, hs.body.exit_congr hs'.body hn hf]⟩

end Straightened

end FloerLinks.RoundMoves

end
