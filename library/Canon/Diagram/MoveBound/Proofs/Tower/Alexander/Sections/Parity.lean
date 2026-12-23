/-
The parity along moving polygons.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Parity
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.PolygonExtend

/-!
# Parities along moving polygons

A point that a moving polygon never meets stays inside it or outside, so the parity of the
polygons round it is constant.

## Main results

* `LowDimensionalTopology.Tower.mem_oddInside_iff_of_moving`: constancy along moving polygons.

This file contains auxiliary lemmas only.
-/

open Set Jordan ContinuousLog

namespace LowDimensionalTopology.Tower

variable {ι : Type*} {s : Finset ι} {z : ℂ}

/-- A point inside a polygon stays inside when the corners move along segments without the polygon
meeting it. -/
theorem mem_inside_of_moving {m : ℕ} {v w : ℕ → ℂ} (hv : Plane.IsSimple m v)
    (hw : Plane.IsSimple m w)
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, z ∉ Plane.chain (fun j => (1 - τ) • v j + τ • w j) 0 m)
    (hz : z ∈ inside (Plane.chain v 0 m)) : z ∈ inside (Plane.chain w 0 m) := by
  obtain ⟨P, hPc, -, hPm, hP⟩ := Plane.exists_param hv hw
  have hKv : IsCompact (Plane.chain v 0 m) := hv.isJordanCurve.isCompact
  have hKw : IsCompact (Plane.chain w 0 m) := hw.isJordanCurve.isCompact
  by_contra hzw
  have hzw' : z ∈ outside (Plane.chain w 0 m) :=
    (mem_inside_or_mem_outside fun hc => h 1 (by norm_num) (by simpa using hc)).resolve_left hzw
  -- a far point, outside both
  obtain ⟨R, hR⟩ := (hKv.union hKw).isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨b, hb⟩ := nonempty_compl_closedBall (0 : ℂ) R
  have hbv := compl_closedBall_subset_outside (subset_union_left.trans hR) hb
  have hbw := compl_closedBall_subset_outside (subset_union_right.trans hR) hb
  have hfin : ∀ x ∈ Plane.chain v 0 m, ∀ τ ∈ Icc (0 : ℝ) 1,
      (1 - τ) • x + τ • P x ≠ z ∧ (1 - τ) • x + τ • P x ≠ b := by
    intro x hx τ hτ
    obtain ⟨l, -, hl, hxl⟩ := Plane.mem_chain.1 hx
    obtain ⟨r, hr, rfl⟩ := Plane.exists_edgeAt_of_mem hxl
    rw [hP l r hr]
    refine ⟨fun he => h τ hτ (he ▸ Plane.mem_chain.2 ⟨l, Nat.zero_le _, hl, ?_⟩), fun he => hb ?_⟩
    · rw [segment_eq_image]
      exact ⟨r, hr, by simp only [Plane.edgeAt, Complex.real_smul]; push_cast; ring⟩
    · rw [← he]
      exact (convex_closedBall _ _).segment_subset (hR (.inl hx))
        (hR (.inr (hP l r hr ▸ hPm hx))) ⟨1 - τ, τ, by linarith [hτ.2], hτ.1, by ring, rfl⟩
  have hlog : HasLogOn (fun x => (x - z) / (x - b)) (Plane.chain w 0 m) :=
    hasLogOn_div_of_mem_connectedComponentIn hKw.isClosed
      (outside_eq_connectedComponentIn hKw hzw' ▸ hbw)
  have hlog' : HasLogOn (fun x => (P x - z) / (P x - b)) (Plane.chain v 0 m) :=
    hlog.comp hPc hPm
  have hH : HasLogOn (fun x => (x - z) / (x - b)) (Plane.chain v 0 m) := by
    have := HasLogOn.of_homotopy hKv
      (fun q : ℂ × ℝ => ((1 - q.2) • P q.1 + q.2 • q.1 - z) / ((1 - q.2) • P q.1 + q.2 • q.1 - b))
      ?_ ?_ (by simpa using hlog')
    · simpa using this
    · have hP' : ContinuousOn (fun q : ℂ × ℝ => P q.1) (Plane.chain v 0 m ×ˢ Icc (0 : ℝ) 1) :=
        hPc.comp continuousOn_fst fun q hq => hq.1
      have hnum : ∀ b : ℂ, ContinuousOn (fun q : ℂ × ℝ => (1 - q.2) • P q.1 + q.2 • q.1 - b)
          (Plane.chain v 0 m ×ˢ Icc (0 : ℝ) 1) := fun b =>
        (((continuousOn_const.sub continuousOn_snd).smul hP').add
          (continuousOn_snd.smul continuousOn_fst)).sub continuousOn_const
      refine (hnum z).div (hnum b) fun q hq => sub_ne_zero.2 fun he => ?_
      refine (hfin q.1 hq.1 (1 - q.2) ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩).2 ?_
      rw [← he, sub_sub_cancel]
      abel
    · rintro ⟨x, τ⟩ ⟨hx, hτ⟩
      have := hfin x hx (1 - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      rw [sub_sub_cancel, add_comm] at this
      exact div_ne_zero (sub_ne_zero.2 this.1) (sub_ne_zero.2 this.2)
  have hmem := mem_connectedComponentIn_of_hasLogOn hKv hz.1 (hbv.1) hH
  exact (disjoint_inside_outside _).le_bot ⟨connectedComponentIn_subset_inside hz hmem, hbv⟩

/-- **Along moving polygons that never meet a point its parity is constant.** -/
theorem mem_oddInside_iff_of_moving {m : ι → ℕ} {p : ι → ℕ → ℝ →ᵃ[ℝ] ℂ} {a c : ℝ} (hac : a ≤ c)
    (hp : ∀ i ∈ s, ∀ t ∈ Icc a c, Plane.IsSimple (m i) fun j => p i j t)
    (hz : ∀ i ∈ s, ∀ t ∈ Icc a c, z ∉ Plane.chain (fun j => p i j t) 0 (m i)) :
    z ∈ oddInside s (fun i => Plane.chain (fun j => p i j a) 0 (m i)) ↔
      z ∈ oddInside s (fun i => Plane.chain (fun j => p i j c) 0 (m i)) := by
  classical
  have key : ∀ i ∈ s, ∀ a' ∈ Icc a c, ∀ c' ∈ Icc a c,
      z ∈ inside (Plane.chain (fun j => p i j a') 0 (m i)) →
        z ∈ inside (Plane.chain (fun j => p i j c') 0 (m i)) := by
    intro i hi a' ha' c' hc'
    refine mem_inside_of_moving (hp i hi a' ha') (hp i hi c' hc') fun τ hτ => ?_
    have hmem : (1 - τ) • a' + τ • c' ∈ Icc a c :=
      convex_Icc a c ha' hc' (by linarith [hτ.2]) hτ.1 (by ring)
    have heq : (fun j => (1 - τ) • p i j a' + τ • p i j c') =
        fun j => p i j ((1 - τ) • a' + τ • c') :=
      funext fun j => (Convex.combo_affine_apply (sub_add_cancel 1 τ)).symm
    exact heq ▸ hz i hi _ hmem
  rw [mem_oddInside, mem_oddInside,
    Finset.filter_congr fun i hi => ⟨key i hi a (left_mem_Icc.2 hac) c (right_mem_Icc.2 hac),
      key i hi c (right_mem_Icc.2 hac) a (left_mem_Icc.2 hac)⟩]

end LowDimensionalTopology.Tower
