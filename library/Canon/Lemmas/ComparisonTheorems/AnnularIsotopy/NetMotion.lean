/-
Moving polygonal pictures with one hole.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.NetReading
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Connected.Clopen

/-!
# Moving polygonal pictures with one hole

When the vertices of a polygonal picture move such that the edges never meet outside of the
vertices, and the ends are kept, the lists of slices at the beginning and at the end belong to
isotopic annular Temperley–Lieb tangles.

## Main results

* `ComparisonTheorems.AnnularIsotopy.Net.isIsotopic_of_motion`: a motion gives an isotopy.
-/

namespace ComparisonTheorems.AnnularIsotopy

open Autonomous Autonomous.WordCat PlanarAlgebraB AnnularTL Filter Topology

namespace Net

variable {V E : Type} {N : Net V E} {j : ℕ} {l r : ℝ}

open Classical in
/-- The map of the plane that moves the vertices and the middles of the edges. -/
noncomputable def shift (N : Net V E) (q q' : V → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if hv : ∃ v, q v = p then q' hv.choose
  else if he : ∃ e, N.mid q e = p then N.mid q' he.choose else p

namespace IsDrawn

variable {q q' : V → ℝ × ℝ} (h : N.IsDrawn j l r q)
include h

/-- The map moves the vertices as prescribed. -/
theorem shift_vert (v : V) : N.shift q q' (q v) = q' v := by
  have hv : ∃ v', q v' = q v := ⟨v, rfl⟩
  rw [shift, dif_pos hv, h.inj hv.choose_spec]

/-- The map moves the middles of the edges as prescribed. -/
theorem shift_mid (e : E) : N.shift q q' (N.mid q e) = N.mid q' e := by
  have he : ∃ e', N.mid q e' = N.mid q e := ⟨e, rfl⟩
  rw [shift, dif_neg fun ⟨v, hv⟩ => h.mid_ne e v hv.symm, dif_pos he,
    h.mid_injective he.choose_spec]

omit h in
/-- The map is as close to the identity as the vertices are to their old places. -/
theorem dist_shift {ε : ℝ} (hε : 0 < ε) (hq : ∀ v, dist (q' v) (q v) < ε) (p : ℝ × ℝ) :
    dist (N.shift q q' p) p < ε := by
  rw [shift]
  split_ifs with hv he
  · have := hq hv.choose
    rwa [hv.choose_spec] at this
  · have h₁ := hq (N.vert (he.choose, false))
    have h₂ := hq (N.vert (he.choose, true))
    have h₃ := dist_midpoint_midpoint_le (q' (N.vert (he.choose, false)))
      (q' (N.vert (he.choose, true))) (q (N.vert (he.choose, false))) (q (N.vert (he.choose, true)))
    have h₄ : dist (N.mid q' he.choose) (N.mid q he.choose) < ε := by
      refine h₃.trans_lt ?_
      linarith
    rwa [he.choose_spec] at h₄
  · rwa [dist_self]

/-- Close to a picture every picture with the same ends has a diagram with the same class. -/
theorem exists_near [Finite V] [Finite E] : ∃ ε > 0, ∀ q' : V → ℝ × ℝ,
    (∀ v, dist (q' v) (q v) < ε) → (∀ d, d ∈ N.ins ∨ d ∈ N.outs → q' (N.vert d) = q (N.vert d)) →
    ∃ D D' : Diagram (holeSig j), N.Draws j q D ∧ N.Draws j q' D' ∧
      Eqv D.dom D.cod D.sweep D'.sweep := by
  obtain ⟨D, hD, hl, hr⟩ := h.exists_diagram
  obtain ⟨ε, hε, H⟩ := eventually_nearId_iff.1 (eventually_exists_diagram D)
  refine ⟨ε, hε, fun q' hq hfix => ?_⟩
  obtain ⟨o, num, hes⟩ := hD.edges
  have hin : ∀ x ∈ D.ins, N.shift q q' (D.left, x.1) = (D.left, x.1) := by
    intro x hx
    obtain ⟨e, he, hex, -⟩ := D.ins_edge x hx
    obtain ⟨d, rfl⟩ := (hes e).1 he
    rcases half_endsAt.1 hex with hd | hd
    · have := (h.eq_left d).1 (by rw [hd, hl])
      rw [← hd, h.shift_vert, hfix d (Or.inl this)]
    · have := (h.mid_mem d).1
      rw [hd, hl] at this
      exact absurd this (lt_irrefl _)
  have hout : ∀ x ∈ D.outs, N.shift q q' (D.right, x.1) = (D.right, x.1) := by
    intro x hx
    obtain ⟨e, he, hex, -⟩ := D.outs_edge x hx
    obtain ⟨d, rfl⟩ := (hes e).1 he
    rcases half_endsAt.1 hex with hd | hd
    · have := (h.eq_right d).1 (by rw [hd, hr])
      rw [← hd, h.shift_vert, hfix d (Or.inr this)]
    · have := (h.mid_mem d).2
      rw [hd, hr] at this
      exact absurd this (lt_irrefl _)
  obtain ⟨D', ν, h₁, h₂, h₃, h₄, h₅⟩ := H (N.shift q q') (dist_shift hε hq) hin hout
  refine ⟨D, D', hD, ⟨by rw [h₁, hD.length_ins], by rw [h₂, hD.length_outs], ?_, ?_, ?_⟩, h₅⟩
  · refine ⟨o, fun d => ν ((N.half q o num d).map (N.shift q q')), fun x => ?_⟩
    have key : ∀ d, Edge.setNum ν ((N.half q o num d).map (N.shift q q')) =
        N.half q' o (fun d => ν ((N.half q o num d).map (N.shift q q'))) d := by
      intro d
      have e₁ := h.shift_vert (q' := q') (N.vert d)
      have e₂ := h.shift_mid (q' := q') d.1
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))
      · show N.shift q q' (N.half q o num d).src = (N.half q' o _ d).src
        rw [half_src, half_src]
        cases o d
        · exact e₂
        · exact e₁
      · show N.shift q q' (N.half q o num d).tgt = (N.half q' o _ d).tgt
        rw [half_tgt, half_tgt]
        cases o d
        · exact e₁
        · exact e₂
      · show _ = (N.half q' o _ d).num
        rw [half_num]
        rfl
    rw [h₃, List.map_map, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨d, rfl⟩ := (hes y).1 hy
      exact ⟨d, (key d).symm⟩
    · rintro ⟨d, rfl⟩
      exact ⟨_, (hes _).2 ⟨d, rfl⟩, key d⟩
  · obtain ⟨x, hx⟩ := hD.hole
    refine ⟨x, ?_⟩
    rw [h₄]
    exact List.mem_map.2 ⟨_, hx, by rw [Prod.map, h.shift_vert]; rfl⟩
  · intro b hb
    rw [h₄] at hb
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
    rcases hD.boxes b hb' with hb' | ⟨e, x, rfl⟩
    · refine Or.inl ?_
      show N.shift q q' b.1 = _
      rw [hb', h.shift_vert]
    · exact Or.inr ⟨e, x, by rw [Prod.map, h.shift_mid]; rfl⟩

end IsDrawn

variable {a b : ShadedObj}

/-- The picture has a list of slices which is that of a tangle isotopic to `T`. -/
private def Linked (N : Net V E) (T : AnnularTLTangle a b) (q : V → ℝ × ℝ) : Prop :=
  ∃ U : AnnularTLTangle a b, N.Reads a.weight q U.word ∧ T.IsIsotopic U

/-- A motion of a picture gives an isotopy of annular Temperley–Lieb tangles. -/
theorem isIsotopic_of_motion [Finite V] [Finite E] (hin : N.ins.length = b.weight)
    (hout : N.outs.length = b.weight) {q : ℝ → V → ℝ × ℝ}
    (hq : ∀ v, ContinuousOn (fun t => q t v) (Set.Icc 0 1))
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, N.IsDrawn a.weight l r (q t))
    (hfix : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ d, d ∈ N.ins ∨ d ∈ N.outs → q t (N.vert d) = q 0 (N.vert d))
    {T T' : AnnularTLTangle a b} (hT : N.Reads a.weight (q 0) T.word)
    (hT' : N.Reads a.weight (q 1) T'.word) : T.IsIsotopic T' := by
  have h₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have key : N.Linked T (q 0) ↔ N.Linked T (q 1) := by
    refine isPreconnected_Icc.induction₂ (fun s t => N.Linked T (q s) ↔ N.Linked T (q t))
      (fun t ht => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) h₀ h₁
    obtain ⟨ε, hε, H⟩ := (hd t ht).exists_near
    have hnear : ∀ᶠ s in 𝓝[Set.Icc 0 1] t, ∀ v, dist (q s v) (q t v) < ε :=
      eventually_all.2 fun v => (hq v t ht).eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [hnear, self_mem_nhdsWithin] with s hs hsI
    obtain ⟨D, D', hD, hD', he⟩ := H (q s) hs fun d hd' =>
      (hfix s hsI d hd').trans (hfix t ht d hd').symm
    have hX : D.dom.length = b.weight := by rw [Diagram.dom, List.length_map, hD.length_ins, hin]
    have hY : D.cod.length = b.weight := by rw [Diagram.cod, List.length_map, hD.length_outs, hout]
    constructor
    · rintro ⟨U, hU, hTU⟩
      obtain ⟨U', hU', hUU⟩ := exists_isIsotopic_of_eqv hX hY he ((hD.reads_iff (hd t ht)).1 hU)
      exact ⟨U', (hD'.reads_iff (hd s hsI)).2 hU', Relation.EqvGen.trans _ _ _ hTU hUU⟩
    · rintro ⟨U, hU, hTU⟩
      obtain ⟨U', hU', hUU⟩ := exists_isIsotopic_of_eqv hX hY he.symm
        ((hD'.reads_iff (hd s hsI)).1 hU)
      exact ⟨U', (hD.reads_iff (hd t ht)).2 hU', Relation.EqvGen.trans _ _ _ hTU hUU⟩
  obtain ⟨U, hU, hTU⟩ := key.1 ⟨T, hT, Relation.EqvGen.refl _⟩
  obtain ⟨D, hD, -⟩ := (hd 1 h₁).exists_diagram
  rwa [AnnularTLTangle.word_injective (((hD.reads_iff (hd 1 h₁)).1 hU).trans
    ((hD.reads_iff (hd 1 h₁)).1 hT').symm)] at hTU

end Net

end ComparisonTheorems.AnnularIsotopy
