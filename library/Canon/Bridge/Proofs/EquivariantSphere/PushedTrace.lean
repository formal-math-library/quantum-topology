/-
The trace of a sphere after pushing a finger across an edge.
-/
import Canon.Bridge.Proofs.EquivariantSphere.EdgeChart
import Canon.Bridge.Proofs.EquivariantSphere.EdgePush
import Canon.Lemmas.Manifold3.EquivariantSphere.BandPieces
import Canon.Lemmas.Manifold3.EquivariantSphere.CellTransport
import Canon.Lemmas.Manifold3.EquivariantSphere.FillPieces

/-!
# The pushed trace

After the push the trace is the old one off the window around the edge.  In the triangle of the
finger it has lost the hairpin, and in each other triangle at the edge the two lines below half
the width are replaced by the band between their ends.  So it is a trace again, with fewer points
on the edges.

## Main results

* `EquivariantSphere.isTrace_push`
-/

open Set Topology

noncomputable section

namespace EquivariantSphere

variable {V : Type*} [DecidableEq V] {T : Set (Finset V)} {τ S : Set (V → ℝ)} {A B g : V} {n : ℕ}
  {v : ℕ → V}

/-- Collars inside a triangle have positive coordinates. -/
theorem collarPoint_pos (hAB : A ≠ B) (hgA : g ≠ A) (hgB : g ≠ B) {t w : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ico (0 : ℝ) 1) :
    0 < collarPoint A B g t w A ∧ 0 < collarPoint A B g t w B := by
  obtain ⟨eA, eB, -⟩ := collarPoint_apply hAB hgA hgB t w
  rw [eA, eB]
  constructor <;> nlinarith [ht.1, ht.2, hw.1, hw.2]

/-- A collar is on the rim of its triangle only on the edge. -/
theorem collarPoint_mem_rim_iff (hAB : A ≠ B) (hgA : g ≠ A) (hgB : g ≠ B) {t w : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ico (0 : ℝ) 1) :
    collarPoint A B g t w ∈ rim ({A, B, g} : Finset V) ↔ w = 0 := by
  refine ⟨fun ⟨_, u, hu, h0⟩ => ?_, fun h => ?_⟩
  · obtain ⟨hA, hB⟩ := collarPoint_pos hAB hgA hgB ht hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact absurd h0 hA.ne'
    · exact absurd h0 hB.ne'
    · rw [(collarPoint_apply hAB hgA hgB t w).2.2] at h0
      linarith
  · subst h
    rw [collarPoint_zero]
    exact edgePoint_mem_rim hAB hgA hgB (Ioo_subset_Icc_self ht)

namespace IsEdgeCycle

variable (hv : IsEdgeCycle T A B n v)
include hv

/-- The first coordinate of a collar in the plane. -/
theorem edgePlane_collar {i : ℕ} (hi : i < n) {w : ℝ} (hw : 0 ≤ w) :
    (edgePlane n i w 0).1 = if i = 0 then w else -w := by
  rcases hv.edgePlane_fst_cases (m := w) hi le_rfl with ⟨e, h, -⟩ | ⟨e, h, -⟩ | ⟨e, h, -⟩
  · rw [e, if_pos h]
  · rw [e, if_neg (by have := hv.three_le; omega)]
  · rw [e, if_neg h, abs_of_nonneg hw, max_eq_left hw]

/-- A point of the window on the triangles is a collar near the finger or below the width. -/
theorem exists_collar_of_mem_window (d : Finger) {p : V → ℝ} (hp : p ∈ skeleton T 3)
    (hpW : p ∈ edgeChart A B n v '' d.support) :
    ∃ j < n, ∃ t ∈ Ioo (d.a - d.ε) (d.b + d.ε), ∃ w ∈ Ico (0 : ℝ) 1,
      p = collarPoint A B (v j) t w ∧
      (j = 0 → w ≤ d.φ t + d.δ) ∧ (j ≠ 0 → w < d.w) := by
  obtain ⟨⟨t, k, z⟩, hq, rfl⟩ := hpW
  obtain ⟨i, hi, m, hm, σ, hσ, he, hc⟩ := hv.exists_coordinates (d.support_subset hq)
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := (d.support_subset hq).1
  obtain rfl : σ = 0 := hv.eq_zero_of_mem_skeleton hi (Ioo_subset_Icc_self ht01)
    (Ioo_subset_Icc_self hm) hσ (hc ▸ hp)
  obtain ⟨j, hj, w, hw, hwc, hwp⟩ : ∃ j < n, ∃ w ∈ Ico (0 : ℝ) 1,
      sectorPoint A B v i t m 0 = collarPoint A B (v j) t w ∧
        edgePlane n i m 0 = edgePlane n j w 0 := by
    by_cases h0 : 0 ≤ m
    · exact ⟨i, hi, m, ⟨h0, hm.2⟩, by rw [sectorPoint_zero, if_pos h0], rfl⟩
    · refine ⟨_, hv.next_lt hi, -m, ⟨by linarith, by linarith [hm.1]⟩, ?_, ?_⟩
      · rw [sectorPoint_zero, if_neg h0, hv.apply_succ]
      · rw [← edgePlane_glue hv.three_le hi (by linarith : 0 ≤ -m), neg_neg]
  have hk : k = if j = 0 then w else -w := by
    rw [← hv.edgePlane_collar hj hw.1, ← hwp, he]
  refine ⟨j, hj, t, ⟨?_, ?_⟩, w, hw, hc.trans hwc, fun h => ?_, fun h => ?_⟩
  · linarith [hq.1.1, d.ε_pos]
  · linarith [hq.1.2, d.ε_pos]
  · have := hq.2.1.2
    rw [show k = w by rw [hk, if_pos h]] at this
    exact this
  · have := hq.2.1.1
    rw [show k = -w by rw [hk, if_neg h]] at this
    linarith [d.w_pos]

/-- In a triangle at the edge a collar is one of that triangle. -/
theorem collarPoint_eq_of_mem_cell {i j : ℕ} (hi : i < n) (hj : j < n) {t w : ℝ}
    (hw : w ∈ Ico (0 : ℝ) 1) (h : collarPoint A B (v i) t w ∈ cell ({A, B, v j} : Finset V)) :
    (i = j ∨ w = 0) ∧ collarPoint A B (v i) t w = collarPoint A B (v j) t w := by
  by_cases hij : i = j
  · exact ⟨Or.inl hij, hij ▸ rfl⟩
  have h0 : w / 3 = 0 := by
    rw [← (collarPoint_apply hv.ne (hv.ne_left i hi) (hv.ne_right i hi) t w).2.2]
    refine h.1 _ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, hv.ne_left i hi, hv.ne_right i hi,
      false_or]
    exact fun e => hij (hv.injOn hi hj e)
  obtain rfl : w = 0 := by linarith
  exact ⟨Or.inr rfl, by rw [collarPoint_zero, collarPoint_zero]⟩

end IsEdgeCycle

/-- **The band in a triangle.**  A set which has the band in the collar of a side triangle and
is the trace outside of it meets the triangle in pieces. -/
theorem exists_pieces_band_triangle (hv : IsEdgeCycle T A B n v) {j : ℕ} (hj : j < n) (d : Finger)
    {P : Set (Set (V → ℝ))} {σ : Set (V → ℝ)} (h1 : P.Finite)
    (h2 : ∀ X ∈ P, IsArcPiece {A, B, v j} X ∨ IsCirclePiece {A, B, v j} X)
    (h3 : P.PairwiseDisjoint id) (h4 : ⋃₀ P = τ ∩ cell ({A, B, v j} : Finset V))
    (hside : ∀ t ∈ Ioo (d.a - d.ε) (d.b + d.ε), ∀ w ∈ Icc 0 d.w,
      collarPoint A B (v j) t w ∈ τ ↔ t = d.a ∨ t = d.b)
    (hσin : ∀ t ∈ Ioo (d.a - d.ε) (d.b + d.ε), ∀ w ∈ Ico 0 d.w,
      collarPoint A B (v j) t w ∈ σ ↔
        ((t = d.a ∨ t = d.b) ∧ d.w / 2 ≤ w) ∨ (t ∈ Icc d.a d.b ∧ w = d.w / 2))
    (hσout : ∀ p ∈ cell ({A, B, v j} : Finset V),
      (¬ ∃ t ∈ Ioo (d.a - d.ε) (d.b + d.ε), ∃ w ∈ Ico 0 d.w, p = collarPoint A B (v j) t w) →
        (p ∈ σ ↔ p ∈ τ)) :
    ∃ P' : Set (Set (V → ℝ)), P'.Finite ∧
      (∀ X ∈ P', IsArcPiece {A, B, v j} X ∨ IsCirclePiece {A, B, v j} X) ∧
      P'.PairwiseDisjoint id ∧ ⋃₀ P' = σ ∩ cell ({A, B, v j} : Finset V) := by
  have hgA := hv.ne_left j hj
  have hgB := hv.ne_right j hj
  have hd := d.w_pos
  have hw2 := d.two_w_le
  have hη := d.η_le
  have ht01 : ∀ {t}, t ∈ Ioo (d.a - d.ε) (d.b + d.ε) → t ∈ Ioo (0 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.1, d.ε_le], by linarith [ht.2, d.b_add_ε]⟩
  have hwab : ∀ {t}, t ∈ Icc d.a d.b → t ∈ Ioo (d.a - d.ε) (d.b + d.ε) := fun ht =>
    ⟨by linarith [ht.1, d.ε_pos], by linarith [ht.2, d.ε_pos]⟩
  set c : ℝ → ℝ → V → ℝ := collarPoint A B (v j)
  have hcc : Continuous fun x : ℝ × ℝ => c x.1 x.2 := by
    unfold c collarPoint radial edgePoint
    fun_prop
  have hw1 : ∀ {w}, w ∈ Icc 0 (d.w / 2) → w ∈ Ico 0 d.w ∧ w ∈ Ico (0 : ℝ) 1 := fun hw =>
    ⟨⟨hw.1, by linarith [hw.2]⟩, hw.1, by linarith [hw.2]⟩
  have hinj : ∀ {t w t' w'}, w ∈ Icc 0 (d.w / 2) → w' ∈ Ico 0 d.w → c t w = c t' w' →
      t = t' ∧ w = w' := fun hw hw' he => by
    obtain ⟨e, e', -⟩ := hv.collarPoint_inj hgA hgB hgA hgB (hw1 hw).2
      ⟨hw'.1, by linarith [hw'.2]⟩ he
    exact ⟨e, e'⟩
  have hhalf : d.w / 2 ∈ Icc 0 (d.w / 2) := ⟨by linarith, le_rfl⟩
  have hline : ∀ t : ℝ, Jordan.IsArc (c t '' Icc 0 (d.w / 2)) (c t 0) (c t (d.w / 2)) :=
    fun t => Jordan.IsArc.of_Icc (by linarith)
      (hcc.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun w hw w' hw' e => (hinj hw (hw1 hw').1 e).2
  have hband : Jordan.IsArc ((c · (d.w / 2)) '' Icc d.a d.b) (c d.a (d.w / 2))
      (c d.b (d.w / 2)) :=
    Jordan.IsArc.of_Icc d.a_lt_b (hcc.comp (continuous_id.prodMk continuous_const)).continuousOn
      fun t _ t' _ e => (hinj hhalf (hw1 hhalf).1 e).1
  have hta := hwab (left_mem_Icc.2 d.a_lt_b.le)
  have htb := hwab (right_mem_Icc.2 d.a_lt_b.le)
  have hcell : ∀ {t}, t ∈ Ioo (d.a - d.ε) (d.b + d.ε) → ∀ {w}, w ∈ Ico 0 d.w →
      c t w ∈ cell ({A, B, v j} : Finset V) := fun {t} ht {w} hw =>
    collarPoint_mem_cell hv.ne hgA hgB (Ioo_subset_Icc_self (ht01 ht))
      ⟨hw.1, by linarith [hw.2]⟩
  have hlineP : ∀ {t}, t ∈ Ioo (d.a - d.ε) (d.b + d.ε) → (t = d.a ∨ t = d.b) →
      c t '' Icc 0 (d.w / 2) ⊆ ⋃₀ P := by
    rintro t ht htab _ ⟨w, hw, rfl⟩
    rw [h4]
    exact ⟨(hside t ht w (Ico_subset_Icc_self (hw1 hw).1)).2 htab,
      hcell ht (hw1 hw).1⟩
  have hlinerim : ∀ {t}, t ∈ Ioo (d.a - d.ε) (d.b + d.ε) →
      c t '' Icc 0 (d.w / 2) ∩ rim ({A, B, v j} : Finset V) = {c t 0} := fun {t} ht => by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨mem_image_of_mem _ ⟨le_rfl, by linarith⟩,
      (collarPoint_mem_rim_iff hv.ne hgA hgB (ht01 ht) ⟨le_rfl, zero_lt_one⟩).2 rfl⟩)
    rintro _ ⟨⟨w, hw, rfl⟩, hr⟩
    rw [(collarPoint_mem_rim_iff hv.ne hgA hgB (ht01 ht) (hw1 hw).2).1 hr]
    rfl
  have hlinedisj : Disjoint (c d.a '' Icc 0 (d.w / 2)) (c d.b '' Icc 0 (d.w / 2)) :=
    disjoint_left.2 fun _ ⟨w, hw, e⟩ ⟨w', hw', e'⟩ =>
      d.a_lt_b.ne (hinj hw (hw1 hw').1 (e.trans e'.symm)).1
  have hbandcell : (c · (d.w / 2)) '' Icc d.a d.b ⊆ cell ({A, B, v j} : Finset V) := by
    rintro _ ⟨t, ht, rfl⟩
    exact hcell (hwab ht) (hw1 hhalf).1
  have hbandrim : Disjoint ((c · (d.w / 2)) '' Icc d.a d.b) (rim ({A, B, v j} : Finset V)) :=
    disjoint_left.2 <| by
      rintro _ ⟨t, ht, rfl⟩ hr
      have := (collarPoint_mem_rim_iff hv.ne hgA hgB (ht01 (hwab ht)) (hw1 hhalf).2).1 hr
      linarith
  have hbandP : (c · (d.w / 2)) '' Icc d.a d.b ∩ ⋃₀ P =
      {c d.a (d.w / 2), c d.b (d.w / 2)} := by
    rw [h4]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨t, ht, rfl⟩, hp, -⟩
      rcases (hside t (hwab ht) _ (Ico_subset_Icc_self (hw1 hhalf).1)).1 hp
        with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro _ (rfl | rfl)
      · exact ⟨hband.left_mem, (hside _ hta _ (Ico_subset_Icc_self (hw1 hhalf).1)).2
          (Or.inl rfl), hcell hta (hw1 hhalf).1⟩
      · exact ⟨hband.right_mem, (hside _ htb _ (Ico_subset_Icc_self (hw1 hhalf).1)).2
          (Or.inr rfl), hcell htb (hw1 hhalf).1⟩
  obtain ⟨P', p1, p2, p3, p4⟩ := exists_pieces_of_band h1 h2 h3 (hline d.a) (hline d.b) hband
    (hlineP hta (Or.inl rfl)) (hlineP htb (Or.inr rfl)) hlinedisj (hlinerim hta) (hlinerim htb)
    hbandcell hbandrim hbandP
  refine ⟨P', p1, p2, p3, p4.trans ?_⟩
  rw [h4]
  ext p
  by_cases hR : ∃ t ∈ Ioo (d.a - d.ε) (d.b + d.ε), ∃ w ∈ Ico 0 d.w, p = c t w
  · obtain ⟨t, ht, w, hw, rfl⟩ := hR
    have hc := hcell ht hw
    have hline_iff : ∀ {s}, c t w ∈ c s '' Icc 0 (d.w / 2) ↔ t = s ∧ w ≤ d.w / 2 := fun {s} =>
      ⟨fun ⟨w', hw', e⟩ => by
        obtain ⟨e₁, e₂⟩ := hinj hw' hw e
        exact ⟨e₁.symm, e₂ ▸ hw'.2⟩,
      fun ⟨e, h⟩ => ⟨w, ⟨hw.1, h⟩, e ▸ rfl⟩⟩
    have hband_iff : c t w ∈ (c · (d.w / 2)) '' Icc d.a d.b ↔
        t ∈ Icc d.a d.b ∧ w = d.w / 2 :=
      ⟨fun ⟨t', ht', e⟩ => by
        obtain ⟨e₁, e₂⟩ := hinj hhalf hw e
        exact ⟨e₁ ▸ ht', e₂.symm⟩,
      fun ⟨h, e⟩ => ⟨t, h, e ▸ rfl⟩⟩
    simp only [mem_union, mem_sdiff, mem_inter_iff, hline_iff, hband_iff, hc, and_true,
      hside t ht w (Ico_subset_Icc_self hw), hσin t ht w hw, c]
    constructor
    · rintro (⟨htab, hn'⟩ | h)
      · exact Or.inl ⟨htab, le_of_not_ge fun hle => hn' (htab.imp (⟨·, hle⟩) (⟨·, hle⟩))⟩
      · exact Or.inr h
    · rintro (⟨htab, hle⟩ | h)
      · rcases hle.eq_or_lt with he | hlt
        · refine Or.inr ⟨?_, he.symm⟩
          rcases htab with rfl | rfl
          exacts [left_mem_Icc.2 d.a_lt_b.le, right_mem_Icc.2 d.a_lt_b.le]
        · exact Or.inl ⟨htab, fun h => h.elim (fun h => hlt.not_ge h.2) fun h => hlt.not_ge h.2⟩
      · exact Or.inr h
  · constructor
    · rintro (⟨h, -⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨(hσout p h.2 hR).2 h.1, h.2⟩
      · exact absurd ⟨t, hwab ht, _, (hw1 hhalf).1, rfl⟩ hR
    · intro h
      refine Or.inl ⟨⟨(hσout p h.2 hR).1 h.1, h.2⟩, ?_⟩
      rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      exacts [hR ⟨_, hta, w, (hw1 hw).1, rfl⟩, hR ⟨_, htb, w, (hw1 hw).1, rfl⟩]

/-- **The pushed trace** is a trace with fewer points on the edges. -/
theorem isTrace_push (hT : IsManifoldComplex T) (hv : IsEdgeCycle T A B n v)
    (hedge : ∀ g, g ≠ A → g ≠ B → (∃ s ∈ T, ({A, B, g} : Finset V) ⊆ s) →
      {s ∈ T | ({A, B, g} : Finset V) ⊆ s}.ncard = 2)
    (hτ : IsTrace T τ) (d : Finger)
    (hside : ∀ i < n, i ≠ 0 → ∀ t ∈ Ioo (d.a - d.ε) (d.b + d.ε), ∀ w ∈ Icc 0 d.w,
      collarPoint A B (v i) t w ∈ τ ↔ t = d.a ∨ t = d.b)
    (hfinger : ∀ t ∈ Ioo (d.a - d.ε) (d.b + d.ε), ∀ w ∈ Icc 0 (d.φ t + d.δ),
      collarPoint A B (v 0) t w ∈ τ ↔ d.Hairpin t w)
    (hF0 : ∃ P : Set (Set (V → ℝ)), P.Finite ∧
      (∀ X ∈ P, IsArcPiece {A, B, v 0} X ∨ IsCirclePiece {A, B, v 0} X) ∧
      P.PairwiseDisjoint id ∧
      ⋃₀ P = (τ ∩ cell {A, B, v 0}) \ {p | ∃ t ∈ Ioo (d.a - d.ε) (d.b + d.ε),
        ∃ w ∈ Icc 0 (d.φ t + d.δ), d.Hairpin t w ∧ p = collarPoint A B (v 0) t w})
    (hS : IsCompact S)
    (hout : ∀ p ∈ skeleton T 3, p ∉ edgeChart A B n v '' d.support → (p ∈ S ↔ p ∈ τ))
    (hwin : ∀ i < n, ∀ t ∈ Ioo (d.a - d.ε) (d.b + d.ε), ∀ m ∈ Ioo (-1 : ℝ) 1,
      (edgePlane n i m 0).1 ∈ Ioc (-d.w) (d.φ t + d.δ) →
      (sectorPoint A B v i t m 0 ∈ S ↔ d.Band t (edgePlane n i m 0).1)) :
    IsTrace T (S ∩ skeleton T 3) ∧
      ((S ∩ skeleton T 3) ∩ skeleton T 2).ncard < (τ ∩ skeleton T 2).ncard := by
  have hn : 0 < n := by have := hv.three_le; omega
  have hd := d.w_pos
  have hw2 := d.two_w_le
  have hη := d.η_le
  have ht01 : ∀ {t}, t ∈ Ioo (d.a - d.ε) (d.b + d.ε) → t ∈ Ioo (0 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.1, d.ε_le], by linarith [ht.2, d.b_add_ε]⟩
  have hwab : ∀ {t}, t ∈ Icc d.a d.b → t ∈ Ioo (d.a - d.ε) (d.b + d.ε) := fun ht =>
    ⟨by linarith [ht.1, d.ε_pos], by linarith [ht.2, d.ε_pos]⟩
  -- membership of collars after the push
  have hwin0 : ∀ {t}, t ∈ Ioo (d.a - d.ε) (d.b + d.ε) → ∀ {w}, w ∈ Icc 0 (d.φ t + d.δ) →
      collarPoint A B (v 0) t w ∉ S := fun {t} ht {w} hw h => by
    have hk := hv.edgePlane_collar hn hw.1
    rw [if_pos rfl] at hk
    have := (hwin 0 hn t ht w ⟨by linarith [hw.1], by linarith [hw.2, d.φ_add_lt t]⟩
      (by rw [hk]; exact ⟨by linarith [hw.1], hw.2⟩)).1 (by rwa [sectorPoint_zero, if_pos hw.1])
    rw [hk] at this
    rcases this with ⟨-, h'⟩ | ⟨-, h'⟩ <;> linarith [hw.1]
  have hwin1 : ∀ {j}, j < n → j ≠ 0 → ∀ {t}, t ∈ Ioo (d.a - d.ε) (d.b + d.ε) → ∀ {w},
      w ∈ Ico 0 d.w → (collarPoint A B (v j) t w ∈ S ↔
        ((t = d.a ∨ t = d.b) ∧ d.w / 2 ≤ w) ∨ (t ∈ Icc d.a d.b ∧ w = d.w / 2)) := by
    intro j hj hj0 t ht w hw
    have hk := hv.edgePlane_collar hj hw.1
    rw [if_neg hj0] at hk
    have h := hwin j hj t ht w ⟨by linarith [hw.1], by linarith [hw.2]⟩
      (by rw [hk]; exact ⟨by linarith [hw.2], by linarith [hw.1, d.φ_pos t, d.δ_pos]⟩)
    rw [sectorPoint_zero, if_pos hw.1, hk] at h
    rw [h, Finger.Band, neg_le_neg_iff, neg_inj]
  -- a point of the window has both ends of the edge and is inside
  have hWpos : ∀ {p}, p ∈ edgeChart A B n v '' d.support → 0 < p A ∧ 0 < p B := by
    rintro p ⟨q, hq, rfl⟩
    exact hv.pos_edgeChart (d.support_subset hq)
  have hmemτ : ∀ {p}, p ∈ S ∩ skeleton T 3 → p ∉ edgeChart A B n v '' d.support → p ∈ τ :=
    fun hp hpW => (hout _ hp.2 hpW).1 hp.1
  -- the points on the edges
  have hedges : (S ∩ skeleton T 3) ∩ skeleton T 2 ⊆
      (τ ∩ skeleton T 2) \ {collarPoint A B (v 0) d.a 0} := by
    rintro p ⟨hp, hp2⟩
    refine ⟨⟨hmemτ hp fun hpW => ?_, hp2⟩, fun he => ?_⟩
    · obtain ⟨j, hj, t, ht, w, hw, rfl, -, -⟩ := hv.exists_collar_of_mem_window d hp.2 hpW
      obtain ⟨G, hG, -, hpG⟩ := hp2
      rcases hw.1.eq_or_lt with rfl | hw0
      · refine hwin0 ht (w := 0) ⟨le_rfl, by linarith [d.φ_pos t, d.δ_pos]⟩ ?_
        rw [collarPoint_zero] at hp ⊢
        exact hp.1
      · obtain ⟨hA, hB⟩ := collarPoint_pos hv.ne (hv.ne_left j hj) (hv.ne_right j hj) (ht01 ht) hw
        have hsub : ({A, B, v j} : Finset V) ⊆ G := fun u hu => by_contra fun huG => by
          have h0 := hpG.1 u huG
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact hA.ne' h0
          · exact hB.ne' h0
          · rw [(collarPoint_apply hv.ne (hv.ne_left j hj) (hv.ne_right j hj) t w).2.2] at h0
            linarith
        have := Finset.card_le_card hsub
        rw [Finset.card_eq_three.2 ⟨A, B, v j, hv.ne, (hv.ne_left j hj).symm,
          (hv.ne_right j hj).symm, rfl⟩] at this
        omega
    · rw [mem_singleton_iff.1 he] at hp
      exact hwin0 (hwab (left_mem_Icc.2 d.a_lt_b.le))
        ⟨le_rfl, by linarith [d.φ_pos d.a, d.δ_pos]⟩ hp.1
  -- pieces in the triangles
  have hpieces : ∀ F : Finset V, F.card = 3 → (∃ s ∈ T, F ⊆ s) →
      ∃ P : Set (Set (V → ℝ)), P.Finite ∧ (∀ X ∈ P, IsArcPiece F X ∨ IsCirclePiece F X) ∧
        P.PairwiseDisjoint id ∧ ⋃₀ P = (S ∩ skeleton T 3) ∩ cell F := by
    intro F hF hFT
    have hskel : ∀ {p}, p ∈ cell F → p ∈ skeleton T 3 := fun hp => ⟨F, hF.le, hFT, hp⟩
    -- outside the window nothing changes
    have hsame : ∀ {p}, p ∈ cell F → p ∉ edgeChart A B n v '' d.support →
        (p ∈ (S ∩ skeleton T 3) ∩ cell F ↔ p ∈ τ ∩ cell F) := fun {p} hp hpW =>
      ⟨fun h => ⟨(hout p h.1.2 hpW).1 h.1.1, hp⟩,
        fun h => ⟨⟨(hout p (hskel hp) hpW).2 h.1, hskel hp⟩, hp⟩⟩
    by_cases hAB : A ∈ F ∧ B ∈ F
    swap
    · obtain ⟨P, h1, h2, h3, h4⟩ := hτ.exists_pieces F hF hFT
      refine ⟨P, h1, h2, h3, h4.trans (ext fun p => ?_)⟩
      have hnot : p ∈ cell F → p ∉ edgeChart A B n v '' d.support := fun hp hpW => hAB
        ⟨by_contra fun h => (hWpos hpW).1.ne' (hp.1 A h),
          by_contra fun h => (hWpos hpW).2.ne' (hp.1 B h)⟩
      exact ⟨fun h => (hsame h.2 (hnot h.2)).2 h, fun h => (hsame h.2 (hnot h.2)).1 h⟩
    obtain ⟨j, hj, rfl⟩ : ∃ j < n, F = {A, B, v j} := by
      obtain ⟨s, hs, hFs⟩ := hFT
      obtain ⟨i, hi, rfl⟩ := hv.exists_tetra_eq hT hedge hs (hFs hAB.1) (hFs hAB.2)
      obtain ⟨g, hg, hgAB⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({A, B} : Finset V).card < F.card by rw [Finset.card_pair hv.ne, hF]; norm_num)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hgAB
      have hFeq : F = {A, B, g} := (Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, hAB.1, hAB.2, hg])
        (by rw [hF, Finset.card_eq_three.2
          ⟨A, B, g, hv.ne, Ne.symm hgAB.1, Ne.symm hgAB.2, rfl⟩])).symm
      have hgs := hFs hg
      simp only [Finset.mem_insert, Finset.mem_singleton, hgAB.1, hgAB.2, false_or] at hgs
      rcases hgs with rfl | rfl
      · exact ⟨i, hi, hFeq⟩
      · exact ⟨_, hv.next_lt hi, hv.apply_succ i ▸ hFeq⟩
    have hgA := hv.ne_left j hj
    have hgB := hv.ne_right j hj
    -- the window in this triangle
    have hW : ∀ {p}, p ∈ cell ({A, B, v j} : Finset V) → p ∈ edgeChart A B n v '' d.support →
        ∃ t ∈ Ioo (d.a - d.ε) (d.b + d.ε), ∃ w, p = collarPoint A B (v j) t w ∧
          (j = 0 → w ∈ Icc 0 (d.φ t + d.δ)) ∧ (j ≠ 0 → w ∈ Ico 0 d.w) := by
      intro p hp hpW
      obtain ⟨i, hi, t, ht, w, hw, rfl, h0, h1⟩ :=
        hv.exists_collar_of_mem_window d (hskel hp) hpW
      obtain ⟨hij, he⟩ := hv.collarPoint_eq_of_mem_cell hi hj hw hp
      refine ⟨t, ht, w, he, fun hj0 => ⟨hw.1, ?_⟩, fun hj0 => ⟨hw.1, ?_⟩⟩
      · rcases hij with rfl | rfl
        exacts [h0 hj0, by linarith [d.φ_pos t, d.δ_pos]]
      · rcases hij with rfl | rfl
        exacts [h1 hj0, hd]
    by_cases hj0 : j = 0
    · subst hj0
      obtain ⟨P, h1, h2, h3, h4⟩ := hF0
      refine ⟨P, h1, h2, h3, h4.trans (ext fun p => ?_)⟩
      -- near the finger both are empty
      by_cases hR : ∃ t ∈ Ioo (d.a - d.ε) (d.b + d.ε), ∃ w ∈ Icc 0 (d.φ t + d.δ),
          p = collarPoint A B (v 0) t w
      · obtain ⟨t, ht, w, hw, rfl⟩ := hR
        exact iff_of_false (fun h => h.2 ⟨t, ht, w, hw, (hfinger t ht w hw).1 h.1.1, rfl⟩)
          fun h => hwin0 ht hw h.1.1
      · have hnot : p ∈ cell ({A, B, v 0} : Finset V) → p ∉ edgeChart A B n v '' d.support :=
          fun hp hpW => hR <| by
            obtain ⟨t, ht, w, he, h0, -⟩ := hW hp hpW
            exact ⟨t, ht, w, h0 rfl, he⟩
        exact ⟨fun h => (hsame h.1.2 (hnot h.1.2)).2 h.1, fun h =>
          ⟨(hsame h.2 (hnot h.2)).1 h, fun ⟨t, ht, w, hw, _, he⟩ => hR ⟨t, ht, w, hw, he⟩⟩⟩
    -- the band
    obtain ⟨P, h1, h2, h3, h4⟩ := hτ.exists_pieces _ hF hFT
    refine exists_pieces_band_triangle hv hj d h1 h2 h3 h4 (hside j hj hj0)
      (fun t ht w hw => ?_) fun p hp hR => ?_
    · refine ⟨fun h => (hwin1 hj hj0 ht hw).1 h.1, fun h => ⟨(hwin1 hj hj0 ht hw).2 h,
        hskel (collarPoint_mem_cell hv.ne hgA hgB (Ioo_subset_Icc_self (ht01 ht))
          ⟨hw.1, by linarith [hw.2]⟩)⟩⟩
    · have hnot : p ∉ edgeChart A B n v '' d.support := fun hpW => hR <| by
        obtain ⟨t, ht, w, he, -, h⟩ := hW hp hpW
        exact ⟨t, ht, w, h hj0, he⟩
      exact ⟨fun h => ((hsame hp hnot).1 ⟨h, hp⟩).1, fun h => ((hsame hp hnot).2 ⟨h, hp⟩).1⟩
  -- finitely many simplices carry the new trace
  have hcompact : IsCompact (S ∩ skeleton T 3) := by
    set ℱ := {s ∈ T | (cell s ∩ τ).Nonempty} ∪ {s ∈ T | A ∈ s}
    have hℱ : ℱ.Finite :=
      (finite_cells_of_isCompact hT hτ.isCompact fun p hp => (hτ.subset_interior hp).1).union
        (hT.finite_star A)
    have heq : S ∩ skeleton T 3 = S ∩ ⋃ G ∈ {G : Finset V | G.card ≤ 3 ∧ ∃ s ∈ ℱ, G ⊆ s}, cell G := by
      refine Subset.antisymm (fun p hp => ⟨hp.1, ?_⟩) fun p ⟨hp, hpG⟩ => ⟨hp, ?_⟩
      · obtain ⟨G, hG, ⟨s, hs, hGs⟩, hpG⟩ := hp.2
        refine mem_biUnion (x := G) ⟨hG, s, ?_, hGs⟩ hpG
        by_cases hpW : p ∈ edgeChart A B n v '' d.support
        · exact Or.inr ⟨hs, by_contra fun h => (hWpos hpW).1.ne' ((cell_mono hGs hpG).1 A h)⟩
        · exact Or.inl ⟨hs, p, cell_mono hGs hpG, hmemτ hp hpW⟩
      · obtain ⟨G, ⟨hG, s, hs, hGs⟩, hp⟩ := mem_iUnion₂.1 hpG
        exact ⟨G, hG, ⟨s, hs.elim (·.1) (·.1), hGs⟩, hp⟩
    rw [heq]
    refine hS.inter_right (Set.Finite.isClosed_biUnion ?_ fun G _ => isClosed_cell G)
    refine (hℱ.biUnion fun s _ => s.powerset.finite_toSet).subset ?_
    rintro G ⟨-, s, hs, hGs⟩
    exact mem_biUnion hs (Finset.mem_coe.2 (Finset.mem_powerset.2 hGs))
  refine ⟨⟨hcompact, inter_subset_right, fun p hp => ?_, fun p hp u hu => ?_,
    hτ.finite_edge_points.subset (hedges.trans sdiff_subset), hpieces⟩, ?_⟩
  · by_cases hpW : p ∈ edgeChart A B n v '' d.support
    · obtain ⟨q, hq, rfl⟩ := hpW
      exact hv.edgeChart_mem_interiorPart hedge (d.support_subset hq)
    · exact hτ.subset_interior (hmemτ hp hpW)
  · by_cases hpW : p ∈ edgeChart A B n v '' d.support
    · obtain ⟨G, -, -, hpG⟩ := hp.2
      have hsingle := (mem_cell_singleton_of_eq_one hpG hu).2
      have hA : A = u := by_contra fun h =>
        (hWpos hpW).1.ne' (hsingle.1 A (by simpa using h))
      have hB : B = u := by_contra fun h =>
        (hWpos hpW).2.ne' (hsingle.1 B (by simpa using h))
      exact hv.ne (hA.trans hB.symm)
    · exact hτ.avoids_vertices p (hmemτ hp hpW) u hu
  · refine (Set.ncard_le_ncard hedges (hτ.finite_edge_points.sdiff)).trans_lt ?_
    refine Set.ncard_sdiff_singleton_lt_of_mem ?_ hτ.finite_edge_points
    have hta := hwab (left_mem_Icc.2 d.a_lt_b.le)
    refine ⟨(hfinger d.a hta 0 ⟨le_rfl, by linarith [d.φ_pos d.a, d.δ_pos]⟩).2
      (Or.inl ⟨Or.inl rfl, (d.φ_pos d.a).le⟩), {A, B}, Finset.card_le_two,
      ⟨_, hv.mem 0 hn, by simp [Finset.insert_subset_iff]⟩, ?_⟩
    rw [collarPoint_zero]
    exact mem_cell_of_subset
      (edgePoint_mem_rim hv.ne (hv.ne_left 0 hn) (hv.ne_right 0 hn)
        (Ioo_subset_Icc_self (ht01 hta))).1
      (by simp [Finset.insert_subset_iff]) fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        simp [edgePoint, hu.1, hu.2]

end EquivariantSphere

end
