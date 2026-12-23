/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.ExtendedLink
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.PortSlots
import Canon.Lemmas.Bordism.PlanarCollar

/-!
# The closed curves of a straight lifted graph

Every arc of a straight lifted graph, followed by the line across the coupon in which it ends, is
a piece of a curve, run at constant speed across the coupon.  The pieces close up to one curve for
every cycle of the permutation of the graph, and with the surgery link these curves form a link,
which crosses a thin slab about the coupons only along the lines of the places.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.placeLine`: the line of a place.
* `FieldTheoryResults.SurgeryHQFT.GraphLift.piece`: an arc followed by its line across a coupon.

## Main results

* `FieldTheoryResults.SurgeryHQFT.GraphLift.exists_graphCurves`: the link of all these curves.
-/

open Set Filter Function CategoryTheory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The line across the first page over the middle of the unit square of the place `j`. -/
def placeLine (g j : ℕ) (y : ℝ) : E3 :=
  !₂[(g : ℝ) + 1 / 2 - j, y, 0]

/-- A place line is determined by its place, and a point on it by its height. -/
theorem placeLine_inj {g j j' : ℕ} {y y' : ℝ} (h : placeLine g j y = placeLine g j' y') :
    j = j' ∧ y = y' := by
  have h0 := congrArg (fun p : E3 => p 0) h
  have h1 := congrArg (fun p : E3 => p 1) h
  simp [placeLine] at h0 h1
  exact ⟨h0, h1⟩

/-- The derivative of a place line run through a height. -/
theorem hasDerivAt_placeLine (g j : ℕ) {f : ℝ → ℝ} {f' v : ℝ} (hf : HasDerivAt f f' v) :
    HasDerivAt (fun s => placeLine g j (f s)) (f' • (!₂[0, 1, 0] : E3)) v := by
  have e : (fun s => placeLine g j (f s)) =
      fun s => placeLine g j 0 + f s • (!₂[0, 1, 0] : E3) := by
    funext s
    ext i
    fin_cases i <;> simp [placeLine]
  rw [e]
  exact (hf.smul_const _).const_add _

/-- A place line run through a smooth height is smooth. -/
theorem contDiffAt_placeLine (g j : ℕ) {f : ℝ → ℝ} {v : ℝ} (hf : ContDiffAt ℝ ∞ f v) :
    ContDiffAt ℝ ∞ (fun s => placeLine g j (f s)) v := by
  have e : (fun s => placeLine g j (f s)) =
      fun s => placeLine g j 0 + f s • (!₂[0, 1, 0] : E3) := by
    funext s
    ext i
    fin_cases i <;> simp [placeLine]
  rw [e]
  exact contDiffAt_const.add (hf.smul contDiffAt_const)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

namespace GraphLift

variable (Q : GraphLift P) (b : ℝ) (e : P.graph.Arc ≃ Fin P.ports)

/-- The arc that starts at the place `j`, run in the first three quarters of the unit of time,
then the line across the coupon in which it ends. -/
def piece (j : Fin P.ports) (v : ℝ) : E3 :=
  if v ≤ 3 / 4 then Q.arc (e.symm j) (1 / 2, 1 - 4 * v / 3, 0)
  else placeLine P.ports (e.permCongr P.graph.perm j) (b * (8 * v - 7))

variable {Q b e} {d η : ℝ}

/-- The middle line of an arc lies in the box. -/
theorem middle_mem_box {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box :=
  ⟨⟨by norm_num, by norm_num⟩, ht, by norm_num, by norm_num⟩

/-- The middle line of a lifted arc is smooth and immersed. -/
theorem arc_middle_facts (Q : GraphLift P) (a : P.graph.Arc) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) (3 / 4)) :
    ContDiffAt ℝ ∞ (fun s => Q.arc a (1 / 2, 1 - 4 * s / 3, 0)) v ∧
      deriv (fun s => Q.arc a (1 / 2, 1 - 4 * s / 3, 0)) v ≠ 0 := by
  obtain ⟨U, hU, hbox, hs, -, ho⟩ := Q.isSpaceBox_arc a
  have hp : ((1 / 2 : ℝ), 1 - 4 * v / 3, (0 : ℝ)) ∈ U :=
    hbox (middle_mem_box ⟨by linarith [hv.2], by linarith [hv.1]⟩)
  have hc : HasDerivAt (fun s : ℝ => ((1 / 2 : ℝ), 1 - 4 * s / 3, (0 : ℝ)))
      ((0 : ℝ), -(4 / 3 : ℝ), (0 : ℝ)) v :=
    (hasDerivAt_const v (1 / 2 : ℝ)).prodMk
      ((((hasDerivAt_id' v).const_mul (4 : ℝ)).div_const 3).const_sub 1 |>.congr_deriv (by ring)
        |>.prodMk (hasDerivAt_const v 0))
  have hd := hs.contDiffAt (hU.mem_nhds hp)
  refine ⟨hd.comp v (contDiffAt_const.prodMk ((contDiffAt_const.sub
    ((contDiffAt_const.mul contDiffAt_id).div_const 3)).prodMk contDiffAt_const)), ?_⟩
  have hb := Manifold.Orientation.PreservesAt.bijective_mfderiv (ho _ hp)
  rw [mfderiv_eq_fderiv] at hb
  have h := (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v hc
  rw [Function.comp_def] at h
  rw [h.deriv]
  intro h0
  have h' := hb.injective (h0.trans (map_zero (fderiv ℝ (Q.arc a) _)).symm)
  have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h'
  exact absurd (show -(4 / 3 : ℝ) = 0 from h2) (by norm_num)

variable (he : ∀ a, (e a : ℕ) = P.portStart a.1 + a.2) (hQ : Q.IsStraight d b η)

include he hQ

/-- Near its end an arc runs along the line of the place where it ends. -/
theorem arc_near_zero (a : P.graph.Arc) {t : ℝ} (ht : |t| < η) :
    Q.arc a (1 / 2, t, 0) = placeLine P.ports (e (P.graph.perm a)) (-(b * (1 + 6 * t))) := by
  rw [(hQ.2.2.2.2.1 a t ht).1, straightCoupon_portPlace _ _ (P.graph.perm a).2.isLt, placeLine, he,
    show b * (1 - 2 * (1 + 3 * t)) = -(b * (1 + 6 * t)) by ring]

/-- Near its start an arc runs along the line of the place where it starts. -/
theorem arc_near_one (a : P.graph.Arc) {t : ℝ} (ht : |t| < η) :
    Q.arc a (1 / 2, 1 + t, 0) = placeLine P.ports (e a) (b * (1 - 6 * t)) := by
  rw [(hQ.2.2.2.2.1 a t ht).2, straightCoupon_portPlace _ _ a.2.isLt, placeLine, he,
    show b * (1 - 2 * (3 * t)) = b * (1 - 6 * t) by ring]

/-- A lifted coupon contains the lines of its places. -/
theorem coupon_line (a : P.graph.Arc) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Q.coupon a.1 (portPlace (P.graph.size a.1) a.2 (1 / 2), s, 0) =
      placeLine P.ports (e a) (b * (1 - 2 * s)) := by
  rw [(hQ.2.2.2.1 a.1).self_of_nhdsSet _ ⟨P.graph.portPlace_mem a, hs, by norm_num, by norm_num⟩,
    straightCoupon_portPlace _ _ a.2.isLt, placeLine, he]

/-- About the junction in the middle of a piece both halves are one line. -/
theorem piece_eventuallyEq_line {j : Fin P.ports} {v₀ : ℝ} (hv : 3 / 4 ≤ v₀) :
    Q.piece b e j =ᶠ[𝓝 v₀]
      fun v => placeLine P.ports (e.permCongr P.graph.perm j) (b * (8 * v - 7)) := by
  have hη := hQ.2.2.1
  filter_upwards [Ioi_mem_nhds (show 3 / 4 - 3 * η / 4 < v₀ by linarith)] with v hlo
  unfold piece
  split_ifs with h
  · rw [arc_near_zero he hQ _ (abs_lt.2 ⟨by linarith, by linarith [mem_Ioi.1 hlo]⟩),
      Equiv.permCongr_apply]
    congr 1
    ring
  · rfl

/-- Each piece is continued by the piece of the next place. -/
theorem piece_join (j : Fin P.ports) :
    ∀ᶠ v in 𝓝 (0 : ℝ), Q.piece b e j (1 + v) = Q.piece b e (e.permCongr P.graph.perm j) v := by
  have hη := hQ.2.2.1
  filter_upwards [Ioo_mem_nhds (show -min (1 / 4) (3 * η / 4) < (0 : ℝ) by
    simp [hη]) (show (0 : ℝ) < min (1 / 4) (3 * η / 4) by simp [hη])] with v ⟨hlo, hhi⟩
  have h1 := min_le_left (1 / 4 : ℝ) (3 * η / 4)
  have h2 := min_le_right (1 / 4 : ℝ) (3 * η / 4)
  rw [piece, piece, if_neg (by linarith), if_pos (by linarith),
    show 1 - 4 * v / 3 = 1 + -(4 * v / 3) by ring,
    arc_near_one he hQ _ (abs_lt.2 ⟨by linarith, by linarith⟩), Equiv.apply_symm_apply]
  congr 1
  ring

/-- Pieces are smooth and immersed. -/
theorem piece_facts (j : Fin P.ports) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (Q.piece b e j) v ∧ deriv (Q.piece b e j) v ≠ 0 := by
  rcases lt_or_ge v (3 / 4) with h | h
  · have he' : Q.piece b e j =ᶠ[𝓝 v] fun s => Q.arc (e.symm j) (1 / 2, 1 - 4 * s / 3, 0) := by
      filter_upwards [Iio_mem_nhds h] with s hs
      exact if_pos hs.le
    obtain ⟨h1, h2⟩ := arc_middle_facts Q (e.symm j) ⟨hv.1, h.le⟩
    exact ⟨h1.congr_of_eventuallyEq he', by rwa [he'.deriv_eq]⟩
  · have he' := piece_eventuallyEq_line he hQ (j := j) h
    have hd : HasDerivAt (fun s : ℝ => b * (8 * s - 7)) (b * 8) v := by
      simpa using (((hasDerivAt_id' v).const_mul 8).sub_const 7).const_mul b
    refine ⟨(contDiffAt_placeLine _ _ (contDiffAt_const.mul
      ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const))).congr_of_eventuallyEq he', ?_⟩
    rw [he'.deriv_eq, (hasDerivAt_placeLine _ _ hd).deriv]
    refine smul_ne_zero (mul_ne_zero hQ.1.ne' (by norm_num)) fun h0 => ?_
    simpa using congrArg (fun p : E3 => p 1) h0

/-- The points of the pieces in the surgered sphere are those of the graph, so pieces are
disjoint. -/
theorem piece_inj (j j' : Fin P.ports) (v : ℝ) (hv : v ∈ Ico (0 : ℝ) 1) (v' : ℝ)
    (hv' : v' ∈ Ico (0 : ℝ) 1) (h : Q.piece b e j v = Q.piece b e j' v') :
    j = j' ∧ v = v' := by
  -- an arc meets no inner point of a line across a coupon
  have mixed : ∀ (a a' : P.graph.Arc) (t s : ℝ), t ∈ Icc (0 : ℝ) 1 → s ∈ Ioo (0 : ℝ) 1 →
      Q.arc a (1 / 2, t, 0) ≠ placeLine P.ports (e a') (b * (1 - 2 * s)) := by
    rintro a ⟨c', i'⟩ t s ht hs h
    rw [← coupon_line he hQ ⟨c', i'⟩ ⟨hs.1.le, hs.2.le⟩] at h
    have hq : (portPlace (P.graph.size c') i' (1 / 2), s, (0 : ℝ)) ∈ box :=
      ⟨P.graph.portPlace_mem ⟨c', i'⟩, ⟨hs.1.le, hs.2.le⟩, by norm_num, by norm_num⟩
    have hW : P.graph.arc a (1 / 2, t, 0) =
        P.graph.coupon c' (portPlace (P.graph.size c') i' (1 / 2), s, 0) := by
      rw [((Q.arc_eq a).self_of_nhdsSet _ (middle_mem_box ht)).2,
        ((Q.coupon_eq c').self_of_nhdsSet _ hq).2, h]
    rcases P.graph.arc_coupon a c' _ (middle_mem_box ht) _ hq hW with ⟨rfl : t = 1, hc⟩ |
      ⟨rfl : t = 0, hc⟩
    · obtain ⟨δ, hδ, H⟩ := P.graph.arc_start a
      have h1 := H (1 / 2) (by norm_num) 0 (by norm_num) 0 (by simpa using hδ)
      rw [add_zero, mul_zero, hW] at h1
      obtain ⟨U, -, hU, -, hi, -⟩ := P.graph.isBoxEmbedding_coupon a.1
      subst hc
      have := hi (hU hq) (hU ⟨P.graph.portPlace_mem a, by norm_num, by norm_num⟩) h1
      simp only [Prod.mk.injEq] at this
      linarith [this.2.1, hs.1]
    · obtain ⟨δ, hδ, H⟩ := P.graph.arc_end a
      have h1 := H (1 / 2) (by norm_num) 0 (by norm_num) 0 (by simpa using hδ)
      rw [mul_zero, add_zero, hW] at h1
      obtain ⟨U, -, hU, -, hi, -⟩ := P.graph.isBoxEmbedding_coupon (P.graph.perm a).1
      subst hc
      have := hi (hU hq)
        (hU ⟨P.graph.portPlace_mem (P.graph.perm a), by norm_num, by norm_num⟩) h1
      simp only [Prod.mk.injEq] at this
      linarith [this.2.1, hs.2]
  have hline : ∀ i v, v ∈ Ico (0 : ℝ) 1 → 3 / 4 < v →
      placeLine P.ports (e.permCongr P.graph.perm i) (b * (8 * v - 7)) =
        placeLine P.ports (e (P.graph.perm (e.symm i))) (b * (1 - 2 * (4 - 4 * v))) ∧
      4 - 4 * v ∈ Ioo (0 : ℝ) 1 := fun i v hv h => by
    rw [Equiv.permCongr_apply, show 1 - 2 * (4 - 4 * v) = 8 * v - 7 by ring]
    exact ⟨rfl, by linarith [hv.2], by linarith⟩
  unfold piece at h
  split_ifs at h with h1 h2 h2
  · have ht : 1 - 4 * v / 3 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hv.1]⟩
    have ht' : 1 - 4 * v' / 3 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hv'.1]⟩
    have hW : P.graph.arc (e.symm j) (1 / 2, 1 - 4 * v / 3, 0) =
        P.graph.arc (e.symm j') (1 / 2, 1 - 4 * v' / 3, 0) := by
      rw [((Q.arc_eq _).self_of_nhdsSet _ (middle_mem_box ht)).2,
        ((Q.arc_eq _).self_of_nhdsSet _ (middle_mem_box ht')).2, h]
    by_cases hj : e.symm j = e.symm j'
    · obtain rfl : j = j' := e.symm.injective hj
      obtain ⟨U, -, hU, -, hi, -⟩ := P.graph.isBoxEmbedding_arc (e.symm j)
      have := hi (hU (middle_mem_box ht)) (hU (middle_mem_box ht')) hW
      simp only [Prod.mk.injEq] at this
      exact ⟨rfl, by linarith [this.2.1]⟩
    · exact ((P.graph.arc_disjoint _ _ hj).ne_of_mem (mem_image_of_mem _ (middle_mem_box ht))
        (mem_image_of_mem _ (middle_mem_box ht')) hW).elim
  · obtain ⟨e', hs⟩ := hline j' v' hv' (lt_of_not_ge h2)
    exact (mixed _ _ _ _ ⟨by linarith, by linarith [hv.1]⟩ hs (h.trans e')).elim
  · obtain ⟨e', hs⟩ := hline j v hv (lt_of_not_ge h1)
    exact (mixed _ _ _ _ ⟨by linarith, by linarith [hv'.1]⟩ hs (h.symm.trans e')).elim
  · obtain ⟨hj, hy⟩ := placeLine_inj h
    exact ⟨(e.permCongr P.graph.perm).injective (Fin.ext hj),
      by linarith [mul_left_cancel₀ hQ.1.ne' hy]⟩

/-- The link misses the pieces. -/
theorem link_ne_piece (i : Fin Q.components) (t : ℝ) (j : Fin P.ports) (v : ℝ)
    (hv : v ∈ Ico (0 : ℝ) 1) : Q.link i t ≠ Q.piece b e j v := by
  unfold piece
  split_ifs with h
  · exact ((Q.arc_eq _).self_of_nhdsSet _
      (middle_mem_box ⟨by linarith, by linarith [hv.1]⟩)).1 i t
  · rw [Equiv.permCongr_apply, show b * (8 * v - 7) = b * (1 - 2 * (4 - 4 * v)) by ring,
      ← coupon_line he hQ _ ⟨by linarith [hv.2], by linarith⟩]
    exact ((Q.coupon_eq _).self_of_nhdsSet _ ⟨P.graph.portPlace_mem _,
      ⟨by linarith [hv.2], by linarith⟩, by norm_num, by norm_num⟩).1 i t

/-- In the slab a piece runs up the line of a place. -/
theorem piece_mem_pageSlab (j : Fin P.ports) {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1)
    (h : Q.piece b e j v ∈ pageSlab P.ports d) :
    ∃ (i : Fin P.ports) (y₀ : ℝ),
      Q.piece b e j =ᶠ[𝓝 v] fun s => placeLine P.ports i (8 * b * s + y₀) := by
  have hη := hQ.2.2.1
  have hlate : 3 / 4 ≤ v → ∃ (i : Fin P.ports) (y₀ : ℝ),
      Q.piece b e j =ᶠ[𝓝 v] fun s => placeLine P.ports i (8 * b * s + y₀) := fun hge => by
    refine ⟨e.permCongr P.graph.perm j, -7 * b,
      (piece_eventuallyEq_line he hQ hge).trans (.of_eq ?_)⟩
    funext s
    congr 1
    ring
  rcases lt_or_ge v (3 / 4) with hlt | hge
  · have he' : ∀ s < 3 / 4, Q.piece b e j s = Q.arc (e.symm j) (1 / 2, 1 - 4 * s / 3, 0) :=
      fun s hs => if_pos hs.le
    rw [he' v hlt] at h
    rcases hQ.2.2.2.2.2.2 _ _ ⟨by linarith, by linarith [hv.1]⟩ h with ht | ht
    · refine ⟨e (P.graph.perm (e.symm j)), -7 * b, ?_⟩
      filter_upwards [Ioo_mem_nhds (show 3 / 4 - 3 * η / 4 < v by linarith) hlt] with s ⟨hlo, hs⟩
      rw [he' s hs, arc_near_zero he hQ _ (abs_lt.2 ⟨by linarith, by linarith⟩)]
      congr 1
      ring
    · refine ⟨j, b, ?_⟩
      filter_upwards [Ioo_mem_nhds (show -(3 * η / 4) < v by linarith [hv.1])
        (show v < min (3 / 4) (3 * η / 4) from lt_min hlt (by linarith))] with s ⟨hlo, hs⟩
      rw [he' s (hs.trans_le (min_le_left _ _)),
        show 1 - 4 * s / 3 = 1 + -(4 * s / 3) by ring, arc_near_one he hQ _
          (abs_lt.2 ⟨by linarith [hs.trans_le (min_le_right _ _)], by linarith⟩),
        Equiv.apply_symm_apply]
      congr 1
      ring
  · exact hlate hge

/-- **The curves of the graph.**  With the surgery link the closed curves of the pieces form a
link; in the slab it runs up the lines of the places, and it crosses every one of them. -/
theorem exists_graphCurves :
    ∃ (K : ℕ) (f : Fin K → Fin P.ports)
      (L : Knot.Link (𝓡 3) E3 (Q.components + K)),
      (∀ a, ∃! c, (e.permCongr P.graph.perm).SameCycle (f c) a) ∧
      (∀ i t, L (Fin.castAdd K i) t = Q.link i t) ∧
      (∀ c t, L (Fin.natAdd Q.components c) t =
        pieceStrand (e.permCongr P.graph.perm) (Q.piece b e) (f c)
          (minimalPeriod (e.permCongr P.graph.perm) (f c) * t)) ∧
      (∀ i t, L i t ∈ pageSlab P.ports d → L i t 2 = 0 ∧
        (∃ j : Fin P.ports, L i t 0 = (P.ports : ℝ) + 1 / 2 - (j : ℕ)) ∧ 0 < deriv (L i) t 1) ∧
      ∀ j : Fin P.ports, ∃ i t, L i t = !₂[(P.ports : ℝ) + 1 / 2 - (j : ℕ), 0, 0] := by
  set π := e.permCongr P.graph.perm with hπ
  obtain ⟨K, f, L, hf, hl, hr⟩ := exists_extendedLink (π := π) (p := Q.piece b e) Q.link
    (piece_join he hQ) (fun j v hv => (piece_facts he hQ j hv).1)
    (fun j v hv => (piece_facts he hQ j hv).2) (piece_inj he hQ) (link_ne_piece he hQ)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨K, f, L, hf, hl, hr, fun i t => ?_, fun j => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun c => ?_) i
    · rw [hl]
      exact fun h => absurd h (hQ.2.2.2.2.2.1 i t)
    set m : ℝ := ((minimalPeriod π (f c) : ℕ) : ℝ) with hm
    have hm0 : 0 < m := Nat.cast_pos.2 (Braid.ClosedBraid.minimalPeriod_pos π (f c))
    set n := ⌊m * t / (2 * Real.pi)⌋
    intro h
    have hev : L (Fin.natAdd Q.components c) =ᶠ[𝓝 t]
        fun s => Q.piece b e ((π ^ n) (f c)) (m * s / (2 * Real.pi) - n) := by
      rw [show L (Fin.natAdd Q.components c) = fun s => pieceStrand π (Q.piece b e) (f c) (m * s)
        from funext (hr c)]
      exact ((continuous_const.mul continuous_id).tendsto t).eventually
        (pieceStrand_eventuallyEq (piece_join he hQ) (f c) (m * t))
    rw [hev.eq_of_nhds] at h
    obtain ⟨i', y₀, hy⟩ := piece_mem_pageSlab he hQ _
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h
    have hu : Continuous fun s : ℝ => m * s / (2 * Real.pi) - n :=
      ((continuous_const.mul continuous_id).div_const _).sub continuous_const
    have hev' : L (Fin.natAdd Q.components c) =ᶠ[𝓝 t]
        fun s => placeLine P.ports i' (8 * b * (m * s / (2 * Real.pi) - n) + y₀) :=
      hev.trans (hu.continuousAt.eventually hy)
    have hd : HasDerivAt (fun s : ℝ => 8 * b * (m * s / (2 * Real.pi) - n) + y₀)
        (8 * b * (m / (2 * Real.pi))) t := by
      simpa using
        (((((hasDerivAt_id' t).const_mul m).div_const (2 * Real.pi)).sub_const (n : ℝ)).const_mul
          (8 * b)).add_const y₀
    rw [hev'.eq_of_nhds, hev'.deriv_eq, (hasDerivAt_placeLine _ _ hd).deriv]
    have hb := hQ.1
    refine ⟨by simp [placeLine], ⟨i', by simp [placeLine]⟩, ?_⟩
    have : (0 : ℝ) < 8 * b * (m / (2 * Real.pi)) := by positivity
    simpa using this
  · obtain ⟨c, ⟨z, hz⟩, -⟩ := hf (π⁻¹ j)
    refine ⟨Fin.natAdd Q.components c,
      (2 * Real.pi) * ((z : ℝ) + 7 / 8) / (minimalPeriod π (f c) : ℕ), ?_⟩
    have hm0 : (0 : ℝ) < (minimalPeriod π (f c) : ℕ) :=
      Nat.cast_pos.2 (Braid.ClosedBraid.minimalPeriod_pos π (f c))
    have e1 : ((minimalPeriod π (f c) : ℕ) : ℝ) *
        ((2 * Real.pi) * ((z : ℝ) + 7 / 8) / (minimalPeriod π (f c) : ℕ)) / (2 * Real.pi) =
          7 / 8 + (z : ℝ) := by
      field_simp
      ring
    rw [hr, pieceStrand, e1, Int.floor_add_intCast, Int.fract_add_intCast,
      Int.floor_eq_zero_iff.2 (by norm_num), Int.fract_eq_self.2 (by norm_num), zero_add, hz,
      piece, if_neg (by norm_num), ← hπ, ← Equiv.Perm.mul_apply,
      mul_inv_cancel, Equiv.Perm.one_apply, placeLine,
      show b * (8 * (7 / 8 : ℝ) - 7) = 0 by ring]

end GraphLift

end FieldTheoryResults.SurgeryHQFT

end
