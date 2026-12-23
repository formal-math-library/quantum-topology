/-
The drawn graph of a layout on a closed braid, in the sphere.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Layout
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.FreePlaces
import Canon.Lemmas.FurtherTheory.GraphHQFT.Drawn.Box

/-!
# The ribbon graph of a layout in the sphere

Coupons on slots of a closed braid with arcs along the strands are a ribbon graph in the sphere.

## Main definitions

* `ShortProofs.SurgeryHQFT.layoutGraph`: the graph.

## Main results

* `ShortProofs.SurgeryHQFT.exists_of_mem_support`: its points.
* `ShortProofs.SurgeryHQFT.spaceSphere_free_notMem`: free points of the page are off it.
-/

open Set Function DefectTQFT Braid Braid.ClosedBraid FieldTheoryResults.CutExterior
open FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} (L : Layout w)

/-- Boxes of different coupons of a layout are apart. -/
theorem coupon_eq_imp {c c' : Fin L.coupons} {q q' : ℝ × ℝ × ℝ} (hq : q ∈ box) (hq' : q' ∈ box)
    (e : drawnCoupon n (L.first c) (L.size c) q = drawnCoupon n (L.first c') (L.size c') q') :
    c = c' := by
  by_contra hc
  exact drawnCoupon_ne (L.size_pos c) (L.size_pos c') (L.first_add_le c) (L.first_add_le c')
    (L.apart c c' hc) hq hq' e

/-- The start of a drawn arc continues its coupon. -/
theorem drawnArc_start (a : L.Arc) (s z : ℝ) {t : ℝ} (ht : |t| < 1 / 12) :
    drawnArc w (L.slot a) (L.turns a) (s, 1 + t, z) =
      drawnCoupon n (L.first a.1) (L.size a.1) (portPlace (L.size a.1) a.2 s, 3 * t, z) :=
  drawnArc_start_eq rfl _ s z ht

/-- The end of a drawn arc continues the coupon at which it ends. -/
theorem drawnArc_end (a : L.Arc) (s z : ℝ) {t : ℝ} (ht : |t| < 1 / 12) :
    drawnArc w (L.slot a) (L.turns a) (s, t, z) =
      drawnCoupon n (L.first (L.next a).1) (L.size (L.next a).1)
        (portPlace (L.size (L.next a).1) (L.next a).2 s, 1 + 3 * t, z) :=
  drawnArc_end_eq (congrArg Fin.val (L.slot_turns a)) s z ht

/-- An arc of a layout meets a coupon only at its ends. -/
theorem drawnArc_coupon {a : L.Arc} {c : Fin L.coupons} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hq : q ∈ box)
    (e : drawnArc w (L.slot a) (L.turns a) p = drawnCoupon n (L.first c) (L.size c) q) :
    (p.2.1 = 1 ∧ c = a.1) ∨ (p.2.1 = 0 ∧ c = (L.next a).1) := by
  obtain ⟨s, t, z⟩ := p
  have hport : ∀ b : L.Arc, portPlace (L.size b.1) b.2 s ∈ Icc (0 : ℝ) 1 := fun b => by
    have h' : ((b.2 : ℕ) : ℝ) + 1 ≤ L.size b.1 := by exact_mod_cast b.2.isLt
    have h'' : (0 : ℝ) ≤ (b.2 : ℕ) := Nat.cast_nonneg _
    exact ⟨div_nonneg (by linarith [hp.1.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hp.1.2])⟩
  rcases eq_or_lt_of_le hp.2.1.1 with h0 | h0
  · obtain rfl : (0 : ℝ) = t := h0
    rw [drawnArc_end L a s z (by norm_num), mul_zero, add_zero] at e
    have hm : (portPlace (L.size (L.next a).1) (L.next a).2 s, (1 : ℝ), z) ∈ box :=
      ⟨hport _, by norm_num, hp.2.2⟩
    exact Or.inr ⟨rfl, (coupon_eq_imp L hm hq e).symm⟩
  rcases eq_or_lt_of_le hp.2.1.2 with h1 | h1
  · obtain rfl : t = 1 := h1
    rw [← add_zero (1 : ℝ), drawnArc_start L a s z (by norm_num), mul_zero] at e
    have hm : (portPlace (L.size a.1) a.2 s, (0 : ℝ), z) ∈ box :=
      ⟨hport _, by norm_num, hp.2.2⟩
    exact Or.inl ⟨rfl, (coupon_eq_imp L hm hq e).symm⟩
  · refine absurd e (Exact.drawnArc_ne_drawnCoupon w (σ := L.slot) (r := L.turns) L.turns_pos
      (fun a i h h' a' => L.slot_between a h h' a') (L.size_pos c) (L.first_add_le c)
      (fun m hm hm' => ⟨⟨c, ⟨m.val - L.first c, by omega⟩⟩, Fin.ext ?_⟩) a hp h0 h1 hq)
    show L.first c + (m.val - L.first c) = m.val
    omega

/-- **The graph of a layout in the sphere.** -/
abbrev layoutGraph : RibbonGraph sphereBare.toCobordism where
  coupons := L.coupons
  size := L.size
  size_pos := L.size_pos
  perm := L.next
  coupon c q := spaceSphere (drawnCoupon n (L.first c) (L.size c) q)
  arc a q := spaceSphere (drawnArc w (L.slot a) (L.turns a) q)
  isBoxEmbedding_coupon c := isBoxEmbedding_drawnCoupon (L.size_pos c) (L.first_add_le c)
  isBoxEmbedding_arc a := isBoxEmbedding_drawnArc w _ (L.turns_pos a)
    fun _ h h' => L.slot_between a h h' a
  arc_start a := ⟨1 / 12, by norm_num, fun s _ z _ _ ht =>
    congrArg spaceSphere (drawnArc_start L a s z ht)⟩
  arc_end a := ⟨1 / 12, by norm_num, fun s _ z _ _ ht =>
    congrArg spaceSphere (drawnArc_end L a s z ht)⟩
  coupon_disjoint c c' hc := disjoint_left.2 fun _ ⟨q, hq, e⟩ ⟨q', hq', e'⟩ =>
    hc (coupon_eq_imp L hq hq' (spaceSphere_injective (e.trans e'.symm)))
  arc_disjoint a a' ha := disjoint_left.2 fun _ ⟨q, hq, e⟩ ⟨q', hq', e'⟩ =>
    ha (Exact.drawnArc_eq_imp w L.slot_injective L.turns_pos
      (fun a i h h' a' => L.slot_between a h h' a') (Exact.box_subset_arcDomain hq)
      (Exact.box_subset_arcDomain hq') (spaceSphere_injective (e.trans e'.symm))).1
  arc_coupon _ _ _ hp _ hq e := drawnArc_coupon L hp hq (spaceSphere_injective e)

/-- **The points of the graph of a layout**: middle lines on strands, coupons among their slots. -/
theorem exists_of_mem_support {y : SphereCobordism.Sphere} (hy : y ∈ (layoutGraph L).support) :
    ∃ (p : ℂ) (θ : ℝ), y = spaceSphere (spacePoint n p θ) ∧ p.re < n ∧
      ((∃ k, p = drawnPoint w k θ) ∨ (p.im = 0 ∧ -(3 / 8 : ℝ) ≤ p.re ∧
        p.re ≤ (n : ℝ) - 5 / 8 ∧ √2 / 2 ≤ Real.cos θ)) := by
  rcases hy with hy | hy
  · obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, rfl⟩ := mem_iUnion.1 hy
    have h1 : (1 : ℝ) ≤ L.size c := by exact_mod_cast L.size_pos c
    have h2 : (L.first c : ℝ) + L.size c ≤ n := by exact_mod_cast L.first_add_le c
    have h3 : (0 : ℝ) ≤ L.first c := Nat.cast_nonneg _
    have h5 := mul_le_mul_of_nonneg_right hs.2 (show (0 : ℝ) ≤ L.size c - 1 / 4 by linarith)
    have h6 := mul_nonneg hs.1 (show (0 : ℝ) ≤ L.size c - 1 / 4 by linarith)
    refine ⟨((L.first c : ℝ) - 3 / 8 + s * ((L.size c : ℝ) - 1 / 4) : ℝ),
      Real.pi / 4 * (1 - 2 * t), ?_, ?_, Or.inr ⟨Complex.ofReal_im _, ?_, ?_, ?_⟩⟩
    · show spaceSphere (drawnCoupon _ _ _ _) = _
      simp [drawnCoupon]
    · rw [Complex.ofReal_re]; linarith
    · rw [Complex.ofReal_re]; linarith
    · rw [Complex.ofReal_re]; linarith
    · rw [← Real.cos_pi_div_four, ← Real.cos_abs (Real.pi / 4 * (1 - 2 * t))]
      have hle : |Real.pi / 4 * (1 - 2 * t)| ≤ Real.pi / 4 := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity)
          (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hle
  · obtain ⟨a, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, -, rfl : z = 0⟩, rfl⟩ := mem_iUnion.1 hy
    refine ⟨drawnPoint w (L.slot a) (drawnAngle (L.turns a) (1 - t)),
      drawnAngle (L.turns a) (1 - t), ?_, ?_, Or.inl ⟨_, rfl⟩⟩
    · show spaceSphere (drawnArc _ _ _ _) = _
      simp [drawnArc]
    · linarith [(Exact.drawnPoint_re_mem w (L.slot a) (drawnAngle (L.turns a) (1 - t))).2]

/-- **Free points are off the graph of a layout.** -/
theorem spaceSphere_free_notMem {p : ℂ} {θ : ℝ} (h : (p, θ) ∈ drawnFree w 0 n) :
    spaceSphere (spacePoint n p θ) ∈ (layoutGraph L).supportᶜ := fun hs => by
  obtain ⟨q, θ', e, hq, hor⟩ := exists_of_mem_support L hs
  obtain ⟨hpq, j, hj⟩ := eq_of_spacePoint_eq h.1 hq (spaceSphere_injective e)
  obtain rfl : p = q := hpq
  rcases hor with ⟨i, hi⟩ | ⟨him, h₁, h₂, hcos⟩
  · refine h.2.1 ((strandPerm w ^ (-j)) i) ?_
    show p = drawnPoint w _ θ
    rw [hi, hj, ← Exact.drawnPoint_add_int_mul]
    congr 1
    push_cast
    ring
  · rcases h.2.2 with hc | hc | hc | hc
    · simp only [hj, Real.cos_add_int_mul_two_pi] at hc
      linarith
    · exact hc him
    · simp only [Nat.cast_zero] at hc
      linarith
    · simp only at hc
      linarith

end ShortProofs.SurgeryHQFT

end
