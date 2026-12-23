/-
The parity of finitely many curves flips at their flat points.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Parity
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Flips of parity

At a flat point of a Jordan curve one side is inside and the other outside.  So the parity of
finitely many disjoint curves changes there, and two families that make up the same set outside a
convex window enclose the same points there an odd number of times.

## Main statements

* `LowDimensionalTopology.Tower.eventually_oddInside_flips`: the change at a flat point.
* `LowDimensionalTopology.Tower.symmDiff_oddInside_diff_subset`: equality outside the window.

This file contains auxiliary lemmas only.
-/

open Set Jordan Filter Topology Metric

namespace LowDimensionalTopology.Tower

variable {ι : Type*} {s up down : Finset ι} {J : ι → Set ℂ}

/-- Being on the line through a point in a direction. -/
theorem exists_smul_iff_im_div {z d y : ℂ} (hd : d ≠ 0) :
    (∃ r : ℝ, y - z = r • d) ↔ ((y - z) / d).im = 0 := by
  refine ⟨fun ⟨r, hr⟩ => ?_, fun h => ⟨((y - z) / d).re, ?_⟩⟩
  · rw [hr, Complex.real_smul, mul_div_assoc, div_self hd, mul_one, Complex.ofReal_im]
  · rw [Complex.real_smul,
      show (((y - z) / d).re : ℂ) = (y - z) / d from Complex.ext (by simp) (by simp [h]),
      div_mul_cancel₀ _ hd]

/-- At a flat point one side of a Jordan curve is inside and the other is not. -/
theorem inside_flips_of_flat {C : Set ℂ} (hC : IsJordanCurve C) {z d : ℂ} {ε : ℝ}
    (hε : 0 < ε) (hline : ∀ y ∈ ball z ε, y ∈ C ↔ ((y - z) / d).im = 0) :
    ∀ y ∈ ball z ε, ∀ y' ∈ ball z ε, 0 < ((y - z) / d).im → ((y' - z) / d).im < 0 →
      (y ∈ inside C ↔ y' ∉ inside C) := by
  intro y hy y' hy' hpos hneg
  let L : ℂ →ₗ[ℝ] ℝ := Complex.imLm.comp (LinearMap.mulRight ℝ d⁻¹)
  have hL : ∀ w, ((w - z) / d).im = L w - L z := fun w => by
    rw [← map_sub]
    simp [L, div_eq_mul_inv]
  have hC' : ∀ w ∈ ball z ε, L w ≠ L z → w ∉ C := fun w hw h hwC =>
    h (sub_eq_zero.1 (hL w ▸ (hline w hw).1 hwC))
  have hside : ∀ S : Set ℂ, Convex ℝ S → (∀ w ∈ S, L w ≠ L z) →
      ball z ε ∩ S ⊆ inside C ∨ ball z ε ∩ S ⊆ outside C := fun S hS hSC =>
    subset_inside_or_subset_outside ((convex_ball z ε).inter hS).isPreconnected
      (disjoint_left.2 fun w hw => hC' w hw.1 (hSC w hw.2))
  have hup := hside {w | L z < L w} (convex_halfSpace_gt L.isLinear _) fun w hw =>
    (ne_of_lt (show L z < L w from hw)).symm
  have hdown := hside {w | L w < L z} (convex_halfSpace_lt L.isLinear _) fun w hw =>
    ne_of_lt (show L w < L z from hw)
  rw [hL, sub_pos] at hpos
  rw [hL, sub_neg] at hneg
  have hzC : z ∈ C := (hline z (mem_ball_self hε)).2 (by simp)
  rcases hup with hu | hu <;> rcases hdown with hw | hw
  · exfalso
    have hball : ball z ε ⊆ cell C := fun w hwb => by
      by_cases hwC : w ∈ C
      · exact .inr hwC
      rcases lt_trichotomy (L w) (L z) with h | h | h
      · exact .inl (hw ⟨hwb, h⟩)
      · exact absurd ((hline w hwb).2 (by rw [hL, h, sub_self])) hwC
      · exact .inl (hu ⟨hwb, h⟩)
    have := interior_maximal hball isOpen_ball (mem_ball_self hε)
    rw [hC.interior_cell] at this
    exact (disjoint_inside C).le_bot ⟨this, hzC⟩
  · exact iff_of_true (hu ⟨hy, hpos⟩) fun h =>
      (disjoint_inside_outside C).le_bot ⟨h, hw ⟨hy', hneg⟩⟩
  · exact iff_of_false (fun h => (disjoint_inside_outside C).le_bot ⟨h, hu ⟨hy, hpos⟩⟩)
      (not_not_intro (hw ⟨hy', hneg⟩))
  · exfalso
    have hz : z ∈ closure (inside C) := by
      rw [← hC.frontier_inside] at hzC
      exact frontier_subset_closure hzC
    obtain ⟨w, hwb, hwi⟩ := mem_closure_iff.1 hz _ isOpen_ball (mem_ball_self hε)
    rcases lt_trichotomy (L w) (L z) with h | h | h
    · exact (disjoint_inside_outside C).le_bot ⟨hwi, hw ⟨hwb, h⟩⟩
    · exact (disjoint_inside C).le_bot ⟨hwi, (hline w hwb).2 (by rw [hL, h, sub_self])⟩
    · exact (disjoint_inside_outside C).le_bot ⟨hwi, hu ⟨hwb, h⟩⟩

/-- **The flip.**  Across a flat point of disjoint curves the parity changes. -/
theorem eventually_oddInside_flips (hJ : ∀ i ∈ s, IsJordanCurve (J i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (J i) (J j)) {z d : ℂ} (hd : d ≠ 0)
    (hline : ∀ᶠ y in 𝓝 z, (y ∈ ⋃ i ∈ s, J i) ↔ ∃ r : ℝ, y - z = r • d) :
    ∃ ε > 0, ∀ y ∈ ball z ε, ∀ y' ∈ ball z ε,
      0 < ((y - z) / d).im → ((y' - z) / d).im < 0 →
        (y ∈ oddInside s J ↔ y' ∉ oddInside s J) := by
  classical
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hline.self_of_nhds.2 ⟨0, by simp⟩)
  have hrest : ∀ k ∈ s.erase i, z ∉ J k := fun k hk h =>
    (hdisj k (Finset.mem_of_mem_erase hk) i hi (Finset.ne_of_mem_erase hk)).le_bot ⟨h, hzi⟩
  have hcl : ∀ k ∈ s.erase i, IsClosed (J k) := fun k hk =>
    (hJ k (Finset.mem_of_mem_erase hk)).isCompact.isClosed
  obtain ⟨ε, hε, hball⟩ := eventually_nhds_iff_ball.1 (hline.and
    (((s.erase i).eventually_all.2 fun k hk =>
      (hcl k hk).isOpen_compl.eventually_mem (hrest k hk)).and
        (eventually_mem_oddInside_iff hcl hrest)))
  have hflat : ∀ y ∈ ball z ε, y ∈ J i ↔ ((y - z) / d).im = 0 := fun y hy => by
    rw [← exists_smul_iff_im_div hd, ← (hball y hy).1]
    refine ⟨fun h => mem_iUnion₂.2 ⟨i, hi, h⟩, fun h => ?_⟩
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 h
    by_contra hyi
    exact (hball y hy).2.1 k (Finset.mem_erase.2 ⟨fun e => hyi (e ▸ hyk), hk⟩) hyk
  refine ⟨ε, hε, fun y hy y' hy' hpos hneg => ?_⟩
  have hsplit : oddInside s J = symmDiff (inside (J i)) (oddInside (s.erase i) J) := by
    rw [← oddInside_singleton (J := J) i,
      ← oddInside_union (Finset.disjoint_singleton_left.2 (Finset.notMem_erase i s)),
      ← Finset.insert_eq, Finset.insert_erase hi]
  have h := inside_flips_of_flat (hJ i hi) hε hflat y hy y' hy' hpos hneg
  simp only [hsplit, mem_symmDiff, (hball y hy).2.2, (hball y' hy').2.2, h]
  tauto

/-- **Outside the window.**  Two families of disjoint curves that make up the same set outside a
window, mostly straight, enclose the same points there an odd number of times. -/
theorem symmDiff_oddInside_diff_subset (hJ : ∀ i, i ∈ up ∨ i ∈ down → IsJordanCurve (J i))
    (hup : ∀ i ∈ up, ∀ j ∈ up, i ≠ j → Disjoint (J i) (J j))
    (hdown : ∀ i ∈ down, ∀ j ∈ down, i ≠ j → Disjoint (J i) (J j))
    {K : Set ℂ} (hK : IsCompact K) (hKc : Convex ℝ K) {F : Set ℂ} (hF : F.Finite)
    (heq : ∀ z ∉ K, z ∈ ⋃ i ∈ up, J i ↔ z ∈ ⋃ i ∈ down, J i)
    (hline : ∀ z ∈ (⋃ i ∈ up, J i) \ (K ∪ F), ∃ d : ℂ, d ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, (y ∈ ⋃ i ∈ up, J i) ↔ ∃ r : ℝ, y - z = r • d) :
    symmDiff (oddInside up J) (oddInside down J) \ (⋃ i ∈ up, J i) ⊆ K := by
  rintro z ⟨hzP, hzU⟩
  by_contra hzK
  set U := ⋃ i ∈ up, J i
  set P := symmDiff (oddInside up J) (oddInside down J)
  set A := {w | ∀ᶠ y in 𝓝 w, y ∉ U → y ∉ P}
  set B := {w | ∀ᶠ y in 𝓝 w, y ∉ U → y ∈ P}
  have hA : IsOpen A := isOpen_setOfPred_eventually_nhds
  have hB : IsOpen B := isOpen_setOfPred_eventually_nhds
  -- every point outside the window, apart from the corners, has one parity about it
  have hlocal : ∀ w ∉ K, w ∉ U ∨ w ∉ F → w ∈ A ∨ w ∈ B := by
    intro w hwK hw
    by_cases hwU : w ∈ U
    · obtain ⟨d, hd, hflat⟩ := hline w
        ⟨hwU, fun h => h.elim hwK (hw.resolve_left (not_not_intro hwU))⟩
      obtain ⟨ε₁, hε₁, hf₁⟩ :=
        eventually_oddInside_flips (fun i hi => hJ i (.inl hi)) hup hd hflat
      have hflat' : ∀ᶠ y in 𝓝 w, (y ∈ ⋃ i ∈ down, J i) ↔ ∃ r : ℝ, y - w = r • d := by
        filter_upwards [hflat, hK.isClosed.isOpen_compl.eventually_mem hwK] with y hy hyK
        rw [← heq y hyK, hy]
      obtain ⟨ε₂, hε₂, hf₂⟩ :=
        eventually_oddInside_flips (fun i hi => hJ i (.inr hi)) hdown hd hflat'
      obtain ⟨ε₃, hε₃, hf₃⟩ := eventually_nhds_iff_ball.1 hflat
      set ε := min (min ε₁ ε₂) ε₃
      have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) hε₃
      have hflip : ∀ y ∈ ball w ε, ∀ y' ∈ ball w ε, 0 < ((y - w) / d).im →
          ((y' - w) / d).im < 0 → (y ∈ P ↔ y' ∈ P) := fun y hy y' hy' hp hn => by
        have hb : ∀ {x}, x ∈ ball w ε → x ∈ ball w ε₁ ∧ x ∈ ball w ε₂ := fun hx =>
          ⟨ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx,
            ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx⟩
        have h₁ := hf₁ y (hb hy).1 y' (hb hy').1 hp hn
        have h₂ := hf₂ y (hb hy).2 y' (hb hy').2 hp hn
        simp only [P, mem_symmDiff]
        tauto
      have hoff : ∀ y ∈ ball w ε, y ∉ U → ((y - w) / d).im ≠ 0 := fun y hy hyU h =>
        hyU ((hf₃ y (ball_subset_ball (min_le_right _ _) hy)).2 ((exists_smul_iff_im_div hd).2 h))
      have hmirror : ∀ y ∈ ball w ε, 2 * w - y ∈ ball w ε ∧
          (((2 * w - y) - w) / d).im = -((y - w) / d).im := fun y hy => by
        refine ⟨?_, by rw [← Complex.neg_im, ← neg_div]; ring_nf⟩
        rw [mem_ball, dist_eq_norm] at hy ⊢
        rwa [show 2 * w - y - w = -(y - w) by ring, norm_neg]
      -- all points near w off the line go together
      have hconst : ∀ y ∈ ball w ε, ∀ y' ∈ ball w ε, y ∉ U → y' ∉ U → (y ∈ P ↔ y' ∈ P) := by
        intro y hy y' hy' hyU hy'U
        obtain ⟨hm, hmi⟩ := hmirror y hy
        rcases lt_or_gt_of_ne (hoff y hy hyU) with h | h <;>
          rcases lt_or_gt_of_ne (hoff y' hy' hy'U) with h' | h'
        · exact ((hflip _ hm y hy (by linarith) h).symm).trans
            (hflip _ hm y' hy' (by linarith) h')
        · exact (hflip y' hy' y hy h' h).symm
        · exact hflip y hy y' hy' h h'
        · exact (hflip y hy _ hm h (by linarith)).trans
            (hflip y' hy' _ hm h' (by linarith)).symm
      by_cases hex : ∃ y ∈ ball w ε, y ∉ U ∧ y ∈ P
      · obtain ⟨y, hy, hyU, hyP⟩ := hex
        exact .inr (eventually_nhds_iff_ball.2 ⟨ε, hε,
          fun x hx hxU => (hconst x hx y hy hxU hyU).2 hyP⟩)
      · exact .inl (eventually_nhds_iff_ball.2 ⟨ε, hε,
          fun x hx hxU hxP => hex ⟨x, hx, hxU, hxP⟩⟩)
    · have hcl : ∀ i, i ∈ up ∨ i ∈ down → w ∉ J i := fun i hi h => hi.elim
        (fun hi => hwU (mem_iUnion₂.2 ⟨i, hi, h⟩))
        fun hi => hwU ((heq w hwK).2 (mem_iUnion₂.2 ⟨i, hi, h⟩))
      have h := eventually_mem_symmDiff_iff (fun i hi => (hJ i hi).isCompact.isClosed) hcl
      by_cases hwP : w ∈ P
      · exact .inr (h.mono fun y hy _ => hy.2 hwP)
      · exact .inl (h.mono fun y hy _ hyP => hwP (hy.1 hyP))
  have hapart : ∀ w ∉ K, w ∉ U ∨ w ∉ F → w ∈ A → w ∉ B := by
    intro w hwK hw hwA hwB
    have hin : ∀ᶠ y in 𝓝 w, y ∈ U := (hwA.and hwB).mono fun y hy => by
      by_contra h
      exact hy.1 h (hy.2 h)
    have hwU := hin.self_of_nhds
    obtain ⟨d, hd, hflat⟩ := hline w
      ⟨hwU, fun h => h.elim hwK (hw.resolve_left (not_not_intro hwU))⟩
    have hc : Tendsto (fun e : ℝ => w + (e : ℂ) * (Complex.I * d)) (𝓝 0) (𝓝 w) := by
      simpa using (Continuous.tendsto (by fun_prop :
        Continuous fun e : ℝ => w + (e : ℂ) * (Complex.I * d)) 0)
    obtain ⟨ε, hε, h⟩ := eventually_nhds_iff_ball.1 (hc.eventually (hin.and hflat))
    obtain ⟨h₁, h₂⟩ := h (ε / 2) (by
      rw [mem_ball, dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith)
    have h₃ := (exists_smul_iff_im_div hd).1 (h₂.1 h₁)
    rw [add_sub_cancel_left, mul_div_assoc, mul_div_assoc, div_self hd, mul_one,
      Complex.im_ofReal_mul, Complex.I_im, mul_one] at h₃
    linarith
  -- a ray from the point away from the window and the corners
  obtain ⟨f, u, hfK, hfz⟩ := geometric_hahn_banach_closed_point hKc hK.isClosed hzK
  obtain ⟨b, hb⟩ := ((hF.image fun p => (p - z).im / (p - z).re).infinite_compl).nonempty
  obtain ⟨v, hfv, hv, hvF⟩ : ∃ v : ℂ, 0 ≤ f v ∧ v ≠ 0 ∧
      ∀ t : ℝ, t ≠ 0 → z + t • v ∉ F := by
    have key : ∀ c : ℝ, c ≠ 0 → ∀ t : ℝ, t ≠ 0 → z + t • c • (⟨1, b⟩ : ℂ) ∉ F :=
      fun c hc t ht hp => hb ⟨_, hp, by
        simp [Complex.real_smul, mul_div_mul_left, hc, ht]⟩
    have hne : (⟨1, b⟩ : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
    rcases le_total 0 (f ⟨1, b⟩) with h | h
    · exact ⟨(1 : ℝ) • ⟨1, b⟩, by simpa using h, by simpa using hne, key 1 one_ne_zero⟩
    · exact ⟨(-1 : ℝ) • ⟨1, b⟩, by simpa using h, by simpa using hne,
        key (-1) (by norm_num)⟩
  set R := (fun t : ℝ => z + t • v) '' Ici 0
  have hR : IsPreconnected R := isPreconnected_Ici.image _ (by fun_prop)
  have hRK : ∀ w ∈ R, w ∉ K ∧ (w ∉ U ∨ w ∉ F) := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨fun h => ?_, ?_⟩
    · have h' := hfK _ h
      rw [map_add, map_smul, smul_eq_mul] at h'
      nlinarith [mul_nonneg (mem_Ici.1 ht) hfv]
    · rcases eq_or_ne t 0 with rfl | h
      · exact .inl (by simpa using hzU)
      · exact .inr (hvF t h)
  have hbd : Bornology.IsBounded (oddInside up J ∪ oddInside down J) :=
    (isBounded_oddInside fun i hi => (hJ i (.inl hi)).isCompact).union
      (isBounded_oddInside fun i hi => (hJ i (.inr hi)).isCompact)
  obtain ⟨r, hr⟩ := hbd.subset_closedBall 0
  set t₀ := (|r| + ‖z‖ + 1) / ‖v‖
  have ht₀ : 0 ≤ t₀ := by positivity
  have hfar : z + t₀ • v ∈ A := by
    have hout : z + t₀ • v ∉ closedBall (0 : ℂ) r := fun h => by
      rw [mem_closedBall, dist_zero_right] at h
      have h' : ‖t₀ • v‖ ≤ ‖z + t₀ • v‖ + ‖z‖ := by
        simpa using norm_sub_le (z + t₀ • v) z
      rw [norm_smul, Real.norm_of_nonneg ht₀, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)] at h'
      linarith [le_abs_self r]
    filter_upwards [isClosed_closedBall.isOpen_compl.eventually_mem hout] with y hy _ hyP
    exact hy (hr (symmDiff_le_sup (a := oddInside up J) (b := oddInside down J) hyP))
  have hzA : z ∈ A := by
    by_contra hzA
    obtain ⟨w, hwR, hwA, hwB⟩ := hR A B hA hB
      (fun w hw => hlocal w (hRK w hw).1 (hRK w hw).2)
      ⟨_, ⟨t₀, ht₀, rfl⟩, hfar⟩
      ⟨z, ⟨0, self_mem_Ici, by simp⟩, (hlocal z hzK (.inl hzU)).resolve_left hzA⟩
    exact hapart w (hRK w hwR).1 (hRK w hwR).2 hwA hwB
  exact hzA.self_of_nhds hzU hzP

end LowDimensionalTopology.Tower
