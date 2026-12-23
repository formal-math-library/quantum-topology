/-
The square between the finger and the small arc it was pushed past.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.FingerChart
import Mathlib.Topology.Order.IntermediateValue

/-!
# The square of a finger

After the push of the column the small arc of the knot is outside the moved side.  In the chart
there is a square outside the moved side from the segment of the moved surface to the arc, with
the two short radii of the old surface as its sides, which meets the knot at the last time only:
it bends out of the plane of the arc in between.

## Main results

* `FloerAnalysis.BP.IsFingerChart.mono`: thinner rectangles.
* `FloerAnalysis.BP.IsFingerChart.exists_square`: the square.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.BP

open Canon

namespace IsFingerChart

variable {M : ClosedOrientedManifold 3} {S : Type*} {K : Circle → M.carrier} {U : Set M.carrier}
  {e : S → M.carrier} {χ : ℂ → S} {θ θ' r : ℝ} {ψ : EuclideanSpace ℝ (Fin 3) → M.carrier}
  {h : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}

/-- A finger chart is one with every thinner rectangle. -/
theorem mono (hc : IsFingerChart K U e χ θ θ' r ψ) {r' : ℝ} (h0 : 0 < r') (h1 : r' ≤ r) :
    IsFingerChart K U e χ θ θ' r' ψ :=
  { hc with
    r_pos := h0
    r_le := h1.trans hc.r_le
    eq_surface := fun x y hx hy => hc.eq_surface x y (by linarith) (by linarith) }

/-- Over the first axis the surface is the disc on the real axis. -/
theorem eq_surface_axis (hc : IsFingerChart K U e χ θ θ' r ψ) {x : ℝ} (hx : |x| < 1 + r) :
    ψ (spacePoint x 0 0) = e (χ ((x - 1) / 2 : ℝ)) := by
  rw [hc.eq_surface x 0 hx (by simpa using hc.r_pos), zero_div]
  rfl

/-- **The square.**  It runs from the moved segment to the arc outside the moved side, its sides
on the old surface along the radii, and meets the knot at time one only. -/
theorem exists_square (hc : IsFingerChart K U e χ θ θ' r ψ) (hh : IsColumnPush ψ (r / 4) h)
    (hlt : θ < θ') (hθ : K (Circle.exp θ) = e (χ (-1))) (hθ' : K (Circle.exp θ') = e (χ 0))
    (hK : Continuous K) :
    ∃ G : ℝ × ℝ → M.carrier, ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, G p ∈ (h '' U)ᶜ) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, G (s, t) ∉ range K) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        G (s, 0) = h (e (χ (((1 + r / 2) * (2 * s - 1) - 1) / 2 : ℝ))) ∧
        G (s, 1) = K (Circle.exp ((1 - s) * θ + s * θ'))) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G (0, t) = e (χ (-1 - r / 4 * (1 - t) : ℝ)) ∧
        G (1, t) = e (χ (r / 4 * (1 - t) : ℝ)) := by
  obtain ⟨g, hg, hgs⟩ := hc.exists_leftInverse
  have hgc : ContinuousOn g (range ψ) := fun y hy => (hgs y hy).continuousAt.continuousWithinAt
  have hr := hc.r_pos
  have hr2 := hc.r_le
  set δ := r / 2 with hδ
  -- the height of the moved surface
  set f : ℝ → ℝ → ℝ := fun x y => g (h (ψ (spacePoint x y 0))) 2 with hf
  have hfval : ∀ x y, h (ψ (spacePoint x y 0)) = ψ (spacePoint x y (f x y)) ∧
      -8 ≤ f x y ∧ f x y ≤ 0 := fun x y => by
    obtain ⟨τ, hτ, hv⟩ := hh.vertical (spacePoint x y 0)
    simp only [spacePoint_zero, spacePoint_one, spacePoint_two, zero_sub] at hv
    have hfe : f x y = -τ := by simp only [hf, hv, hg, spacePoint_two]
    exact ⟨by rw [hfe, hv], by rw [hfe]; linarith [hτ.2], by rw [hfe]; linarith [hτ.1]⟩
  have hfc : Continuous fun p : ℝ × ℝ => f p.1 p.2 := by
    refine (PiLp.continuous_apply 2 _ 2).comp (hgc.comp_continuous (h.continuous.comp
      (hc.contMDiff.continuous.comp
        (continuous_spacePoint continuous_fst continuous_snd continuous_const))) fun p => ?_)
    rw [(hfval p.1 p.2).1]
    exact mem_range_self _
  have hfout : ∀ x, 1 + r / 4 ≤ |x| → f x 0 = 0 := fun x hx => by
    simp [hf, hh.eq_of_notMem hc.injective
      (q := spacePoint x 0 0) (fun hm => absurd hm.1 (not_lt.2 (by simpa using hx))), hg]
  have hfin : ∀ x, |x| ≤ 1 → f x 0 = -8 := fun x hx => by
    simp [hf, hh.segment x (abs_le.1 hx), hg]
  -- the arc in the chart
  set a : ℝ → ℝ := fun s => (1 - s) * θ + s * θ'
  have hamem : ∀ s ∈ Icc (0 : ℝ) 1, a s ∈ Icc θ θ' := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  set Q : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => g (K (Circle.exp (a s))) with hQ
  have hQval : ∀ s ∈ Icc (0 : ℝ) 1, ψ (Q s) = K (Circle.exp (a s)) ∧
      Q s 1 = 0 ∧ |Q s 0| ≤ 1 ∧ -5 ≤ Q s 2 ∧ Q s 2 ≤ 0 := fun s hs => by
    obtain ⟨q, hq, hq2⟩ := hc.arc _ (hamem s hs)
    obtain ⟨h1, h0, h5, -⟩ := hc.only_arc q hq2 (hq ▸ mem_range_self _)
    simp only [hQ, ← hq, hg]
    exact ⟨trivial, h1, h0, h5, hq2⟩
  have hQc : ContinuousOn Q (Icc 0 1) :=
    hgc.comp (hK.comp (Circle.exp.continuous.comp (by fun_prop : Continuous a))).continuousOn
      fun s hs => ⟨Q s, (hQval s hs).1⟩
  have hQend : Q 0 = spacePoint (-1) 0 0 ∧ Q 1 = spacePoint 1 0 0 := by
    constructor
    · have h1 := hc.eq_surface_axis (x := -1) (by rw [abs_neg, abs_one]; linarith)
      rw [show (((-1 : ℝ) - 1) / 2 : ℝ) = -1 by norm_num, Complex.ofReal_neg,
        Complex.ofReal_one] at h1
      simp [hQ, a, hθ, ← h1, hg]
    · have h1 := hc.eq_surface_axis (x := 1) (by rw [abs_one]; linarith)
      rw [show (((1 : ℝ) - 1) / 2 : ℝ) = 0 by norm_num, Complex.ofReal_zero] at h1
      simp [hQ, a, hθ', ← h1, hg]
  -- the square
  set xb : ℝ → ℝ := fun s => (1 + δ) * (2 * s - 1) with hxb
  set X : ℝ × ℝ → ℝ := fun p => (1 - p.2) * xb p.1 + p.2 * Q p.1 0 with hX
  set Y : ℝ × ℝ → ℝ := fun p => δ * (p.2 * (1 - p.2)) * (p.1 * (1 - p.1)) with hY
  set Z : ℝ × ℝ → ℝ := fun p =>
    max (f (X p) (Y p)) ((1 - p.2) * f (xb p.1) 0 + p.2 * Q p.1 2) with hZ
  have hxb' : ∀ s ∈ Icc (0 : ℝ) 1, |xb s| ≤ 1 + δ := fun s hs => by
    rw [abs_le]
    constructor <;> nlinarith [hs.1, hs.2]
  have hXb : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |X p| ≤ 1 + δ := fun p hp => by
    have h1 := abs_le.1 (hxb' p.1 hp.1)
    have h2 := abs_le.1 (hQval p.1 hp.1).2.2.1
    rw [abs_le]
    constructor <;> nlinarith [hp.2.1, hp.2.2]
  have hZb : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f (X p) (Y p) ≤ Z p ∧ Z p ≤ 0 := fun p hp =>
    ⟨le_max_left _ _, max_le (hfval _ _).2.2 (by
      nlinarith [(hfval (xb p.1) 0).2.2, (hQval p.1 hp.1).2.2.2.2, hp.2.1, hp.2.2])⟩
  have hYzero : ∀ p : ℝ × ℝ, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 → Y p = 0 := fun p hp => by
    rcases hp with h' | h' | h' | h' <;> simp [hY, h']
  set P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => spacePoint (X p) (Y p) (Z p) with hP
  have hQ0 : ContinuousOn (fun p : ℝ × ℝ => Q p.1 0) (Icc 0 1 ×ˢ Icc 0 1) :=
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn
      (hQc.comp continuous_fst.continuousOn fun p hp => hp.1)
  have hQ2 : ContinuousOn (fun p : ℝ × ℝ => Q p.1 2) (Icc 0 1 ×ˢ Icc 0 1) :=
    (PiLp.continuous_apply 2 _ 2).comp_continuousOn
      (hQc.comp continuous_fst.continuousOn fun p hp => hp.1)
  have hXc : ContinuousOn X (Icc 0 1 ×ˢ Icc 0 1) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => (1 - p.2) * xb p.1).continuousOn.add
      (continuous_snd.continuousOn.mul hQ0)
  have hYc : Continuous Y := by fun_prop
  have hfx : Continuous fun p : ℝ × ℝ => f (xb p.1) 0 :=
    hfc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (xb p.1, (0 : ℝ)))
  have hZc : ContinuousOn Z (Icc 0 1 ×ˢ Icc 0 1) :=
    continuous_max.comp_continuousOn ((hfc.comp_continuousOn (hXc.prodMk hYc.continuousOn)).prodMk
      (((continuous_const.sub continuous_snd).mul hfx).continuousOn.add
        (continuous_snd.continuousOn.mul hQ2)))
  have hPc : ContinuousOn (fun p => ψ (P p)) (Icc 0 1 ×ˢ Icc 0 1) := by
    refine hc.contMDiff.continuous.comp_continuousOn ?_
    exact ((continuous_spacePoint (continuous_fst) (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd)).comp_continuousOn
      (hXc.prodMk (hYc.continuousOn.prodMk hZc)) :)
  refine ⟨fun p => ψ (P p), hPc, fun p hp => ?_, fun s hs t ht => ?_,
    fun s hs => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩⟩
  · -- outside the moved side
    obtain ⟨hlo, hhi⟩ := hZb p hp
    set F : ℝ → ℝ := fun z => g (h (ψ (spacePoint (X p) (Y p) z))) 2
    have hFv : ∀ z, h (ψ (spacePoint (X p) (Y p) z)) = ψ (spacePoint (X p) (Y p) (F z)) ∧
        z - 8 ≤ F z := fun z => by
      obtain ⟨τ, hτ, hv⟩ := hh.vertical (spacePoint (X p) (Y p) z)
      simp only [spacePoint_zero, spacePoint_one, spacePoint_two] at hv
      simp only [F, hv, hg, spacePoint_two]
      exact ⟨trivial, by linarith [hτ.2]⟩
    have hFc : Continuous F := (PiLp.continuous_apply 2 _ 2).comp (hgc.comp_continuous
      (h.continuous.comp (hc.contMDiff.continuous.comp
        (continuous_spacePoint continuous_const continuous_const continuous_id)))
      fun z => (hFv z).1 ▸ mem_range_self _)
    obtain ⟨z, hz, hFz⟩ : Z p ∈ F '' Icc 0 8 :=
      intermediate_value_Icc (by norm_num) hFc.continuousOn ⟨hlo, by linarith [(hFv 8).2]⟩
    rintro ⟨x, hx, hxe⟩
    dsimp only at hxe
    rw [hP] at hxe
    simp only [← hFz, ← (hFv z).1] at hxe
    rw [h.injective hxe, hc.mem_iff, spacePoint_two] at hx
    linarith [hz.1]
  · -- off the knot before time one
    intro hm
    have hp : (s, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨hs, Ico_subset_Icc_self ht⟩
    obtain ⟨h1, h0, h5, -⟩ := hc.only_arc (P (s, t)) (hZb _ hp).2 hm
    simp only [hP, spacePoint_one, spacePoint_zero, spacePoint_two] at h1 h0 h5
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    · have : X ((0 : ℝ), t) = -1 - δ * (1 - t) := by
        simp only [hX, hxb, hQend.1, spacePoint_zero]; ring
      rw [this, abs_le] at h0
      nlinarith [h0.1, ht.2]
    · have : X ((1 : ℝ), t) = 1 + δ * (1 - t) := by
        simp only [hX, hxb, hQend.2, spacePoint_zero]; ring
      rw [this, abs_le] at h0
      nlinarith [h0.2, ht.2]
    · rcases ht.1.lt_or_eq with htp | rfl
      · refine absurd h1 (ne_of_gt ?_)
        simp only [hY]
        exact mul_pos (mul_pos (by linarith) (mul_pos htp (by linarith [ht.2])))
          (mul_pos hs'.1 (by linarith [hs'.2]))
      · have hXs : X (s, (0 : ℝ)) = xb s := by simp [hX]
        have hZs : Z (s, (0 : ℝ)) = f (xb s) 0 := by
          simp [hZ, hXs, hYzero (s, 0) (Or.inr (Or.inr (Or.inl rfl)))]
        rw [hXs] at h0
        rw [hZs, hfin _ h0] at h5
        linarith
  · -- the bottom
    have hY0 := hYzero (s, (0 : ℝ)) (Or.inr (Or.inr (Or.inl rfl)))
    have hX0 : X (s, (0 : ℝ)) = xb s := by simp [hX]
    have hZ0 : Z (s, (0 : ℝ)) = f (xb s) 0 := by simp [hZ, hX0, hY0]
    show ψ (P (s, 0)) = _
    simp only [hP, hX0, hY0, hZ0]
    rw [← (hfval (xb s) 0).1, hc.eq_surface_axis (lt_of_le_of_lt (hxb' s hs) (by linarith))]
  · -- the top
    have hY1 := hYzero (s, (1 : ℝ)) (Or.inr (Or.inr (Or.inr rfl)))
    obtain ⟨hv, h1, h0, h5, h2⟩ := hQval s hs
    have hX1 : X (s, (1 : ℝ)) = Q s 0 := by simp [hX]
    have hZ1 : Z (s, (1 : ℝ)) = Q s 2 := by
      simp [hZ, hX1, hY1, hfin _ h0]
      linarith
    show ψ (P (s, 1)) = _
    simp only [hP, hX1, hY1, hZ1]
    rw [← h1, spacePoint_eta, hv]
  · -- the left side
    have hY0 := hYzero ((0 : ℝ), t) (Or.inl rfl)
    have hX0 : X ((0 : ℝ), t) = -1 - δ * (1 - t) := by
      simp only [hX, hxb, hQend.1, spacePoint_zero]; ring
    have hxb0 : f (xb 0) 0 = 0 := hfout _ (by
      simp only [hxb, mul_zero, zero_sub, mul_neg, mul_one, abs_neg]
      rw [abs_of_pos (by linarith)]; linarith)
    have hZ0 : Z ((0 : ℝ), t) = 0 := by
      simp [hZ, hX0, hY0, hxb0, hQend.1, (hfval (-1 - δ * (1 - t)) 0).2.2]
    show ψ (P (0, t)) = _
    simp only [hP, hX0, hY0, hZ0]
    rw [hc.eq_surface_axis (by rw [abs_lt]; constructor <;> nlinarith [ht.1, ht.2])]
    congr 3
    rw [hδ]; ring
  · -- the right side
    have hY0 := hYzero ((1 : ℝ), t) (Or.inr (Or.inl rfl))
    have hX0 : X ((1 : ℝ), t) = 1 + δ * (1 - t) := by
      simp only [hX, hxb, hQend.2, spacePoint_zero]; ring
    have hxb0 : f (xb 1) 0 = 0 := hfout _ (by
      simp only [hxb]
      rw [abs_of_pos (by nlinarith)]; nlinarith)
    have hZ0 : Z ((1 : ℝ), t) = 0 := by
      simp [hZ, hX0, hY0, hxb0, hQend.2, (hfval (1 + δ * (1 - t)) 0).2.2]
    show ψ (P (1, t)) = _
    simp only [hP, hX0, hY0, hZ0]
    rw [hc.eq_surface_axis (by rw [abs_lt]; constructor <;> nlinarith [ht.1, ht.2])]
    congr 3
    rw [hδ]; ring

end IsFingerChart

end FloerAnalysis.BP

end
