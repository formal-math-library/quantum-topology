/-
Stretching space along vertical rays.
-/
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Blend
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Stretching space along vertical rays

Points of the horizontal plane are pushed down, or up, along the vertical line through them by
a given amount, by an injective map of space that moves heights only and leaves a compact set
alone that avoids the half lines swept out.

## Main results

* `CGP.Bridge.exists_stretch`
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open Canon Canon.GraphSplitting

namespace CGP.Bridge

/-- A vertical motion that raises heights is injective and preserves the orientation. -/
theorem injective_and_preserves_of_monotone {g : (EuclideanSpace ℝ (Fin 3)) → ℝ}
    (hg : ContDiff ℝ ∞ g)
    (hmono : ∀ w, Monotone fun z : ℝ => g (w + z • !₂[0, 0, 1])) :
    Injective (fun w => w + g w • !₂[0, 0, 1]) ∧
      ∀ w, PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
        (fun w => w + g w • !₂[0, 0, 1]) w := by
  refine ⟨fun w w' h => ?_, fun w => ?_⟩
  · have hl : ∀ l : Fin 3, (w + g w • !₂[0, 0, 1] : (EuclideanSpace ℝ (Fin 3))) l =
      (w' + g w' • !₂[0, 0, 1] : (EuclideanSpace ℝ (Fin 3))) l :=
      fun l => congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v l) h
    have h0 : w 0 = w' 0 := by simpa using hl 0
    have h1 : w 1 = w' 1 := by simpa using hl 1
    have h2 : w 2 + g w = w' 2 + g w' := by simpa using hl 2
    have hw : w' = w + (w' 2 - w 2) • !₂[0, 0, 1] := by
      ext l
      fin_cases l <;> simp [h0, h1]
    rcases le_total (w' 2 - w 2) 0 with hle | hle
    · have := hmono w hle
      simp only [zero_smul, add_zero, ← hw] at this
      have he : w' 2 - w 2 = 0 := le_antisymm hle (by linarith)
      rw [hw, he, zero_smul, add_zero]
    · have := hmono w hle
      simp only [zero_smul, add_zero, ← hw] at this
      have he : w' 2 - w 2 = 0 := le_antisymm (by linarith) hle
      rw [hw, he, zero_smul, add_zero]
  · rw [preservesOrientationAt_iff_det_pos]
    have hgd := (hg.differentiable (by simp) w).hasFDerivAt
    have hd : HasFDerivAt (fun w => w + g w • !₂[0, 0, 1])
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) + (fderiv ℝ g w).smulRight
            !₂[0, 0, 1]) w :=
      (hasFDerivAt_id w).add (hgd.smul_const _)
    have hline : HasDerivAt (fun z : ℝ => g (w + z • !₂[0, 0, 1]))
        (fderiv ℝ g w !₂[0, 0, 1]) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (f := fun z : ℝ => w + z • !₂[0, 0, 1]) 0
        (by simpa using hgd) ?_
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (!₂[0, 0, 1] : (EuclideanSpace ℝ (Fin 3)))).const_add w
    have hnn := (hmono w).deriv_nonneg (x := (0 : ℝ))
    rw [hline.deriv] at hnn
    have he : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = !₂[0, 0, 1] := by
      ext l
      fin_cases l <;> simp
    rw [hd.fderiv,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, he]
    linarith

/-- Points of the horizontal plane are pushed along the half lines below or above them, through
a given distance, by an injective orientation preserving map of space which moves heights only
and is the identity near a compact set off the half lines. -/
theorem exists_stretch {κ : Type*} [Finite κ] {b : κ → (EuclideanSpace ℝ (Fin 3))}
    (hb : ∀ k, b k 2 = 0)
    (hbinj : Injective fun k => (b k 0, b k 1)) {s : κ → ℝ} (hs : ∀ k, s k = 1 ∨ s k = -1)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C)
    (hCK : ∀ k, ∀ w ∈ C, w 0 = b k 0 → w 1 = b k 1 → 0 < s k * w 2) {R : ℝ} (hR : 0 ≤ R) :
    ∃ (Φ : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (U : Set (ℝ × ℝ)) (l : ℝ → ℝ),
        ContDiff ℝ ∞ Φ ∧ Injective Φ ∧
      (∀ w, PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) Φ w) ∧
      (∃ O, IsOpen O ∧ C ⊆ O ∧ EqOn Φ id O) ∧ IsOpen U ∧ (0 : ℝ × ℝ) ∈ U ∧
      ContDiff ℝ ∞ l ∧ l 0 = -R ∧ (∃ η > 0, ∀ u ≤ η, l u = u - R) ∧
      (∀ u, 0 < u → l u ≤ u ∧ (0 < R → -R < l u)) ∧
      ∀ k, ∀ q ∈ U, ∀ u : ℝ,
        Φ (b k + !₂[q.1, q.2, s k * u]) = b k + !₂[q.1, q.2, s k * l u] := by
  classical
  have := Fintype.ofFinite κ
  -- the separation of the columns from the compact set and from each other
  set F : κ → (EuclideanSpace ℝ (Fin 3)) → ℝ := fun k w => max (|w 0 - b k 0|)
      (max (|w 1 - b k 1|) (s k * w 2))
  have hF : ∀ k, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ C, ε < F k w := fun k => by
    have hpos : ∀ w ∈ C, 0 < F k w := fun w hw => by
      by_contra h
      simp only [F, not_lt, max_le_iff] at h
      have h0 := sub_eq_zero.1 (abs_nonpos_iff.1 h.1)
      have h1 := sub_eq_zero.1 (abs_nonpos_iff.1 h.2.1)
      linarith [hCK k w hw h0 h1, h.2.2]
    have hcont : Continuous (F k) := by fun_prop
    rcases eq_empty_or_nonempty C with rfl | hne
    · simp
    obtain ⟨w₀, hw₀, hmin⟩ := hC.exists_isMinOn hne hcont.continuousOn
    filter_upwards [Ioo_mem_nhdsGT (hpos w₀ hw₀)] with ε hε w hw
    exact hε.2.trans_le (hmin hw)
  have hsep : ∀ p : κ × κ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), p.1 ≠ p.2 →
      2 * ε < dist (b p.1 0, b p.1 1) (b p.2 0, b p.2 1) := fun p => by
    by_cases hp : p.1 = p.2
    · exact Eventually.of_forall fun ε h => absurd hp h
    · have hd : 0 < dist (b p.1 0, b p.1 1) (b p.2 0, b p.2 1) :=
        dist_pos.2 fun h => hp (hbinj h)
      filter_upwards [Ioo_mem_nhdsGT (half_pos hd)] with ε hε _
      linarith [hε.2]
  obtain ⟨ε, ⟨hεC, hεs⟩, hε⟩ :=
    (((eventually_all.2 hF).and (eventually_all.2 hsep)).and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε
  let χ : ∀ k, ContDiffBump ((b k 0, b k 1) : ℝ × ℝ) := fun k =>
    ⟨ε / 2, ε, half_pos hε0, half_lt_self hε0⟩
  set φ : ℝ → ℝ := fun u => Real.smoothTransition (2 - 2 * u / ε)
  have hφ : ContDiff ℝ ∞ φ :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const ε))
  have hφanti : Antitone φ := fun u v huv => Real.smoothTransition.monotone (by
    have : 2 * u / ε ≤ 2 * v / ε := by gcongr
    linarith)
  set g : (EuclideanSpace ℝ (Fin 3)) → ℝ := fun w => ∑ k, -(R * s k) *
      (χ k (w 0, w 1) * φ (s k * w 2))
  have hgs : ContDiff ℝ ∞ g := by
    refine ContDiff.sum fun k _ => contDiff_const.mul (ContDiff.mul ?_ ?_)
    · exact (χ k).contDiff.comp ((contDiff_piLp_apply (p := 2) (i := (0 : Fin 3))).prodMk
        (contDiff_piLp_apply (p := 2) (i := (1 : Fin 3))))
    · exact hφ.comp (contDiff_const.mul (contDiff_piLp_apply (p := 2) (i := (2 : Fin 3))))
  have hgm : ∀ w, Monotone fun z : ℝ => g (w + z • !₂[0, 0, 1]) := fun w z z' hz => by
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero,
      mul_one]
    have hn := mul_nonneg hR (χ k).nonneg (b := χ k (w 0, w 1))
    rcases hs k with h | h <;> rw [h]
    · have := mul_le_mul_of_nonneg_left (hφanti (show 1 * (w 2 + z) ≤ 1 * (w 2 + z') by
        linarith)) hn
      nlinarith
    · have := mul_le_mul_of_nonneg_left (hφanti (show -1 * (w 2 + z') ≤ -1 * (w 2 + z) by
        linarith)) hn
      nlinarith
  obtain ⟨hinj, hpos⟩ := injective_and_preserves_of_monotone hgs hgm
  set O : Set (EuclideanSpace ℝ (Fin 3)) := ⋂ k, {w | ε < F k w}
  refine ⟨fun w => w + g w • !₂[0, 0, 1], ball 0 (ε / 2), fun u => u - R * φ u,
    contDiff_id.add (hgs.smul contDiff_const), hinj, hpos, ⟨O, ?_, ?_, ?_⟩, isOpen_ball,
    mem_ball_self (half_pos hε0), contDiff_id.sub (contDiff_const.mul hφ), ?_,
    ⟨ε / 2, half_pos hε0, fun u hu => ?_⟩, ?_, ?_⟩
  · exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop)
  · exact fun w hw => mem_iInter.2 fun k => hεC k w hw
  · intro w hw
    have hz : g w = 0 := Finset.sum_eq_zero fun k _ => by
      have h := mem_iInter.1 hw k
      simp only [F, mem_ofPred_eq, lt_max_iff] at h
      rcases h with h | h | h
      · rw [(χ k).zero_of_le_dist
          (by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_of_le_left h.le)]
        ring
      · rw [(χ k).zero_of_le_dist (by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_of_le_right h.le)]
        ring
      · have h' : 2 - 2 * (s k * w 2) / ε ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ hε0]
          linarith
        simp only [φ, Real.smoothTransition.zero_of_nonpos h', mul_zero]
    simp [hz]
  · simp [φ, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num)]
  · have h' : 1 ≤ 2 - 2 * u / ε := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hε0]
      linarith
    simp [φ, Real.smoothTransition.one_of_one_le h']
  · intro u hu
    refine ⟨sub_le_self _ (mul_nonneg hR (Real.smoothTransition.nonneg _)), fun hR0 => ?_⟩
    have h1 : φ u ≤ 1 := Real.smoothTransition.le_one _
    nlinarith
  · intro k q hq u
    set w : (EuclideanSpace ℝ (Fin 3)) := b k + !₂[q.1, q.2, s k * u] with hw
    have hwk : ((w 0, w 1) : ℝ × ℝ) = (b k 0, b k 1) + q := by simp [hw, Prod.ext_iff]
    have hqn : ‖q‖ < ε / 2 := mem_ball_zero_iff.1 hq
    have hone : χ k (w 0, w 1) = 1 := (χ k).one_of_mem_closedBall (by
      rw [mem_closedBall, hwk, dist_self_add_left]
      exact hqn.le)
    have hother : ∀ j, j ≠ k → χ j (w 0, w 1) = 0 := fun j hj => (χ j).zero_of_le_dist (by
      show ε ≤ _
      have h1 := hεs (j, k) hj
      have h2 := dist_triangle (b j 0, b j 1) (w 0, w 1) (b k 0, b k 1)
      have h3 : dist ((w 0, w 1) : ℝ × ℝ) (b k 0, b k 1) = ‖q‖ := by
        rw [hwk, dist_self_add_left]
      have h4 := dist_comm ((w 0, w 1) : ℝ × ℝ) (b j 0, b j 1)
      simp only at h1
      linarith)
    have hw2 : w 2 = s k * u := by simp [hw, hb]
    have hss : s k * s k = 1 := by rcases hs k with h | h <;> simp [h]
    have hgw : g w = -(R * s k) * φ u := by
      refine (Finset.sum_eq_single k (fun j _ hj => by rw [hother j hj]; ring) (by simp)).trans ?_
      rw [hone, hw2, ← mul_assoc (s k), hss, one_mul, one_mul]
    show w + g w • !₂[0, 0, 1] = _
    rw [hgw, hw]
    ext l
    fin_cases l <;> simp; ring

end CGP.Bridge
