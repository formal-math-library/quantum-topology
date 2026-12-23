/-
The two circles that carry a full twist are linked and two concentric circles are not.
-/
import Canon.Lemmas.Analysis.GaussLinking.PathPairing
import Canon.Lemmas.Analysis.GaussLinking.Values
import Canon.Lemmas.Braid.GeometricIsotopy
import Canon.Lemmas.Braid.PairWinding
import Canon.Lemmas.Clasper.BraidCircles
import Canon.Lemmas.Knot.LinkingIntegral
import Canon.Lemmas.TangleSkeleton.Reparam

/-!
# The linking integral of a bent full twist

Two circles around the vertical axis that carry the full twist of two strands over half a turn
have a linking integral other than `0`, the value for two concentric circles.

## Main results

* `Knot.linkingIntegral_neg_neg`: the point reflection changes the sign of the linking integral.
* `Clasper.linkingIntegral_braidCircles_fullTwist_pos`: the two twisted circles are linked.
* `Clasper.linkingIntegral_braidCircles_nil`: two concentric circles are not.
-/

open Set Function GaussLinking Braid Braid.ClosedBraid

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The point reflection changes the sign of the linking integral. -/
theorem linkingIntegral_neg_neg (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    linkingIntegral (fun s => -c₁ s) (fun t => -c₂ t) = -linkingIntegral c₁ c₂ := by
  have key : ∀ a b d : ℝ × ℝ × ℝ,
      gaussIntegrand (-a) (-b) (-d) = -gaussIntegrand a b d := by
    intro a b d
    have h1 : det3 (-a) (-b) (-d) = -det3 a b d := by
      simp only [det3, Prod.fst_neg, Prod.snd_neg]
      ring
    rw [gaussIntegrand, gaussIntegrand, h1, dot3_neg_neg, neg_div]
  simp only [linkingIntegral, gaussLinking, map_neg, deriv.fun_neg]
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [← key]
  congr 1
  abel

end Knot

namespace GaussLinking

/-- **Deforming one closed curve with a fixed point.** The linking integral with a closed curve is
the same for two closed curves joined by a continuous deformation that fixes their point of
parameter `0` and avoids the other curve. -/
theorem gaussLinking_eq_of_homotopy {T : ℝ} (hT : 0 ≤ T) {c₀ c₁ K : ℝ → ℝ × ℝ × ℝ}
    (hK : ContDiff ℝ 1 K) (hp : Periodic K T) (h₀ : ContDiff ℝ 1 c₀) (h₁ : ContDiff ℝ 1 c₁)
    (H : ℝ → ℝ → ℝ × ℝ × ℝ) (hH : ContinuousOn (uncurry H) (Icc 0 1 ×ˢ Icc 0 T))
    (hH0 : ∀ t ∈ Icc (0:ℝ) T, H 0 t = c₀ t) (hH1 : ∀ t ∈ Icc (0:ℝ) T, H 1 t = c₁ t)
    (hend : ∀ u ∈ Icc (0:ℝ) 1, H u 0 = c₀ 0 ∧ H u T = c₀ T)
    (hne : ∀ u ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) T, ∀ s, H u t ≠ K s) :
    gaussLinking T c₀ K = gaussLinking T c₁ K := by
  have hkey : ∀ c : ℝ → ℝ × ℝ × ℝ, pathPairing T (fun v => c (T * v)) K = gaussLinking T c K := by
    intro c
    have hd : ∀ v, deriv (fun v => c (T * v)) v = T • deriv c (T * v) :=
      fun v => deriv_comp_mul_left T c v
    have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun s => ∫ u in (0:ℝ)..T, gaussIntegrand (deriv c s) (deriv K u) (c s - K u)) T
    simp only [mul_zero, mul_one, smul_eq_mul] at h
    simp only [pathPairing, hd, gaussIntegrand_smul_left, intervalIntegral.integral_const_mul]
    exact h
  have hmem : ∀ v ∈ Icc (0:ℝ) 1, T * v ∈ Icc (0:ℝ) T := fun v hv =>
    ⟨mul_nonneg hT hv.1, by nlinarith [hv.2]⟩
  rw [← hkey, ← hkey]
  exact pathPairing_eq_of_homotopy hT hK hp (h₀.comp (contDiff_const.mul contDiff_id))
    (h₁.comp (contDiff_const.mul contDiff_id)) (fun u v => H u (T * v))
    (hH.comp ((continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn)
      fun x hx => ⟨hx.1, hmem _ hx.2⟩)
    (fun v hv => hH0 _ (hmem v hv)) (fun v hv => hH1 _ (hmem v hv))
    (fun u hu => by simpa using hend u hu) fun u hu v hv => hne u hu _ (hmem v hv)

end GaussLinking

namespace Clasper

/-- A deformation, fixed at the angle `0`, of the radius and height of a closed curve that winds
once around the axis, avoiding those of another such curve at every angle, keeps the linking
integral of the two curves. -/
theorem linkingIntegral_cyl_eq_of_homotopy {P Q Q' : ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P)
    (hQ : ContDiff ℝ ∞ Q) (hQ' : ContDiff ℝ ∞ Q') (hPp : Periodic P (2 * Real.pi))
    (hP0 : ∀ t, 0 < (P t).1) (F : ℝ → ℝ → ℝ × ℝ) (hF : Continuous (uncurry F))
    (hF0 : ∀ t ∈ Icc (0:ℝ) (2 * Real.pi), F 0 t = Q t)
    (hF1 : ∀ t ∈ Icc (0:ℝ) (2 * Real.pi), F 1 t = Q' t)
    (hFe : ∀ u ∈ Icc (0:ℝ) 1, F u 0 = Q 0 ∧ F u (2 * Real.pi) = Q (2 * Real.pi))
    (hFr : ∀ u ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) (2 * Real.pi), 0 < (F u t).1)
    (hFP : ∀ u ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) (2 * Real.pi), F u t ≠ P t) :
    Knot.linkingIntegral (fun t => cyl (Q t) t) (fun t => cyl (P t) t) =
      Knot.linkingIntegral (fun t => cyl (Q' t) t) (fun t => cyl (P t) t) := by
  have hc : ∀ {R : ℝ → ℝ × ℝ}, ContDiff ℝ ∞ R →
      ContDiff ℝ 1 fun t => Knot.coords3 (cyl (R t) t) := fun hR =>
    Knot.coords3.contDiff.comp ((contDiff_cyl hR contDiff_id).of_le ENat.LEInfty.out)
  refine gaussLinking_eq_of_homotopy (by positivity) (hc hP) (fun t => ?_) (hc hQ) (hc hQ')
    (fun u t => Knot.coords3 (cyl (F u t) t)) ?_ (fun t ht => by simp only [hF0 t ht])
    (fun t ht => by simp only [hF1 t ht])
    (fun u hu => by simp only [(hFe u hu).1, (hFe u hu).2, and_self]) fun u hu t ht s e => ?_
  · simp only [hPp t]
    simpa using congrArg Knot.coords3 (cyl_add_int_mul_two_pi (P t) t 1)
  · have hcyl : Continuous fun x : (ℝ × ℝ) × ℝ => cyl x.1 x.2 :=
      (contDiff_cyl contDiff_fst contDiff_snd).continuous
    exact (Knot.coords3.continuous.comp (hcyl.comp (hF.prodMk continuous_snd))).continuousOn
  · obtain ⟨he, m, hm⟩ :=
      cyl_eq_cyl (hFr u hu t ht) (hP0 s) (Knot.coords3_injective e)
    refine hFP u hu t ht ?_
    rw [he, show t = s + m * (2 * Real.pi) by linarith]
    exact (hPp.int_mul m s).symm

/-- On two strands the two strands stay opposite to each other about the point `1/2`. -/
theorem strand_zero_add_strand_one (w : List (Fin (2 - 1) × Bool)) (t : ℝ) :
    strand w (0 : Fin 2) t + strand w (1 : Fin 2) t = 1 := by
  induction w generalizing t with
  | nil =>
    show ((0 : Fin 2).val : ℂ) + ((1 : Fin 2).val : ℂ) = 1
    simp
  | cons a w ih =>
    have ha : a.1.val = 0 := by
      have := a.1.isLt
      omega
    rcases le_total t 1 with ht | ht
    · rw [strand_cons_of_le a w _ ht, strand_cons_of_le a w _ ht,
        halfTurn_right a (k := (1 : Fin 2)) (by rw [ha]; rfl),
        halfTurn_left a (k := (0 : Fin 2)) (by rw [ha]; rfl), ha]
      push_cast
      ring
    · have h1 : BraidGroup.adjSwap 2 a.1 (1 : Fin 2) = 0 :=
        Fin.ext (by rw [adjSwap_val_right a.1 (k := (1 : Fin 2)) (by rw [ha]; rfl), ha]; rfl)
      have h0 : BraidGroup.adjSwap 2 a.1 (0 : Fin 2) = 1 :=
        Fin.ext (by rw [adjSwap_val_left a.1 (k := (0 : Fin 2)) (by rw [ha]; rfl), ha]; rfl)
      rw [strand_cons_of_one_le a w _ ht, strand_cons_of_one_le a w _ ht, h1, h0, add_comm]
      exact ih _

/-- **The full twist links the two circles.** The two circles around the axis that contain the
full twist of two strands, bent over half a turn, have a positive linking integral. -/
theorem linkingIntegral_braidCircles_fullTwist_pos :
    0 < Knot.linkingIntegral
        (braidCircles ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
          (strandPerm_pair 0 true true) 0)
        (braidCircles ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
          (strandPerm_pair 0 true true) 1) := by
  have hpi := Real.pi_pos
  set w : List (Fin (2 - 1) × Bool) := [(0, true), (0, true)] with hw_def
  have hw : strandPerm w = 1 := strandPerm_pair 0 true true
  -- the angle of rotation of the strands over a turn
  let θ : ℝ → ℝ := fun t => twistAngle w (w.length * (t / Real.pi))
  have hθc : Continuous θ := (continuous_twistAngle w).comp (by fun_prop)
  have hθ0 : θ 0 = 0 := by simp [θ, twistAngle_of_nonpos]
  have hθ1 : θ (2 * Real.pi) = -(2 * Real.pi) := by
    have hd : 2 * Real.pi / Real.pi = 2 := by field_simp
    have hl : (w.length : ℝ) = 2 := by simp [hw_def]
    simp only [θ, hd]
    rw [twistAngle_of_length_le w (by rw [hl]; norm_num)]
    simp [hw_def]
    ring
  let P : Fin 2 → ℝ → ℝ × ℝ := fun k => halfTurnStrand w k
  have hP : ∀ t ∈ Icc (0:ℝ) (2 * Real.pi),
      P 0 t = (Real.exp ((Real.cos (θ t) - 1) / 2), Real.sin (θ t) / 2) ∧
        P 1 t = (Real.exp ((-1 - Real.cos (θ t)) / 2), -Real.sin (θ t) / 2) := by
    intro t ht
    have hd := strand_one_sub_strand_zero w (w.length * (t / Real.pi))
    have hs := strand_zero_add_strand_one w (w.length * (t / Real.pi))
    have hdr := congrArg Complex.re hd
    have hdi := congrArg Complex.im hd
    have hsr := congrArg Complex.re hs
    have hsi := congrArg Complex.im hs
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re,
      Complex.one_im] at hdr hdi hsr hsi
    simp only [P, halfTurnStrand_of_mem_Icc w _ ht, θ, Prod.mk.injEq]
    refine ⟨⟨congrArg Real.exp ?_, ?_⟩, congrArg Real.exp ?_, ?_⟩ <;> linarith
  have hPc : ∀ k, ContDiff ℝ ∞ (P k) := fun k => contDiff_halfTurnStrand w k
  have hPp : ∀ k, Periodic (P k) (2 * Real.pi) := fun k => halfTurnStrand_add_two_pi hw k
  have hPpos : ∀ k t, 0 < (P k t).1 := fun k t => halfTurnStrand_fst_pos w k t
  -- the second curve pushed out to the radius `(3 - cos θ) / 4` around the centre
  let S : ℝ → ℝ × ℝ := fun φ => (Real.exp (-1 / 2 - (3 - Real.cos φ) / 4 * Real.cos φ),
    -((3 - Real.cos φ) / 4 * Real.sin φ))
  let P' : ℝ → ℝ × ℝ := fun t => (Real.exp (-1 / 2 + (2 + Real.log (P 1 t).1) *
    (Real.log (P 1 t).1 + 1 / 2)), (2 + Real.log (P 1 t).1) * (P 1 t).2)
  have hlogc : ContDiff ℝ ∞ fun t => Real.log (P 1 t).1 :=
    (hPc 1).fst.log fun t => (hPpos 1 t).ne'
  have hP'c : ContDiff ℝ ∞ P' :=
    ((contDiff_const.add ((contDiff_const.add hlogc).mul (hlogc.add contDiff_const))).exp).prodMk
      ((contDiff_const.add hlogc).mul (hPc 1).snd)
  have hP'p : Periodic P' (2 * Real.pi) := fun t => by simp only [P', hPp 1 t]
  have hP' : ∀ t ∈ Icc (0:ℝ) (2 * Real.pi), P' t = S (θ t) := by
    intro t ht
    simp only [P', S, (hP t ht).2, Real.log_exp, Prod.mk.injEq]
    exact ⟨congrArg Real.exp (by ring), by ring⟩
  let axis : ℝ → ℝ × ℝ := fun _ => (1, 0)
  let ε : ℝ := 1 - Real.exp (-1)
  let Q : ℝ → ℝ × ℝ := fun t => (1 - ε * Real.cos t, ε * Real.sin t)
  have he : 0 < Real.exp (-1) ∧ Real.exp (-1) < 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by norm_num)⟩
  have hε : 0 < ε ∧ ε < 1 := ⟨sub_pos.2 he.2, sub_lt_self _ he.1⟩
  have hQc : ContDiff ℝ ∞ Q :=
    (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)).prodMk
      (contDiff_const.mul Real.contDiff_sin)
  have hQpos : ∀ t, 0 < (Q t).1 := fun t => by
    have := mul_le_mul_of_nonneg_left (Real.cos_le_one t) hε.1.le
    show 0 < 1 - ε * Real.cos t
    linarith [hε.2]
  have hSpos : ∀ φ, 0 < (S φ).1 := fun φ => Real.exp_pos _
  have hmem : (0:ℝ) ∈ Icc (0:ℝ) (2 * Real.pi) ∧ 2 * Real.pi ∈ Icc (0:ℝ) (2 * Real.pi) :=
    ⟨⟨le_rfl, by positivity⟩, by positivity, le_rfl⟩
  have hρ : ∀ φ, 1 / 2 ≤ (3 - Real.cos φ) / 4 := fun φ => by linarith [Real.cos_le_one φ]
  have hsc : ∀ {φ}, Real.sin φ = 0 → Real.cos φ = 1 ∨ Real.cos φ = -1 := fun h =>
    Real.sin_eq_zero_iff_cos_eq.1 h
  -- first step: the second circle moves out
  have s1 : Knot.linkingIntegral (fun t => cyl (P 1 t) t) (fun t => cyl (P 0 t) t) =
      Knot.linkingIntegral (fun t => cyl (P' t) t) (fun t => cyl (P 0 t) t) := by
    refine linkingIntegral_cyl_eq_of_homotopy (hPc 0) (hPc 1) hP'c (hPp 0) (hPpos 0)
      (fun u t => (Real.exp (-1 / 2 - ((1 - u) / 2 + u * ((3 - Real.cos (θ t)) / 4)) *
          Real.cos (θ t)),
        -(((1 - u) / 2 + u * ((3 - Real.cos (θ t)) / 4)) * Real.sin (θ t))))
      (by fun_prop) (fun t ht => ?_) (fun t ht => ?_) (fun u _ => ?_) (fun u _ t _ => Real.exp_pos _)
      fun u hu t ht e => ?_
    · rw [(hP t ht).2]
      simp only [Prod.mk.injEq]
      exact ⟨congrArg Real.exp (by ring), by ring⟩
    · simp [hP' t ht, S]
    · rw [(hP 0 hmem.1).2, (hP _ hmem.2).2, hθ0, hθ1]
      simp only [Real.cos_neg, Real.cos_two_pi, Real.cos_zero, Real.sin_neg, Real.sin_two_pi,
        Real.sin_zero, Prod.mk.injEq]
      refine ⟨⟨congrArg Real.exp ?_, ?_⟩, congrArg Real.exp ?_, ?_⟩ <;> ring
    · rw [(hP t ht).1] at e
      simp only [Prod.mk.injEq, Real.exp_eq_exp] at e
      have hr : (0:ℝ) < 1 / 2 + ((1 - u) / 2 + u * ((3 - Real.cos (θ t)) / 4)) := by
        nlinarith [mul_le_mul_of_nonneg_left (hρ (θ t)) hu.1]
      have e1 := (mul_eq_zero.1 (show (1 / 2 + ((1 - u) / 2 + u * ((3 - Real.cos (θ t)) / 4))) *
        Real.cos (θ t) = 0 by linarith [e.1])).resolve_left hr.ne'
      have e2 := (mul_eq_zero.1 (show (1 / 2 + ((1 - u) / 2 + u * ((3 - Real.cos (θ t)) / 4))) *
        Real.sin (θ t) = 0 by linarith [e.2])).resolve_left hr.ne'
      have := Real.sin_sq_add_cos_sq (θ t)
      rw [e1, e2] at this
      norm_num at this
  -- second step: the first circle shrinks to the unit circle
  have s2 : Knot.linkingIntegral (fun t => cyl (P 0 t) t) (fun t => cyl (P' t) t) =
      Knot.linkingIntegral (fun t => cyl (axis t) t) (fun t => cyl (P' t) t) := by
    refine linkingIntegral_cyl_eq_of_homotopy hP'c (hPc 0) contDiff_const hP'p
      (fun t => Real.exp_pos _)
      (fun u t => (Real.exp ((1 - u) * ((Real.cos (θ t) - 1) / 2)),
        (1 - u) * (Real.sin (θ t) / 2)))
      (by fun_prop) (fun t ht => ?_) (fun t _ => ?_) (fun u _ => ?_) (fun u _ t _ => Real.exp_pos _)
      fun u hu t ht e => ?_
    · simp [(hP t ht).1]
    · simp [axis]
    · rw [(hP 0 hmem.1).1, (hP _ hmem.2).1, hθ0, hθ1]
      simp
    · rw [hP' t ht] at e
      simp only [S, Prod.mk.injEq, Real.exp_eq_exp] at e
      have hr : (0:ℝ) < (1 - u) / 2 + (3 - Real.cos (θ t)) / 4 := by linarith [hρ (θ t), hu.2]
      have e2 := (mul_eq_zero.1 (show ((1 - u) / 2 + (3 - Real.cos (θ t)) / 4) *
        Real.sin (θ t) = 0 by linarith [e.2])).resolve_left hr.ne'
      rcases hsc e2 with hcs | hcs <;> rw [hcs] at e <;> linarith [e.1, hu.1, hu.2]
  -- third step: the second circle becomes the twisted circle
  have s3 : Knot.linkingIntegral (fun t => cyl (P' t) t) (fun t => cyl (axis t) t) =
      Knot.linkingIntegral (fun t => cyl (Q t) t) (fun t => cyl (axis t) t) := by
    let α : ℝ → ℝ := fun u => min (2 * u) 1
    let β : ℝ → ℝ := fun u => max (2 * u - 1) 0
    refine linkingIntegral_cyl_eq_of_homotopy contDiff_const hP'c hQc (fun _ => rfl)
      (fun _ => one_pos)
      (fun u t => ((1 - β u) * (S ((1 - α u) * θ t + α u * -t)).1 + β u * (Q t).1,
        (1 - β u) * (S ((1 - α u) * θ t + α u * -t)).2 + β u * (Q t).2))
      (by simp only [S, Q, α, β]; fun_prop) (fun t ht => ?_) (fun t _ => ?_) (fun u _ => ?_)
      (fun u hu t _ => ?_) fun u hu t _ e => ?_
    · simp [α, β, hP' t ht]
    · norm_num [α, β, Q]
    · have hQ0 : Q 0 = S 0 := by
        simp only [Q, S, ε, Real.cos_zero, Real.sin_zero, Prod.mk.injEq]
        exact ⟨by norm_num, by ring⟩
      have hS : S (-(2 * Real.pi)) = S 0 := by simp [S]
      have hQ1 : Q (2 * Real.pi) = S 0 := by rw [← hQ0]; simp [Q]
      rw [hP' 0 hmem.1, hP' _ hmem.2, hθ0, hθ1, hS, hQ0, hQ1]
      rw [show (1 - α u) * (0:ℝ) + α u * -0 = 0 by ring,
        show (1 - α u) * -(2 * Real.pi) + α u * -(2 * Real.pi) = -(2 * Real.pi) by ring, hS]
      constructor <;> refine Prod.ext ?_ ?_ <;> simp only <;> ring
    all_goals
      have hβ : β u ∈ Icc (0:ℝ) 1 := ⟨le_max_right _ _, max_le (by linarith [hu.2]) zero_le_one⟩
    · have h1 := hQpos t
      have h2 := hSpos ((1 - α u) * θ t + α u * -t)
      show 0 < (1 - β u) * _ + β u * _
      rcases hβ.1.eq_or_lt with h | h
      · rw [← h]
        linarith
      · nlinarith [mul_pos h h1, mul_nonneg (sub_nonneg.2 hβ.2) h2.le]
    · simp only [S, Q, axis, Prod.mk.injEq] at e
      by_cases hα : (2 * u) ≤ 1
      · have hb0 : β u = 0 := max_eq_right (by linarith)
        rw [hb0] at e
        obtain ⟨e1, e2⟩ := e
        simp only [sub_zero, one_mul, zero_mul, add_zero, Real.exp_eq_one_iff] at e1 e2
        set φ := (1 - α u) * θ t + α u * -t
        have hs0 : Real.sin φ = 0 :=
          (mul_eq_zero.1 (neg_eq_zero.1 e2)).resolve_left (by linarith [hρ φ])
        rcases hsc hs0 with hcs | hcs <;> rw [hcs] at e1 <;> norm_num at e1
      · have hα1 : α u = 1 := min_eq_right (not_le.1 hα).le
        rw [hα1, show (1 - (1:ℝ)) * θ t + 1 * -t = -t by ring] at e
        simp only [Real.cos_neg, Real.sin_neg] at e
        obtain ⟨e1, e2⟩ := e
        have hr : (0:ℝ) < (1 - β u) * ((3 - Real.cos t) / 4) + β u * ε := by
          rcases hβ.1.eq_or_lt with h | h
          · rw [← h]
            linarith [hρ t]
          · nlinarith [mul_pos h hε.1,
              mul_nonneg (sub_nonneg.2 hβ.2) (show (0:ℝ) ≤ (3 - Real.cos t) / 4 by linarith [hρ t])]
        have hs0 : Real.sin t = 0 := (mul_eq_zero.1 (show
          ((1 - β u) * ((3 - Real.cos t) / 4) + β u * ε) * Real.sin t = 0 by linarith)).resolve_left
          hr.ne'
        rcases hsc hs0 with hcs | hcs
        · rw [hcs, show -1 / 2 - (3 - 1) / 4 * (1:ℝ) = -1 by norm_num] at e1
          simp only [ε] at e1
          nlinarith [he.2]
        · rw [hcs] at e1
          have h1 : 1 < Real.exp (-1 / 2 - (3 - -1) / 4 * -1) :=
            Real.one_lt_exp_iff.2 (by norm_num)
          rcases hβ.1.eq_or_lt with h | h
          · rw [← h] at e1
            linarith
          · nlinarith [mul_pos h hε.1, mul_nonneg (sub_nonneg.2 hβ.2) (sub_nonneg.2 h1.le)]
  -- the twisted circle is the point reflection of the standard one
  have hu : ∀ t, cyl (axis t) t = -Knot.unknotCurve (t + Real.pi) := fun t => by
    ext j
    fin_cases j <;> simp [cyl, axis, Knot.unknotCurve]
  have hq : ∀ t, cyl (Q t) t = -Knot.twistedCurve ε (t + Real.pi) := fun t => by
    ext j
    fin_cases j <;> simp [cyl, Q, Knot.twistedCurve, sub_eq_add_neg]
  have hsmooth : ∀ {R : ℝ → ℝ × ℝ}, ContDiff ℝ ∞ R →
      ContDiff ℝ 1 fun t => cyl (R t) t := fun hR =>
    (contDiff_cyl hR contDiff_id).of_le ENat.LEInfty.out
  have ne01 : ∀ s t, cyl (P 0 s) s ≠ cyl (P 1 t) t := fun s t e =>
    absurd ((braidCircles w hw).injective (i := 0) (j := 1) e).1 (by decide)
  have neP' : ∀ {R : ℝ → ℝ × ℝ}, (∀ t, 0 < (R t).1) → Periodic R (2 * Real.pi) →
      (∀ t ∈ Icc (0:ℝ) (2 * Real.pi), R t ≠ P' t) → ∀ s t, cyl (R s) s ≠ cyl (P' t) t := by
    intro R hR hRp hne s t e
    obtain ⟨he', m, hm⟩ := cyl_eq_cyl (hR s) (Real.exp_pos _) e
    obtain ⟨t', k, h0, h1, rfl⟩ := exists_eq_add_int_mul_two_pi t
    have hs : R s = R t' := by
      rw [show s = t' + (m + k : ℤ) * (2 * Real.pi) by push_cast; linarith]
      exact hRp.int_mul _ t'
    exact hne t' ⟨h0, h1.le⟩ (hs.symm.trans (he'.trans (hP'p.int_mul k t')))
  have neA : ∀ s t, cyl (axis s) s ≠ cyl (P' t) t := by
    refine neP' (fun _ => one_pos) (fun _ => rfl) fun t ht e => ?_
    rw [hP' t ht] at e
    simp only [axis, S, Prod.mk.injEq, eq_comm (a := (1:ℝ)), Real.exp_eq_one_iff] at e
    have hs0 : Real.sin (θ t) = 0 :=
      (mul_eq_zero.1 (neg_eq_zero.1 e.2.symm)).resolve_left (by linarith [hρ (θ t)])
    rcases hsc hs0 with hcs | hcs <;> rw [hcs] at e <;> linarith [e.1]
  have ne0' : ∀ s t, cyl (P 0 s) s ≠ cyl (P' t) t := by
    refine neP' (hPpos 0) (hPp 0) fun t ht e => ?_
    rw [(hP t ht).1, hP' t ht] at e
    simp only [S, Prod.mk.injEq, Real.exp_eq_exp] at e
    have hr : (0:ℝ) < 1 / 2 + (3 - Real.cos (θ t)) / 4 := by linarith [hρ (θ t)]
    have e2 := (mul_eq_zero.1 (show (1 / 2 + (3 - Real.cos (θ t)) / 4) * Real.sin (θ t) = 0 by
      linarith [e.2])).resolve_left hr.ne'
    rcases hsc e2 with hcs | hcs <;> rw [hcs] at e <;> linarith [e.1]
  have hU : ContDiff ℝ 2 Knot.unknotCurve := Knot.contDiff_unknotCurve.of_le ENat.LEInfty.out
  have hT : ContDiff ℝ 2 (Knot.twistedCurve ε) :=
    ((Knot.contDiff_twistedCurve (e := fun _ => ε) contDiff_const).comp
      ((contDiff_const (c := (0:ℝ))).prodMk contDiff_id)).of_le ENat.LEInfty.out
  have key : Knot.linkingIntegral (braidCircles w hw 0) (braidCircles w hw 1) =
      Knot.linkingIntegral (fun t => cyl (Q t) t) (fun t => cyl (axis t) t) :=
    (Knot.linkingIntegral_symm (hsmooth (hPc 0)) (hsmooth (hPc 1)) ne01).trans <|
      (s1.trans (Knot.linkingIntegral_symm (hsmooth (hPc 0)) (hsmooth hP'c) ne0').symm).trans <|
        (s2.trans (Knot.linkingIntegral_symm (hsmooth contDiff_const) (hsmooth hP'c) neA)).trans s3
  rw [key]
  simp only [hu, hq, Knot.linkingIntegral_neg_neg]
  rw [Knot.linkingIntegral_comp_comp (θ₁ := fun t => t + Real.pi) (θ₂ := fun t => t + Real.pi)
      hT hU (Knot.periodic_twistedCurve ε) Knot.periodic_unknotCurve
      (fun s t e => Knot.unknotCurve_ne_twistedCurve hε.1 (by linarith [hε.2]) t s e.symm)
      (contDiff_id.add contDiff_const) (contDiff_id.add contDiff_const)
      (fun t => by ring) (fun t => by ring),
    Knot.linkingIntegral_symm (hT.of_le one_le_two) (hU.of_le one_le_two)
      fun s t e => Knot.unknotCurve_ne_twistedCurve hε.1 (by linarith [hε.2]) t s e.symm]
  exact neg_pos.2 (Knot.linkingIntegral_unknotCurve_twistedCurve_neg hε.1 hε.2.le)

/-- Two concentric circles have linking integral `0`. -/
theorem linkingIntegral_braidCircles_nil (j l : Fin 2) :
    Knot.linkingIntegral (braidCircles ([] : List (Fin (2 - 1) × Bool)) strandPerm_nil j)
      (braidCircles ([] : List (Fin (2 - 1) × Bool)) strandPerm_nil l) = 0 :=
  GaussLinking.gaussLinking_eq_zero_of_coplanar (k := 0)
    (fun s => by
      rw [braidCircles_nil_apply, Knot.coords3_apply]
      rfl)
    (fun s => by
      rw [braidCircles_nil_apply, Knot.coords3_apply]
      rfl)

end Clasper
