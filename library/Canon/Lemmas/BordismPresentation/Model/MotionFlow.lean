/-
Moving finitely many discs of the plane along smooth paths, with a parameter.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Surface.PlanarHalfTwist

/-!
# Isotopies of the plane which follow moving discs

A smooth family of paths of finitely many separated points of the plane is followed by a smooth
family of isotopies of the plane: each small disc about one of the points is translated along its
path, the points outside a large disc are fixed, and so is everything at the parameters at which
the paths do not move.  The isotopies are the flows of the velocities of the points, cut off near
the discs.

## Main results

* `BordismPresentation.Motion.exists_following`: the family of isotopies.
-/

open Set Metric
open scoped ContDiff NNReal ComplexConjugate

noncomputable section

namespace BordismPresentation.Motion

/-- A smooth family of points moving in time `q.1`, with the parameter `q.2`, whose discs of
radius `d` are disjoint and lie in the disc of radius `R` about the origin, is followed by
isotopies of the plane, up to the time `1` and for parameters between `0` and `1`: they start at
the identity, fix the points of norm at least `R`, translate the discs of radius `a < d` along
the paths, are the identity at the parameters at which no point moves, and commute with complex
conjugation if all the points are real. -/
theorem exists_following {ι : Type*} [Fintype ι] (c : ι → ℝ × ℝ → ℂ)
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) {a d R : ℝ} (ha : 0 ≤ a) (hd : a < d)
    (hsep : ∀ i j, i ≠ j → ∀ q, 2 * d ≤ ‖c i q - c j q‖) (hin : ∀ i q, ‖c i q‖ + d ≤ R) :
    ∃ Φ Ψ : (ℝ × ℝ) × ℂ → ℂ, ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, ∀ z,
        Ψ ((s, r), Φ ((s, r), z)) = z ∧ Φ ((s, r), Ψ ((s, r), z)) = z) ∧
      (∀ r z, Φ ((0, r), z) = z) ∧
      (∀ q z, R ≤ ‖z‖ → Φ (q, z) = z ∧ Ψ (q, z) = z) ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, ∀ v : ℂ, ‖v‖ ≤ a →
        Φ ((s, r), c i (0, r) + v) = c i (s, r) + v) ∧
      (∀ r, (∀ i u, c i (u, r) = c i (0, r)) → ∀ s z, Φ ((s, r), z) = z) ∧
      ((∀ i q, conj (c i q) = c i q) → ∀ q z, Φ (q, conj z) = conj (Φ (q, z))) := by
  classical
  have hd0 : 0 < d := ha.trans_lt hd
  -- the velocities, cut off near the discs
  let dc : ι → ℝ × ℝ → ℂ := fun i q => fderiv ℝ (c i) q (1, 0)
  have hdc : ∀ i, ContDiff ℝ ∞ (dc i) := fun i =>
    ((hc i).fderiv_right (by simp)).clm_apply contDiff_const
  have hderiv : ∀ i (r t : ℝ), HasDerivAt (fun u => c i (u, r)) (dc i (t, r)) t := fun i r t =>
    ((hc i).differentiable (by simp) (t, r)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t r))
  let cut : ι → (ℝ × ℝ) × ℂ → ℝ := fun i p =>
    Surface.PlanarHalfTwist.cutoff (a ^ 2) (d ^ 2) (‖p.2 - c i p.1‖ ^ 2)
  let V : (ℝ × ℝ) × ℂ → ℂ := fun p => ∑ i, cut i p • dc i p.1
  have hsq : a ^ 2 < d ^ 2 := pow_lt_pow_left₀ hd ha (by norm_num)
  have hcut0 : ∀ i p, d ≤ ‖p.2 - c i p.1‖ → cut i p = 0 := fun i p h =>
    Surface.PlanarHalfTwist.cutoff_of_ge hsq (pow_le_pow_left₀ hd0.le h 2)
  have hVout : ∀ (p : (ℝ × ℝ) × ℂ), R ≤ ‖p.2‖ → V p = 0 := fun p hp =>
    Finset.sum_eq_zero fun i _ => by
      rw [hcut0 i p (by linarith [norm_sub_norm_le p.2 (c i p.1), hin i p.1]), zero_smul]
  have hVdisc : ∀ i q v, ‖v‖ ≤ a → V (q, c i q + v) = dc i q := fun i q v hv => by
    refine (Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)).trans ?_
    · rw [hcut0 j _ ?_, zero_smul]
      have h1 := hsep j i hj q
      rw [norm_sub_rev] at h1
      have h2 := norm_le_add_norm_add (c i q - c j q) v
      rw [show c i q + v - c j q = c i q - c j q + v by ring]
      linarith
    · rw [show cut i (q, c i q + v) = 1 from Surface.PlanarHalfTwist.cutoff_of_le hsq (by
        simpa using pow_le_pow_left₀ (norm_nonneg v) hv 2), one_smul]
  -- the field on times, parameters and points
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨3, 4, by norm_num, by norm_num⟩
  let β : ℂ → ℝ := fun z =>
    Surface.PlanarHalfTwist.cutoff ((|R| + 1) ^ 2) ((|R| + 2) ^ 2) (‖z‖ ^ 2)
  have hR2 : (|R| + 1) ^ 2 < (|R| + 2) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
  have hb : ∀ s r : ℝ, |s| ≤ 3 → |r| ≤ 3 → b (s, r) = 1 := fun s r hs hr =>
    b.one_of_mem_closedBall (by simp [b, Prod.norm_def, hs, hr])
  have hβ : ∀ z : ℂ, ‖z‖ ≤ |R| + 1 → β z = 1 := fun z hz =>
    Surface.PlanarHalfTwist.cutoff_of_le hR2 (pow_le_pow_left₀ (norm_nonneg z) hz 2)
  have hβc : ContDiff ℝ ∞ β :=
    (Surface.PlanarHalfTwist.contDiff_cutoff _ _).comp (contDiff_norm_sq ℝ)
  let W : (ℝ × ℝ) × ℂ → (ℝ × ℝ) × ℂ := fun p => b p.1 • ((β p.2, 0), V p)
  have hW : ContDiff ℝ ∞ W := by
    have hV : ContDiff ℝ ∞ V := ContDiff.sum fun i _ =>
      ((Surface.PlanarHalfTwist.contDiff_cutoff _ _).comp
        ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub ((hc i).comp contDiff_fst)))).smul
          ((hdc i).comp contDiff_fst)
    exact (b.contDiff.comp contDiff_fst).smul
      (((hβc.comp contDiff_snd).prodMk contDiff_const).prodMk hV)
  have hWs : HasCompactSupport W := by
    refine HasCompactSupport.of_support_subset_isCompact
      (IsCompact.prod b.hasCompactSupport (isCompact_closedBall (0 : ℂ) (|R| + 2))) fun p hp => ?_
    by_contra hmem
    apply hp
    rw [mem_prod, not_and_or] at hmem
    rcases hmem with h | h
    · simp [W, image_eq_zero_of_notMem_tsupport h]
    · have h1 : β p.2 = 0 := by
        rw [mem_closedBall, dist_zero_right, not_le] at h
        exact Surface.PlanarHalfTwist.cutoff_of_ge hR2
          (pow_le_pow_left₀ (by positivity) h.le 2)
      have h2 : R ≤ ‖p.2‖ := by
        by_contra hlt
        have := hβ p.2 (by linarith [le_abs_self R, not_le.1 hlt])
        rw [h1] at this
        exact zero_ne_one this
      simp [W, h1, hVout p h2]
  obtain ⟨Θ, hΘc, hΘ0, hΘd, hΘadd, -⟩ := SmoothFlow.exists_contDiff_flow hW hWs
  obtain ⟨K, C, hK, hC⟩ := SmoothFlow.exists_lipschitzWith_bound (hW.of_le (by simp)) hWs
  -- the parameter never changes
  have hpar : ∀ p t, (Θ t p).1.2 = p.1.2 := fun p t => by
    have hd' : ∀ u, HasDerivAt (fun x => (Θ x p).1.2) 0 u := fun u => by
      have h := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℂ)).hasFDerivAt.comp_hasDerivAt u (hΘd u p))
      simpa [W, Function.comp_def] using h
    have h := is_const_of_deriv_eq_zero (fun u => (hd' u).differentiableAt)
      (fun u => (hd' u).deriv) t 0
    simpa [hΘ0] using h
  -- a point at which the cut-off velocities vanish at all times stays
  have hstay : ∀ p, (∀ u : ℝ, V ((u, p.1.2), p.2) = 0) → ∀ t, (Θ t p).2 = p.2 := by
    intro p hp t
    let v : ℝ → ℂ → ℂ := fun u z => (W ((Θ u p).1, z)).2
    have hv : ∀ u, LipschitzWith K (v u) := fun u => by
      have h := LipschitzWith.prod_snd.comp (hK.comp (LipschitzWith.prodMk_left (Θ u p).1))
      simpa [v, Function.comp_def] using h
    have h1 : LipschitzFlow.IsSol v fun u => (Θ u p).2 := fun u => (hΘd u p).snd
    have h2 : LipschitzFlow.IsSol v fun _ => p.2 := fun u => by
      have e : v u p.2 = 0 := by
        have := hp (Θ u p).1.1
        rw [← hpar p u] at this
        simp [v, W, this]
      rw [e]
      exact hasDerivAt_const u p.2
    exact congrFun (h1.eq_of_eq hv h2 (s := 0) (by simp [hΘ0])) t
  have hout : ∀ p : (ℝ × ℝ) × ℂ, R ≤ ‖p.2‖ → ∀ t, (Θ t p).2 = p.2 := fun p hp =>
    hstay p fun u => hVout _ hp
  -- inside, the time goes at speed one
  have htime : ∀ (s r : ℝ) z, |s| ≤ 1 → |r| ≤ 1 → ‖z‖ < R → ∀ t, |t| ≤ 1 →
      (Θ t ((s, r), z)).1 = (s + t, r) := by
    intro s r z hs hr hz t ht
    set p : (ℝ × ℝ) × ℂ := ((s, r), z) with hp
    have hlt : ∀ u, ‖(Θ u p).2‖ < R := fun u => by
      by_contra h
      have h1 := hout (Θ u p) (not_lt.1 h) (-u)
      rw [← hΘadd, neg_add_cancel, hΘ0] at h1
      rw [← h1] at h
      exact h hz
    have hβ1 : ∀ u, β (Θ u p).2 = 1 := fun u =>
      hβ _ (by linarith [hlt u, le_abs_self R])
    have hd' : ∀ u, HasDerivAt (fun x => (Θ x p).1.1) (b (Θ u p).1) u := fun u => by
      have h := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℂ)).hasFDerivAt.comp_hasDerivAt u (hΘd u p))
      simpa [W, hβ1 u, Function.comp_def] using h
    have hnear : ∀ u, |u| ≤ 1 → b (Θ u p).1 = 1 := fun u hu => by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
        (fun x _ => (hd' x).hasDerivWithinAt)
        (fun x _ => by rw [Real.norm_of_nonneg b.nonneg]; exact b.le_one)
        convex_univ (mem_univ 0) (mem_univ u)
      simp only [hΘ0, sub_zero, one_mul, Real.norm_eq_abs, hp] at h
      refine hb _ _ ?_ (by rw [hpar]; linarith)
      have := abs_sub_abs_le_abs_sub (Θ u p).1.1 s
      linarith
    have hI : ∀ u ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt (fun x => (Θ x p).1.1 - x) 0 (Icc (-1) 1) u :=
      fun u hu => by
        have h := (hd' u).sub (hasDerivAt_id u)
        rw [hnear u (abs_le.2 hu), sub_self] at h
        exact h.hasDerivWithinAt
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hI
      (fun _ _ => by simp) (convex_Icc _ _) (show (0 : ℝ) ∈ Icc (-1) 1 by simp) (abs_le.1 ht)
    simp only [hΘ0, sub_zero, zero_mul, norm_le_zero_iff, hp] at h
    exact Prod.ext (by linarith) (hpar p t)
  have habs : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → |x| ≤ 1 := fun hx =>
    abs_le.2 ⟨by linarith [hx.1], hx.2⟩
  refine ⟨fun p => (Θ p.1.1 ((0, p.1.2), p.2)).2, fun p => (Θ (-p.1.1) (p.1, p.2)).2,
    contDiff_snd.comp (hΘc.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_const.prodMk (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd))),
    contDiff_snd.comp (hΘc.comp ((contDiff_fst.comp contDiff_fst).neg.prodMk
      (contDiff_fst.prodMk contDiff_snd))), fun s hs r hr z => ⟨?_, ?_⟩, fun r z => by simp [hΘ0],
    fun q z hz => ⟨hout _ hz _, hout _ hz _⟩, fun i s hs r hr v hv => ?_,
    fun r hr s z => hstay _ (fun u => Finset.sum_eq_zero fun i _ => ?_) s, fun hreal q z => ?_⟩
  · rcases le_or_gt R ‖z‖ with hz | hz
    · dsimp only; rw [hout ((_, r), z) hz, hout ((_, r), z) hz]
    · have e := htime 0 r z (by simp) (habs hr) hz s (habs hs)
      rw [zero_add] at e
      dsimp only
      rw [← e, Prod.mk.eta, ← hΘadd, neg_add_cancel, hΘ0]
  · rcases le_or_gt R ‖z‖ with hz | hz
    · dsimp only; rw [hout ((_, r), z) hz, hout ((_, r), z) hz]
    · have e := htime s r z (habs hs) (habs hr) hz (-s) (by rw [abs_neg]; exact habs hs)
      rw [add_neg_cancel] at e
      dsimp only
      rw [← e, Prod.mk.eta, ← hΘadd, add_neg_cancel, hΘ0]
  · let γ : ℝ → (ℝ × ℝ) × ℂ := fun u => ((u, r), c i (u, r) + v)
    have hγ : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt γ (W (γ u)) u := fun u hu => by
      have e : W (γ u) = ((1, 0), dc i (u, r)) := by
        simp only [W, γ]
        rw [hb u r (by linarith [habs hu]) (by linarith [habs hr]), one_smul,
          hβ _ (by linarith [norm_add_le (c i (u, r)) v, hin i (u, r), le_abs_self R]),
          hVdisc i (u, r) v hv]
      rw [e]
      exact ((hasDerivAt_id u).prodMk (hasDerivAt_const u r)).prodMk
        ((hderiv i r u).add_const v)
    have h := dist_le_of_trajectories_ODE (v := fun _ => W) (δ := 0) (fun _ => hK)
      (f := fun u => Θ u (γ 0)) (g := γ) (a := 0) (b := 1)
      (fun u _ => (hΘd u (γ 0)).continuousAt.continuousWithinAt)
      (fun u _ => (hΘd u (γ 0)).hasDerivWithinAt)
      (fun u hu => (hγ u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hγ u (Ico_subset_Icc_self hu)).hasDerivWithinAt) (by simp [hΘ0]) s hs
    rw [zero_mul, dist_le_zero] at h
    exact congrArg Prod.snd h
  · have hconst : (fun x => c i (x, r)) = fun _ => c i (0, r) := funext (hr i)
    have h := (hderiv i r u).deriv
    rw [hconst, deriv_const] at h
    simp only [← h, smul_zero]
  · let C : (ℝ × ℝ) × ℂ →L[ℝ] (ℝ × ℝ) × ℂ :=
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    have hC : ∀ p, C p = (p.1, conj p.2) := fun p => rfl
    have hdcr : ∀ i q, conj (dc i q) = dc i q := fun i q => by
      obtain ⟨u, r⟩ := q
      have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u (hderiv i r u)
      rw [show (⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ fun x => c i (x, r)) = fun x => c i (x, r) from
        funext fun x => hreal i (x, r)] at h
      exact h.unique (hderiv i r u)
    have hWC : ∀ p, W (C p) = C (W p) := fun p => by
      have e1 : β (conj p.2) = β p.2 := by simp only [β, Complex.norm_conj]
      have e2 : V (p.1, conj p.2) = conj (V p) := by
        simp only [V, map_sum, cut, Complex.real_smul, map_mul, Complex.conj_ofReal, hdcr]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Complex.norm_conj (p.2 - c i p.1), map_sub, hreal]
      rw [hC p, map_smul C, hC]
      simp only [W, e1, e2]
    let p : (ℝ × ℝ) × ℂ := ((0, q.2), z)
    have h1 : LipschitzFlow.IsSol (fun _ => W) fun u => C (Θ u p) := fun u => by
      have h := C.hasFDerivAt.comp_hasDerivAt u (hΘd u p)
      rw [← hWC] at h
      exact h
    have h := h1.eq_of_eq (fun _ => hK) (fun u => hΘd u (C p)) (s := 0) (by simp [hΘ0])
    exact (congrArg Prod.snd (congrFun h q.1)).symm

end BordismPresentation.Motion
