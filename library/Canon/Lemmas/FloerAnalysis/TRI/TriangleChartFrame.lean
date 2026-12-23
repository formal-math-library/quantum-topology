/-
A frame of a chart family along a triangle that is constant in the ends.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFrame
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEndDerivative

/-!
# A frame of a chart family along a triangle

The multiplication by `i` read in a chart family along a triangle depends only on the abscissa far
out in the three ends, and there the inverse of the fibre derivative at the zero section carries
`i` to it.  So it has a frame that becomes in each end that inverse times a fixed complex linear
map, and that on the edges preserves real vectors at real vectors as at the zero section.

## Main results

* `FloerAnalysis.exists_chart_frame`: the frame.
* `FloerAnalysis.hasFDerivAt_cornerInv_point`: the coordinate of the end at the puncture is
  holomorphic up to the edges, with derivative inverse to `cornerDeriv`.
-/

open Set Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

open Gauge GLUB IndexBridge

/-- Below height zero the derivative of the inverse coordinate at the puncture is inverse to
`cornerDeriv`, up to the edges. -/
theorem hasFDerivAt_cornerInv_point {w : ℝ × ℝ} (ht : w.2 < 0) :
    HasFDerivAt (holoMap (cornerInv 0))
      (planeMul (cornerDeriv 0 (Complex.equivRealProdCLM.symm (holoMap (cornerInv 0) w)))⁻¹) w := by
  set z := Complex.equivRealProdCLM.symm w with hz
  have him : z.im = w.2 := by simp [hz, Complex.equivRealProdCLM_symm_apply]
  set E := Complex.exp (-(π * Complex.I * z)) with hE
  have hn : ‖E‖ < 1 := by
    rw [hE, Complex.norm_exp, Real.exp_lt_one_iff]
    simp [him]
    nlinarith [Real.pi_pos]
  have hne : E ≠ 1 := fun h => by simp [h] at hn
  have hslit : 1 - E ∈ Complex.slitPlane := by
    refine Or.inl ?_
    have := (Complex.re_le_norm E).trans_lt hn
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have h : HasDerivAt (fun w => Complex.exp (-(π * Complex.I * w)))
      (E * -(π * Complex.I)) z := by
    simpa [hE] using ((hasDerivAt_id z).const_mul (π * Complex.I : ℂ)).neg.cexp
  have hd : HasDerivAt (cornerInv 0) (E / (1 - E)) z := by
    refine ((((h.const_sub 1).clog hslit).div_const (π * Complex.I : ℂ)).const_add _).congr_deriv ?_
    have := Complex.slitPlane_ne_zero hslit
    rw [← hE]
    field_simp
  refine (hasFDerivAt_holoMap hd).congr_fderiv (congrArg planeMul ?_)
  rw [holoMap, ContinuousLinearEquiv.symm_apply_apply, ← hz, cornerDeriv,
    cornerExp_cornerInv (c := 0) hne, sub_sub_cancel, ← hE, inv_div]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {Tα Tβ Tγ : Set X} {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R r : ℝ}

/-- **The frame of a chart family along a triangle.** For `r < ρ` a smooth frame of `chartI` on
the closed `r`-ball that depends only on the abscissa far out in each end, whose product with the
fibre derivative at the zero section is constant there, and that sends vectors to real ones at a
real vector of an edge exactly as at the zero section. -/
theorem exists_chart_frame (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) (hr0 : 0 ≤ r)
    (hr : r < ρ)
    (hedge : ∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 → ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
      (∀ k, (w k).im = 0) → IsUnit (edgeMap (chartI Φ (p, w)))) :
    ∃ (Θ : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d) (T : ℝ) (Kv Kx Ky : RealLinearMaps d),
      R + 1 ≤ T ∧ ContDiffOn ℝ ∞ Θ (triangleStrip ×ˢ closedBall 0 r) ∧
      (∀ z ∈ triangleStrip ×ˢ closedBall (0 : Fin d → ℂ) r,
        IsUnit (Θ z) ∧ Θ z * mulI d = chartI Φ z * Θ z) ∧
      (∀ p ∈ triangleStrip, ∀ p' ∈ triangleStrip, EndEquiv T p p' →
        ∀ w, Θ (p, w) = Θ (p', w)) ∧
      (∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 → ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
        (∀ k, (w k).im = 0) → ∀ u,
          (∀ k, (Θ (p, w) u k).im = 0) ↔ ∀ k, (Θ (p, 0) u k).im = 0) ∧
      (∀ p ∈ triangleStrip, IsUnit (fibreDeriv Φ (p, 0) * Θ (p, 0)) ∧
        Commute (fibreDeriv Φ (p, 0) * Θ (p, 0)) (mulI d)) ∧
      (IsUnit Kv ∧ Commute Kv (mulI d)) ∧ (IsUnit Kx ∧ Commute Kx (mulI d)) ∧
      (IsUnit Ky ∧ Commute Ky (mulI d)) ∧
      ∀ p ∈ triangleStrip, (T ≤ p.2 → fibreDeriv Φ (p, 0) * Θ (p, 0) = Kv) ∧
        (p.2 ≤ -T → fibreDeriv Φ (p, 0) * Θ (p, 0) = Kx) ∧
        ((cornerCoord p).2 ≤ -T → fibreDeriv Φ (p, 0) * Θ (p, 0) = Ky) := by
  have hR := h.time_nonneg
  set B₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)) := triangleStrip ×ˢ closedBall 0 r with hB₀
  have hball : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, w ∈ ball (0 : Fin d → ℂ) ρ := fun w hw =>
    closedBall_subset_ball hr hw
  have hV : ∀ z ∈ B₀, z ∈ V := fun z hz => h.subset_source (mk_mem_prod hz.1 (hball _ hz.2))
  have h0 : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_self h.radius_pos
  obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ → RealLinearMaps d, ∀ p, D p = fibreDeriv Φ (p, 0) :=
    ⟨_, fun _ => rfl⟩
  have hDu : ∀ p ∈ triangleStrip, IsUnit (D p) := fun p hp => hD p ▸
    isUnit_of_isInvertible (h.isInvertible _ (h.zero_mem hp))
  have hDI : ∀ p ∈ triangleStrip, Ring.inverse (D p) * mulI d =
      chartI Φ (p, 0) * Ring.inverse (D p) := fun p hp =>
    (mul_ringInverse_of_intertwines (hDu p hp)
      (by rw [hD]; exact (fibreDeriv_mul_chartI (h.isInvertible _ (h.zero_mem hp))).1)).symm
  have hIs : ContDiffOn ℝ ∞ (chartI Φ) B₀ :=
    ((contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn h.isInvertible
      (J := fun _ _ => mulI d) ComplexStructurePath.isAlmostComplexPath_smul_I).1).mono fun z hz =>
          ⟨hV z hz, hz.1.1.1⟩
  have hI2 : ∀ z ∈ B₀, chartI Φ z * chartI Φ z = -1 := fun z hz =>
    (fibreDeriv_mul_chartI (h.isInvertible _ (hV z hz))).2
  have hstat : ∀ p ∈ triangleStrip, ∀ p' ∈ triangleStrip, EndEquiv (R + 1) p p' →
      ∀ w ∈ closedBall (0 : Fin d → ℂ) r, chartI Φ (p, w) = chartI Φ (p', w) :=
    fun p hp p' hp' he w hw => (h.endEquiv_static (lt_add_one R) hp hp' he (hball w hw)).2.2
  have hDs : ∀ p ∈ triangleStrip, ∀ p' ∈ triangleStrip, EndEquiv (R + 1) p p' → D p = D p' :=
    fun p hp p' hp' he => by
      rw [hD, hD]; exact (h.endEquiv_static (lt_add_one R) hp hp' he h0).2.1
  have hcI : ∀ p ∈ triangleStrip, ∀ p' ∈ triangleStrip, EndEquiv (R + 1) p p' →
      chartI Φ (p, 0) = chartI Φ (p', 0) :=
    fun p hp p' hp' he => hstat p hp p' hp' he 0 (mem_closedBall_self hr0)
  -- the three paths
  have hmv : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ((s, R + 1) : ℝ × ℝ) ∈ triangleStrip := fun hs =>
    ⟨⟨hs, trivial⟩, fun e => by
      have := congrArg Prod.snd (mem_singleton_iff.1 e)
      simp at this
      linarith⟩
  have hmx : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ((s, -(R + 1)) : ℝ × ℝ) ∈ triangleStrip := fun hs =>
    ⟨⟨hs, trivial⟩, fun e => by
      have := congrArg Prod.snd (mem_singleton_iff.1 e)
      simp at this
      linarith⟩
  have hmy : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      holoMap (cornerInv 0) (s, -(R + 1)) ∈ triangleStrip ∧
      cornerCoord (holoMap (cornerInv 0) (s, -(R + 1))) = (s, -(R + 1)) ∧
      ContDiffAt ℝ ∞ (holoMap (cornerInv 0)) (s, -(R + 1)) := fun hs =>
    cornerInv_point hs (show -(R + 1) < 0 by linarith)
  obtain ⟨Dv, hDv⟩ : ∃ Dv : ℝ → RealLinearMaps d, ∀ s, Dv s = Ring.inverse (D (s, R + 1)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Dx, hDx⟩ : ∃ Dx : ℝ → RealLinearMaps d, ∀ s, Dx s = Ring.inverse (D (s, -(R + 1))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Dy, hDy⟩ : ∃ Dy : ℝ → RealLinearMaps d,
      ∀ s, Dy s = Ring.inverse (D (holoMap (cornerInv 0) (s, -(R + 1)))) := ⟨_, fun _ => rfl⟩
  have hsm : ∀ {ψ : ℝ → ℝ × ℝ} {z : X}, ContDiffOn ℝ ∞ ψ (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, ψ s ∈ triangleStrip ∧ Φ (ψ s, 0) = z) →
      ContDiffOn ℝ ∞ (fun s => Ring.inverse (D (ψ s))) (Icc 0 1) := fun {ψ z} hψ hz => by
    simp only [hD]
    exact contDiffOn_ringInverse
      (contDiffOn_fibreDeriv_of_const h.isOpen_source h.contMDiffOn hψ
        (fun s hs => h.zero_mem (hz s hs).1) fun s hs => (hz s hs).2)
      fun s hs => isUnit_of_isInvertible (h.isInvertible _ (h.zero_mem (hz s hs).1))
  obtain ⟨Θ₁, T₁, Kv, Kx, Ky, hT₁, -, hΘ₁s, hΘ₁, hΘ₁T, hKv, hKx, hKy, hend⟩ :=
    exists_punctured_frame hr0 hIs hI2 hstat
      (Dv := Dv) (Dx := Dx) (Dy := Dy)
      ((hsm (z := v) (contDiffOn_id.prodMk contDiffOn_const) fun s hs =>
        ⟨hmv hs, h.zero_pos _ (h.zero_mem (hmv hs)) (lt_add_one R)⟩).congr fun s _ => hDv s)
      ((hsm (z := x) (contDiffOn_id.prodMk contDiffOn_const) fun s hs =>
        ⟨hmx hs, h.zero_neg _ (h.zero_mem (hmx hs)) (neg_lt_neg (lt_add_one R))⟩).congr
          fun s _ => hDx s)
      ((hsm (ψ := fun s => holoMap (cornerInv 0) (s, -(R + 1))) (z := y)
        (fun s hs => ((hmy hs).2.2.comp s
          (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt) fun s hs =>
        ⟨(hmy hs).1, h.zero_corner _ (hmy hs).1 (by
          rw [(hmy hs).2.1]; exact neg_lt_neg (lt_add_one R))⟩).congr fun s _ => hDy s)
      (fun p hp ht => by
        have hs : p.1 ∈ Icc (0 : ℝ) 1 := hp.1.1
        rw [hDv, hcI p hp _ (hmv hs) (Or.inl ⟨ht, le_rfl, rfl⟩)]
        exact ⟨(hDu _ (hmv hs)).ringInverse, hDI _ (hmv hs)⟩)
      (fun p hp ht => by
        have hs : p.1 ∈ Icc (0 : ℝ) 1 := hp.1.1
        rw [hDx, hcI p hp _ (hmx hs) (Or.inr (Or.inl ⟨ht, le_rfl, rfl⟩))]
        exact ⟨(hDu _ (hmx hs)).ringInverse, hDI _ (hmx hs)⟩)
      (fun p hp ht => by
        obtain ⟨hm, he, -⟩ := hmy (cornerCoord_fst_mem hp)
        rw [hDy, hcI p hp _ hm (Or.inr (Or.inr ⟨ht, by rw [he], by rw [he]⟩))]
        exact ⟨(hDu _ hm).ringInverse, hDI _ hm⟩)
  obtain ⟨Θ, T, hT, hΘs, hΘ, hΘT, hΘ0, hΘe⟩ :=
    exists_punctured_edge_frame hr0 hI2 hΘ₁s hΘ₁ hΘ₁T hedge
  refine ⟨Θ, T, Kv, Kx, Ky, by linarith, hΘs, hΘ, hΘT, hΘe, fun p hp => ?_, hKv, hKx, hKy,
    fun p hp => ?_⟩
  · obtain ⟨hu, hi⟩ := hΘ (p, 0) (mk_mem_prod hp (mem_closedBall_self hr0))
    refine ⟨(isUnit_of_isInvertible (h.isInvertible _ (h.zero_mem hp))).mul hu, ?_⟩
    simp only [Commute, SemiconjBy, mul_assoc, hi]
    rw [← mul_assoc, (fibreDeriv_mul_chartI (h.isInvertible _ (h.zero_mem hp))).1, mul_assoc]
  · have hs : p.1 ∈ Icc (0 : ℝ) 1 := hp.1.1
    obtain ⟨ev, ex, ey⟩ := hend p hp
    rw [← hD, hΘ0 p hp]
    refine ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
    · rw [ev (by linarith), hDv,
        hDs p hp _ (hmv hs) (Or.inl ⟨by linarith, le_rfl, rfl⟩), ← mul_assoc,
        Ring.mul_inverse_cancel _ (hDu _ (hmv hs)), one_mul]
    · rw [ex (by linarith), hDx,
        hDs p hp _ (hmx hs) (Or.inr (Or.inl ⟨by linarith, le_rfl, rfl⟩)), ← mul_assoc,
        Ring.mul_inverse_cancel _ (hDu _ (hmx hs)), one_mul]
    · obtain ⟨hm, he, -⟩ := hmy (cornerCoord_fst_mem hp)
      rw [ey (by linarith), hDy,
        hDs p hp _ hm (Or.inr (Or.inr ⟨by linarith, by rw [he], by rw [he]⟩)), ← mul_assoc,
        Ring.mul_inverse_cancel _ (hDu _ hm), one_mul]

end FloerAnalysis
