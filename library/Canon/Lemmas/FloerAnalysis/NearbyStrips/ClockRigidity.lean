/-
Rigidity of a holomorphic disc with clocks that see one point of the tuples.
-/
import Canon.Lemmas.FloerAnalysis.NearbyStrips.Clocks
import Canon.Lemmas.FloerAnalysis.NearbyStrips.Rigidity

/-!
# Rigidity of a disc with clocks

A holomorphic map near a disc does not move along the kernel of the linearised equation, if some
functions of the positions of single points, the clocks, have the same integrals for both.

## Main result

* `FloerAnalysis.NearbyStrips.exists_integral_gap_le_of_clocks`
-/

open Filter FloerAnalysis.TR FloerAnalysis.GenericCurves HeegaardFloer MeasureTheory Metric Set
open Topology
open HeegaardFloer.CurveFamily (IsCurveFamily Crosses)
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace FloerAnalysis.NearbyStrips

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {g : ℕ} {a b : Fin g → Circle → S} {x y : SymmetricProductSpace S g}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ξ : StripSections g p} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}

/-- **Rigidity of a disc**: a holomorphic map of a slightly narrower strip near a disc for which the
clocks show the same time differs from the disc by at most a constant times its imaginary part on
the edges. The clocks see the position of one point of the tuples. -/
theorem exists_integral_gap_le_of_clocks (hp : 2 < p) (hp' : p ≠ ⊤) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hΦ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => complexStructurePath _) (chartZero Φ fun _ => complexStructurePath _))
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hab : Crosses a b)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) u x y)
    {m : ℕ} {φ : Fin m → OpenPartialHomeomorph S ℂ}
    {c : Fin m → ℂ} {r : Fin m → ℝ} (hφ : ∀ i, φ i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧
      closedBall (c i) (r i) ⊆ (φ i).target) {K : Fin m → Set ℂ} (hK : ∀ i, IsCompact (K i) ∧
      ∀ ζ ∈ K i, ζ.re ∈ Ioo 0 1 ∧ stripForm u (ζ.re, ζ.im) ∈ onePoint (φ i) (c i) (r i) g)
    {χ : Fin m → ℂ × ℂ → ℝ} (hχ : ∀ i, ContDiff ℝ ∞ (χ i) ∧ ∀ ζ w, χ i (ζ, w) ≠ 0 → ζ ∈ K i)
    (hker : ∀ η : StripSections g p, linearisation Φ (complexStructurePath _) ξ η = 0 →
      (∀ i, ∫ ζ : ℂ, fderiv ℝ (fun w => χ i (ζ, w)) (c i + coordinate (φ i) (c i) (r i)
        (stripForm u (ζ.re, ζ.im))) (pointVelocity Φ (φ i) (c i) (r i)
          ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (CR.rep η (ζ.re, ζ.im))) = 0) → η = 0) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∃ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)),
      ∀ μ ∈ Ioc 0 ε, ∀ γ ∈ Ioc 0 ε, ∀ U : ℂ → SymmetricProductSpace S g,
      IsNearbyStrip g (fun ζ => stripForm u (ζ.re, ζ.im)) O μ U →
      (∀ i, ∃ χ' : ℂ × ℂ → ℝ, ContDiff ℝ 1 χ' ∧ (∀ ζ w, χ' (ζ, w) ≠ 0 → ζ ∈ K i) ∧
        (∀ ζ w, ‖fderiv ℝ (fun w => χ' (ζ, w) - χ i (ζ, w)) w‖ ≤ ε) ∧
        ∫ ζ, χ' (ζ, c i + coordinate (φ i) (c i) (r i) (U ζ)) =
          ∫ ζ : ℂ, χ' (ζ, c i + coordinate (φ i) (c i) (r i) (stripForm u (ζ.re, ζ.im)))) →
      ∫ ζ in {ζ | ζ.re ∈ Icc μ (1 - μ)}, (‖gap Ψ (CR.rep ξ) U ζ‖ / Real.cosh (γ * ζ.im)) ^ 2 ≤
        C * ∫ t, edgeGap Ψ (CR.rep ξ) U μ t / Real.cosh (γ * t) ^ 2 := by
  set ψ : Fin m → ℝ × ℝ → (Fin g → ℂ) →L[ℝ] ℝ := fun i q =>
    (fderiv ℝ (fun w => χ i (⟨q.1, q.2⟩, w)) (c i + coordinate (φ i) (c i) (r i)
      (stripForm u q))).comp (pointVelocity Φ (φ i) (c i) (r i) (q, CR.rep ξ q))
  have hclock (i : Fin m) := exists_clock_sq_le h hξ (hφ i).1 (hφ i).2 (hK i).1 (hK i).2
    (hχ i).1 (hχ i).2
  have hker' (η : StripSections g p) (hη : linearisation Φ (complexStructurePath _) ξ η = 0)
      (h0 : ∀ i, ∫ q in strip, ψ i q (CR.rep η q) = 0) : η = 0 := by
    refine hker η hη fun i => ?_
    have h1 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := strip)
      (f := fun q => ψ i q (CR.rep η q)) fun q hq => by
        have h2 : ψ i q = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          hq (Transverse.openStrip_subset_strip ((hclock i).2.2.1 h))
        rw [h2, zero_apply]
    exact (Complex.volume_preserving_equiv_real_prod.integral_comp
      (MeasurableEquiv.measurableEmbedding _) fun q => ψ i q (CR.rep η q)).trans
        (h1.symm.trans (h0 i))
  obtain ⟨C, ε, hε, O, hO, key⟩ := exists_integral_gap_le hp hp' ha hb hu h hΦ hhol hξ hab hsm hends
    (fun i => (hclock i).1) (fun i => (hclock i).2.1) (fun i => (hclock i).2.2.1) hker'
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ i, ∀ ζ ∈ K i, |ζ.im| ≤ A := by
    choose A hA using fun i => (hK i).1.exists_bound_of_continuousOn (f := Complex.im) (by fun_prop)
    obtain ⟨A', hA'⟩ := Finite.exists_le A
    exact ⟨A', fun i ζ hζ => (hA i ζ hζ).trans (hA' i)⟩
  choose δ hδ hδK using fun i => (hK i).1.exists_forall_le'
    (f := fun ζ : ℂ => min ζ.re (1 - ζ.re)) (by fun_prop) (a := 0) fun ζ hζ =>
      lt_min ((hK i).2 ζ hζ).1.1 (sub_pos.2 ((hK i).2 ζ hζ).1.2)
  have hA0 : 0 < Real.cosh A ^ 2 := pow_pos (Real.cosh_pos A) 2
  choose ε' hε' O' hO' h1 using fun i => (hclock i).2.2.2 (ε / Real.cosh A ^ 2) (by positivity)
  obtain ⟨κ, ⟨hκ, hκε⟩, hκδ⟩ : ∃ κ, κ ∈ Ioc 0 (min ε 1) ∧ ∀ i, κ ∈ Ioc 0 (min (δ i) (ε' i)) :=
    (Eventually.and (Ioc_mem_nhdsGT (show 0 < min ε 1 by positivity)) (eventually_all.2 fun i =>
      Ioc_mem_nhdsGT (lt_min (hδ i) (hε' i)))).exists
  refine ⟨max C 0, κ, le_max_right _ _, hκ, O ∩ ⋂ i, O' i, inter_mem hO (iInter_mem.2 hO'),
    fun μ hμ γ hγ U hU hχU => ?_⟩
  obtain ⟨h2, h3, h4⟩ := key μ ⟨hμ.1, hμ.2.trans (hκε.trans (min_le_left _ _))⟩ γ
    ⟨hγ.1, hγ.2.trans (hκε.trans (min_le_left _ _))⟩ U
      ⟨hU.contMDiffAt, fun ζ hζ => (hU.mem ζ hζ).1⟩
  refine (h4 fun i => ?_).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (integral_nonneg fun t => div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))
  obtain ⟨χ', hχ', hχK, hχχ, h5⟩ := hχU i
  refine (h1 i μ ⟨hμ.1, hμ.2.trans ((hκδ i).2.trans (min_le_right _ _))⟩ U
    ⟨hU.contMDiffAt, fun ζ hζ => mem_iInter.1 (hU.mem ζ hζ).2 i⟩ χ' hχ' hχK
      (fun ζ w => (hχχ ζ w).trans ((hκδ i).2.trans (min_le_right _ _))) h5).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hA0, mul_assoc, mul_comm _ (Real.cosh A ^ 2)]
  refine mul_le_mul_of_nonneg_left (setIntegral_le_mul (hK i).1.measurableSet (fun ζ hζ => ?_)
    hA0.le (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) h2 fun ζ hζ => ?_) hε.le
  · have h6 := le_min_iff.1 (hδK i ζ hζ)
    have h7 := hμ.2.trans ((hκδ i).2.trans (min_le_left _ _))
    exact ⟨h7.trans h6.1, by linarith [h6.2]⟩
  · have h6 := Real.cosh_pos (γ * ζ.im)
    rw [div_pow, mul_div_left_comm]
    refine le_mul_of_one_le_right (sq_nonneg _) ((one_le_div (by positivity)).2
      (pow_le_pow_left₀ h6.le (Real.cosh_le_cosh.2 ?_) 2))
    rw [abs_mul, abs_of_pos hγ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hγ.2.trans (hκε.trans (min_le_right _ _)))).trans
      ((hA i ζ hζ).trans (le_abs_self A))

end FloerAnalysis.NearbyStrips
