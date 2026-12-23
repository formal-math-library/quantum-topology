/-
One crossing of a thin family in the window of a crossing of the coarse picture.
-/
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.SURG.TriangleWindows

/-!
# The crossing in a window

An interval of the parameters of a closed curve contains one point of the coarse picture, where
the curve crosses the axis of local coordinates.  Every thin family that is a small graph in these
coordinates and misses a compact set off the coarse picture meets the curve in the interval in
exactly one point, inside and transversally.

## Main definitions

* `FloerAnalysis.Surgery.MeetsOnce`: one transverse crossing in an interval.

## Main results

* `FloerAnalysis.Surgery.exists_forall_existsUnique_crossing`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Manifold Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis.Surgery

/-- Transversality is a non-zero area of the velocities. -/
theorem im_conj_mul_eq_signedArea (u v : ℂ) : (conj u * v).im = signedArea u v := by
  simp [signedArea]
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The curve `a` meets the family `c` on the interval from `lo` to `hi` in exactly one parameter,
inside and transversally. -/
def MeetsOnce (a : Circle → S) {e : ℕ} (c : Fin e → Circle → S) (lo hi : ℝ) : Prop :=
  ∃ θ ∈ Ioo lo hi, a (Circle.exp θ) ∈ circleSet c ∧
    (∀ θ' ∈ Icc lo hi, a (Circle.exp θ') ∈ circleSet c → θ' = θ) ∧
    ∃ j v, c j v = a (Circle.exp θ) ∧
      (conj (velocity a (Circle.exp θ)) * velocity (c j) v).im ≠ 0

variable [RiemannSurface S]

omit [RiemannSurface S] in
/-- The velocity of a reparametrised curve. -/
theorem curveVelocity_comp_real {γ : ℝ → S} {σ : ℝ → ℝ} {s : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ (σ s)) (hσ : DifferentiableAt ℝ σ s) :
    curveVelocity (γ ∘ σ) s = deriv σ s • curveVelocity γ (σ s) := by
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (γ ∘ σ) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ (σ s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) σ s (1 : ℝ)) :=
    mfderiv_comp_apply s hγ hσ.mdifferentiableAt _
  rw [hσ.hasDerivAt.hasFDerivAt.hasMFDerivAt.mfderiv] at h
  refine h.trans ((congrArg _ ?_).trans
    (map_smul (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ (σ s)) (deriv σ s) (1 : ℝ)))
  show (1 : ℝ) • deriv σ s = deriv σ s • (1 : ℝ)
  exact mul_comm _ _

/-- **The crossing in a window.**  On `[lo, hi]` the curve `a` meets the coarse picture `Z` only at
`θ₀`, crossing there the axis of the coordinates `G`.  Then there are a compact set off `Z` and a
bound such that a family missing the set, equal near the point to a graph below the bound, meets
the curve on the interval exactly once, inside and transversally. -/
theorem exists_forall_existsUnique_crossing {a : Circle → S}
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => a (Circle.exp θ)) {G : ℝ × ℝ → S}
    {x₀ : ℝ × ℝ} (hG : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G x₀) (hx₀ : x₀.2 = 0)
    {θ₀ lo hi : ℝ} (hθ : θ₀ ∈ Ioo lo hi) (hθ₀ : a (Circle.exp θ₀) = G x₀)
    (htr : signedArea (curveVelocity (fun θ => a (Circle.exp θ)) θ₀)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G x₀ ((1 : ℝ), (0 : ℝ))) ≠ 0)
    {Z : Set S} (honly : ∀ θ ∈ Icc lo hi, a (Circle.exp θ) ∈ Z → θ = θ₀)
    {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 x₀) :
    ∃ C : Set S, IsCompact C ∧ Disjoint C Z ∧ ∃ δ > 0, ∀ (h : ℝ → ℝ) {e : ℕ}
      (c : Fin e → Circle → S),
      (∀ s, (s, (0 : ℝ)) ∈ U → DifferentiableAt ℝ h s ∧ |h s| ≤ δ ∧ |deriv h s| ≤ δ) →
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c j (Circle.exp θ)) →
      Disjoint C (circleSet c) →
      (∀ x ∈ U, G x ∈ circleSet c ↔ x.2 = h x.1) →
      (∀ s, (s, h s) ∈ U → ∃ j, ∃ σ : ℝ → ℝ, DifferentiableAt ℝ σ s ∧
        (fun u => c j (Circle.exp (σ u))) =ᶠ[𝓝 s] fun u => G (u, h u)) →
      MeetsOnce a c lo hi := by
  obtain ⟨ρ, hρ, hinj, hball, a', b', hab, hP, -, himg, δ, hδ, key⟩ :=
    exists_window_small_graph (c := fun θ => a (Circle.exp θ)) ha hG hx₀ hθ₀ htr hU
      (Icc_mem_nhds hθ.1 hθ.2)
  refine ⟨(fun θ => a (Circle.exp θ)) '' (Icc lo hi \ Ioo a' b'),
    ((isCompact_Icc.diff isOpen_Ioo)).image ha.continuous, ?_, δ, hδ,
    fun h e c hsmall hc hdis hloc hrep => ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨θ, ⟨hθ', hθ''⟩, rfl⟩ hZ
    exact hθ'' (honly θ hθ' hZ ▸ hab)
  have haxis : ∀ s ∈ Metric.ball x₀.1 ρ, (s, (0 : ℝ)) ∈ U := fun s hs => hball (by
    rw [Metric.mem_ball, Prod.dist_eq, hx₀]
    simpa [hρ] using hs)
  obtain ⟨θ, hθ', s, hs, heq, harea, huniq⟩ := key h (fun s hs => (hsmall s (haxis s hs)).1)
    fun s hs => (hsmall s (haxis s hs)).2
  have hsub : θ ∈ Ioo lo hi := by
    have h1 := hP (left_mem_Icc.2 (hθ'.1.trans hθ'.2).le)
    have h2 := hP (right_mem_Icc.2 (hθ'.1.trans hθ'.2).le)
    exact ⟨h1.1.trans_lt hθ'.1, hθ'.2.trans_le h2.2⟩
  refine ⟨θ, hsub, heq ▸ (hloc _ (hball hs)).2 rfl, fun θ' hθ'' hmem => ?_, ?_⟩
  · by_cases hw : θ' ∈ Icc a' b'
    · obtain ⟨y, hy, hyeq⟩ := himg (mem_image_of_mem _ hw)
      have hy2 : y.2 = h y.1 := (hloc y (hball hy)).1 (hyeq ▸ hmem)
      exact huniq θ' hw y.1 (by rwa [← hy2]) (by rw [← hy2]; exact hyeq.symm)
    · exact absurd hmem (disjoint_left.1 hdis
        ⟨θ', ⟨hθ'', fun hh => hw (Ioo_subset_Icc_self hh)⟩, rfl⟩)
  · obtain ⟨j, σ, hσ, hσeq⟩ := hrep s (hball hs)
    refine ⟨j, Circle.exp (σ s), hσeq.self_of_nhds.trans heq.symm, ?_⟩
    rw [im_conj_mul_eq_signedArea, ← RegionIndex.curveVelocity_comp_exp ha θ,
      ← RegionIndex.curveVelocity_comp_exp (hc j)]
    intro h0
    refine harea ?_
    have hv : curveVelocity (fun u => G (u, h u)) s =
        deriv σ s • curveVelocity (fun u => c j (Circle.exp u)) (σ s) := by
      rw [← curveVelocity_comp_real (((hc j) _).mdifferentiableAt one_ne_zero) hσ]
      simp only [curveVelocity]
      rw [show ((fun θ : ℝ => c j (Circle.exp θ)) ∘ σ) = fun u => c j (Circle.exp (σ u)) from rfl,
        hσeq.mfderiv_eq]
      rfl
    rw [hv]
    simp only [signedArea, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im] at h0 ⊢
    linear_combination (deriv σ s) * h0

end FloerAnalysis.Surgery
