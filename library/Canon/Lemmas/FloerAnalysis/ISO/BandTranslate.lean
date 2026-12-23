/-
The third wave of a band model is a small translate of the cores.
-/
import Canon.Lemmas.FloerAnalysis.HS.TranslateDomains
import Canon.Lemmas.FloerAnalysis.ISO.BandModelExists
import Canon.Lemmas.FloerAnalysis.ISO.PairDomains

/-!
# The small translate of a band model

For a small amplitude the wave `η sin (t - φ)` is a small translate of the cores that changes its
sign near each of its two zeros in a band.  If one zero in each band is chosen, the triangle
domains of the lower circles, the cores and the wave through the other zeros have the properties
of the triangles of a small translate.

## Main result

* `FloerAnalysis.Isotopy.eventually_hasTranslateTriangles`: they have them for all small
  amplitudes.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Isotopy

/-- A wave of small amplitude is small. -/
theorem abs_coeff_wave_le {η : ℝ} (hη : 0 ≤ η) (φ : ℝ) :
    |η * Real.cos φ| + |-(η * Real.sin φ)| ≤ 2 * η := by
  rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hη, two_mul]
  exact add_le_add (mul_le_of_le_one_right hη (Real.abs_cos_le_one φ))
    (mul_le_of_le_one_right hη (Real.abs_sin_le_one φ))

variable {D : PointedDiagram} {z Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- The cores of a band model and the lower circles are admissible. -/
theorem isAdmissibleDiagram_core {v : Fin 3 → ℝ × ℝ} (h : IsBandModel D z Q G v) (h0 : v 0 = 0)
    (hM : (bandQuadruple h).IsAdmissible) :
    IsAdmissibleDiagram univ D.lower (bandCurve G 0) (range D.w) := by
  have h' : IsAdmissibleDiagram univ D.lower (bandCurve G (v 0)) (range D.w) :=
    hM.pair (i := 0) (j := 1) (by decide)
  rwa [h0] at h'

/-- **The small translate of a band model.**  For every small amplitude the wave has, with the
lower circles and the cores, the triangle domains of a small translate through its zeros
`φ₁ i + π`; the translates of the crossings lie in given neighbourhoods of them. -/
theorem eventually_hasTranslateTriangles {E : Set D.Surface} (hE : E.Finite) {r φ η₀ : ℝ}
    (hη₀ : 0 < η₀)
    (h : ∀ η ∈ Ioo 0 η₀,
      IsBandModel D z Q G ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))])
    (hEz : E ⊆ z) (hEa : ∀ p ∈ E, p ∉ circleSet D.lower)
    (hadm : IsAdmissibleDiagram univ D.lower (bandCurve G 0) (range D.w))
    {φ₁ : Fin D.d → ℝ} (hφ₁ : ∀ i, Real.sin (φ₁ i - φ) = 0)
    {U : D.Surface → Set D.Surface}
    (hU : ∀ p ∈ circleSet D.lower ∩ circleSet (bandCurve G 0), U p ∈ 𝓝 p) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo 0 η₀ ∧ ∃ (T : D.Surface → D.Surface)
      (e : ↥(torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G 0)) ≃
        ↥(torus (range ∘ D.lower) ∩
          torus (range ∘ bandCurve G (η * Real.cos φ, -(η * Real.sin φ))))),
      BijOn T (circleSet D.lower ∩ circleSet (bandCurve G 0))
        (circleSet D.lower ∩ circleSet (bandCurve G (η * Real.cos φ, -(η * Real.sin φ)))) ∧
      (∀ p ∈ circleSet D.lower ∩ circleSet (bandCurve G 0), T p ∈ U p ∧ ∀ k,
        (p ∈ range (D.lower k) → T p ∈ range (D.lower k)) ∧
        (p ∈ range (bandCurve G 0 k) →
          T p ∈ range (bandCurve G (η * Real.cos φ, -(η * Real.sin φ)) k))) ∧
      (∀ x, ∀ p : Fin D.d → D.Surface, (∀ k, p k ∈ range (D.lower k)) →
        SymmetricProductSpace.mk p = x.1 → (e x).1 = SymmetricProductSpace.mk (T ∘ p)) ∧
      HS.HasTranslateTriangles D.lower (bandCurve G 0)
        (bandCurve G (η * Real.cos φ, -(η * Real.sin φ))) (range D.w) E
        (SymmetricProductSpace.mk fun k => G k (φ₁ k + π, 0)) e := by
  have h₁ := h (η₀ / 2) ⟨half_pos hη₀, half_lt_self hη₀⟩
  set M₁ := bandQuadruple h₁
  have hbands := h₁.bands
  have : Nonempty (Fin D.d) := ⟨⟨0, D.d_pos⟩⟩
  have hper : ∀ (v : ℝ × ℝ) i, Periodic (waveGraph G v i) (2 * π) := fun v i s => by
    simp only [waveGraph, periodic_wave v s, (hbands.isBand i).periodic]
  have hexp : ∀ (v : ℝ × ℝ) i s, bandCurve G v i (Circle.exp s) = G i (s, wave v s) :=
    fun v i s => Manifold.circleDescent_exp (hper v i) s
  have hφ : ∀ i, G i (φ₁ i, 0) ∉ circleSet D.lower := by
    intro i hmem
    refine eq_empty_iff_forall_notMem.1 (h₁.no_triple 0 2 (by decide)) (G i (φ₁ i, 0))
      ⟨⟨hmem, mem_iUnion.2 ⟨i, Circle.exp (φ₁ i), ?_⟩⟩, mem_iUnion.2 ⟨i, Circle.exp (φ₁ i), ?_⟩⟩
    · simp [hexp, wave]
    · rw [hexp]
      simp [wave_phase, hφ₁ i]
  have hoff : range D.w ∪ E ⊆ univ \ (circleSet D.lower ∪ circleSet (bandCurve G 0)) := by
    rintro p (⟨m, rfl⟩ | hp)
    · exact ⟨trivial, fun hm => hm.elim (M₁.w_notMem m 0) (M₁.w_notMem m 1)⟩
    · refine ⟨trivial, fun hm => hm.elim (hEa p hp) fun hb => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hb
      rw [hbands.range_bandCurve_zero] at hi
      obtain ⟨t, ht⟩ := hi
      exact hbands.notMem i (t, 0) (by simp) (Or.inl (Or.inr (by
        rw [← ht] at hp
        exact hEz hp)))
  obtain ⟨η', hη', τ, hτ, htr⟩ := HS.exists_hasTranslateTriangles (a := D.lower)
    (M₁.isCurveFamily_curve 0) (M₁.isCurveFamily_curve 1) (h₁.crosses 0) (finite_range D.w) hE
    (w := range D.w) hoff hadm hbands.isBand
    (b := bandCurve G 0) (fun i s => by simpa [wave] using hexp 0 i s) hbands.eq_of_apply_eq hφ
    zero_lt_one hU
  filter_upwards [Ioo_mem_nhdsGT hη₀, Ioo_mem_nhdsGT (half_pos hτ)] with η hη hητ
  set u : ℝ × ℝ := (η * Real.cos φ, -(η * Real.sin φ))
  have hsmall : |u.1| + |u.2| < τ :=
    (abs_coeff_wave_le hη.1.le φ).trans_lt (by linarith [hητ.2])
  have hsign : ∀ i, wave u (φ₁ i - η') * wave u (φ₁ i + η') < 0 := fun i => by
    have hc : Real.cos (φ₁ i - φ) ^ 2 = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (φ₁ i - φ), hφ₁ i]
    have hsin : 0 < Real.sin η' :=
      Real.sin_pos_of_pos_of_lt_pi hη'.1 (hη'.2.trans_lt
          (lt_of_le_of_lt (by norm_num) Real.pi_gt_three))
    simp only [wave_phase, u, show φ₁ i - η' - φ = φ₁ i - φ - η' from sub_right_comm _ _ _,
      show φ₁ i + η' - φ = φ₁ i - φ + η' from add_sub_right_comm _ _ _, Real.sin_sub, Real.sin_add,
          hφ₁ i, zero_mul,
      zero_add, zero_sub]
    nlinarith [mul_pos (mul_pos hη.1 hη.1) (mul_pos hsin hsin)]
  have key : ∀ i k, ∀ s ∈ Icc (φ₁ i - η') (φ₁ i + η'), ∀ t : ℝ, |t| < 1 →
      G i (s, t) ≠ G k (φ₁ k + π, 0) := by
    intro i k s hs t ht heq
    obtain rfl := hbands.eq_of_apply_eq i k (s, t) (φ₁ k + π, 0) ht (by simp) heq
    obtain ⟨-, m, hm⟩ := (hbands.isBand i).injective (s, t) (φ₁ i + π, 0) ht (by simp) heq
    simp only at hm
    obtain ⟨hs1, hs2⟩ := hs
    have hη1 : η' ≤ 1 := hη'.2
    rcases le_or_gt 0 m with hm0 | hm0
    · have : (0 : ℝ) ≤ m := by exact_mod_cast hm0
      nlinarith [Real.pi_gt_three]
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      nlinarith [Real.pi_gt_three]
  obtain ⟨-, T, e, hT, hTU, he, hH⟩ := htr (fun _ => wave u)
    (fun _ => (contDiff_wave u).differentiable (by simp)) (fun _ => periodic_wave u)
    (fun _ s => (abs_wave_le u s).trans_lt hsmall)
    (fun _ s => by
      rw [(hasDerivAt_wave u s).deriv]
      refine (abs_wave_le _ s).trans_lt ?_
      simpa [add_comm] using hsmall)
    hsign (bandCurve G u)
    (Diag.isCurveFamily_of_isSmoothEmbedding ((h η hη).isDiagramFamily 2).isSmoothEmbedding
      ((h η hη).isDiagramFamily 2).disjoint)
    (fun i s => hexp u i s)
    ((h η hη).crosses 2) ((h η hη).crosses_graphs (show (0 : Fin 3) ≠ 2 by decide))
    (SymmetricProductSpace.mk fun k => G k (φ₁ k + π, 0)) _ rfl fun i s hs k =>
      ⟨key i k s hs 0 (by simp), key i k s hs _ ((abs_wave_le u s).trans_lt ((h η hη).small 2))⟩
  exact ⟨hη, T, e, hT, hTU, he, hH⟩

end FloerAnalysis.Isotopy
