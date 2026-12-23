/-
The small translate of a band model with its top generator.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandTops
import Canon.Lemmas.FloerAnalysis.ISO.BandTranslate

/-!
# The small translate at the top

The top crossing of the cores and a wave `η sin (t - φ)` does not depend on the positive amplitude
`η`.  So for all small amplitudes the triangle domains of the lower circles, the cores and the
wave through the top generator are those of a small translate.

## Main results

* `FloerAnalysis.Isotopy.topAngle_scale`: the top does not depend on the amplitude.
* `FloerAnalysis.Isotopy.eventually_hasTranslateTriangles_top`: the translate at the top.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer
open scoped Real

noncomputable section

namespace FloerAnalysis.Isotopy

/-- The phase does not depend on a positive amplitude. -/
theorem waveArg_scale {η : ℝ} (hη : 0 < η) (φ : ℝ) :
    waveArg 0 (η * Real.cos φ, -(η * Real.sin φ)) = waveArg 0 (Real.cos φ, -Real.sin φ) := by
  rw [waveArg, waveArg, ← Complex.arg_real_mul ⟨((Real.cos φ, -Real.sin φ) - (0 : ℝ × ℝ)).1,
    -((Real.cos φ, -Real.sin φ) - (0 : ℝ × ℝ)).2⟩ hη]
  congr 1
  apply Complex.ext <;> simp

variable {D : PointedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- The top angle does not depend on a positive amplitude. -/
theorem topAngle_scale {η : ℝ} (hη : 0 < η) (φ : ℝ) (k : Fin D.d) :
    topAngle G 0 (η * Real.cos φ, -(η * Real.sin φ)) k =
      topAngle G 0 (Real.cos φ, -Real.sin φ) k := by
  simp only [topAngle, waveArg_scale hη]

/-- The top angle is a zero of the wave. -/
theorem sin_topAngle_sub (φ : ℝ) (k : Fin D.d) :
    Real.sin (topAngle G 0 (Real.cos φ, -Real.sin φ) k - φ) = 0 := by
  have h := sin_waveArg_sub (one_ne_zero' ℝ) φ
  simp only [one_mul] at h
  simp only [topAngle]
  split_ifs
  · rwa [add_zero]
  · rw [add_sub_right_comm, Real.sin_add_pi, h, neg_zero]

variable {z : Finset D.Surface} {Q : Set D.Surface}

/-- **The small translate at the top.**  For all small amplitudes the translate has the triangle
domains of a small translate through the top generator; the translates of the crossings lie in
given neighbourhoods of them. -/
theorem eventually_hasTranslateTriangles_top {r φ η₀ : ℝ} (hη₀ : 0 < η₀)
    (h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
      ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))])
    (hz : ∀ p ∈ z, p ∉ circleSet D.lower)
    (hadm : IsAdmissibleDiagram univ D.lower (bandCurve G 0) (range D.w))
    {U : D.Surface → Set D.Surface}
    (hU : ∀ p ∈ circleSet D.lower ∩ circleSet (bandCurve G 0), U p ∈ 𝓝 p) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀, ∃ (T : D.Surface → D.Surface)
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
        (bandCurve G (η * Real.cos φ, -(η * Real.sin φ))) (range D.w) (z : Set D.Surface)
        (bandTop (h η hη) 0 2).1 e := by
  set φ₁ : Fin D.d → ℝ := fun k => topAngle G 0 (Real.cos φ, -Real.sin φ) k - π with hφ₁
  filter_upwards [eventually_hasTranslateTriangles z.finite_toSet hη₀ h subset_rfl hz hadm
    (φ₁ := φ₁) (fun k => by
      rw [hφ₁, sub_right_comm, Real.sin_sub_pi, sin_topAngle_sub, neg_zero]) hU]
    with η ⟨hη', T, e, hT, hTU, he, hH⟩ hη
  refine ⟨T, e, hT, hTU, he, ?_⟩
  have key : (SymmetricProductSpace.mk fun k => G k (φ₁ k + π, 0)) = (bandTop (h η hη) 0 2).1 := by
    refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
    show G k (φ₁ k + π, 0) = topPoint G 0 (η * Real.cos φ, -(η * Real.sin φ)) k
    simp [topPoint, topAngle_scale hη.1, hφ₁, wave]
  rwa [key] at hH

end FloerAnalysis.Isotopy
