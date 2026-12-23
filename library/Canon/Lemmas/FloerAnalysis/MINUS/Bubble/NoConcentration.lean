/-
Strips that stay off an open set about the basepoints do not concentrate energy.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramEnergy
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Concentration

/-!
# No concentration away from the divisors of the basepoints

For an open set `N` that meets the regions of the basepoints of a diagram, strips that are tamed with one constant and
holomorphic for the complex structure in `V` carry less than a given amount on a small square
about a point near which no point of their values lies in `N`.  So at a point of concentration
such strips eventually have values with points in `N` in every square.

## Main results

* `FloerAnalysis.AnalyticData.exists_squareIntegral_lt`: the radius.
* `FloerAnalysis.AnalyticData.eventually_exists_mem_of_concentration`: the points in `N`.
-/

open Set Filter Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

namespace FloerAnalysis

variable {D : PointedDiagram} (A : AnalyticData D) {N : Set D.Surface}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}

/-- **No concentration off the divisors.**  Tamed strips carry less than `q` on the squares of a
radius that depends on `δ` only about points whose `δ`-square they map to tuples of points off
`N`. -/
theorem AnalyticData.exists_squareIntegral_lt (hNo : IsOpen N)
    (hwN : ∀ i, (connectedComponentIn
      ((⋃ j, range (D.lower j)) ∪ ⋃ j, range (D.upper j))ᶜ (D.w i) ∩ N).Nonempty)
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) {C₁ q δ : ℝ} (hC₁ : 0 < C₁) (hq : 0 < q)
    (hδ : 0 < δ) :
    ∃ r > 0, ∀ {v : ℝ × ℝ → SymmetricProductSpace D.Surface D.d},
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) ∞ v (Icc (0 : ℝ) 1 ×ˢ univ) →
      (∀ t : ℝ, v (0, t) ∈ torus (range ∘ D.upper)) →
      (∀ t : ℝ, v (1, t) ∈ torus (range ∘ D.lower)) →
      (∀ w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v w ∈ A.nearDiagonal →
        planeVel v w (0, 1) = Complex.I • planeVel v w (1, 0)) →
      (∀ w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), IsTamedAt A.metric C₁ v w) →
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        (∀ w ∈ ball z δ ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∀ p ∈ SymmetricProductSpace.points (v w),
          p ∉ N) →
        ∀ s ≤ r, squareIntegral (e ∘ v) z s < ENNReal.ofReal q := by
  obtain ⟨J₀, ⟨-, -, hVo, hdiag, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨r, hr, hmain⟩ :=
    A.exists_small_energy_of_isolated hNo hwN he hC₁ (half_pos hδ) (half_pos hq)
  refine ⟨r, hr, fun {v} hv he₀ he₁ hhol htame z hz hN s hs => ?_⟩
  have hnd : ∀ w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ∀ᶠ y in 𝓝[≠] w, (SymmetricProductSpace.points (v y)).Nodup := fun w hw =>
    eventually_nodup_strip hVo hdiag D.upper_disjoint isOpen_univ
      (by rw [univ_inter]; exact ((convex_Ioo (0 : ℝ) 1).prod convex_univ).isPreconnected)
      (by rwa [univ_inter]) (fun y hy => hhol y hy.2) (c := (0, 0)) (mem_univ _) (Or.inl rfl)
      (he₀ 0) ⟨mem_univ _, hw⟩
  have h := hmain isOpen_ball (hv.mono inter_subset_right) hN (fun t _ => he₀ t)
    (fun t _ => he₁ t) (fun w hw => hnd w hw.2) (fun w hw => htame w hw.2) z hz
    (closedBall_subset_ball (half_lt_self hδ)) s hs
  exact h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hq).2 (half_lt_self hq))

/-- At a point of concentration tamed strips eventually have, in every square, a value with a
point in `N`. -/
theorem AnalyticData.eventually_exists_mem_of_concentration (hNo : IsOpen N)
    (hwN : ∀ i, (connectedComponentIn
      ((⋃ j, range (D.lower j)) ∪ ⋃ j, range (D.upper j))ᶜ (D.w i) ∩ N).Nonempty)
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) {C₁ q δ : ℝ}
    (hC₁ : 0 < C₁) (hq : 0 < q) (hδ : 0 < δ)
    {v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hv : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (v n) (Icc (0 : ℝ) 1 ×ˢ univ))
    (he₀ : ∀ n (t : ℝ), v n (0, t) ∈ torus (range ∘ D.upper))
    (he₁ : ∀ n (t : ℝ), v n (1, t) ∈ torus (range ∘ D.lower))
    (hhol : ∀ n, ∀ w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v n w ∈ A.nearDiagonal →
      planeVel (v n) w (0, 1) = Complex.I • planeVel (v n) w (1, 0))
    (htame : ∀ n, ∀ w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), IsTamedAt A.metric C₁ (v n) w)
    {B : Set (ℝ × ℝ)} {g : ℝ × ℝ → W} (h : IsPuncturedLimit (fun n => e ∘ v n) q B g)
    {z : ℝ × ℝ} (hz : z ∈ B) :
    ∀ᶠ n in atTop, ∃ w ∈ closedBall z δ ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      ∃ p ∈ N, p ∈ SymmetricProductSpace.points (v n w) := by
  obtain ⟨r, hr, hlt⟩ := A.exists_squareIntegral_lt hNo hwN he hC₁ hq hδ
  filter_upwards [h.concentrates z hz r hr] with n hn
  by_contra hno
  push Not at hno
  exact (hlt (hv n) (he₀ n) (he₁ n) (hhol n) (htame n) z (h.subset hz)
    (fun w hw p hp hpN => hno w ⟨ball_subset_closedBall hw.1, hw.2⟩ p hpN hp) r le_rfl).not_ge hn

end FloerAnalysis
