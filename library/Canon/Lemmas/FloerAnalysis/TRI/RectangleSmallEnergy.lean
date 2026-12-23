/-
Small energy on small squares in the charts of polygons with tamed structures.
-/
import Canon.Lemmas.FloerAnalysis.EN.Taming
import Canon.Lemmas.FloerAnalysis.TRI.PolygonAvoid
import Canon.Lemmas.FloerAnalysis.TRI.PolygonSmallEnergy
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCharts

/-!
# Small squares of rectangles carry little energy

A field that is the complex structure near the diagonal and is tamed bounds the squares of two
related tuples of tangent vectors by their areas.  Hence in every chart of the strip that shows
two of the families, holomorphic maps of the disc for such fields with one constant, whose
boundary lies on the circles and which do not wind about the basepoints, have little energy on
small squares, uniformly in the chart, the fields and the maps; the domains of the charts of a
rectangle qualify.

## Main results

* `FloerAnalysis.IsTamedField.sum_sq_le_taming`: the bound by the areas.
* `FloerAnalysis.MultiAnalyticData.exists_small_energy_polygon`: small energy in a chart.
* `FloerAnalysis.isPreconnected_rectangle_domains`,
  `FloerAnalysis.exists_edge_mem_rectangle_domains`: the domains of rectangles.
-/

open Complex Metric Set Function MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

/-- **A tamed field that is the complex structure near the diagonal bounds the squares of related
vectors by their areas.** -/
theorem IsTamedField.sum_sq_le_taming {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {V : Set (SymmetricProductSpace S d)} {C : ℝ} (hC : 0 ≤ C)
    {F : ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (h : IsTamedField g G V C F) (hg : IsInvariantI g)
    (hFV : ∀ x ∈ V, ∀ v : Fin d → ℂ, F x v = Complex.I • v) {p : Fin d → S} (hp : Injective p)
    {v w : Fin d → ℂ} (hvw : mkDeriv p w = F (SymmetricProductSpace.mk p) (mkDeriv p v)) :
    ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
      (C * C + 2) * ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
  obtain ⟨h0, hG, hoff⟩ := h p hp v w hvw
  change 0 ≤ ∑ k, g.inner (p k) (Complex.I * v k) (w k) at h0
  by_cases hV : SymmetricProductSpace.mk p ∈ V
  · have hw : w = Complex.I • v :=
      (bijective_mkDeriv hp).1 (hvw.trans ((hFV _ hV _).trans (mkDeriv_smul_I p v).symm))
    subst hw
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_self_nonneg C)) h0)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show g.inner (p k) (Complex.I * v k) (Complex.I * v k) = g.inner (p k) (v k) (v k) from
      hg (p k) (v k) (v k)]
    ring
  · refine (hoff hV).trans ((mul_le_mul_of_nonneg_left hG hC).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right two_pos.le) h0

/-- The parts of the domains of a rectangle in the open strip are connected. -/
theorem isPreconnected_rectangle_domains (b τ : ℝ) :
    IsPreconnected (middleDomain b ∩ Ioo (0 : ℝ) 1 ×ˢ univ) ∧
      IsPreconnected (aboveDomain b ∩ Ioo (0 : ℝ) 1 ×ˢ univ) ∧
      IsPreconnected (endDomain τ ∩ Ioo (0 : ℝ) 1 ×ˢ univ) := by
  have hS : IsPreconnected (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    ((convex_Ioo (0 : ℝ) 1).prod convex_univ).isPreconnected
  refine ⟨?_, ?_, ?_⟩
  · rwa [inter_eq_right.2 fun p hp => show p ∈ middleDomain b from Or.inl hp.1.1]
  · rwa [inter_eq_right.2 fun p hp => show p ∈ aboveDomain b from Or.inl hp.1.1]
  · rw [show endDomain τ ∩ Ioo (0 : ℝ) 1 ×ˢ univ = Ioo (0 : ℝ) 1 ×ˢ Iio (-τ) by
      ext p; simp [endDomain, and_comm]]
    exact ((convex_Ioo (0 : ℝ) 1).prod (convex_Iio _)).isPreconnected

/-- Each of the domains of a rectangle meets an edge of the strip. -/
theorem exists_edge_mem_rectangle_domains (b τ : ℝ) :
    (∃ q ∈ middleDomain b, q.1 = 0 ∨ q.1 = 1) ∧ (∃ q ∈ aboveDomain b, q.1 = 0 ∨ q.1 = 1) ∧
      ∃ q ∈ endDomain τ, q.1 = 0 ∨ q.1 = 1 :=
  ⟨⟨(1, 0), Or.inl one_pos, Or.inr rfl⟩, ⟨(1, 0), Or.inl one_pos, Or.inr rfl⟩,
    ⟨((0 : ℝ), -τ - 1), show -τ - 1 < -τ by linarith, Or.inl rfl⟩⟩

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)

/-- **Small squares in a chart of a polygon carry little energy,** uniformly in the chart, the
fields tamed with the constant `C` and the maps. -/
theorem exists_small_energy_polygon
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {i j : Fin n} (hij : i ≠ j) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) {C δ η : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hη : 0 < η) :
    ∃ ρ > 0, ∀ (U : Set (ℝ × ℝ)) (κ : ℂ → ℂ)
      (J : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsStripSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i))
        (fun p => J (κ (p.1 + p.2 * I))) U (fun p => diskExtension u (κ (p.1 + p.2 * I))) →
      IsPreconnected (U ∩ Ioo (0 : ℝ) 1 ×ˢ univ) → (∃ q ∈ U, q.1 = 0 ∨ q.1 = 1) →
      (∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → ‖κ w‖ ≤ 1) →
      (∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → ‖κ w‖ < 1) →
      (∀ z ∈ ball (0 : ℂ) 1, IsTamedField Δ.metric G Δ.nearDiagonal C (J z) ∧
        (∀ (x : SymmetricProductSpace D.Surface D.d) (a : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x),
          J z x (J z x a) = -a) ∧
        ∀ x ∈ Δ.nearDiagonal, ∀ a : Fin D.d → ℂ, J z x a = I • a) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) (diskExtension u) z I =
        J z (diskExtension u z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) (diskExtension u) z (1 : ℂ))) →
      (∀ z ∈ sphere (0 : ℂ) 1, ∀ q, SymmetricProductSpace.mk q = diskExtension u z →
        ∀ k, q k ∈ ⋃ a, familySet D.curve a) →
      (∀ m, HasDiscWinding SymmetricProductSpace.mk (D.w m) (diskExtension u) 0) →
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ ρ, closedBall z δ ⊆ U →
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
          ENNReal.ofReal (‖fderiv ℝ (e ∘ fun p : ℝ × ℝ => diskExtension u (κ (p.1 + p.2 * I))) w‖
            ^ 2) ≤ ENNReal.ofReal η := by
  obtain ⟨-, -, -, hg⟩ := Δ.data_conditions
  obtain ⟨N, hNo, hwN, hN⟩ := Δ.exists_avoid_basepoints_polygon
  obtain ⟨ρ, hρ, hmain⟩ := Δ.exists_small_energy_solution hij hNo hwN he
    (show 0 < C * C + 2 by positivity) hδ hη
  refine ⟨ρ, hρ, fun U κ J u hsol hUc hedge hle hlt hJ hsm hhol hbd hw => hmain U _ _ hsol hUc
    hedge
    (fun w hwU p hp => ?_) fun w hwU => ?_⟩
  · have hb : κ ((w.1 : ℂ) + w.2 * I) ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 (hle _ (by rw [re_coord]; exact hwU.2.1))
    simp only [diskExtension, dif_pos hb] at hp
    exact hN J u (fun z hz => (hJ z hz).2.2) hsm hhol hbd hw ⟨_, hb⟩ p hp
  · obtain ⟨ht, hsq, hI⟩ := hJ (κ ((w.1 : ℂ) + w.2 * I))
      (mem_ball_zero_iff.2 (hlt _ (by rw [re_coord]; exact hwU.2.1)))
    exact ⟨hsq, hI, fun p hp a b hab => ht.sum_sq_le_taming hC hg hI hp hab⟩

end MultiAnalyticData

end FloerAnalysis
