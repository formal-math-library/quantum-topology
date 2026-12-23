/-
The graphs of two small waves in bands are the middle pair of the triple of a translate.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.FundamentalGroup.CircleDisplacement
import Canon.Lemmas.Topology.CircleDegree

/-!
# The middle pair of a translate

The graphs of two small waves in common bands are homotopic circle by circle, so maps to the
circle have the same degrees on them.  A common point of the two tori has one crossing in every
band, and the sweep between two crossings of a band joins any two such points by a disc.

## Main results

* `FarFloer.Signs.degree_comp_bandCurve`: equal degrees.
* `FarFloer.Signs.exists_sum_degree_bandCurve`: each graph is one of the others.
* `FarFloer.Signs.exists_sum_degree_of_range_eq`: the same for circles along the graphs.
* `FarFloer.Signs.exists_wavePaths`: paths along two waves with equal turns.
* `FarFloer.Signs.nonempty_whitneyClass_bandCurve`: the discs.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {K : Set S} {G : Fin d → ℝ × ℝ → S} {v v' : ℝ × ℝ}

omit [RiemannSurface S] in
/-- **Equal degrees on two waves.** -/
theorem degree_comp_bandCurve (hG : IsBandFamily K G) {i : Fin d} (u : C(S, Circle))
    {hc : Continuous (bandCurve G v i)} {hc' : Continuous (bandCurve G v' i)} :
    Circle.degree (u.comp ⟨bandCurve G v i, hc⟩) =
      Circle.degree (u.comp ⟨bandCurve G v' i, hc'⟩) := by
  set c : ℝ × ℝ → S := fun p => G i (p.2, wave ((1 - p.1) • v + p.1 • v') p.2)
  have hper : ∀ τ, Periodic (fun θ => c (τ, θ)) (2 * π) := fun τ θ => by
    simp only [c, periodic_wave _ θ, (hG.isBand i).periodic]
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ c :=
    (hG.isBand i).contMDiff.comp (contDiff_snd.prodMk (by unfold wave; fun_prop)).contMDiff
  have hcont : Continuous fun p : I × Circle =>
      Manifold.circleDescent (fun θ => c ((p.1 : ℝ), θ)) p.2 :=
    (contMDiff_circleDescent_family hsm hper).continuous.comp
      (continuous_subtype_val.prodMap continuous_id)
  refine Circle.degree_eq_of_homotopic ⟨⟨⟨fun p => u (Manifold.circleDescent
    (fun θ => c ((p.1 : ℝ), θ)) p.2), u.continuous.comp hcont⟩, fun z => ?_, fun z => ?_⟩⟩
  · simp [c, bandCurve]
    rfl
  · simp [c, bandCurve]
    rfl

omit [RiemannSurface S] in
/-- Each graph of one wave is a combination of those of another for all maps to the circle. -/
theorem exists_sum_degree_bandCurve (hG : IsBandFamily K G)
    (hc : ∀ k, Continuous (bandCurve G v k)) (hc' : ∀ k, Continuous (bandCurve G v' k))
    (i : Fin d) : ∃ m : Fin d → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp ⟨bandCurve G v' i, hc' i⟩) =
        ∑ k, m k * Circle.degree (u.comp ⟨bandCurve G v k, hc k⟩) := by
  classical
  exact ⟨Pi.single i 1, fun u => by
    simp [Pi.single_apply, degree_comp_bandCurve hG (v := v') (v' := v) u (hc' := hc i)]⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A circle inside an embedded one has a fixed multiple of its degrees. -/
theorem exists_degree_of_range_subset {f g : Circle → S} (hf : Topology.IsEmbedding f)
    (hg : Continuous g) (h : range g ⊆ range f) : ∃ m : ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp ⟨g, hg⟩) = m * Circle.degree (u.comp ⟨f, hf.continuous⟩) := by
  choose p hp using fun z => h (mem_range_self z)
  have hpc : Continuous p := hf.continuous_iff.2 ((funext hp : f ∘ p = g).symm ▸ hg)
  refine ⟨Circle.degree ⟨p, hpc⟩, fun u => ?_⟩
  rw [mul_comm, ← Circle.degree_comp]
  exact congrArg Circle.degree (ContinuousMap.ext fun z => congrArg u (hp z).symm)

/-- Circles on the graphs of one wave are combinations of circles along those of another. -/
theorem exists_sum_degree_of_range_eq (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) {X Y : Fin d → Circle → S}
    (hX : ∀ k, Topology.IsEmbedding (X k)) (hY : ∀ k, Continuous (Y k))
    (hXr : ∀ k, range (X k) = range (bandCurve G v k))
    (hYr : ∀ k, range (Y k) = range (bandCurve G v' k)) (i : Fin d) :
    ∃ m : Fin d → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp ⟨Y i, hY i⟩) =
        ∑ k, m k * Circle.degree (u.comp ⟨X k, (hX k).continuous⟩) := by
  classical
  have hs := hG.isCircleSystem_waveGraph hv
  have hs' := hG.isCircleSystem_waveGraph hv'
  have hv'e : Topology.IsEmbedding (bandCurve G v' i) :=
    (hs'.isSmoothEmbedding_circleDescent i).isEmbedding
  have hvc : Continuous (bandCurve G v i) :=
    (hs.isSmoothEmbedding_circleDescent i).isEmbedding.continuous
  obtain ⟨m, hm⟩ := exists_degree_of_range_subset hv'e (hY i) (hYr i).subset
  obtain ⟨n, hn⟩ := exists_degree_of_range_subset (hX i) hvc (hXr i).symm.subset
  refine ⟨Pi.single i (m * n), fun u => ?_⟩
  rw [hm u, ← degree_comp_bandCurve hG (v := v) u (hc := hvc), hn u]
  simp [Pi.single_apply, mul_assoc]

omit [RiemannSurface S] in
/-- **Paths with equal turns** along the graphs of two waves in one band between two of their
common points. -/
theorem exists_wavePaths (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) {i : Fin d} {p p' : S}
    (hp : p ∈ range (bandCurve G v i) ∩ range (bandCurve G v' i))
    (hp' : p' ∈ range (bandCurve G v i) ∩ range (bandCurve G v' i)) :
    ∃ P Q : Path p p', (∀ r, P r ∈ range (bandCurve G v i)) ∧
      (∀ r, Q r ∈ range (bandCurve G v' i)) ∧
      ∀ u : C(S, Circle), Circle.displacement u P = Circle.displacement u Q := by
  have key : ∀ {q}, q ∈ range (bandCurve G v i) ∩ range (bandCurve G v' i) →
      ∃ t, G i (t, wave v t) = q ∧ wave v' t = wave v t := by
    intro q hq
    rw [hG.range_bandCurve, hG.range_bandCurve] at hq
    obtain ⟨⟨t, ht⟩, s, hs⟩ := hq
    obtain ⟨-, ⟨k, hk⟩, h0⟩ := hG.exists_eq_of_mem hv hv' (i := i) (j := i) (s := t) (t := s)
      (ht.trans hs.symm)
    rw [← (periodic_wave (v - v')).int_mul k s, ← hk, wave_sub] at h0
    exact ⟨t, ht, by linarith⟩
  obtain ⟨t, ht, hw⟩ := key hp
  obtain ⟨t', ht', hw'⟩ := key hp'
  let P : ∀ z : ℝ × ℝ, wave z t = wave v t → wave z t' = wave v t' → Path p p' := fun z h h' =>
    ⟨⟨fun r => G i ((1 - (r : ℝ)) * t + r * t', wave z ((1 - (r : ℝ)) * t + r * t')),
      (hG.isBand i).contMDiff.continuous.comp ((by fun_prop : Continuous fun r : I =>
        (1 - (r : ℝ)) * t + r * t').prodMk ((contDiff_wave z).continuous.comp (by fun_prop)))⟩,
      by simp [h, ht], by simp [h', ht']⟩
  refine ⟨P v rfl rfl, P v' hw hw', fun r => ?_, fun r => ?_, fun u => ?_⟩
  · rw [hG.range_bandCurve]
    exact ⟨_, rfl⟩
  · rw [hG.range_bandCurve]
    exact ⟨_, rfl⟩
  -- an angle over the plane of the band
  let f : C(ℝ × ℝ, Circle) := u.comp ⟨G i, (hG.isBand i).contMDiff.continuous⟩
  obtain ⟨a₀, ha₀⟩ := Circle.exp_surjective (f 0)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 a₀ ha₀
  have hd : ∀ z h h', Circle.displacement u (P z h h') =
      (L (t', wave v t') - L (t, wave v t)) / (2 * π) := fun z h h' => by
    rw [Circle.displacement_eq u (P z h h')
      ⟨fun r => L ((1 - (r : ℝ)) * t + r * t', wave z ((1 - (r : ℝ)) * t + r * t')),
        L.continuous.comp ((by fun_prop : Continuous fun r : I =>
          (1 - (r : ℝ)) * t + r * t').prodMk ((contDiff_wave z).continuous.comp (by fun_prop)))⟩
      fun r => congrFun hL _]
    simp [h, h']
  exact (hd v rfl rfl).trans (hd v' hw hw').symm

/-- **Discs between common points of the tori of two waves.** -/
theorem nonempty_whitneyClass_bandCurve (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) {x y : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ bandCurve G v)) (hx' : x ∈ torus (range ∘ bandCurve G v'))
    (hy : y ∈ torus (range ∘ bandCurve G v)) (hy' : y ∈ torus (range ∘ bandCurve G v')) :
    Nonempty (WhitneyClass (torus (range ∘ bandCurve G v)) (torus (range ∘ bandCurve G v'))
      x y) := by
  obtain ⟨p, -, φ, -, -, rfl, -, -, -, hφ⟩ := hG.exists_entries_of_mem_torus (e := id) hv hv'
    (fun _ => rfl) (fun _ => rfl) (fun k hk => absurd ⟨k, rfl⟩ hk) hx hx'
  obtain ⟨q, -, ψ, -, -, rfl, -, -, -, hψ⟩ := hG.exists_entries_of_mem_torus (e := id) hv hv'
    (fun _ => rfl) (fun _ => rfl) (fun k hk => absurd ⟨k, rfl⟩ hk) hy hy'
  set P : ℂ → Fin d → S := fun z k =>
    G k (sweepAngle (φ k) (ψ k) z, sweepHeight v v' (φ k) (ψ k) z)
  have hP : Continuous fun z => SymmetricProductSpace.mk (P z) :=
    SymmetricProductSpace.isQuotientMap_mk.continuous.comp (continuous_pi fun k =>
      (hG.isBand k).contMDiff.continuous.comp
        ((continuous_sweepAngle _ _).prodMk (continuous_sweepHeight _ _ _ _)))
  refine ⟨Quot.mk _ ⟨⟨fun z => SymmetricProductSpace.mk (P z),
    hP.comp continuous_subtype_val⟩, ?_, ?_, ?_, ?_⟩⟩
  · rintro z hz
    show SymmetricProductSpace.mk (P z) = _
    refine congrArg _ (funext fun k => ?_)
    simp only [P, hz, sweepHeight_of_nonneg (z := -Complex.I) (by simp : (0 : ℝ) ≤ (-Complex.I).re)]
    rw [show p k = _ from (hφ k).1, show sweepAngle (φ k) (ψ k) (-Complex.I) = φ k by
      simp [sweepAngle]]
  · rintro z hz
    show SymmetricProductSpace.mk (P z) = _
    refine congrArg _ (funext fun k => ?_)
    simp only [P, hz, sweepHeight_of_nonneg (z := Complex.I) (by simp : (0 : ℝ) ≤ Complex.I.re)]
    rw [show q k = _ from (hψ k).1, show sweepAngle (φ k) (ψ k) Complex.I = ψ k by
      simp [sweepAngle]; ring]
  · refine fun z _ hre => ⟨P z, fun k => ?_, rfl⟩
    simp only [comp_apply, hG.range_bandCurve, P, sweepHeight_of_nonneg hre]
    exact mem_range_self _
  · refine fun z hn hre => ⟨P z, fun k => ?_, rfl⟩
    simp only [comp_apply, hG.range_bandCurve, P,
      sweepHeight_of_nonpos (hφ k).2 (hψ k).2 hn hre]
    exact mem_range_self _

end FarFloer.Signs

end
