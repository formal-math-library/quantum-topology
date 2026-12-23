/-
A regular disc with a constant crossing added is regular.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularChart
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularRecentre
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs
import Canon.Lemmas.FloerAnalysis.TR.ChartStripCoeff

/-!
# Regularity of glued discs

The linearised operator of a glued disc is the sum of that of the old disc and of the operator of
the constant crossing, which is onto.  So a regular disc with a constant crossing added is
regular, and for a split pair all discs of classes free of the basepoints are regular when those
of the old diagram are (Ozsváth–Szabó, the proof of Theorem 10.1).

## Main results

* `FloerAnalysis.Stab.isRegularDisc_glueDisk`: the glued disc is regular.
* `FloerAnalysis.Stab.IsSplitPair.isRegularDisc_of_isWFree`: the discs of a split pair.
-/

open Set Metric SymmetricProductSpace Filter HeegaardFloer

open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.Stab

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {e : OpenPartialHomeomorph S S'} {W A B : Set S'} {c : S'}
  {φ : OpenPartialHomeomorph S' ℂ} {a b : Fin d → Set S}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))}
  {K : ℝ → S' → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The angle of the constant crossing is not a multiple of `π`. -/
theorem neg_pi_div_two_ne (n : ℤ) : -(Real.pi / 2) ≠ (n : ℝ) * Real.pi := fun h => by
  have h2 : ((2 * n + 1 : ℤ) : ℝ) * Real.pi = 0 := by push_cast; linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · have h4 : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h3
    omega
  · exact Real.pi_ne_zero h3

/-- **A regular disc with a constant crossing added is regular.** -/
theorem isRegularDisc_glueDisk (hp : 2 < p) (hp' : p ≠ ⊤)
    (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
    (hW : IsOpen W) (hd : Disjoint e.target W) (hφ : IsCrossingCoord φ W A B c)
    (hA : A ⊆ W) (hB : B ⊆ W) (ha : ∀ i, a i ⊆ e.source) (hb : ∀ i, b i ⊆ e.source)
    {Tα Tβ : Set (SymmetricProductSpace S' (d + 1))}
    (hTα : Tα = torus (Fin.cons A fun i => e '' a i))
    (hTβ : Tβ = torus (Fin.cons B fun i => e '' b i))
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hsα : ∀ z ∈ torus a, ∃ G,
      TorusChart.IsStraightening J z (torus a) (TorusChart.coordIm d) G)
    (hsβ : ∀ z ∈ torus b, ∃ G,
      TorusChart.IsStraightening J z (torus b) (TorusChart.coordIm d) G)
    (hsplit : IsSplit e W K J')
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ φ.source, ∀ x : SymmetricProductSpace S d,
      (∀ r ∈ points x, r ∈ e.source) → K s q x = J s x)
    {x y : SymmetricProductSpace S d} (hx : ∀ r ∈ points x, r ∈ e.source)
    (hy : ∀ r ∈ points y, r ∈ e.source) {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hs : ∀ z, ∀ r ∈ points (u z), r ∈ e.source)
    (hreg : TR.IsRegularDisc p J (torus a) (torus b) x y u) :
    TR.IsRegularDisc p J' Tα Tβ (gluePoint e (x, c)) (gluePoint e (y, c)) (glueDisk e c u) := by
  obtain ⟨Φ₀, Ψ₀, V₀, W₀, ρ₀, R₀, hC₀, ξ₀, hu₀, hreg₀⟩ := hreg
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 φ.open_target 0 hφ.zero_mem_target
  obtain ⟨Φ, Ψ, V, W₁, ρ, R, hC, hρε, hmaps, ξ, hu, htransfer⟩ :=
    hC₀.exists_recentre hp hp' hu₀ (mapPoints d e).open_source hx hy hs hε
  have hreg₁ := htransfer J (EuclideanSpace ℝ (Fin 0)) 0 hreg₀
  obtain ⟨Ψ', W', hC'⟩ := isDiscChart_glueChart he hes hφ hmaps hW hd hC
    ((ball_subset_ball hρε).trans hball) hTα hTβ hA hB ha hb
  have hab := TR.isStripCoeff_chart hC isOpen_univ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
    (fun _ _ => hJ)
    (fun x₀ => ((PathCoefficients.contDiffOn_coefficients hJ.2 x₀).comp contDiff_snd.contDiffOn
      fun _ hb => hb.2))
    (fun _ _ => hsβ) (fun _ _ => hsα)
  obtain ⟨⟨r, hr, hle⟩, hval⟩ := hu
  obtain ⟨ξ', hrep, hreg'⟩ := isRegularZero_cons hp hp' hab le_rfl neg_pi_div_two_ne
    (a' := TR.chartLead (glueChart e φ Φ) fun _ : EuclideanSpace ℝ (Fin 0) => J')
    (b' := TR.chartZero (glueChart e φ Φ) fun _ : EuclideanSpace ℝ (Fin 0) => J')
    (fun q hq _ _ v hv => by
      have hsrc := hC'.subset_source (Set.mk_mem_prod hq hv)
      exact (glueChart_coefficients he hes hφ hmaps hC.isOpen_source hC.contMDiffOn hd hsrc
        (hC.isInvertible _ hsrc.1)).2 K J' J hsplit hq.1
          (hK q.1 hq.1 _ (φ.map_target hsrc.2) _ (hmaps hsrc.1)))
    (mem_univ _) hr hle hreg₁
  refine ⟨glueChart e φ Φ, Ψ', _, W', ρ, R, hC', ξ', ⟨⟨r, hr, fun q => ?_⟩, fun q hq => ?_⟩,
    hreg'⟩
  · rw [hrep]
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hle q))).2 fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using (norm_nonneg _).trans (hle q)
    · simpa using (norm_le_pi_norm _ i).trans (hle q)
  · have hext : stripForm (glueDisk e c u) q = gluePoint e (stripForm u q, c) := by
      simp only [stripForm, diskExtension]
      split_ifs <;> exact glueDisk_apply hs _
    show _ = gluePoint e (Φ (q, Fin.tail (CR.rep ξ' q)), φ.symm (turn q.1 * CR.rep ξ' q 0))
    rw [hext, hrep, hval q hq, Fin.tail_cons, Fin.cons_zero, mul_zero, hφ.symm_zero]

/-- **The discs of a split pair are regular**: every non-constant disc of the new diagram of a
class free of the basepoints is regular when the old ones are. -/
theorem IsSplitPair.isRegularDisc_of_isWFree {w : Fin k → S} {a' b' : Fin (d + 1) → Set S'}
    {w' : Fin k → S'} (h : IsSplitPair e W A B c a b w J a' b' w' J') (hp : 2 < p) (hp' : p ≠ ⊤)
    (hφ : IsCrossingCoord φ W A B c)
    (hsα : ∀ z ∈ torus a, ∃ G,
      TorusChart.IsStraightening J z (torus a) (TorusChart.coordIm d) G)
    (hsβ : ∀ z ∈ torus b, ∃ G,
      TorusChart.IsStraightening J z (torus b) (TorusChart.coordIm d) G)
    (hsplit : IsSplit e W K J')
    (hKc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ φ.source, ∀ x : SymmetricProductSpace S d,
      (∀ r ∈ points x, r ∈ e.source) → K s q x = J s x)
    {x y : SymmetricProductSpace S d} (hx : x ∈ torus a) (hy : y ∈ torus a)
    (hold : ∀ ψ : WhitneyClass (torus a) (torus b) x y, IsWFree a b w ψ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y ψ,
        (∃ z, u z ≠ x) → TR.IsRegularDisc p J (torus a) (torus b) x y u)
    {ψ : WhitneyClass (torus a') (torus b') (gluePoint e (x, c)) (gluePoint e (y, c))}
    (hψ : IsWFree a' b' w' ψ)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + 1))}
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin (d + 1) → ℂ) J' (torus a') (torus b')
      (gluePoint e (x, c)) (gluePoint e (y, c)) ψ)
    (hne : ∃ z, v z ≠ gluePoint e (x, c)) :
    TR.IsRegularDisc p J' (torus a') (torus b') (gluePoint e (x, c)) (gluePoint e (y, c)) v := by
  obtain ⟨-, hv, rfl, hol⟩ := hv
  have hmem := forall_mem_of_multiplicity_zero h.isClosed_lower' h.isClosed_upper' h.neck' hv
    hol fun i => (hψ i 0).2 rfl
  have hv' : IsWhitneyDisk (torus (Fin.cons A fun i => e '' a i))
      (torus (Fin.cons B fun i => e '' b i)) (gluePoint e (x, c)) (gluePoint e (y, c)) v := by
    rw [← h.torus_lower, ← h.torus_upper]; exact hv
  have hc : c ∈ A ∩ B := h.inter_eq ▸ Set.mem_singleton c
  obtain ⟨u, hs, rfl, hu, hol₁⟩ := exists_eq_glueDisk h.contMDiffOn h.contMDiffOn_symm hsplit
    (fun s hs x hx => hKc s hs c hφ.mem_source x hx)
    h.disjoint h.isOpen h.lower_new h.upper_new hc.1 h.lower_source h.upper_source
    h.interior_eq h.isPreconnected h.not_subset_compact hx hy hv' hol hmem
  have hcW : c ∈ W := h.lower_new hc.1
  have hne' : ∃ z, u z ≠ x := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, fun he => hz (by rw [glueDisk_apply hs, he])⟩
  have hfree : IsWFree a b w (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus a) (torus b) x y) := by
    intro i n
    have hz : HasClassMultiplicity SymmetricProductSpace.mk a b (w i)
        (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus a) (torus b) x y) 0 :=
      hasClassMultiplicity_zero_of_notMem_points hu fun z hz =>
        notMem_points_of_multiplicity_zero (fun j => (h.w_off' i j).1) (fun j => (h.w_off' i j).2)
          (h.standard_w' i) hv hol ((hψ i 0).2 rfl) z (by
            rw [h.w_eq, glueDisk_apply hs]
            exact (mem_points_gluePoint_iff (q := (u z, c)) h.disjoint ⟨hs z, hcW⟩
              (h.w_source i)).2 hz)
    exact ⟨fun hm => DiagramClasses.hasClassMultiplicity_unique (fun j => (h.w_off i j).1)
      (fun j => (h.w_off i j).2) hm hz, fun he => he ▸ hz⟩
  exact isRegularDisc_glueDisk hp hp' h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjoint hφ
    h.lower_new h.upper_new h.lower_source h.upper_source h.torus_lower h.torus_upper
    h.isAlmostComplexPath hsα hsβ hsplit hKc
    (fun r hr => (mem_piece_of_mem_torus h.lower_source hx hcW).1 r hr)
    (fun r hr => (mem_piece_of_mem_torus h.lower_source hy hcW).1 r hr) hs
    (hold _ hfree u ⟨h.isAlmostComplexPath, hu, rfl, hol₁⟩ hne')

end FloerAnalysis.Stab
