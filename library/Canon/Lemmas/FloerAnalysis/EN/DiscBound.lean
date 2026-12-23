/-
The energy of the holomorphic discs of a class against the multiplicities at the marked points.
-/
import Canon.Lemmas.FloerAnalysis.EN.Bound
import Canon.Lemmas.FloerAnalysis.EN.DiscCount
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.EN.ZeroEnergy
import Canon.Lemmas.HeegaardFloer.MultiplicityPositive

/-!
# The energy bound for holomorphic discs

For a path of nearly symmetric structures there is one constant `C` such that a holomorphic disc
of finite energy has energy at most `C M`, for every bound `M` on the multiplicities of its class
at the marked points (Ozsváth and Szabó, Lemma 3.5).  In particular a disc of a class without
positive multiplicity has no energy, and then it is constant (Lemma 3.2).

## Main results

* `FloerAnalysis.exists_energy_le_mul`: the bound, one constant for all classes.
* `FloerAnalysis.eq_of_mem_moduliSpace_of_energy_eq_zero`: a disc without energy is constant.
-/

open MeasureTheory Set Filter Metric SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis

/-- The energy on an open set depends only on the restriction of the map to it. -/
theorem energy_congr_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : M => TangentSpace 𝓘(ℝ, E) x)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {u v : ℂ → M} (h : EqOn u v Ω) :
    energy G Ω u = energy G Ω v := by
  unfold energy
  congr 1
  refine setLIntegral_congr_fun hΩ.measurableSet fun z hz => ?_
  have he : u =ᶠ[𝓝 z] v := h.eventuallyEq_of_mem (hΩ.mem_nhds hz)
  simp only [he.mfderiv_eq]
  set a : E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v z (1 : ℂ)
  set b : E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v z Complex.I
  exact congrArg (fun p : M => ENNReal.ofReal (G.inner p a a + G.inner p b b)) (h hz)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
    fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- A holomorphic disc without energy is constant at its starting point. -/
theorem eq_of_mem_moduliSpace_of_energy_eq_zero {Tα Tβ : Set (SymmetricProductSpace S d)}
    {x y : SymmetricProductSpace S d} {φ : WhitneyClass Tα Tβ x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ)
    (h0 : energy G (ball 0 1) (diskExtension u) = 0) (z : closedBall (0 : ℂ) 1) : u z = x := by
  obtain ⟨-, hW, -, hsm, -⟩ := hu
  have hball : EqOn (diskExtension u) (fun _ => diskExtension u 0) (ball 0 1) := fun w hw =>
    eq_of_energy_eq_zero isOpen_ball (convex_ball 0 1).isPreconnected
      (hsm.of_le (by simp)) h0 hw (mem_ball_self one_pos)
  have hclosed : EqOn (diskExtension u) (fun _ => diskExtension u 0) (closedBall 0 1) :=
    hball.of_subset_closure (MultiplicityUnique.continuousOn_diskExtension u) continuousOn_const
      ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).ge
  have hval : ∀ w : closedBall (0 : ℂ) 1, u w = diskExtension u 0 := fun w => by
    have := hclosed w.2
    rwa [diskExtension, dif_pos w.2] at this
  rw [hval z, ← hval ⟨-Complex.I, by simp⟩, hW.1 _ rfl]

variable [CompactSpace S] {a b : Fin d → Set S} {B : Set S}
  {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- **The energy bound for holomorphic discs.**  For a path of nearly symmetric structures one
constant `C` serves all classes: a disc of finite energy has energy at most `C M` when `M` bounds
the multiplicities of its class at the marked points. -/
theorem exists_energy_le_mul (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    (hN : IsChartNull (⋃ k, a k ∪ b k)) (hB : MeetsEveryRegion a b B)
    (hV : IsNearlySymmetricData SymmetricProductSpace.mk B (torus a ∪ torus b) V g)
    (hJ : IsNearlySymmetricPathFor
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) V g J) :
    ∃ C : ℝ≥0, ∀ (x y : SymmetricProductSpace S d) (φ : WhitneyClass (torus a) (torus b) x y)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)),
      u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ →
      energy G (ball 0 1) (diskExtension u) ≠ ⊤ →
      ∀ M : ℕ, (∀ z ∈ B, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk a b z φ n →
        n ≤ (M : ℤ)) →
      energy G (ball 0 1) (diskExtension u) ≤ C * M := by
  obtain ⟨hVo, hdiag, -, hT, hg⟩ := hV
  obtain ⟨C, hC0, hC⟩ := exists_isTamedField_of_path g G hVo hdiag hg hJ
  obtain ⟨K, hK⟩ := exists_energy_le_of_counts (g := g) G hg
  lift C to ℝ≥0 using hC0.le
  refine ⟨C * K, fun x y φ u hu hfin M hM => ?_⟩
  have hfinite := finite_diagonalPreimage hVo hdiag hJ.2.1 hT hu
  obtain ⟨-, hW, hφ, hsm, hhol⟩ := hu
  rw [ENNReal.coe_mul]
  refine hK V C (fun z => J (stripCoordinate z)) (ball 0 1) (diskExtension u)
    isOpen_ball hsm (fun z hz => ?_) hhol hfinite.countable hfin _ hN
    (fun w hw => isCompact_setOf_mem_points hW hw) M fun w hw F ε hF hε => ?_
  · have hs := MultiplicityPositive.stripCoordinate_mem_Icc hz
    exact ⟨hC _ hs, hJ.2.1 _ hs⟩
  · exact hasClassMultiplicity_le ha hb hB hM hw
      ⟨u, hW, hφ, hasMultiplicity_sum_sign hW hw hF hε⟩

end FloerAnalysis
