/-
The change of the field of a generator pushed off a compact set which misses the trajectories.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.BallIndependence

/-!
# The change of a field pushed off a compact set

The field of a generator equals the compatible field outside balls about closed trajectories.  On
every compact set which misses these trajectories it may be taken equal to the compatible field
without changing its class.

## Main results

* `FloerAnalysis.SpinBalls.exists_eqOn_compact`: the field pushed off the compact set.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer.IsGeneratorSpinClass

noncomputable section

namespace FloerAnalysis.SpinBalls

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {z : M} {x : Fin g → M}
  {w v : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **Pushing the change off a compact set.**  If a compact set misses the closed trajectories of
the tuple and of the base point, the class of the field of a generator has a field equal to the
compatible field on it. -/
theorem exists_eqOn_compact (hw : IsCompatibleField H₁ H₂ α β w) (σ τ : Equiv.Perm (Fin g))
    (hxα : ∀ k, x k ∈ range (α (σ k))) (hxβ : ∀ k, x k ∈ range (β (τ k))) (hz : z ∈ H₁ ∩ H₂)
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v) (hball : IsBallChange w z x v)
    {P : Set M} (hP : IsCompact P)
    (hoff : ∀ γ : ℝ → M, IsMIntegralCurve γ w → (γ 0 = z ∨ ∃ k, γ 0 = x k) →
      Disjoint P (closure (range γ))) :
    ∃ (u : ∀ q : M, TangentSpace (𝓡 3) q)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk v hv ∧
        ∀ q ∈ P, u q = w q := by
  obtain ⟨B₀, B, γ₀, γ, hB₀, hB, hd, hdd, hγ₀, hγ, hvw⟩ := hball
  set A : Option (Fin g) → Set M := fun i => i.elim B₀ B with hA
  set δ : Option (Fin g) → ℝ → M := fun i => i.elim γ₀ γ with hδ
  have hAball : ∀ i, IsChartBall (A i) := fun i => i.rec hB₀ hB
  have hAd : Pairwise fun i j => Disjoint (A i) (A j) := by
    rintro (_ | k) (_ | l) hkl
    exacts [absurd rfl hkl, hd l, (hd k).symm, hdd fun h => hkl (congrArg some h)]
  have hU : (⋃ i : Option (Fin g), A i) = B₀ ∪ ⋃ k, B k := iUnion_option _
  have hδc : ∀ i, Continuous (δ i) := fun i => i.rec
    (continuous_iff_continuousAt.2 fun t => (hγ₀.1 t).1)
    fun k => continuous_iff_continuousAt.2 fun t => ((hγ k).1 t).1
  have hPi : ∀ i, Disjoint P (closure (range (δ i))) := fun i => i.rec
    (hoff γ₀ hγ₀.1 (Or.inl hγ₀.2.1)) fun k => hoff (γ k) (hγ k).1 (Or.inr ⟨k, (hγ k).2.1⟩)
  have hsub : ∀ i, closure (range (δ i)) ⊆ interior (A i) ∩ Pᶜ := fun i q hq =>
    ⟨i.rec (fun hq => hγ₀.2.2 hq) (fun k hq => (hγ k).2.2 hq) hq,
      fun h => disjoint_left.1 (hPi i) h hq⟩
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  set N : Option (Fin g) → Set M := fun i =>
    connectedComponentIn (interior (A i) ∩ Pᶜ) (δ i 0) with hN
  have hNsub : ∀ i, closure (range (δ i)) ⊆ N i := fun i =>
    (isPreconnected_range (hδc i)).closure.subset_connectedComponentIn
      (subset_closure (mem_range_self _)) (hsub i)
  have hzero : ∀ i, {q ∈ A i | w q = 0} ⊆ N i := fun i q hq => by
    have hq' := zero_mem_closure hw hd hγ₀ hγ σ τ hxα hxβ hz hq.2
    obtain ⟨j, hjδ⟩ : ∃ j, q ∈ closure (range (δ j)) := by
      rcases hq' with hq' | hq'
      · exact ⟨none, hq'⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hq'
        exact ⟨some k, hk⟩
    obtain rfl : j = i := not_ne_iff.1 fun hne =>
      disjoint_left.1 (hAd hne) (interior_subset (hsub j hjδ).1) hq.1
    exact hNsub j hjδ
  have hfin : {q | w q = 0}.Finite := by
    obtain ⟨-, a₀, b₀, a, b, f, c, -, -, -, -, -, -, hz', -⟩ := hw
    exact (((finite_range a).insert a₀).union ((finite_range b).insert b₀)).subset
      fun q hq => (hz' q).1 hq
  obtain ⟨u, hu, hue⟩ := BallExtension.exists_isRelativeVectorField_eq_off hw.1.continuous hv
    hAball hAd (fun q hq => hvw q (by rwa [hU] at hq))
    (fun i => (isOpen_interior.inter hP.isClosed.isOpen_compl).connectedComponentIn)
    (fun i => isPreconnected_connectedComponentIn)
    (fun i => (connectedComponentIn_subset _ _).trans (inter_subset_left.trans interior_subset))
    (fun i => ⟨_, hNsub i (subset_closure (mem_range_self 0))⟩) hfin hzero
  have huP : ∀ q ∈ P, u q = w q := fun q hq => hue q fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact (connectedComponentIn_subset _ _ hi).2 hq
  refine ⟨u, hu, (Quotient.sound (SmoothEulerStructure.homologous_of_eqOn_compl_balls hv hu A hAball hAd
    fun q hq => ?_)).symm, huP⟩
  rw [hvw q (by rwa [hU] at hq), hue q fun h => hq ?_]
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact mem_iUnion.2 ⟨i, interior_subset (connectedComponentIn_subset _ _ hi).1⟩

end FloerAnalysis.SpinBalls
