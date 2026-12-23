/-
Lemmas only: curves in general position are transverse to a four-chain.
-/
import Canon.Lemmas.BareCurves.Linear.SpanningFields
import Canon.Lemmas.BareCurves.ParametricTransversality

/-!
# Curves and four-chains in general position

Let the maps `w z` of a surface with boundary on a threefold depend on finitely many parameters, and
move freely at each inner point where they are not transverse to a four-chain.  Then the maps whose
parameters solve an equation `y z = c` are transverse to the chain, for almost all `c`, if the
equation has at least as many components as there are parameters.

## Main results

* `BareCurves.IsMapFamily.ae_isTransverse`: almost all maps are transverse to the chain.
-/

open Function Manifold MeasureTheory Module Set SkeinCount
open scoped ContDiff

namespace BareCurves

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P]
  [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure] {U : Set V} {y : V → P}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [SecondCountableTopology X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {J : EndoField E X} {w : V → S → X} {o : Orientation (𝓡 3) M}
  {a : ∀ m : M, TangentSpace (𝓡 3) m} (C : FourChain J i o a)

/-- For almost all `c` the maps `w z` with `y z = c` are transverse to the chain, if there are at
most as many parameters as equations. -/
theorem IsMapFamily.ae_isTransverse (h : IsMapFamily (fun _ => J) i U w)
    (hy : ContDiffOn ℝ ∞ y U) (hd : finrank ℝ V ≤ finrank ℝ P)
    (hk : ∀ z ∈ U, nodes i (w z) = ∅)
    (ha : ∀ z ∈ U, ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = w z p →
      LinearIndependent ℝ ![edgeDeriv E (w z) p, threefoldDeriv i m (a m)])
    (hj : ∀ z ∈ U, ∀ p ∈ (𝓡∂ 2).interior S, ∀ x, w z p = C.toFun x →
      ¬ Surjective (sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) (w z) C.toFun p x) →
        HasVelocities (E := E) i w z {p}) :
    ∀ᵐ c ∂μ, ∀ z ∈ U, y z = c → C.IsTransverse (w z) := by
  have hC := C.isFourChain
  have hwz (z : V) (hz : z ∈ U) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (w z) := fun p =>
    (h.contMDiffOn.contMDiffAt ((h.isOpen.prod isOpen_univ).mem_nhds ⟨hz, mem_univ p⟩)).comp p
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hns (z : V) (hz : z ∈ U) (p : S) (hp : p ∈ (𝓡∂ 2).interior S) : w z p ∉ range i :=
    fun hpi => (hk z hz).le (.inr ⟨hp, hpi⟩ : p ∈ nodes i (w z))
  -- the spaces are second countable
  have := ChartedSpace.locallyCompactSpace E X
  have : SigmaCompactSpace C.carrier := ⟨⟨fun n => C.toFun ⁻¹' compactCovering X n,
    fun n => hC.isProperMap.isCompact_preimage (isCompact_compactCovering X n),
    by rw [← preimage_iUnion, iUnion_compactCovering, preimage_univ]⟩⟩
  have (n : ℕ) [NeZero n] : SecondCountableTopology (EuclideanHalfSpace n) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) C.carrier
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  refine (ae_surjective_sumDeriv μ h.isOpen hy hd h.contMDiffOn hC.contMDiff fun z hz p hp x hx hpx
    e => ?_).mono fun c hc z hz hzc => ⟨hwz z hz, fun p hp => ?_, hns z hz, fun p hp x hx => ?_⟩
  · have hD (v : V) (b : EuclideanSpace ℝ (Fin 2)) :
        (show V × EuclideanSpace ℝ (Fin 2) →L[ℝ] E from mfderiv (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E)
          (fun q : V × S => w q.1 q.2) (z, p)) (v, b) =
            familyVelocity E w z v p + curveDeriv (w z) p b :=
      mfderiv_prod_eq_add_apply ((h.contMDiffOn.contMDiffAt ((h.isOpen.prod isOpen_univ).mem_nhds
        ⟨hz, mem_univ p⟩)).mdifferentiableAt (by simp))
    by_cases hs : Surjective (sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) (w z) C.toFun p x)
    · obtain ⟨⟨b, b'⟩, rfl⟩ := hs e
      exact ⟨((0, b), b'), congrArg (· + _) ((hD 0 b).trans ((congrArg (· + _)
        (map_zero _)).trans (zero_add _)))⟩
    · obtain ⟨ξ, hξ, rfl, hξb⟩ := exists_isSmoothAlong_eq h.isSmoothEmbedding (hwz z hz)
        (h.mapsTo z hz) (p₀ := p) (e := e) fun hb =>
          absurd hb (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 hp)
      obtain ⟨v, η, -, -, hv⟩ := hj z hz p hp x hpx hs ξ 0 hξ fun q hq => ⟨rfl, hξb q hq⟩
      exact ⟨((v, η p), 0), (congrArg₂ (· + ·) ((hD v (η p)).trans (hv p rfl).1)
        (map_zero (show EuclideanSpace ℝ (Fin 4) →L[ℝ] E from
          mfderiv (𝓡∂ 4) 𝓘(ℝ, E) C.toFun x))).trans (add_zero _)⟩
  · obtain ⟨m, hm⟩ := h.mapsTo z hz hp
    exact ⟨m, hm, ha z hz p hp m hm⟩
  · refine hc z hz hzc p hp x (((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint x).resolve_right
      fun hb => ?_) hx
    obtain ⟨m, rfl⟩ := hC.isBoundary.2.2.1.ge hb
    exact hns z hz p hp ⟨_, (hx.trans (hC.apply_edge m)).symm⟩

end BareCurves
