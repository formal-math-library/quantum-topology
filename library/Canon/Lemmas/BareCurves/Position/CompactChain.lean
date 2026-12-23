/-
The curves near a given one meet a four-chain in a compact set of inner points.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.FourChain
import Canon.Lemmas.BareCurves.Position.Near

/-!
# Hits near a given curve

A four-chain leaves a threefold along `J a` and `-J a` for a vector field `a`, and a curve `u` along
`J b`, where `b` is the direction of its boundary.  If `a` and `b` are independent, the curves near
`u` do not meet the chain near the boundary.

## Main result

* `BareCurves.exists_isCompact_chain`: the hits are in a compact set of inner points.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

open NearMaps

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {J : EndoField E X} {o : Manifold.Orientation (𝓡 3) M}
  {a : ∀ m : M, TangentSpace (𝓡 3) m} (C : FourChain J i o a) {u : S → X}
  (hu : IsMapFamily (fun _ : Fin 0 → ℝ => J) i univ fun _ => u)

include hu

/-- Near a boundary point where the chain leaves the threefold in another direction, the curves near
`u` meet the chain at the boundary only. -/
private theorem eventually_mem_boundary_of_mem_range {p : S} (hp : p ∈ (𝓡∂ 2).boundary S)
    (ha : ∀ m, i m = u p →
      LinearIndependent ℝ ![edgeDeriv E u p, threefoldDeriv i m (a m)]) :
    ∀ᶠ q in nearMaps E i u ×ˢ 𝓝 p, q.1.1 q.2 ∈ range C.toFun → q.2 ∈ (𝓡∂ 2).boundary S := by
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  have h0 := (tendsC1_nearMaps hu).tendsto (mem_univ p)
  have hC := C.isFourChain.contMDiff
  obtain ⟨N, hN, -, hNc⟩ := local_compact_nhds (x := u p) univ_mem
  have h1 : ∀ᶠ q in nearMaps E i u ×ˢ 𝓝 p, ∀ x ∈ C.toFun ⁻¹' N, q.1.1 q.2 = C.toFun x →
      q.2 ∈ (𝓡∂ 2).boundary S := by
    refine eventually_forall_of_isCompact (C.isFourChain.isProperMap.isCompact_preimage hNc)
      fun x _ => ?_
    by_cases hx : u p = C.toFun x
    swap
    · exact (((h0.comp tendsto_fst).prodMk_nhds ((hC.continuous.tendsto x).comp
        tendsto_snd)).eventually (isClosed_diagonal.isOpen_compl.mem_nhds hx)).mono fun q hq h =>
          (hq h).elim
    obtain ⟨m', rfl⟩ := C.isFourChain.mem_range x (hx ▸ hu.mapsTo 0 (mem_univ _) hp)
    obtain ⟨(ν : EuclideanSpace ℝ (Fin 4)), -, hν⟩ := C.exists_ray m'
    obtain ⟨k, hk, hνk⟩ : ∃ k : ℝ, k ≠ 0 ∧
        @Eq E (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) C.toFun (C.edge m') ν)
          (k • structureAt J (i (Sum.elim id id m'))
            (threefoldDeriv i (Sum.elim id id m') (a (Sum.elim id id m')))) := by
      rcases m' with m | m
      · exact ⟨-1, by simp, by rw [neg_one_smul]; exact hν⟩
      · exact ⟨1, one_ne_zero, by rw [one_smul]; exact hν⟩
    have hm := (C.isFourChain.apply_edge m').symm.trans hx.symm
    have hCS := C.isFourChain.isBoundary.2.2.1
    have hCi : MapsTo C.toFun ((𝓡∂ 4).boundary C.carrier) (range i) := by
      rw [← hCS]
      rintro _ ⟨m, rfl⟩
      exact C.isFourChain.apply_edge m ▸ mem_range_self _
    have hm' : C.edge m' ∈ (𝓡∂ 4).boundary C.carrier := hCS ▸ mem_range_self m'
    generalize Sum.elim id id m' = m at hm hνk
    let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] E := mfderiv (𝓡∂ 4) 𝓘(ℝ, E) C.toFun (C.edge m')
    have hDν : D ν = k • structureAt J (i m) (threefoldDeriv i m (a m)) := hνk
    have hD : ∀ w : EuclideanSpace ℝ (Fin 4), w 0 = 0 → D w ∈ threefoldTangent E i m :=
      fun w hw => mfderiv_mem_range_threefoldDeriv hu.isSmoothEmbedding
        (hC.mdifferentiable (by simp) _) hCi hm' (hm.trans hx) (by simp [hw])
    obtain ⟨h2, c, hc, h3⟩ := exists_edge hu hp hm
    have hν0 : ν 0 ≠ 0 := fun h => by
      have h4 := hD ν h
      rw [hDν] at h4
      have h5 : (0 : E) - k • structureAt J (i m) (threefoldDeriv i m (a m)) ∈
          threefoldTangent E i m := by
        rw [zero_sub]
        exact neg_mem h4
      have h6 : (0 : ℝ) = 0 ∧ (1 : ℝ) = 0 :=
        eq_zero_of_sub_mem_threefoldTangent hu h2 ⟨_, rfl⟩ (ha m hm) hc hk h3 h5 (by simp)
      exact one_ne_zero h6.2
    have h1 : D (EuclideanSpace.single 0 (1 : ℝ)) -
        ((ν 0)⁻¹ * k) • structureAt J (i m) (threefoldDeriv i m (a m)) ∈
          threefoldTangent E i m := by
      have h4 := hD (EuclideanSpace.single 0 (1 : ℝ) - (ν 0)⁻¹ • ν) (by simp [hν0])
      rw [map_sub, map_smul, hDν, smul_smul] at h4
      exact h4
    have h4 := (tendsC1_nearMaps hu).eventually_mem_boundary_of_eq (fun v => v.2.1)
      ((hu.contMDiff (mem_univ 0)).mdifferentiable (by simp)) (fun v => v.2.2) hp
        (g' := fun _ => C.toFun) (fun ξ _ => ((hC.continuous_tangentMap (by simp)).tendsto ξ).comp
          tendsto_snd) (fun _ => hC) (hC.mdifferentiable (by simp)) (fun _ => hCi) hm'
            hu.isSmoothEmbedding hm (hm.trans hx) fun y z hyz =>
              eq_zero_of_sub_mem_threefoldTangent hu h2 ⟨_, rfl⟩ (ha m hm) hc
                (mul_ne_zero (inv_ne_zero hν0) hk) h3 h1 hyz
    rw [nhds_prod_eq] at h4
    exact (tendsto_prodAssoc.eventually h4).mono fun q hq h => (hq h).1
  filter_upwards [h1, h0.eventually hN] with q h1 h2 ⟨x, hx⟩
  exact h1 x (show C.toFun x ∈ N from hx ▸ h2) hx.symm

/-- **The curves near `u` meet the chain** in a compact set of inner points. -/
theorem exists_isCompact_chain [CompactSpace S] (ha : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p →
      LinearIndependent ℝ ![edgeDeriv E u p, threefoldDeriv i m (a m)]) :
    ∃ T ⊆ (𝓡∂ 2).interior S, IsCompact T ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set V)
        (w : V → S → X), IsMapFamily (fun _ => J) i U w → ∀ z₀ ∈ U, w z₀ = u →
        ∀ᶠ z in 𝓝 z₀, ∀ p ∈ (𝓡∂ 2).interior S, w z p ∈ range C.toFun → p ∈ T := by
  obtain ⟨T, hT, hTc, hT'⟩ := exists_isCompact_of_eventually (isCompact_univ (X := S))
    ((𝓡∂ 2).isOpen_interior (M := S) (n := ∞) (by simp)) (l := nearMaps E i u)
    (D := fun v p => p ∈ (𝓡∂ 2).interior S ∧ v.1 p ∈ range C.toFun) fun p hp => by
      have hpS : p ∈ (𝓡∂ 2).boundary S :=
        by_contra fun h => hp.2 (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).2 h)
      filter_upwards [eventually_mem_boundary_of_mem_range C hu hpS (ha p hpS)] with q hq ⟨h1, h2⟩
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint q.2).1 h1 (hq h2)
  refine ⟨T, hT.trans inter_subset_right, hTc, fun V _ _ _ U w h z₀ hz hw => ?_⟩
  subst hw
  exact h.eventually_of_nearMaps hz
    (P := fun v => ∀ p ∈ (𝓡∂ 2).interior S, v p ∈ range C.toFun → p ∈ T)
      (hT'.mono fun v hv p hp hpC => hv p (mem_univ p) ⟨hp, hpC⟩)

end BareCurves
