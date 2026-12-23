/-
The tangent spaces along a map with boundary on a totally real submanifold.
-/
import Canon.Lemmas.BareCurves.MapFamily.Equation

/-!
# The tangent spaces along a map are a summand

## Main results

* `BareCurves.IsFlatSet.isBoundaryBundle`: the tangent spaces of a submanifold are a bundle at the
  boundary of a surface.
* `BareCurves.exists_isTangentSummand`: **the tangent spaces along a map are a summand** of a
  trivial bundle, with the tangent spaces of a totally real submanifold at the boundary.
-/

open Set SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {L : Set X} {T : X → Set E} {u : S → X}

/-- The tangent spaces of a submanifold, at the boundary of a surface. -/
theorem IsFlatSet.isBoundaryBundle (hL : IsFlatSet L T) (hu : Continuous u)
    (hb : MapsTo u ((𝓡∂ 2).boundary S) L) : IsBoundaryBundle (fun p => T (u p)) u where
  exists_submodule p hp := by
    obtain ⟨c, -, -, V, h⟩ := hL _ (hb hp)
    exact ⟨V.comap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u p)).toLinearMap,
      ext fun e => (h.self_of_nhds.2 (hb hp) e).symm⟩
  exists_chartField p₀ hp₀ e he := by
    obtain ⟨c, hc, hx, V, h⟩ := hL _ (hb hp₀)
    obtain ⟨v, rfl⟩ := exists_chartField_eq hc hx e
    have hv := (h.self_of_nhds.2 (hb hp₀) _).1 he
    rw [mfderiv_chartField hc hx] at hv
    refine ⟨c, hc, hx, v, rfl, ?_⟩
    filter_upwards [hu.continuousAt.eventually h,
      hu.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx)] with p hp hpc hpb
    exact (hp.2 (hb hpb) _).2 ((mfderiv_chartField hc hpc v).symm ▸ hv)

/-- **The tangent spaces along a map are a summand** of a trivial bundle, if the map has its
boundary on a totally real submanifold. -/
theorem exists_isTangentSummand [IsManifold 𝓘(ℝ, E) ∞ X] [BorderedRiemannSurface S] [CompactSpace S]
    [FiniteDimensional ℝ E] {I : S → E →L[ℝ] E}
    (hI : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => I p (w p))
    (hI' : ∀ p e, I p (I p e) = -e) (hL : IsFlatSet L T) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hb : MapsTo u ((𝓡∂ 2).boundary S) L)
    (hT : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ e, ∃! t : E × E, t.1 ∈ T (u p) ∧ t.2 ∈ T (u p) ∧
      t.1 + I p t.2 = e) :
    ∃ (n : ℕ) (a : S → E →L[ℝ] (Fin n → ℂ)) (b : S → (Fin n → ℂ) →L[ℝ] E),
      IsTangentSummand u I (fun p => T (u p)) a b := by
  have hR := hL.isBoundaryBundle hu.continuous hb
  have h0 {p} (hp : p ∈ (𝓡∂ 2).boundary S) : (0 : E) ∈ T (u p) := by
    obtain ⟨V, hV⟩ := hR.exists_submodule p hp
    exact hV.le V.zero_mem
  have hS : SpansAlong I (fun p => T (u p)) u :=
    { hR with
      contMDiff := hu
      isSmoothAlong := hI
      apply_apply := hI'
      exists_add_eq := fun p hp e =>
        let ⟨t, ht, _⟩ := hT p hp e
        ⟨t.1, ht.1, t.2, ht.2.1, ht.2.2⟩ }
  obtain ⟨n, -, a, b, -, ha, hb, hab, hba, hr⟩ := hS.exists_summand (π := fun _ => .id ℝ E)
    (fun _ => id) (fun _ _ => rfl) (fun _ _ => rfl) fun p hp v hv w hw h => congrArg Prod.fst
      ((hT p hp v).unique (y₁ := (v, 0)) (y₂ := (0, w))
        ⟨hv, h0 hp, by rw [map_zero, add_zero]⟩ ⟨h0 hp, hw, (zero_add _).trans h.symm⟩)
  refine ⟨n, a, b, ha, hb, fun p e => (hab p e).1, fun p e => (hab p e).2.2,
    fun p z => (hba p z).2, fun p hp => (hr p hp).1, fun p hp z hz => ?_⟩
  obtain ⟨v, hv, h⟩ := (hr p hp).2 fun k => (z k).re
  have h1 : (fun k => ((z k).re : ℂ)) = z := funext fun k => Complex.ext rfl (hz k).symm
  rw [h1] at h
  exact h ▸ hv

end BareCurves
