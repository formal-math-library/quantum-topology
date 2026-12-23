/-
Two holomorphic curves have countably many common points.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.SameImage
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Chart
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OrbitCurve

/-!
# Common points of holomorphic curves

Two different holomorphic curves meet in isolated points. So a curve that is not the cylinder over a
closed orbit meets it at countably many heights.

## Main results

* `EmbeddedContact.Parametrisation.IsTamedCurve.countable_inter`
* `EmbeddedContact.Ends.IsFibredChart.countable_heights`
-/

open Filter Manifold3 Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {u v : Parametrisation M}

/-- **Two holomorphic curves** have countably many common points. -/
theorem Parametrisation.IsTamedCurve.countable_inter (hX : IsInvariantStructure X)
    (hu : u.IsTamedCurve α X) (hv : v.IsTamedCurve α X) (h : u.image ≠ v.image) :
    (u.image ∩ v.image).Countable := by
  have := hu.1
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ u.Domain
  let B : Set u.Domain := {y | ∃ c, curveDeriv v c = 0 ∧ c ∈ v.interior ∧ u.map y = v.map c}
  have h1 : (B ∩ u.interior).Countable := countable_of_isolated fun z hz =>
    (hu.eventually_forall_map_ne_map hX hv hz (Z := {c | curveDeriv v c = 0})
      fun y hy => hv.eventually_curveDeriv_ne_zero hX hy).mono
        fun y hy ⟨c, h1, h2, h3⟩ => hy c h1 h2 h3
  have h2 : ({y | u.map y ∈ v.image} ∩ (u.interior \ B)).Countable := by
    refine countable_of_isolated fun z hz => (hu.exists_branch_or_notMem_image hX hv hz.1
      fun w hw hwz h0 => hz.2 ⟨w, h0, hw, hwz.symm⟩).resolve_left ?_
    rintro ⟨ψ, hψ, hψz, h3⟩
    refine h (hu.image_eq_of_eventually hX hv hz.1 ?_)
    filter_upwards [h3, hψ.eventually_mem (hv.isOpen_interior.mem_nhds hψz)] with y h4 h5
      using ⟨_, h5, h4.symm⟩
  refine ((h1.union h2).image u.map).mono ?_
  rintro _ ⟨⟨z, hz, rfl⟩, hzv⟩
  by_cases hB : z ∈ B
  exacts [⟨z, .inl ⟨hB, hz⟩, rfl⟩, ⟨z, .inr ⟨hzv, hz, hB⟩, rfl⟩]

/-- **A holomorphic curve** meets the cylinder over a closed orbit at countably many heights. -/
theorem Ends.IsFibredChart.countable_heights [CompactSpace M] (hα : IsContactForm o α)
    (hX : IsTamedStructure α X) (hu : u.IsTamedCurve α X) {σ : ℤˣ} {C : Set M}
    {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
    {Φ : ℝ × ℝ × ℂ → ℝ × M} (hΦ : IsFibredChart α X σ C K Φ) (h : u.image ≠ univ ×ˢ C) :
    {s | ∃ t, Φ (s, t, 0) ∈ u.image}.Countable := by
  obtain ⟨γ, T, hγ, rfl, hΦ, -⟩ := hΦ.exists_isReebOrbit
  obtain ⟨hw, hwC, -⟩ := isTamedCurve_orbitCylinder hα hX hγ
  have h1 := (hu.countable_inter hX.toIsInvariantStructure hw (hwC ▸ h)).image Prod.fst
  have h2 : ((σ : ℤ) : ℝ) * T ≠ 0 := mul_ne_zero (by exact_mod_cast σ.ne_zero) hγ.1.ne'
  refine (h1.preimage_of_injOn (mul_right_injective₀ h2).injOn).mono ?_
  rintro s ⟨t, ht⟩
  refine ⟨_, ⟨ht, ?_⟩, by rw [hΦ]⟩
  rw [hwC, hΦ]
  exact ⟨mem_univ _, mem_range_self _⟩

end EmbeddedContact
