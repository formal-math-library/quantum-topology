/-
Common points of a holomorphic curve and its small translates.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.FlowBox
import Canon.Lemmas.EmbeddedContact.Adjunction.Pairs
import Canon.Lemmas.EmbeddedContact.Local.Image

/-!
# Common points of a curve and its translates

A holomorphic curve in a symplectisation meets its small translates near each tangency to the
cylinders over the trajectories of the Reeb field, as often as the order of the tangency says, and
once more near a critical point for some translations that are as small as one likes.

## Main results

* `EmbeddedContact.Parametrisation.IsCurve.eventually_exists_finset`: tangencies.
* `EmbeddedContact.Parametrisation.IsCurve.frequently_exists_finset`: critical points.
-/

open Filter Manifold3 Set Topology FarFloer.Taubes
open BorderedFloer.Strips.Adjunction (HasOrder)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {u : Parametrisation M} {z w : u.Domain}

namespace Parametrisation.IsCurve

variable [T2Space M] (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J)
include hα hJ hu

/-- Double points of a curve are isolated where the curve is immersed. -/
theorem eventually_map_ne_map_self (hz : z ∈ u.interior) (hw : w ∈ u.interior) (hzw : z ≠ w)
    (h : u.map z = u.map w) (hd : curveDeriv u w ≠ 0) :
    ∀ᶠ r in 𝓝[≠] (z, w), u.map r.1 ≠ u.map r.2 := by
  have := hu.2.1
  rcases hu.exists_factor hα hJ hu hz hw h hd with ⟨N, hN, N', hN', h1⟩ | ⟨ψ, hψ, hψz, h1⟩
  · obtain ⟨U, hU, hi⟩ := hu.exists_injOn hα hJ hw hd
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hN (inter_mem hN' hU))] with r hr hr' h2
    have h3 := h1 _ hr'.1 _ hr'.2.1 h2
    exact hr (Prod.ext h3 (hi hr'.2.2 (mem_of_mem_nhds hU) (by rw [← h2, h3, h])))
  · have h2 : ∀ᶠ y in 𝓝 z, y ∉ u.injectivePoints := by
      filter_upwards [h1, hψ.continuousAt.eventually_mem (hu.isOpen_interior.mem_nhds (hψz ▸ hw)),
        (hψ.continuousAt.ne_iff_eventually_ne continuousAt_id).1 (hψz ▸ hzw.symm)]
        with y h2 h3 h4 h5
      exact h4 (h5.2.1 _ h3 h2.symm)
    obtain ⟨y, hy, hy'⟩ := (mem_closure_iff_frequently.1 ((hu.countable_compl hα hJ
      (S := u.injectivePoints) rfl).2.dense_of_chartedSpace z)).and_eventually h2 |>.exists
    exact absurd hy hy'

variable [CompactSpace M]

/-- **A curve in a flow box.**  Pairs of points in the box with one base point and heights that
differ by `c` are common points of the curve and a translate. -/
theorem exists_isFlowBoxCurve_finset (hz : z ∈ u.interior) {N : Set (u.Domain × u.Domain)}
    (hN : N ∈ 𝓝 (z, z)) :
    ∃ j l W Q, IsFlowBoxCurve j l W Q (chartAt ℂ z z) ∧
      (curveDeriv u z = 0 → fderiv ℝ W (chartAt ℂ z z) = 0 ∧ fderiv ℝ Q (chartAt ℂ z z) = 0) ∧
      (∀ m : ℤ, HasContactOrder α J u z m →
        HasOrder (fun ζ => fderiv ℝ Q ζ 1) (chartAt ℂ z z) m) ∧
      ∃ N' ∈ 𝓝 (chartAt ℂ z z),
        {ζ ∈ N' | ∃ ζ' ∈ N', ζ' ≠ ζ ∧ Q ζ' = Q ζ ∧ W ζ' = W ζ}.Countable ∧
        ∀ (c : ℝ) (S : Finset (ℂ × ℂ)),
          (∀ r ∈ S, r.1 ∈ N' ∧ r.2 ∈ N' ∧ Q r.1 = Q r.2 ∧ W r.1 = W r.2 + c) →
          ∃ S' : Finset (u.Domain × u.Domain), S'.card = S.card ∧
            ∀ r ∈ S', r ∈ N ∧ u.map r.1 = (u.shift c).map r.2 := by
  obtain ⟨j, l, W, Q, hb, h1, -, h2, h3⟩ := hu.exists_isFlowBoxCurve hα hJ hz
  set χ := chartAt ℂ z
  have hχ := mem_chart_target ℂ z
  have hc : ContinuousAt χ.symm (χ z) := χ.continuousAt_symm hχ
  have hχz : χ.symm (χ z) = z := χ.left_inv (mem_chart_source ℂ z)
  have hN1 : ∀ᶠ r : ℂ × ℂ in 𝓝 (χ z, χ z), (χ.symm r.1, χ.symm r.2) ∈ N := by
    have h4 : ContinuousAt (fun r : ℂ × ℂ => (χ.symm r.1, χ.symm r.2)) (χ z, χ z) :=
      (hc.comp (f := Prod.fst) continuousAt_fst).prodMk (hc.comp (f := Prod.snd) continuousAt_snd)
    exact h4 (by simpa only [hχz] using hN)
  obtain ⟨N₁, hN₁, N₂, hN₂, h4⟩ := mem_nhds_prod_iff.1 (h1.and hN1)
  let N' := N₁ ∩ N₂ ∩ (χ.target ∩ χ.symm ⁻¹' u.interior)
  have hN' : N' ∈ 𝓝 (χ z) := inter_mem (inter_mem hN₁ hN₂) (inter_mem (χ.open_target.mem_nhds hχ)
    (hc (hu.isOpen_interior.mem_nhds (by rwa [hχz]))))
  have h5 : ∀ ζ ∈ N', ∀ ζ' ∈ N', (∀ c : ℝ, u.map (χ.symm ζ) = (u.shift c).map (χ.symm ζ') ↔
      Q ζ = Q ζ' ∧ W ζ = W ζ' + c) ∧ (χ.symm ζ, χ.symm ζ') ∈ N := fun ζ hζ ζ' hζ' =>
    h4 (mk_mem_prod hζ.1.1 hζ'.1.2)
  refine ⟨j, l, W, Q, hb, h2, fun m => (h3 m).1, N', hN', ?_, fun c S hS => ?_⟩
  · refine MapsTo.countable_of_injOn (f := χ.symm) (t := u.injectivePointsᶜ) ?_
      (χ.symm.injOn.mono fun ζ hζ => hζ.1.2.1) (hu.countable_compl hα hJ rfl).2
    rintro ζ ⟨hζ, ζ', hζ', hne, hQ, hW⟩ h6
    have h7 := ((h5 ζ' hζ' ζ hζ).1 0).2 ⟨hQ, by simpa using hW⟩
    exact hne (χ.symm.injOn hζ'.2.1 hζ.2.1
      (h6.2.1 _ hζ'.2.2 (h7.trans (by simp [Parametrisation.shift]))))
  · classical
    refine ⟨S.image fun r => (χ.symm r.1, χ.symm r.2), Finset.card_image_of_injOn ?_, ?_⟩
    · intro r hr r' hr' h
      exact Prod.ext (χ.symm.injOn (hS r hr).1.2.1 (hS r' hr').1.2.1 (congrArg Prod.fst h))
        (χ.symm.injOn (hS r hr).2.1.2.1 (hS r' hr').2.1.2.1 (congrArg Prod.snd h))
    · intro r hr
      obtain ⟨r', hr', rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨hr1, hr2, hQ, hW⟩ := hS r' hr'
      exact ⟨(h5 _ hr1 _ hr2).2, ((h5 _ hr1 _ hr2).1 c).2 ⟨hQ, hW⟩⟩

/-- **Tangencies give common points** of a curve and its translates. -/
theorem eventually_exists_finset (hz : z ∈ u.interior) {m : ℕ} (hm : HasContactOrder α J u z m)
    {N : Set (u.Domain × u.Domain)} (hN : N ∈ 𝓝 (z, z)) :
    ∀ᶠ c : ℝ in 𝓝[≠] 0, ∃ S : Finset (u.Domain × u.Domain), S.card = m ∧
      ∀ r ∈ S, r ∈ N ∧ u.map r.1 = (u.shift c).map r.2 := by
  obtain ⟨j, l, W, Q, hb, -, h1, N', hN', hi, h2⟩ := hu.exists_isFlowBoxCurve_finset hα hJ hz hN
  filter_upwards [hb.exists_pairs (h1 m hm) hN' hi hN'] with c ⟨S, hS, hS'⟩
  obtain ⟨S', h3, h4⟩ := h2 c S hS'
  exact ⟨S', h3.trans hS, h4⟩

/-- **Critical points give one more common point** of a curve and its translates. -/
theorem frequently_exists_finset (hz : z ∈ u.interior) (hd : curveDeriv u z = 0) {m : ℕ}
    (hm : HasContactOrder α J u z m) {N : Set (u.Domain × u.Domain)} (hN : N ∈ 𝓝 (z, z)) :
    ∃ᶠ c : ℝ in 𝓝[≠] 0, ∃ S : Finset (u.Domain × u.Domain), S.card = m + 1 ∧
      ∀ r ∈ S, r ∈ N ∧ u.map r.1 = (u.shift c).map r.2 := by
  obtain ⟨j, l, W, Q, hb, h0, h1, N', hN', hi, h2⟩ := hu.exists_isFlowBoxCurve_finset hα hJ hz hN
  refine (hb.frequently_exists_pairs (h1 m hm) (h0 hd).2 (h0 hd).1 hN' hi hN').mono ?_
  rintro c ⟨S, hS, hS'⟩
  obtain ⟨S', h3, h4⟩ := h2 c S hS'
  exact ⟨S', h3.trans hS, h4⟩

end Parametrisation.IsCurve

end EmbeddedContact
