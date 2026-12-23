/-
Almost every class has all handles in a given conull set of pairs.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.NullClasses

/-!
# Tuples of handles at almost every class

At almost every class the pair of each handle lies in a given conjugation invariant conull set of
pairs: a pair of handle values only sees the generators off another handle.

## Main results

* `Goldman.CompactErgodicity.Orbit.measure_exists_handle_notMem_eq_zero`: the pairs.
-/

open MeasureTheory Set LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman.CompactErgodicity.Orbit

/-- The preimage of a null set of pairs under two distinct coordinates is null. -/
theorem measure_pi_preimage_pair_eq_zero {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {s t : ι} (hst : s ≠ t) {T : Set (α × α)}
    (hT : μ.prod μ T = 0) :
    Measure.pi (fun _ : ι => μ) ((fun f => (f s, f t)) ⁻¹' T) = 0 := by
  classical
  have hm : Measurable fun f : ι → α => (f s, f t) :=
    (measurable_pi_apply s).prodMk (measurable_pi_apply t)
  refine (MeasurePreserving.mk hm (Measure.prod_eq fun A B hA hB => ?_).symm
    ).quasiMeasurePreserving.preimage_null hT
  rw [Measure.map_apply hm (hA.prod hB)]
  rw [show (fun f : ι → α => (f s, f t)) ⁻¹' A ×ˢ B =
      univ.pi fun i => if i = s then A else if i = t then B else univ by
    ext f
    simp only [mem_preimage, mem_prod, mem_univ_pi]
    refine ⟨fun h i => ?_, fun h => ⟨by simpa using h s, by simpa [hst.symm] using h t⟩⟩
    split_ifs with hs ht
    exacts [hs ▸ h.1, ht ▸ h.2, mem_univ _], Measure.pi_pi,
    Finset.prod_eq_mul s t hst (fun i _ hi => by simp [hi.1, hi.2])
      (fun h => absurd (Finset.mem_univ s) h) fun h => absurd (Finset.mem_univ t) h]
  simp [hst.symm]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {g : ℕ}
  (e : π ≃* SurfaceGroup g) (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ X Y, Bc X Y = B X Y) {c : π × π →₀ ℤ}
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {U : Set (π →* G)} (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π)
  (hUo : IsOpen[homTopology π G] U)
  {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    @Measure (HomConj π G) (borel (HomConj π G))}
  (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c U ν)
  {r : ℝ} (hr : r ≠ 0)
  (hval : ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
    ∑ ab ∈ c.support, (c ab : ℝ) * f ab.1 ab.2 =
      r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
  {O : Set (G × G)} (hO : μ.prod μ Oᶜ = 0)
  (hOinv : ∀ a b K, (a, b) ∈ O → (K * a * K⁻¹, K * b * K⁻¹) ∈ O)

include hBc hB hsym hpos hcyc hUW hUo hν hr hval hO hOinv in
/-- **Every handle is in a conull set at almost every class.** -/
theorem measure_exists_handle_notMem_eq_zero (hg : 2 ≤ g) :
    ν (HomConj.mk '' {φ | ∃ i, (genValues e φ (.inl i), genValues e φ (.inr i)) ∉ O}) = 0 := by
  classical
  let _ := homConjTopology π G
  have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
  rw [Set.ofPred_exists, image_iUnion]
  refine measure_iUnion_null fun i => ?_
  obtain ⟨j, hj⟩ := exists_ne i
  refine measure_rest_mem_eq_zero e B hBc hB hsym hpos hcyc hUW hUo hν hr hval μ hg j
    (N := (fun f => (f ⟨.inl i, hj.symm⟩, f ⟨.inr i, hj.symm⟩)) ⁻¹' Oᶜ)
    (measure_pi_preimage_pair_eq_zero μ (fun h => Sum.inl_ne_inr (congrArg Subtype.val h)) hO)
    fun k f hf hk => hf ?_
  simpa [mul_assoc] using hOinv _ _ k⁻¹ hk

end Goldman.CompactErgodicity.Orbit
