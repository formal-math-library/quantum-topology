/-
Null sets of classes of representations in slices.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.CentralMeasure
import Canon.Lemmas.Goldman.Ergodicity.LiouvilleExistence
import Canon.Lemmas.Goldman.Ergodicity.OrbifoldChart

/-!
# Null sets of classes in slices

In a slice of the representations with minimal infinitesimal centraliser the null sets of the
Liouville measure are those null in the parameters, and parameters whose velocities span the
first cohomology at a point of the slice span the parameters.

## Main results

* `Goldman.CompactErgodicity.measure_image_eq_zero_of_isSliceChart`,
  `Goldman.CompactErgodicity.volume_preimage_eq_zero_of_isSliceChart`: the null sets in slices.
* `Goldman.CompactErgodicity.span_eq_top_of_forall_cocycle`: velocities spanning the parameters.
-/

open Set Filter Function MeasureTheory LieGroup.ChartCalculus groupCohomology
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman.CompactErgodicity

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {g : ℕ}
  (e : π ≃* SurfaceGroup g) (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ X Y, Bc X Y = B X Y) {c : π × π →₀ ℤ}
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hnd : ∀ a, (∀ b, Bc a b = 0) → a = 0)
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {U : Set (π →* G)} (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π)
  {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    @Measure (HomConj π G) (borel (HomConj π G))}
  (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c U ν)
  {D : Set (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)))}
  {σ : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) → (π →* G)}

include e hBc hB hsym hnd hcyc hUW hν in
/-- A null set of parameters of a slice has a null set of classes. -/
theorem measure_image_eq_zero_of_isSliceChart (hS : IsSliceChart E D σ) (hDU : MapsTo σ D U)
    {Z : Set (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)))} (hZD : Z ⊆ D)
    (hZ : volume Z = 0) : ν ((fun q => HomConj.mk (σ q)) '' Z) = 0 := by
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have := secondCountableTopology_of_compact E G
  obtain ⟨ι, _, P, hP, hcov⟩ := hS.exists_injective_cover hBc hB hsym hcyc
  obtain ⟨Z', hZZ', hZ'm, hZ'0⟩ := exists_measurable_superset_of_null hZ
  refine measure_mono_null ?_ (measure_iUnion_null
    (s := fun i => (fun q => HomConj.mk (σ q)) '' (P i ∩ Z')) fun i => ?_)
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (hZD hq))
    exact mem_iUnion.2 ⟨i, q, ⟨hi, hZZ' hq⟩, rfl⟩
  · rw [hν.2.2.1 _ D σ hS.isOpen (fun γ q hq => (hS.contMDiffAt q hq γ).contMDiffWithinAt)
      (fun q hq => ⟨hDU hq, finrank_H1_eq_orbitSpaceDim e Bc hB hsym hnd (hUW (hDU hq))⟩)
      _ (inter_subset_left.trans (hP i).1) ((hP i).2.1.inter hZ'm)
      ((hP i).2.2.mono inter_subset_left)]
    exact setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_right hZ'0)

variable {r : ℝ} (hr : r ≠ 0)
  (hval : ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
    ∑ ab ∈ c.support, (c ab : ℝ) * f ab.1 ab.2 =
      r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))

include hBc hB hsym hnd hcyc hUW hν hr hval in
/-- A null set of classes has a null set of parameters in a slice. -/
theorem volume_preimage_eq_zero_of_isSliceChart (hS : IsSliceChart E D σ) (hDU : MapsTo σ D U)
    {T : Set (HomConj π G)} (hT : ν T = 0) :
    volume (D ∩ (fun q => HomConj.mk (σ q)) ⁻¹' T) = 0 := by
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have := secondCountableTopology_of_compact E G
  obtain ⟨ι, _, P, hP, hcov⟩ := hS.exists_injective_cover hBc hB hsym hcyc
  obtain ⟨T', hTT', hT'm, hT'0⟩ := exists_measurable_superset_of_null hT
  refine measure_mono_null ?_ (measure_iUnion_null
    (s := fun i => P i ∩ (fun q => HomConj.mk (σ q)) ⁻¹' T') fun i => ?_)
  · rintro q ⟨hq, hqT⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hq)
    exact mem_iUnion.2 ⟨i, hi, hTT' hqT⟩
  · have hm := hS.measurableSet_inter_preimage (hP i).1 (hP i).2.1 T' hT'm
    have h0 : ν ((fun q => HomConj.mk (σ q)) ''
        (P i ∩ (fun q => HomConj.mk (σ q)) ⁻¹' T')) = 0 :=
      measure_mono_null (fun _ ⟨q, hq, hqe⟩ => hqe ▸ hq.2) hT'0
    rw [hν.2.2.1 _ D σ hS.isOpen (fun γ q hq => (hS.contMDiffAt q hq γ).contMDiffWithinAt)
      (fun q hq => ⟨hDU hq, finrank_H1_eq_orbitSpaceDim e Bc hB hsym hnd (hUW (hDU hq))⟩)
      _ (inter_subset_left.trans (hP i).1) hm ((hP i).2.2.mono inter_subset_left)] at h0
    have hf : AEMeasurable (fun q => ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c σ q))
        (volume.restrict (P i ∩ (fun q => HomConj.mk (σ q)) ⁻¹' T')) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (((continuousOn_pairingDensity hBc fun y hy => hS.contMDiffAt y hy).mono
          (inter_subset_left.trans (hP i).1)).aemeasurable hm)
    rw [setLIntegral_eq_zero_iff' hm hf] at h0
    refine measure_mono_null (fun q hq => ?_) (ae_iff.1 h0)
    exact fun h => (ENNReal.ofReal_ne_zero_iff.2 (lt_of_le_of_ne (Real.sqrt_nonneg _)
      (pairingDensity_ne_zero_of_isSliceChart e B hBc hB hsym hnd hcyc hr hval hS
        ((hP i).1 hq.1)).symm)) (h hq)

omit [T2Space G] [CompactSpace G] in
include e Bc hB hsym hnd in
/-- Parameters whose velocities span the first cohomology at a point of a slice span the
parameters. -/
theorem span_eq_top_of_forall_cocycle {φ : π →* G}
    (hφ : φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) {n : ℕ}
    (hsm : ∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))) 𝓘(ℝ, E) ∞
      (fun q => σ q γ) 0) (hσ0 : σ 0 = φ)
    (v : Fin n → EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)))
    (h : ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (φ a) (u b)) →
      ∃ (a : Fin n → ℝ) (X : E), ∀ γ, u γ =
        ∑ i, a i • rightLogDeriv 𝓘(ℝ, E) (fun q => σ q γ) 0 (v i) +
          (chartAd 𝓘(ℝ, E) (φ γ) X - X)) :
    Submodule.span ℝ (range v) = ⊤ := by
  let V := fun (w : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))) γ =>
    rightLogDeriv 𝓘(ℝ, E) (fun q => σ q γ) 0 w
  have hV : ∀ w a b, V w (a * b) = V w a + chartAd 𝓘(ℝ, E) (φ a) (V w b) := fun w a b => by
    rw [← hσ0]
    exact DFunLike.congr_fun (rightLogDeriv_map_mul 𝓘(ℝ, E) hsm a b) w
  choose L hL using fun w => exists_cocycleValues_eq (hV w)
  have hinj : ∀ u u' : cocycles₁ (adRep ℝ E φ),
      cocycleValues φ u = cocycleValues φ u' → u = u' :=
    fun u u' h => Subtype.ext (funext fun γ => congrFun h γ)
  let L' : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) →ₗ[ℝ] H1 (adRep ℝ E φ) :=
    (H1π (adRep ℝ E φ)).hom.comp
      { toFun := L
        map_add' := fun x y => hinj _ _ (funext fun γ => by
          rw [map_add, Pi.add_apply, hL, hL, hL]
          exact map_add _ x y)
        map_smul' := fun t x => hinj _ _ (funext fun γ => by
          rw [RingHom.id_apply, map_smul, Pi.smul_apply, hL, hL]
          exact map_smul _ t x) }
  have hsurj : Surjective (L'.domRestrict (Submodule.span ℝ (range v))) := fun z => by
    obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective (H1π (adRep ℝ E φ))).1 inferInstance z
    obtain ⟨a, X, hX⟩ := h _ (cocycleValues_mul w)
    refine ⟨⟨∑ i, a i • v i, Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩, ?_⟩
    show H1π _ (L (∑ i, a i • v i)) = _
    rw [← sub_eq_zero, ← map_sub]
    refine (H1π_eq_zero_iff_cocycleValues _).2 ⟨-X, fun γ => ?_⟩
    rw [map_sub, Pi.sub_apply, hL, hX γ, map_neg]
    simp only [V, map_sum, map_smul]
    abel
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
  have : FiniteDimensional ℝ (H1 (adRep ℝ E φ)) := Module.Finite.of_surjective _ hsurj
  exact (finrank_euclideanSpace_fin.trans
    (finrank_H1_eq_orbitSpaceDim e Bc hB hsym hnd hφ).symm).trans_le
      (LinearMap.finrank_le_finrank_of_surjective hsurj)

end Goldman.CompactErgodicity
