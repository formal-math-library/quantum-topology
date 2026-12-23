/-
Null sets of classes read in submersive families of representations.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.LocalTransitiveClasses
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
# Null sets under submersions

A map with surjective derivative at a point is near it a linear surjection after a change of
coordinates, so null sets are exactly the sets with null preimage.  Hence, if the velocities of a
family of representations and the coboundaries span the cocycles at one of its members, a set of
classes is null for the Liouville measure near that class exactly when it is null in the family.

## Main results

* `Goldman.CompactErgodicity.exists_nhds_null_iff_of_surjective_fderiv`
* `Goldman.CompactErgodicity.exists_nhds_classes_null_iff_of_family`
-/

open Set Filter MeasureTheory Function LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman.CompactErgodicity

section Submersion


variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] (μ : Measure X) [μ.IsAddHaarMeasure]
  (ν : Measure Y) [ν.IsAddHaarMeasure]

omit [FiniteDimensional ℝ Y] in
/-- The preimage of a null set under a surjective linear map is null. -/
theorem measure_preimage_linearMap_eq_zero {L : X →L[ℝ] Y} (hL : Surjective L) {Z : Set Y}
    (hZ : ν Z = 0) : μ (L ⁻¹' Z) = 0 := by
  obtain ⟨Z', hZZ', hZ'm, hZ'0⟩ := exists_measurable_superset_of_null hZ
  have h := (ae_comp_linearMap_mem_iff L.toLinearMap μ ν hL hZ'm.compl).2
    (measure_eq_zero_iff_ae_notMem.1 hZ'0)
  exact measure_mono_null (preimage_mono hZZ') (measure_eq_zero_iff_ae_notMem.2 h)

/-- A measurable set whose preimage under a surjective linear map is null in an open set is null
in the image of that open set. -/
theorem measure_inter_image_linearMap_eq_zero {L : X →L[ℝ] Y} (hL : Surjective L) {T : Set X}
    (hT : IsOpen T) {Z : Set Y} (hZ : MeasurableSet Z) (h0 : μ (T ∩ L ⁻¹' Z) = 0) :
    ν (L '' T ∩ Z) = 0 := by
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense (LinearMap.ker L.toLinearMap)
  have hTm : MeasurableSet (L '' T) :=
    (L.toLinearMap.isOpenMap_of_finiteDimensional hL T hT).measurableSet
  have h : μ (L ⁻¹' (L '' T ∩ Z)) = 0 := by
    refine measure_mono_null (t := ⋃ k ∈ D, (fun x => x + -(k : X)) ⁻¹' (T ∩ L ⁻¹' Z)) ?_
      ((measure_biUnion_null_iff hD).2 fun k _ => (measure_preimage_add_right μ _ _).trans h0)
    rintro x ⟨⟨t, ht, htx⟩, hxZ⟩
    have hxt : x - t ∈ LinearMap.ker L.toLinearMap := by simp [htx]
    obtain ⟨k, hkD, hk⟩ := hDd.exists_mem_open
      (hT.preimage ((continuous_const (y := x)).add continuous_subtype_val.neg))
      ⟨⟨x - t, hxt⟩, show x + -(x - t) ∈ T by simpa using ht⟩
    have hLk : L (k : X) = 0 := k.2
    exact mem_iUnion₂.2 ⟨k, hkD, hk, show L (x + -(k : X)) ∈ Z by simpa [hLk] using hxZ⟩
  refine measure_eq_zero_iff_ae_notMem.2
    ((ae_comp_linearMap_mem_iff L.toLinearMap μ ν hL (hTm.inter hZ).compl).1 ?_)
  exact measure_eq_zero_iff_ae_notMem.1 h

/-- **Null sets under a submersion.** -/
theorem exists_nhds_null_iff_of_surjective_fderiv {s : X → Y} {z₀ : X}
    (hs : ContDiffAt ℝ 1 s z₀) (hsurj : Surjective (fderiv ℝ s z₀)) :
    ∃ N : Set X, IsOpen N ∧ z₀ ∈ N ∧ ∀ N' ⊆ N, IsOpen N' → IsOpen (s '' N') ∧
      ∀ Z : Set Y, (ν Z = 0 → μ (N' ∩ s ⁻¹' Z) = 0) ∧
        (MeasurableSet Z → μ (N' ∩ s ⁻¹' Z) = 0 → ν (s '' N' ∩ Z) = 0) := by
  set L := fderiv ℝ s z₀
  obtain ⟨r, hr⟩ := L.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  let R : Y →L[ℝ] X := r.toContinuousLinearMap
  have hLR : ∀ y, L (R y) = y := fun y => LinearMap.congr_fun hr y
  -- a local change of coordinates that makes the map linear
  let Ψ : X → X := fun z => z + R (s z - L z)
  have hΨ : ContDiffAt ℝ 1 Ψ z₀ :=
    contDiffAt_id.add (R.contDiff.contDiffAt.comp z₀ (hs.sub L.contDiff.contDiffAt))
  have hΨd : HasFDerivAt Ψ ((ContinuousLinearEquiv.refl ℝ X : X ≃L[ℝ] X) : X →L[ℝ] X) z₀ := by
    refine ((hasFDerivAt_id z₀).add (R.hasFDerivAt.comp z₀
      ((hs.differentiableAt one_ne_zero).hasFDerivAt.sub L.hasFDerivAt))).congr_fderiv ?_
    ext v
    simp [L]
  have hfac : ∀ z, L (Ψ z) = s z := fun z => by simp [Ψ, hLR]
  let e := hΨ.toOpenPartialHomeomorph Ψ hΨd one_ne_zero
  have he : ∀ z, e z = Ψ z := fun z => rfl
  set G := hΨ.localInverse hΨd one_ne_zero
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ e.source ∧ DifferentiableAt ℝ Ψ z ∧
      DifferentiableAt ℝ G (Ψ z) ∧ G (Ψ z) = z := by
    have hG : ∀ᶠ y in 𝓝 (Ψ z₀), DifferentiableAt ℝ G y :=
      ((hΨ.to_localInverse hΨd one_ne_zero).eventually (by simp)).mono
        fun _ h => h.differentiableAt one_ne_zero
    exact (e.open_source.eventually_mem (hΨ.mem_toOpenPartialHomeomorph_source hΨd one_ne_zero)).and
      (((hΨ.eventually (by simp)).mono fun _ h => h.differentiableAt one_ne_zero).and
      ((hΨ.continuousAt.eventually hG).and
        (hΨ.hasStrictFDerivAt' hΨd one_ne_zero).eventually_left_inverse))
  obtain ⟨N, hN, hNo, hz₀⟩ := eventually_nhds_iff.1 hev
  refine ⟨N, hNo, hz₀, fun N' hN' hN'o => ?_⟩
  have himg : s '' N' = L '' (e '' N') := by
    rw [image_image]
    exact image_congr' fun z => ((congrArg L (he z)).trans (hfac z)).symm
  have hopen : IsOpen (e '' N') :=
    e.isOpen_image_of_subset_source hN'o fun z hz => (hN z (hN' hz)).1
  refine ⟨himg ▸ L.toLinearMap.isOpenMap_of_finiteDimensional hsurj _ hopen, fun Z => ⟨?_, ?_⟩⟩
  · intro hZ
    refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (f := G) (s := L ⁻¹' Z ∩ {y | DifferentiableAt ℝ G y})
      (fun y hy => (hy.2 : DifferentiableAt ℝ G y).differentiableWithinAt)
      (measure_mono_null inter_subset_left (measure_preimage_linearMap_eq_zero μ ν hsurj hZ)))
    rintro z ⟨hz, hzZ⟩
    obtain ⟨-, -, hG, hGz⟩ := hN z (hN' hz)
    exact ⟨Ψ z, ⟨show L (Ψ z) ∈ Z by rw [hfac]; exact hzZ, hG⟩, hGz⟩
  · intro hZm hZ
    rw [himg]
    refine measure_inter_image_linearMap_eq_zero μ ν hsurj hopen hZm (measure_mono_null ?_
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ (f := Ψ)
        (fun z hz => (hN z (hN' hz.1)).2.1.differentiableWithinAt) hZ))
    rintro _ ⟨⟨z, hz, rfl⟩, hzZ⟩
    exact ⟨z, ⟨hz, by simpa [he, hfac] using hzZ⟩, (he z).symm⟩

end Submersion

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
  {r : ℝ} (hr : r ≠ 0)
  (hval : ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
    ∑ ab ∈ c.support, (c ab : ℝ) * f ab.1 ab.2 =
      r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

include hBc hB hsym hnd hcyc hUW hν hr hval in
/-- **Null sets of classes in a submersive family.**  If the velocities of a family at `z₀` and
the coboundaries span the cocycles at `τ z₀`, then near `z₀` a null set of classes has null
preimage, open sets have open classes, and a measurable set of classes with null preimage in such
a set is null in its classes. -/
theorem exists_nhds_classes_null_iff_of_family (hUo : IsOpen[homTopology π G] U)
    {τ : X → (π →* G)} {z₀ : X} (hτU : τ z₀ ∈ U)
    (hτ : ∀ γ, ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ (fun z => τ z γ) z₀)
    (hspan : ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ z₀ a) (u b)) →
      ∃ (w : X) (Y : E), ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun z => τ z γ) z₀ w +
        (chartAd 𝓘(ℝ, E) (τ z₀ γ) Y - Y)) :
    letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    ∃ N : Set X, IsOpen N ∧ z₀ ∈ N ∧
      ∀ N' ⊆ N, IsOpen N' → IsOpen ((fun z => HomConj.mk (τ z)) '' N') ∧
        ∀ T : Set (HomConj π G),
          (ν T = 0 → μ (N' ∩ (fun z => HomConj.mk (τ z)) ⁻¹' T) = 0) ∧
          (MeasurableSet T → μ (N' ∩ (fun z => HomConj.mk (τ z)) ⁻¹' T) = 0 →
            ν ((fun z => HomConj.mk (τ z)) '' N' ∩ T) = 0) := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have := secondCountableTopology_of_compact E G
  obtain ⟨D₀, σ, hD₀, h00, hσ0, hW, hsm, hlift, huniq, hop⟩ :=
    exists_sliceChart e Bc hB hsym hnd (hUW hτU)
  have hS₀ : IsSliceChart E D₀ σ := ⟨hD₀, hW, hsm, fun ρ y => hlift ρ y, huniq, hop⟩
  set D := D₀ ∩ σ ⁻¹' U
  have hD : IsOpen D := hS₀.continuousOn.1.isOpen_inter_preimage hD₀ hUo
  have hS := hS₀.restrict hD inter_subset_left
  have hDU : MapsTo σ D U := fun q hq => hq.2
  have h0D : (0 : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))) ∈ D :=
    ⟨h00, show σ 0 ∈ U by rwa [hσ0]⟩
  obtain ⟨s, κ, hs, hs0, hκ, hκ0, hev⟩ :=
    hlift τ z₀ hτ 0 h00 1 (by rw [conjHom_one, hσ0])
  -- the velocities in the family are those in the slice up to coboundaries
  have hvel : ∀ γ w, rightLogDeriv 𝓘(ℝ, E) (fun z => τ z γ) z₀ w =
      rightLogDeriv 𝓘(ℝ, E) (fun q => σ q γ) 0 (fderiv ℝ s z₀ w) +
        (chartAd 𝓘(ℝ, E) (τ z₀ γ) (rightLogDeriv 𝓘(ℝ, E) κ z₀ w) -
          rightLogDeriv 𝓘(ℝ, E) κ z₀ w) := by
    intro γ w
    have h1 := rightLogDeriv_conjHom hκ hτ γ w
    rw [rightLogDeriv_congr 𝓘(ℝ, E) (y := fun z => σ (s z) γ) (hev.mono fun z hz => by
        simpa using DFunLike.congr_fun hz.2.1 γ),
      rightLogDeriv_comp 𝓘(ℝ, E) (y := fun q => σ q γ) (by rw [hs0]; exact hsm 0 h00 γ)
        (hs.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, hs0, hκ0, conjHom_one, chartAd_one,
      ContinuousLinearMap.id_apply] at h1
    rw [h1]
    abel
  have hsurj : Surjective (fderiv ℝ s z₀) := by
    let b := Module.finBasis ℝ X
    have hspan' : Submodule.span ℝ (range fun i => fderiv ℝ s z₀ (b i)) = ⊤ := by
      refine span_eq_top_of_forall_cocycle e hB hsym hnd (hUW hτU) (hsm 0 h00) hσ0 _ fun u hu => ?_
      obtain ⟨w, Y, hY⟩ := hspan u hu
      refine ⟨b.repr w, Y + rightLogDeriv 𝓘(ℝ, E) κ z₀ w, fun γ => ?_⟩
      conv_rhs => rw [← Finset.sum_congr rfl fun i _ => map_smul (rightLogDeriv 𝓘(ℝ, E)
        (fun q => σ q γ) 0) (b.repr w i) _, ← map_sum,
        ← Finset.sum_congr rfl fun i _ => map_smul (fderiv ℝ s z₀) (b.repr w i) (b i), ← map_sum,
        b.sum_repr]
      rw [hY γ, hvel γ w, map_add]
      abel
    rw [range_comp' (fderiv ℝ s z₀) b] at hspan'
    have : LinearMap.range (fderiv ℝ s z₀).toLinearMap = ⊤ :=
      top_le_iff.1 (hspan' ▸ Submodule.span_le.2 fun _ ⟨x, _, hx⟩ => ⟨x, hx⟩)
    exact LinearMap.range_eq_top.1 this
  obtain ⟨N₁, hN₁, hz₀, hnull⟩ :=
    exists_nhds_null_iff_of_surjective_fderiv μ volume (hs.of_le (by simp)) hsurj
  obtain ⟨N₂, hN₂, hN₂o, hz₂⟩ := eventually_nhds_iff.1 (hev.and
    (hs.continuousAt.eventually (hD.mem_nhds (show s z₀ ∈ D by rwa [hs0]))))
  refine ⟨N₁ ∩ N₂, hN₁.inter hN₂o, ⟨hz₀, hz₂⟩, fun N' hN' hN'o => ?_⟩
  obtain ⟨hopen, hZ⟩ := hnull N' (hN'.trans inter_subset_left) hN'o
  have hmk : ∀ z ∈ N', s z ∈ D ∧ HomConj.mk (τ z) = HomConj.mk (σ (s z)) := fun z hz => by
    obtain ⟨h, hzD⟩ := hN₂ z (hN' hz).2
    exact ⟨hzD, homConj_mk_eq_iff.2 ⟨_, h.2.1⟩⟩
  have hsub : s '' N' ⊆ D := image_subset_iff.2 fun z hz => (hmk z hz).1
  have himg : (fun z => HomConj.mk (τ z)) '' N' = (fun q => HomConj.mk (σ q)) '' (s '' N') := by
    rw [image_image]
    exact image_congr fun z hz => (hmk z hz).2
  refine ⟨?_, fun T => ⟨fun hT => ?_, fun hTm hT => ?_⟩⟩
  · rw [himg]
    refine isOpen_coinduced.2 ?_
    convert hS.isOpen_classes _ hsub hopen using 1
    ext ρ
    simp only [mem_preimage, mem_image, mem_ofPred_eq, homConj_mk_eq_iff]
    exact ⟨fun ⟨q, hq, k, hk⟩ => ⟨k, q, hq, hk⟩, fun ⟨k, q, hq, hk⟩ => ⟨q, hq, k, hk⟩⟩
  · refine measure_mono_null ?_ ((hZ _).1
      (volume_preimage_eq_zero_of_isSliceChart e B hBc hB hsym hnd hcyc hUW hν hr hval hS hDU hT))
    refine fun z hz => ⟨hz.1, (hmk z hz.1).1, ?_⟩
    show HomConj.mk (σ (s z)) ∈ T
    exact (hmk z hz.1).2 ▸ hz.2
  · have hPm : MeasurableSet (D ∩ (fun q => HomConj.mk (σ q)) ⁻¹' T) :=
      hS.measurableSet_inter_preimage Subset.rfl hD.measurableSet T hTm
    have h0 := (hZ _).2 hPm (measure_mono_null
      (s := N' ∩ s ⁻¹' (D ∩ (fun q => HomConj.mk (σ q)) ⁻¹' T))
      (t := N' ∩ (fun z => HomConj.mk (τ z)) ⁻¹' T)
      (fun z hz => ⟨hz.1, show HomConj.mk (τ z) ∈ T by rw [(hmk z hz.1).2]; exact hz.2.2⟩) hT)
    refine measure_mono_null ?_ (measure_image_eq_zero_of_isSliceChart e B hBc hB hsym hnd hcyc
      hUW hν hS hDU (Z := s '' N' ∩ (D ∩ (fun q => HomConj.mk (σ q)) ⁻¹' T))
      (fun q hq => hq.2.1) h0)
    rw [himg]
    rintro _ ⟨⟨q, hq, rfl⟩, hqT⟩
    exact ⟨q, ⟨hq, hsub hq, hqT⟩, rfl⟩

end Goldman.CompactErgodicity
