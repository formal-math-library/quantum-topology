/-
Null conditions on the classes: values off one handle.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.LocalTransitiveClasses
import Canon.Goldman.Ergodicity.Proofs.Compact.NullPullback

/-!
# Null sets of classes

For a Liouville measure of an open set of representations with minimal infinitesimal
centralisers, a set of classes is null as soon as it is null in every slice.  Hence a conjugation
invariant Haar null condition on the values off one handle is null.  In particular what holds for
Haar almost every element of the group, invariantly under conjugation, holds for the value of
each generator at almost every class.

## Main results

* `Goldman.CompactErgodicity.measure_eq_zero_of_forall_slice`
* `Goldman.CompactErgodicity.measure_rest_mem_eq_zero`
* `Goldman.CompactErgodicity.ae_forall_genValues`
-/

open Filter Function MeasureTheory Module Set LieGroup.ChartCalculus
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

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [ConnectedSpace G] in
include hpos in
/-- A positive form is nondegenerate. -/
theorem eq_zero_of_forall_form_eq_zero (a : E) (h : ∀ b, Bc a b = 0) : a = 0 :=
  by_contra fun ha => (hpos a ha).ne' (h a)

include e hBc hB hsym hpos hcyc hUW hUo hν in
/-- **A set of classes is null if it is null in every slice.** -/
theorem measure_eq_zero_of_forall_slice {S : Set (HomConj π G)}
    (h : ∀ (D : Set (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))))
      (σ : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) → (π →* G)),
      IsSliceChart E D σ → MapsTo σ D U → volume (D ∩ (fun q => HomConj.mk (σ q)) ⁻¹' S) = 0) :
    ν S = 0 := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have := secondCountableTopology_homConj E (G := G) e
  have hnd : ∀ a : E, (∀ b, Bc a b = 0) → a = 0 := eq_zero_of_forall_form_eq_zero hpos
  refine measure_mono_null (t := (HomConj.mk '' U)ᶜ ∪ (S ∩ HomConj.mk '' U))
    (fun z hz => (em (z ∈ HomConj.mk '' U)).elim (fun hU => .inr ⟨hz, hU⟩) .inl)
    (measure_union_null hν.2.1 (measure_null_of_locally_null _ ?_))
  rintro _ ⟨-, φ, hφ, rfl⟩
  obtain ⟨D₀, σ, hS₀, h00, hσ0⟩ := exists_isSliceChart e Bc hB hsym hnd (hUW hφ)
  have hD : IsOpen (D₀ ∩ σ ⁻¹' U) := hS₀.continuousOn.1.isOpen_inter_preimage hS₀.isOpen hUo
  have hS := hS₀.restrict hD inter_subset_left
  have hopen : IsOpen ((fun q => HomConj.mk (σ q)) '' (D₀ ∩ σ ⁻¹' U)) := by
    refine isOpen_coinduced.2 ?_
    convert hS.isOpen_classes _ subset_rfl hD using 1
    ext ρ
    simp only [mem_preimage, mem_image, mem_ofPred_eq, homConj_mk_eq_iff]
    exact ⟨fun ⟨q, hq, k, hk⟩ => ⟨k, q, hq, hk⟩, fun ⟨k, q, hq, hk⟩ => ⟨q, hq, k, hk⟩⟩
  refine ⟨_, inter_mem_nhdsWithin _ (hopen.mem_nhds
    ⟨0, ⟨h00, show σ 0 ∈ U by rwa [hσ0]⟩, congrArg HomConj.mk hσ0⟩), ?_⟩
  refine measure_mono_null ?_ (measure_image_eq_zero_of_isSliceChart e B hBc hB hsym hnd hcyc hUW
    hν hS (fun q hq => hq.2) (Z := (D₀ ∩ σ ⁻¹' U) ∩ (fun q => HomConj.mk (σ q)) ⁻¹' S)
    inter_subset_left (h _ σ hS fun q hq => hq.2))
  rintro _ ⟨⟨hzS, -⟩, q, hq, rfl⟩
  exact ⟨q, ⟨hq, hzS⟩, rfl⟩

include e hBc hB hsym hpos hcyc hUW hr hval in
/-- The velocities of a slice and the coboundaries span the cocycles at each of its points. -/
theorem exists_velocity_add_coboundary_of_isSliceChart
    {D : Set (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)))}
    {σ : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) → (π →* G)} (hS : IsSliceChart E D σ)
    (hDU : MapsTo σ D U) {q : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))} (hq : q ∈ D)
    (u : π → E) (hu : ∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (σ q a) (u b)) :
    ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun w => σ w γ) q v +
      (z - chartAd 𝓘(ℝ, E) (σ q γ) z) := by
  have hnd : ∀ a : E, (∀ b, Bc a b = 0) → a = 0 := eq_zero_of_forall_form_eq_zero hpos
  exact exists_velocity_add_coboundary_of_pairingDensity_ne_zero e B Bc hBc c hB hcyc
    (hS.contMDiffAt q hq) (finrank_H1_eq_orbitSpaceDim e Bc hB hsym hnd (hUW (hDU hq)))
    (pairingDensity_ne_zero_of_isSliceChart e B hBc hB hsym hnd hcyc hr hval hS hq) hu

include hBc hB hsym hpos hcyc hUW hUo hν hr hval in
/-- **Null conditions off one handle**: the classes whose values off a handle lie in a conjugation
invariant Haar null set form a null set. -/
theorem measure_rest_mem_eq_zero [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] (hg : 2 ≤ g) (j : Fin g) {N : Set (OffHandle j → G)}
    (hN : Measure.pi (fun _ : OffHandle j => μ) N = 0)
    (hNinv : ∀ (k : G), ∀ f ∈ N, (fun s => k * f s * k⁻¹) ∈ N) :
    ν (HomConj.mk '' {φ | (fun s : OffHandle j => genValues e φ s.1) ∈ N}) = 0 := by
  let _ := homConjTopology π G
  refine measure_eq_zero_of_forall_slice e B hBc hB hsym hpos hcyc hUW hUo hν
    fun D σ hS hDU => ?_
  refine measure_mono_null ?_ (measure_union_null (measure_setOf_handle_fixed_eq_zero e hB hsym hpos
    hg volume hS.isOpen hS.contMDiffAt j) (measure_setOf_genValues_mem_eq_zero e hB hsym hpos μ
      volume (V := D) hS.contMDiffAt j hN hNinv))
  rintro q ⟨hq, φ, hφN, hφ⟩
  obtain ⟨k, hk⟩ := homConj_mk_eq_iff.1 hφ
  have hspan := exists_velocity_add_coboundary_of_isSliceChart e B hBc hB hsym hpos hcyc hUW hr
    hval hS hDU hq
  by_cases hfix : ∀ η, chartAd 𝓘(ℝ, E) (σ q (e.symm (surfaceA g j))) η = η →
      chartAd 𝓘(ℝ, E) (σ q (e.symm (surfaceB g j))) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G
  · refine .inr ⟨hq, hspan, hfix, ?_⟩
    rw [← hk]
    exact hNinv k _ hφN
  · push Not at hfix
    obtain ⟨η, h1, h2, h3⟩ := hfix
    exact .inl ⟨hq, hspan, η, h3, h1, h2⟩

include hBc hB hsym hpos hcyc hUW hUo hν hr hval in
/-- **What holds for almost every element holds at almost every class for the value of each
generator.** -/
theorem ae_forall_genValues [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] (hg : 2 ≤ g) (s : Fin g ⊕ Fin g) {P : G → Prop} (hP : ∀ᵐ a ∂μ, P a)
    (hPinv : ∀ k a, P a → P (k * a * k⁻¹)) :
    letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    ∀ᵐ x ∂ν, ∀ φ : π →* G, HomConj.mk φ = x → P (genValues e φ s) := by
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have := secondCountableTopology_of_compact E G
  have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
  obtain ⟨j, hj⟩ := exists_ne (Sum.elim id id s)
  let s' : OffHandle j := ⟨s, hj.symm⟩
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_rest_mem_eq_zero e B hBc hB hsym hpos hcyc hUW hUo hν hr hval
    μ hg j (N := Function.eval s' ⁻¹' {a | ¬P a}) (Measure.pi_eval_preimage_null _ hP)
    fun k f hf h => hf (by simpa [mul_assoc] using hPinv k⁻¹ _ h))
  intro x hx
  simp only [mem_ofPred_eq, not_forall] at hx
  obtain ⟨φ, hφ, hne⟩ := hx
  exact ⟨φ, hne, hφ⟩

end Goldman.CompactErgodicity
