/-
The representations over invariants with full points form an open and conull set of classes.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.FullSpan
import Canon.Goldman.Ergodicity.Proofs.Compact.CentralMeasure
import Canon.Goldman.Ergodicity.Proofs.Compact.SubmersionNull

/-!
# Fibres with full points

Flows keep a set of tuples and boxes cover the fibres of an invariant on it.  Over an open set `S`
of representations those whose fibre has a full point form an open set.  If it is dense in `S`,
every box meets the full points, so in each box the slices without full points have a null set of
values, and the classes of `S` none of whose representatives have a fibre with a full point form
a null set.

## Main results

* `Goldman.CompactErgodicity.Orbit.isOpen_setOf_exists_isFullAt_fibre`: openness.
* `Goldman.CompactErgodicity.Orbit.measure_classes_forall_not_isFullAt_fibre_eq_zero`: almost
  every class has a fibre with a full point.
-/

open Set Filter MeasureTheory Function LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} {φ : ι → ℝ → V → V}
  (hφ : ∀ i, AnalyticOnNhd ℝ (fun q : ℝ × V => φ i q.1 q.2) univ)
  (h0 : ∀ i x, φ i 0 x = x) (hinv : ∀ i t x, φ i (-t) (φ i t x) = x)
  {H : Set V} (hH : ∀ i t, ∀ x ∈ H, φ i t x ∈ H) {α : Type*} {F : V → α}
  {emb : (π →* G) → V} {S : Set (π →* G)} (hSH : ∀ ψ ∈ S, emb ψ ∈ H)
  (hconn : ∀ ψ ∈ S, IsPreconnected {x | x ∈ H ∧ F x = F (emb ψ)})
  {U M : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  (hboxes : ∀ ψ ∈ S, ∀ x ∈ H, F x = F (emb ψ) →
    ∃ (τ : U × M → (π →* G)) (χ : V → U × M) (W : Set V) (I : Set U) (J : Set M),
      x ∈ W ∧ IsBox H F (emb ∘ τ) χ W I J ∧
      (∀ z ∈ I ×ˢ J, ∀ γ, ContMDiffAt 𝓘(ℝ, U × M) 𝓘(ℝ, E) ∞ (fun w => τ w γ) z) ∧
      (∀ z ∈ I ×ˢ J, ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ z a) (u b)) →
        ∃ (w : U × M) (Y : E), ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) z w +
          (chartAd 𝓘(ℝ, E) (τ z γ) Y - Y)) ∧
      ∀ ψ', emb ψ' ∈ W → τ (χ (emb ψ')) = ψ')

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [LieGroup 𝓘(ℝ, E) ∞ G] in
include hφ h0 hinv hH hSH hconn hboxes in
/-- **Fullness in the fibre is open.** -/
theorem isOpen_setOf_exists_isFullAt_fibre (hS : IsOpen[homTopology π G] S)
    (hemb : Continuous[homTopology π G, _] emb) :
    IsOpen[homTopology π G]
      {ψ ∈ S | ∃ x ∈ H, F x = F (emb ψ) ∧ IsFullAt φ H x} := by
  let _ := homTopology π G
  refine isOpen_iff_mem_nhds.2 fun ψ ⟨hψ, hne⟩ => ?_
  obtain ⟨τ, χ, W, I, J, hW, hb, -⟩ := hboxes ψ hψ _ (hSH ψ hψ) rfl
  obtain ⟨hz, hτz⟩ := hb.right_inv _ ⟨hSH ψ hψ, hW⟩
  have hslice := exists_isFullAt_slice_of_fibre hφ h0 hinv hH (M₀ := F (emb ψ))
    (fun x hx hxF => by
      obtain ⟨τ', χ', W', I', J', hxW, hb', -⟩ := hboxes ψ hψ x hx hxF
      exact ⟨_, χ', W', I', J', hxW, hb'⟩)
    (hconn ψ hψ) hne hb hz (congrArg F hτz)
  have hc : ContinuousAt (fun ψ' => (χ (emb ψ')).2) ψ :=
    (continuous_snd.continuousAt.comp (hb.analyticOn_symm _ hW).continuousAt).comp
      hemb.continuousAt
  filter_upwards [hS.mem_nhds hψ, (hb.isOpen_source.preimage hemb).mem_nhds hW,
    hc.preimage_mem_nhds ((isOpen_setOf_exists_isFullAt_slice hφ h0 hinv hH hb).mem_nhds
      ⟨hz.2, hslice⟩)] with ψ' hψ' hW' ⟨hm, u, hu, hfull⟩
  obtain ⟨hz', hτz'⟩ := hb.right_inv _ ⟨hSH ψ' hψ', hW'⟩
  exact ⟨hψ', _, (hb.mapsTo (show (u, _) ∈ I ×ˢ J from ⟨hu, hm⟩)).1,
    (hb.eq_of_snd_eq (u, _) ⟨hu, hm⟩ _ hz' rfl).trans (congrArg F hτz'), hfull⟩

variable {g : ℕ} (e : π ≃* SurfaceGroup g)
  (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ a b, Bc a b = B a b) {c : π × π →₀ ℤ}
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    @Measure (HomConj π G) (borel (HomConj π G))}
  (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c (centralLocus π G) ν)
  {r : ℝ} (hr : r ≠ 0)
  (hval : ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
    ∑ ab ∈ c.support, (c ab : ℝ) * f ab.1 ab.2 =
      r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))

include hφ h0 hinv hH hSH hconn hboxes e hBc hB hsym hpos hcyc hν hr hval in
/-- **Almost every class has a fibre with a full point**, once the representations over fibres
with full points are dense in `S`. -/
theorem measure_classes_forall_not_isFullAt_fibre_eq_zero (hS : IsOpen[homTopology π G] S)
    (hemb : Continuous[homTopology π G, _] emb)
    (hdense : ∀ O, IsOpen[homTopology π G] O → (O ∩ S).Nonempty →
      ∃ ψ ∈ O ∩ S, ∃ x ∈ H, F x = F (emb ψ) ∧ IsFullAt φ H x) :
    ν (HomConj.mk '' {ψ ∈ S | ∀ ψ' ∈ S, HomConj.mk ψ' = HomConj.mk ψ →
      ∀ x ∈ H, F x = F (emb ψ') → ¬IsFullAt φ H x}) = 0 := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have : BorelSpace (HomConj π G) := ⟨rfl⟩
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have := secondCountableTopology_homConj E (G := G) e
  have hmk : ∀ O : Set (π →* G), IsOpen O → IsOpen (HomConj.mk '' O) := fun _ hO =>
    isOpen_image_mk hO
  set R : Set (π →* G) := {ψ ∈ S | ∃ x ∈ H, F x = F (emb ψ) ∧ IsFullAt φ H x}
  have hR : IsOpen R := isOpen_setOf_exists_isFullAt_fibre hφ h0 hinv hH hSH hconn hboxes hS hemb
  set T := HomConj.mk '' S \ HomConj.mk '' R with hT
  have hTm : MeasurableSet T := (hmk S hS).measurableSet.diff (hmk R hR).measurableSet
  refine measure_mono_null (t := (HomConj.mk '' centralLocus π G)ᶜ ∪
    (T ∩ HomConj.mk '' centralLocus π G)) ?_
    (measure_union_null hν.2.1 (measure_null_of_locally_null _ ?_))
  · rintro _ ⟨ψ, ⟨hψ, hnot⟩, rfl⟩
    refine (em (HomConj.mk ψ ∈ HomConj.mk '' centralLocus π G)).elim (fun hU => .inr ⟨⟨⟨ψ, hψ,
      rfl⟩, fun ⟨ψ', ⟨hψ', x, hx, hxF, hfull⟩, h⟩ => hnot ψ' hψ' h x hx hxF hfull⟩, hU⟩) .inl
  rintro _ ⟨⟨⟨ψ₁, hψ₁, rfl⟩, -⟩, ψ₂, hψ₂, h₁₂⟩
  have hU : ψ₁ ∈ centralLocus π G := by
    obtain ⟨k, rfl⟩ := homConj_mk_eq_iff.1 h₁₂
    exact conjHom_mem_centralLocus k hψ₂
  obtain ⟨τ, χ, W, I, J, hW, hb, hτ, hspan, hright⟩ := hboxes ψ₁ hψ₁ _ (hSH ψ₁ hψ₁) rfl
  obtain ⟨hz, -⟩ := hb.right_inv _ ⟨hSH ψ₁ hψ₁, hW⟩
  borelize U M
  let μU : Measure U := (Module.finBasis ℝ U).addHaar
  let μM : Measure M := (Module.finBasis ℝ M).addHaar
  -- the box meets the full points, so few of its slices have none
  obtain ⟨ψ₀, ⟨hψ₀W, hψ₀⟩, hne⟩ := hdense (emb ⁻¹' W) (hb.isOpen_source.preimage hemb)
    ⟨ψ₁, hW, hψ₁⟩
  obtain ⟨hz₀, hτz₀⟩ := hb.right_inv _ ⟨hSH ψ₀ hψ₀, hψ₀W⟩
  obtain ⟨u₀, hu₀, hfull₀⟩ := exists_isFullAt_slice_of_fibre hφ h0 hinv hH (M₀ := F (emb ψ₀))
    (fun x hx hxF => by
      obtain ⟨τ', χ', W', I', J', hxW, hb', -⟩ := hboxes ψ₀ hψ₀ x hx hxF
      exact ⟨_, χ', W', I', J', hxW, hb'⟩)
    (hconn ψ₀ hψ₀) hne hb hz₀ (congrArg F hτz₀)
  have hbad := measure_setOf_forall_not_isFullAt_eq_zero hφ h0 hinv hH hb μM
    ⟨(u₀, (χ (emb ψ₀)).2), ⟨hu₀, hz₀.2⟩, hfull₀⟩
  have hτU : τ (χ (emb ψ₁)) ∈ centralLocus π G := (hright ψ₁ hW).symm ▸ hU
  obtain ⟨N, hN, hzN, hnull⟩ := exists_nhds_classes_null_iff_of_family e B hBc hB hsym
    (fun a ha => by_contra fun hne => (hpos a hne).ne' (ha a)) hcyc centralLocus_subset_minimal hν
    hr hval (μU.prod μM) (isOpen_centralLocus_of_compact (E := E) π) hτU (hτ _ hz) (hspan _ hz)
  have hcont : ContinuousOn τ (I ×ˢ J) := fun z hz =>
    ContinuousAt.continuousWithinAt ((isInducing_genValues e).continuousAt_iff.2
      (continuousAt_pi.2 fun s => (hτ z hz (e.symm (PresentedGroup.of s))).continuousAt))
  have hO : IsOpen ((I ×ˢ J) ∩ τ ⁻¹' S) := hcont.isOpen_inter_preimage hb.isOpen_box hS
  obtain ⟨hopen, hn⟩ := hnull _ inter_subset_left (hN.inter hO)
  refine ⟨_, inter_mem_nhdsWithin _ (hopen.mem_nhds
    ⟨_, ⟨hzN, hz, show τ (χ (emb ψ₁)) ∈ S by rwa [hright ψ₁ hW]⟩,
      congrArg HomConj.mk (hright ψ₁ hW)⟩), ?_⟩
  refine measure_mono_null ?_ ((hn T).2 hTm (measure_mono_null
    (t := (univ : Set U) ×ˢ {m | m ∈ J ∧ ∀ u ∈ I, ¬IsFullAt φ H ((emb ∘ τ) (u, m))}) ?_ ?_))
  · exact fun y hy => ⟨hy.2, hy.1.1⟩
  · rintro z ⟨⟨-, hzb, hzS⟩, hzT⟩
    refine ⟨mem_univ _, hzb.2, fun u hu hfull => hzT.2 ⟨τ z, ⟨hzS, _,
      (hb.mapsTo (show (u, z.2) ∈ I ×ˢ J from ⟨hu, hzb.2⟩)).1,
      hb.eq_of_snd_eq (u, z.2) ⟨hu, hzb.2⟩ z hzb rfl, hfull⟩, rfl⟩⟩
  · rw [Measure.prod_prod, hbad, mul_zero]

end Goldman.CompactErgodicity.Orbit
