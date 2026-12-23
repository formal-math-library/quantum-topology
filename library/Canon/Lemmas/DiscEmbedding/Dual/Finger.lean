/-
Pushing a branch of a map off a disc along a segment.
-/
import Canon.Lemmas.DiscEmbedding.Dual.DomainImplant
import Canon.Lemmas.DiscEmbedding.TranslationFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The finger move off an immersed disc

Let `q` be a local diffeomorphism of an open set `N` of `E₁ × E₂`, let `Z` be a compact piece of
`E₁ × 0`, seen by `q` as a possibly self-crossing disc, and let a map `f` meet `q '' Z` at `x₀` in
an isolated point over `(z₀, 0)`. If a segment from `z₀` to a point off `Z` has no other
coincidences with `Z` under `q` and misses a closed set `G`, a flow translating along the segment
pushes the branch of `f` at `x₀` off `q '' Z`; meanwhile the branch never meets `G`. No
transversality is needed. The resulting maps are implants in the domain of `f`.

## Main results

* `DiscEmbedding.exists_open_forall_coincidence`: absence of coincidences is an open condition.
* `DiscEmbedding.exists_finger`: the finger move.
-/

open Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M]

/-- If no point of the compact set `S` has the image of another point of the compact set `Z`,
then neither has any point of an open set about `S`. -/
theorem exists_open_forall_coincidence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → M} {N : Set E} (hN : IsOpen N)
    (hq : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ q z) {Z S : Set E} (hZ : IsCompact Z)
    (hZN : Z ⊆ N) (hSN : S ⊆ N) (h : ∀ p ∈ S, ∀ d ∈ Z, q d = q p → d = p) :
    ∃ O, IsOpen O ∧ S ⊆ O ∧ O ⊆ N ∧ ∀ p ∈ O, ∀ d ∈ Z, q d = q p → d = p := by
  refine ⟨interior {p | ∀ d ∈ Z, q d = q p → d = p} ∩ N, isOpen_interior.inter hN,
    fun p hp => ⟨?_, hSN hp⟩, inter_subset_right, fun p hp => interior_subset hp.1⟩
  rw [mem_interior_iff_mem_nhds]
  refine hZ.eventually_forall_of_forall_eventually fun d hd => ?_
  by_cases hne : q d = q p
  · obtain rfl := h p hp d hd hne
    obtain ⟨Φ, hdΦ, hΦ⟩ := hq d (hZN hd)
    filter_upwards [(Φ.open_source.prod Φ.open_source).mem_nhds ⟨hdΦ, hdΦ⟩] with y hy hyq
    exact Φ.toPartialEquiv.injOn hy.2 hy.1 (by rw [← hΦ hy.2, ← hΦ hy.1]; exact hyq)
  · have hc : ContinuousAt (fun y : E × E => (q y.2, q y.1)) (p, d) :=
      (ContinuousAt.comp (hq d (hZN hd)).contMDiffAt.continuousAt continuousAt_snd).prodMk
        (ContinuousAt.comp (hq p (hSN hp)).contMDiffAt.continuousAt continuousAt_fst)
    filter_upwards [hc.preimage_mem_nhds
      (isClosed_diagonal.isOpen_compl.mem_nhds (x := (q d, q p)) hne)] with y hy hyq
    exact absurd hyq hy

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

/-- **The finger move**: a compactly supported flow of `N`, implanted in a small piece `U` of the
domain of `f`, moves the branch at `x₀` along the segment off `q '' Z` without meeting `G`. -/
theorem exists_finger {q : E₁ × E₂ → M} {N : Set (E₁ × E₂)} (hN : IsOpen N)
    (hq : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, E₁ × E₂) I ∞ q z) {Z : Set (E₁ × E₂)}
    (hZ : IsCompact Z) (hZN : Z ⊆ N) (hZplane : ∀ d ∈ Z, d.2 = 0) {z₀ v : E₁}
    (hz₀ : ∀ᶠ z in 𝓝 z₀, ((z, 0) : E₁ × E₂) ∈ Z) (hend : ((z₀ + v, 0) : E₁ × E₂) ∉ Z)
    (hsegN : ∀ r ∈ Icc (0 : ℝ) 1, ((z₀ + r • v, 0) : E₁ × E₂) ∈ N)
    (hcoinc : ∀ r ∈ Icc (0 : ℝ) 1, ∀ d ∈ Z, q d = q (z₀ + r • v, 0) → d = (z₀ + r • v, 0))
    {G : Set M} (hG : IsClosed G) (hGseg : ∀ r ∈ Icc (0 : ℝ) 1, q (z₀ + r • v, 0) ∉ G)
    {f : X → M} {O : Set X} (hO : IsOpen O) {x₀ : X} (hx₀ : x₀ ∈ O) (hf : ContinuousOn f O)
    (hfx : f x₀ = q (z₀, 0)) (hiso : ∀ᶠ x in 𝓝 x₀, f x ∈ q '' Z → x = x₀) :
    ∃ (C : Set (E₁ × E₂)) (Θ : ℝ → E₁ × E₂ → E₁ × E₂) (U K : Set X) (ι : X → E₁ × E₂),
      IsCompact C ∧ C ⊆ N ∧ ContDiff ℝ ∞ (fun p : ℝ × (E₁ × E₂) => Θ p.1 p.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      (∀ t, ∀ x ∉ C, Θ t x = x) ∧
      IsLiftOn q N f U ι ∧ IsCompact K ∧ K ⊆ U ∧ x₀ ∈ K ∧ U ⊆ O ∧
      (∀ x ∈ U, x ∉ K → ∀ᶠ p in 𝓝 (ι x), ∀ t, Θ t p = p) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, q (Θ t (ι x)) ∉ G) ∧
      (∀ x ∈ U, f x ∈ q '' Z → x = x₀) ∧
      ∀ x ∈ U, q (Θ 1 (ι x)) ∉ q '' Z := by
  set seg : Set (E₁ × E₂) := (fun r : ℝ => ((z₀ + r • v, 0) : E₁ × E₂)) '' Icc 0 1 with hseg
  have hsegc : IsCompact seg := isCompact_Icc.image (by fun_prop)
  obtain ⟨O₁, hO₁, hsegO₁, hO₁N, hcoincO⟩ := exists_open_forall_coincidence hN hq hZ hZN
    (S := seg) (by rintro _ ⟨r, hr, rfl⟩; exact hsegN r hr)
    (by rintro _ ⟨r, hr, rfl⟩; exact hcoinc r hr)
  set S := O₁ ∩ q ⁻¹' Gᶜ with hSdef
  have hS : IsOpen S :=
    ContinuousOn.isOpen_inter_preimage
      (fun z hz => (hq z (hO₁N hz)).contMDiffAt.continuousAt.continuousWithinAt) hO₁
      hG.isOpen_compl
  have hsegS : seg ⊆ S := fun p hp => ⟨hsegO₁ hp, by
    obtain ⟨r, hr, rfl⟩ := hp
    exact hGseg r hr⟩
  obtain ⟨δ, hδ, hδS⟩ := hsegc.exists_thickening_subset_open hS hsegS
  have hz₀N : ((z₀, 0) : E₁ × E₂) ∈ N := by simpa using hsegN 0 (left_mem_Icc.2 zero_le_one)
  set hd := hq (z₀, 0) hz₀N
  set ι : X → E₁ × E₂ := hd.localInverse ∘ f with hιdef
  have hιx₀ : ι x₀ = (z₀, 0) := by
    simp only [hιdef, Function.comp_apply, hfx]
    exact hd.localInverse_left_inv hd.localInverse_mem_target
  have hιc : ∀ x ∈ O, f x ∈ hd.localInverse.source → ContinuousAt ι x := fun x hx hx' =>
    (hd.localInverse.toOpenPartialHomeomorph.continuousAt hx').comp
      (hf.continuousAt (hO.mem_nhds hx))
  have hsrc : f ⁻¹' hd.localInverse.source ∈ 𝓝 x₀ :=
    (hf.continuousAt (hO.mem_nhds hx₀)).preimage_mem_nhds
      (hd.localInverse.open_source.mem_nhds (hfx ▸ hd.localInverse_mem_source))
  have hι₀ : ContinuousAt ι x₀ := hιc x₀ hx₀ (hfx ▸ hd.localInverse_mem_source)
  have hplane : ∀ᶠ x in 𝓝 x₀, ((ι x).1, (0 : E₂)) ∈ Z :=
    (continuous_fst.continuousAt.comp hι₀).eventually (by simpa [hιx₀] using hz₀)
  have hnear : ∀ᶠ x in 𝓝 x₀, ι x ∈ ball ((z₀, 0) : E₁ × E₂) δ :=
    hι₀.preimage_mem_nhds (by rw [hιx₀]; exact ball_mem_nhds _ hδ)
  set A : Set X := {x | x ∈ O ∧ f x ∈ hd.localInverse.source ∧ (f x ∈ q '' Z → x = x₀) ∧
    ((ι x).1, (0 : E₂)) ∈ Z ∧ ι x ∈ ball ((z₀, 0) : E₁ × E₂) δ} with hAdef
  have hA : A ∈ 𝓝 x₀ := by
    filter_upwards [hO.mem_nhds hx₀, hsrc, hiso, hplane, hnear] with x h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨K', hK'x, hK'A, hK'⟩ := local_compact_nhds hA
  have hιK' : ContinuousOn ι K' := fun x hx =>
    (hιc x (hK'A hx).1 (hK'A hx).2.1).continuousWithinAt
  have hlift : ∀ x ∈ K', q (ι x) = f x := fun x hx => hd.localInverse_right_inv (hK'A hx).2.1
  have honly : ∀ x ∈ K', (ι x).2 = 0 → x = x₀ := fun x hx h2 =>
    (hK'A hx).2.2.1 ⟨ι x, by rw [← Prod.mk.eta (p := ι x), h2]; exact (hK'A hx).2.2.2.1,
      hlift x hx⟩
  set U := interior K' with hUdef
  have hxU : x₀ ∈ U := mem_interior_iff_mem_nhds.2 hK'x
  have hF : IsCompact ((fun x => (ι x).2) '' (K' \ U)) :=
    (hK'.diff isOpen_interior).image_of_continuousOn
      (continuous_snd.comp_continuousOn (hιK'.mono sdiff_subset))
  obtain ⟨c, hc, hcF⟩ := Metric.mem_nhds_iff.1 (hF.isClosed.isOpen_compl.mem_nhds
    (x := (0 : E₂)) fun ⟨x, hx, hx0⟩ => hx.2 ((honly x hx.1 hx0).symm ▸ hxU))
  let β : ContDiffBump (0 : E₂) := ⟨c / 4, c / 2, by positivity, by linarith⟩
  set K := K' ∩ (fun x => (ι x).2) ⁻¹' closedBall (0 : E₂) (c / 2) with hKdef
  have hK : IsCompact K := hK'.of_isClosed_subset
    (ContinuousOn.preimage_isClosed_of_isClosed (continuous_snd.comp_continuousOn hιK')
      hK'.isClosed isClosed_closedBall) inter_subset_left
  have hKU : K ⊆ U := fun x hx => by
    by_contra hxU'
    exact hcF (closedBall_subset_ball (by linarith) hx.2) ⟨x, ⟨hx.1, hxU'⟩, rfl⟩
  set w : E₁ × E₂ → E₁ × E₂ := fun p => (β p.2 • v, 0) with hwdef
  have hw : ContDiff ℝ ∞ w :=
    ((β.contDiff.comp contDiff_snd).smul contDiff_const).prodMk contDiff_const
  have hmem : ∀ x ∈ K', ∀ r ∈ Icc (0 : ℝ) 1, ι x + r • w (ι x) ∈ S := by
    intro x hx r hr
    refine hδS (mem_thickening_iff.2 ⟨(z₀ + (r * β (ι x).2) • v, 0),
      ⟨r * β (ι x).2, ⟨mul_nonneg hr.1 β.nonneg, mul_le_one₀ hr.2 β.nonneg β.le_one⟩, rfl⟩, ?_⟩)
    have hsub : ι x + r • w (ι x) - (z₀ + (r * β (ι x).2) • v, 0) = ι x - (z₀, 0) := by
      ext <;> simp [hwdef, mul_smul]
    rw [dist_eq_norm, hsub, ← dist_eq_norm]
    exact (hK'A hx).2.2.2.2
  obtain ⟨C, Θ, hC, hCS, hΘ, h0, hadd, hfix, hmove, hzero⟩ :=
    exists_translationFlow hw (hK'.image_of_continuousOn hιK') hS
      (by rintro _ ⟨x, hx, rfl⟩ r hr; exact hmem x hx r hr)
      (by intro p _ r _; simp [hwdef])
  refine ⟨C, Θ, U, K, ι, hC, hCS.trans (inter_subset_left.trans hO₁N), hΘ, h0, hadd, hfix,
    ⟨isOpen_interior, hιK'.mono interior_subset, fun x hx => hO₁N (by
      simpa using (hmem x (interior_subset hx) 0 (left_mem_Icc.2 zero_le_one)).1),
      fun x hx => hlift x (interior_subset hx)⟩,
    hK, hKU, ⟨interior_subset hxU, by
      simpa [hιx₀] using (half_pos hc).le⟩,
    fun x hx => (hK'A (interior_subset hx)).1, fun x hx hxK => ?_,
    fun t ht x hx => ?_, fun x hx => (hK'A (interior_subset hx)).2.2.1, fun x hx => ?_⟩
  · have hlt : c / 2 < dist (ι x).2 0 := not_le.1 fun h => hxK ⟨interior_subset hx, h⟩
    filter_upwards [(Continuous.dist continuous_snd continuous_const).continuousAt.eventually
      (lt_mem_nhds hlt)] with p hp t
    refine hzero t p ?_
    simp [hwdef, show β p.2 = 0 from β.zero_of_le_dist hp.le]
  · rw [hmove _ (mem_image_of_mem ι (interior_subset hx)) t ht]
    exact (hmem x (interior_subset hx) t ht).2
  · rintro ⟨d, hd', hqd⟩
    have hx' := interior_subset hx
    rw [hmove _ (mem_image_of_mem ι hx') 1 (right_mem_Icc.2 zero_le_one)] at hqd
    have hdy := hcoincO _ (hmem x hx' 1 (right_mem_Icc.2 zero_le_one)).1 d hd' hqd
    have h2 : (ι x).2 = 0 := by
      have := hZplane d hd'
      rw [hdy] at this
      simpa [hwdef] using this
    obtain rfl := honly x hx' h2
    apply hend
    have hβ : β (0 : E₂) = 1 := β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)
    have : d = ((z₀ + v, 0) : E₁ × E₂) := by rw [hdy, hιx₀]; ext <;> simp [hwdef, hβ]
    exact this ▸ hd'

end DiscEmbedding
