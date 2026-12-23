/-
Stabilisations of trisection diagrams are connect sums along boundary circles.
-/
import Canon.Lemmas.Checks.Trisection.CurveSystems
import Canon.Lemmas.Manifold.CircleGluing
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Surface.TypeCompact
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Connect sums of trisection diagrams

The connect sum of two trisection diagrams is formed along the circles that bound two removed discs.
In a stabilisation of a diagram the two surfaces overlap in an annulus; this is the same thing.

## Main definitions

* `Checks.Trisection.IsConnectSum`: the connect sum of two diagrams.

## Main results

* `Checks.Trisection.isStabilisation_iff`: a stabilisation is a connect sum with a standard
  stabilising diagram.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Checks.Trisection

open _root_.Trisection

/-- The map `D` is a smooth chart of a disc in the surface of `T`, and the closed unit disc meets no
curve of `T`. -/
structure IsFreeDisc (T : Diagram) (D : ℂ → T.surface.carrier) : Prop where
  isOpenEmbedding : IsOpenEmbedding D
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ D
  disjoint : ∀ c, Disjoint (D '' closedBall 0 1) (T.system c)

/-- The map `f` embeds the part `A` of the surface of `T` smoothly in the surface of `T'` and
preserves the orientation. -/
structure IsEmbeddingOn {T T' : Diagram} (f : T.surface.carrier → T'.surface.carrier)
    (A : Set T.surface.carrier) : Prop where
  isLocalDiffeomorphOn : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ f A
  injOn : InjOn f A
  preservesAt : ∀ x ∈ A, T.surface.orientation.PreservesAt T'.surface.orientation f x

/-- The trisection diagram `T'` is a **connect sum** of `T` and `T₀`: the open discs `D` and `D₀`,
whose closures meet no curve, are removed from the two surfaces, and the surfaces with boundary that
are left are glued along their boundary circles.  The curves are those of `T` and of `T₀`.

See more: ccc-4-manifold-invariants p.27 -/
def IsConnectSum (T T₀ T' : Diagram) : Prop :=
  ∃ (D : ℂ → T.surface.carrier) (D₀ : ℂ → T₀.surface.carrier)
    (f : T.surface.carrier → T'.surface.carrier) (f₀ : T₀.surface.carrier → T'.surface.carrier),
    IsFreeDisc T D ∧ IsFreeDisc T₀ D₀ ∧
    IsEmbeddingOn f (D '' ball 0 1)ᶜ ∧ IsEmbeddingOn f₀ (D₀ '' ball 0 1)ᶜ ∧
    f '' (D '' ball 0 1)ᶜ ∪ f₀ '' (D₀ '' ball 0 1)ᶜ = univ ∧
    f '' (D '' ball 0 1)ᶜ ∩ f₀ '' (D₀ '' ball 0 1)ᶜ = f '' (D '' sphere 0 1) ∧
    f '' (D '' sphere 0 1) = f₀ '' (D₀ '' sphere 0 1) ∧
    ∀ c, T'.system c = f '' T.system c ∪ f₀ '' T₀.system c

private theorem norm_inv_bounds {z : ℂ} (h1 : 1 / 2 < ‖z‖) (h2 : ‖z‖ ≤ 1) :
    1 ≤ ‖z⁻¹‖ ∧ ‖z⁻¹‖ < 2 := by
  rw [norm_inv]
  exact ⟨(one_le_inv₀ (by linarith)).2 h2, inv_lt_of_inv_lt₀ two_pos (by rwa [← one_div])⟩

/-- A map that embeds the outside of an open disc embeds the outside of some smaller disc, and some
larger disc meets no curve. -/
private theorem exists_radius {T T' : Diagram} {D : ℂ → T.surface.carrier}
    {f : T.surface.carrier → T'.surface.carrier} (hD : IsFreeDisc T D)
    (hf : IsEmbeddingOn f (D '' ball 0 1)ᶜ) : ∃ ρ > 1, ∀ r, 1 < r → r ≤ ρ →
      IsEmbeddingOn f (D '' closedBall 0 r⁻¹)ᶜ ∧ ∀ c, Disjoint (D '' ball 0 r) (T.system c) := by
  have : CompactSpace T.surface.carrier := T.isOfType.compactSpace
  have hK : IsCompact (D '' ball 0 1)ᶜ :=
    (hD.isOpenEmbedding.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  have hΦ {x} (hx : x ∈ (D '' ball 0 1)ᶜ) : ∃ u ∈ 𝓝 x, InjOn f u ∧
      ∀ y ∈ u, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f y := by
    obtain ⟨Φ, hxΦ, hΦ⟩ := hf.isLocalDiffeomorphOn ⟨x, hx⟩
    exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ,
      (Φ.toOpenPartialHomeomorph.injOn).congr hΦ.symm, fun y hy => ⟨Φ, hy, hΦ⟩⟩
  obtain ⟨t, ht, hti⟩ := hf.injOn.exists_mem_nhdsSet hK
    (fun x hx => (hf.isLocalDiffeomorphOn ⟨x, hx⟩).contMDiffAt.continuousAt)
    fun x hx => (hΦ hx).imp fun u hu => ⟨hu.1, hu.2.1⟩
  let U : Set T.surface.carrier := {x | IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f x ∧
    T.surface.orientation.PreservesAt T'.surface.orientation f x}
  have hU : U ∈ 𝓝ˢ (D '' ball 0 1)ᶜ := mem_nhdsSet_iff_forall.2 fun x hx => by
    obtain ⟨u, hu, -, hul⟩ := hΦ hx
    have h := (hf.preservesAt x hx).eventually
      ((hf.isLocalDiffeomorphOn ⟨x, hx⟩).contMDiffAt.of_le (by simp))
    filter_upwards [hu, h] with y hy hy' using ⟨hul y hy, hy'⟩
  have hV : (D '' ball 0 1)ᶜ ⊆ interior (t ∩ U) :=
    subset_interior_iff_mem_nhdsSet.2 (Filter.inter_mem ht hU)
  -- the smaller disc
  obtain ⟨ρ₁, ⟨hρ₁, hρ₁'⟩, hρ⟩ := exists_pos_lt_subset_ball one_pos
    (isOpen_interior.isClosed_compl.preimage hD.isOpenEmbedding.continuous)
    (s := D ⁻¹' (interior (t ∩ U))ᶜ) fun z hz => by
      obtain ⟨w, hw, hwz⟩ := compl_subset_comm.1 hV hz
      rwa [← hD.isOpenEmbedding.injective hwz]
  -- the larger disc
  have hc : IsCompact (⋃ c, T.system c) := isCompact_iUnion fun c => isCompact_iUnion fun i =>
    isCompact_range (T.isSmoothEmbedding c i).contMDiff.continuous
  obtain ⟨δ, hδ, hδc⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hc.isClosed.isOpen_compl.preimage hD.isOpenEmbedding.continuous) fun z hz h => by
      obtain ⟨c, hc⟩ := mem_iUnion.1 h
      exact (hD.disjoint c).le_bot ⟨mem_image_of_mem D hz, hc⟩
  rw [thickening_closedBall hδ zero_le_one] at hδc
  refine ⟨min ρ₁⁻¹ (δ + 1), lt_min ((one_lt_inv₀ hρ₁).2 hρ₁') (lt_add_of_pos_left 1 hδ),
    fun r hr hrρ => ⟨?_, fun c => disjoint_left.2 ?_⟩⟩
  · have hsub : (D '' closedBall 0 r⁻¹)ᶜ ⊆ t ∩ U := by
      refine (compl_subset_comm.1 fun x hx => ?_).trans interior_subset
      obtain ⟨z, -, rfl⟩ := compl_subset_comm.1 hV hx
      exact ⟨z, ball_subset_closedBall (ball_subset_ball
        (le_inv_of_le_inv₀ (one_pos.trans hr) (hrρ.trans (min_le_left _ _))) (hρ hx)), rfl⟩
    exact ⟨fun x => (hsub x.2).2.1, hti.mono (hsub.trans inter_subset_left),
      fun x hx => (hsub hx).2.2⟩
  · rintro _ ⟨z, hz, rfl⟩ h
    exact hδc (ball_subset_ball (hrρ.trans (min_le_right _ _)) hz) (mem_iUnion_of_mem c h)

/-- The disc `D` in the coordinates `G`, which preserve the unit circle and its sides and change
distances little. -/
private theorem exists_coordinates {T : Diagram} {D : ℂ → T.surface.carrier} (hD : IsFreeDisc T D)
    {G : ℂ ≃ₘ[ℝ] ℂ} {r : ℝ} (hG : ∀ z, (‖z‖ ≤ 2 → ‖G z‖ < r) ∧ (1 / 2 ≤ ‖z‖ → r⁻¹ < ‖G z‖) ∧
      (‖G z‖ < 1 ↔ ‖z‖ < 1) ∧ (‖G z‖ ≤ 1 ↔ ‖z‖ ≤ 1)) :
    IsOpenEmbedding (D ∘ G) ∧ IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (D ∘ G) ∧
      D ∘ G '' closedBall 0 2 ⊆ D '' ball 0 r ∧
      (D ∘ G '' closedBall 0 (1 / 2))ᶜ ⊆ (D '' closedBall 0 r⁻¹)ᶜ ∧
      (D '' ball 0 1)ᶜ ⊆ (D ∘ G '' closedBall 0 (1 / 2))ᶜ ∧
      (∀ x ∉ D ∘ G '' closedBall 0 (1 / 2), x ∉ D '' ball 0 1 ∨
        ∃ z, 1 / 2 < ‖z‖ ∧ ‖z‖ < 1 ∧ D (G z) = x) ∧
      ∀ x ∈ D '' sphere 0 1, ∃ z, ‖z‖ = 1 ∧ D (G z) = x := by
  refine ⟨hD.isOpenEmbedding.comp G.toHomeomorph.isOpenEmbedding,
    fun z => (G.isLocalDiffeomorph z).comp (𝓡 2) _ (hD.isLocalDiffeomorph _), ?_, ?_, ?_,
    fun x hx => ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨G z, mem_ball_zero_iff.2 ((hG z).1 (mem_closedBall_zero_iff.1 hz)), rfl⟩
  · refine compl_subset_compl.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨G.symm w, mem_closedBall_zero_iff.2 (not_lt.1 fun h => ?_),
      congrArg D (G.apply_symm_apply w)⟩
    have h1 := (hG (G.symm w)).2.1 h.le
    rw [G.apply_symm_apply] at h1
    exact h1.not_ge (mem_closedBall_zero_iff.1 hw)
  · refine compl_subset_compl.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨G z, mem_ball_zero_iff.2 ((hG z).2.2.1.2
      ((mem_closedBall_zero_iff.1 hz).trans_lt one_half_lt_one)), rfl⟩
  · by_cases h : x ∈ D '' ball 0 1
    · obtain ⟨w, hw, rfl⟩ := h
      refine .inr ⟨G.symm w, not_le.1 fun h => hx ⟨G.symm w, mem_closedBall_zero_iff.2 h,
        congrArg D (G.apply_symm_apply w)⟩, (hG _).2.2.1.1 ?_, congrArg D (G.apply_symm_apply w)⟩
      rw [G.apply_symm_apply]
      exact mem_ball_zero_iff.1 hw
    · exact .inl h
  · rintro _ ⟨w, hw, rfl⟩
    have h := mem_sphere_zero_iff_norm.1 hw
    refine ⟨G.symm w, le_antisymm ((hG _).2.2.2.1 ?_) (not_lt.1 ((hG _).2.2.1.not.1 ?_)),
      congrArg D (G.apply_symm_apply w)⟩
    · rw [G.apply_symm_apply, h]
    · rw [G.apply_symm_apply, h]
      exact lt_irrefl 1

/-- **A stabilisation is a connect sum with a standard stabilising diagram.** -/
theorem isStabilisation_iff {T T' : Diagram} : IsStabilisation T T' ↔
    ∃ T₀, IsStandardStabilising T₀ ∧ IsConnectSum T T₀ T' := by
  constructor
  · rintro ⟨T₀, e, e₀, f, f₀, hT₀, he, hel, he₀, hel₀, hd, hd₀, hf, hf₀, ho, ho₀, hi, hi₀, hU, hg,
      hI, hc⟩
    have hsub {X : Type} (e : ℂ → X) (x : X) (hx : x ∉ e '' ball 0 1) :
        x ∉ e '' closedBall 0 (1 / 2) := fun h =>
      hx (image_mono (closedBall_subset_ball (by norm_num)) h)
    have hball {X : Type} [TopologicalSpace X] {e : ℂ → X} (he : IsOpenEmbedding e) {z : ℂ} :
        e z ∉ e '' ball 0 1 ↔ 1 ≤ ‖z‖ := by
      rw [he.injective.mem_set_image, mem_ball_zero_iff, not_lt]
    have hsph {z : ℂ} (h : ‖z‖ = 1) : 1 / 2 < ‖z‖ ∧ ‖z‖ < 2 := by norm_num [h]
    refine ⟨T₀, hT₀, e, e₀, f, f₀, ⟨he, hel, fun c => (hd c).mono_left (image_mono
      (closedBall_subset_closedBall one_le_two))⟩, ⟨he₀, hel₀, fun c => (hd₀ c).mono_left
      (image_mono (closedBall_subset_closedBall one_le_two))⟩, ⟨fun x => hf ⟨x, hsub _ _ x.2⟩,
      hi.mono fun x => hsub _ _, fun x hx => ho x (hsub _ _ hx)⟩, ⟨fun x => hf₀ ⟨x, hsub _ _ x.2⟩,
      hi₀.mono fun x => hsub _ _, fun x hx => ho₀ x (hsub _ _ hx)⟩, ?_, ?_, ?_, hc⟩
    · refine eq_univ_of_forall fun y => ?_
      rcases hU.symm.subset (mem_univ y) with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · by_cases h : x ∈ e '' ball 0 1
        · obtain ⟨z, hz, rfl⟩ := h
          have hz1 : 1 / 2 < ‖z‖ := not_le.1 fun h => hx ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩
          have hz2 := mem_ball_zero_iff.1 hz
          exact .inr ⟨e₀ z⁻¹, (hball he₀).2 (norm_inv_bounds hz1 hz2.le).1,
            (hg z hz1 (hz2.trans one_lt_two)).symm⟩
        · exact .inl ⟨x, h, rfl⟩
      · by_cases h : x ∈ e₀ '' ball 0 1
        · obtain ⟨z, hz, rfl⟩ := h
          have hz1 : 1 / 2 < ‖z‖ := not_le.1 fun h => hx ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩
          have hz2 := mem_ball_zero_iff.1 hz
          obtain ⟨h1, h2⟩ := norm_inv_bounds hz1 hz2.le
          exact .inl ⟨e z⁻¹, (hball he).2 h1, by
            rw [hg z⁻¹ (one_half_lt_one.trans_le h1) h2, inv_inv]⟩
        · exact .inr ⟨x, h, rfl⟩
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩
        obtain ⟨z, -, -, rfl, rfl⟩ := hI x (hsub _ _ hx) y (hsub _ _ hy) hxy.symm
        have h := (hball he₀).1 hy
        rw [norm_inv] at h
        have h0 : 0 < ‖z‖ := one_pos.trans_le ((hball he).1 hx)
        exact ⟨_, ⟨z, mem_sphere_zero_iff_norm.2
          (((one_le_inv₀ h0).1 h).antisymm ((hball he).1 hx)), rfl⟩, rfl⟩
      · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        have h := mem_sphere_zero_iff_norm.1 hz
        exact ⟨⟨_, (hball he).2 h.ge, rfl⟩, _, (hball he₀).2 (by rw [norm_inv, h, inv_one]),
          (hg z (hsph h).1 (hsph h).2).symm⟩
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        have h := mem_sphere_zero_iff_norm.1 hz
        exact ⟨_, ⟨z⁻¹, mem_sphere_zero_iff_norm.2 (by rw [norm_inv, h, inv_one]), rfl⟩,
          (hg z (hsph h).1 (hsph h).2).symm⟩
      · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        have h : ‖z⁻¹‖ = 1 := by rw [norm_inv, mem_sphere_zero_iff_norm.1 hz, inv_one]
        exact ⟨_, ⟨z⁻¹, mem_sphere_zero_iff_norm.2 h, rfl⟩, by
          rw [hg z⁻¹ (hsph h).1 (hsph h).2, inv_inv]⟩
  · rintro ⟨T₀, hT₀, D, D₀, f, f₀, hD, hD₀, hf, hf₀, hU, hI, hS, hc⟩
    obtain ⟨ρ, hρ, hr⟩ := exists_radius hD hf
    obtain ⟨ρ₀, hρ₀, hr₀⟩ := exists_radius hD₀ hf₀
    obtain ⟨r, hr1, hrρ, hrρ₀⟩ : ∃ r, 1 < r ∧ r ≤ ρ ∧ r ≤ ρ₀ :=
      ⟨min ρ ρ₀, lt_min hρ hρ₀, min_le_left _ _, min_le_right _ _⟩
    obtain ⟨hfr, hcr⟩ := hr r hr1 hrρ
    obtain ⟨hfr₀, hcr₀⟩ := hr₀ r hr1 hrρ₀
    have hmem {X : Type} [TopologicalSpace X] {D : ℂ → X} (hD : IsOpenEmbedding D) {z : ℂ}
        (hz : r⁻¹ < ‖z‖) : D z ∈ (D '' closedBall 0 r⁻¹)ᶜ := by
      rw [mem_compl_iff, hD.injective.mem_set_image, mem_closedBall_zero_iff, not_le]
      exact hz
    have hball {X : Type} [TopologicalSpace X] {D : ℂ → X} (hD : IsOpenEmbedding D) {z : ℂ}
        (hz : 1 ≤ ‖z‖) : D z ∈ (D '' ball 0 1)ᶜ := by
      rw [mem_compl_iff, hD.injective.mem_set_image, mem_ball_zero_iff, not_lt]
      exact hz
    obtain ⟨G, G₀, hG, hG₀, hGG⟩ := Manifold.exists_annulus_of_circle (J := 𝓡 2) (F := f ∘ D)
      (F₀ := f₀ ∘ D₀) hr1
      (fun z => (hD.isLocalDiffeomorph z).comp (𝓡 2) _
        (hfr.isLocalDiffeomorphOn ⟨_, hmem hD.isOpenEmbedding z.2.1⟩))
      (fun z hz w hw h => hD.isOpenEmbedding.injective
        (hfr.injOn (hmem hD.isOpenEmbedding hz.1) (hmem hD.isOpenEmbedding hw.1) h))
      (fun z => (hD₀.isLocalDiffeomorph z).comp (𝓡 2) _
        (hfr₀.isLocalDiffeomorphOn ⟨_, hmem hD₀.isOpenEmbedding z.2.1⟩))
      (fun z hz w hw h => hD₀.isOpenEmbedding.injective
        (hfr₀.injOn (hmem hD₀.isOpenEmbedding hz.1) (hmem hD₀.isOpenEmbedding hw.1) h))
      (by rw [image_comp, image_comp, hS]) fun z w hz _ hw _ h => by
        obtain ⟨_, ⟨u, hu, rfl⟩, huz⟩ := hI.subset
          ⟨mem_image_of_mem f (hball hD.isOpenEmbedding hz.le),
            _, hball hD₀.isOpenEmbedding hw.le, h.symm⟩
        have h1 := mem_sphere_zero_iff_norm.1 hu
        have h2 := hD.isOpenEmbedding.injective (hf.injOn (hball hD.isOpenEmbedding h1.ge)
          (hball hD.isOpenEmbedding hz.le) huz)
        exact hz.ne' (h2 ▸ h1)
    obtain ⟨he, hel, h2, h3, h4, h5, h6⟩ := exists_coordinates hD hG
    obtain ⟨he₀, hel₀, h2₀, h3₀, h4₀, h5₀, h6₀⟩ := exists_coordinates hD₀ hG₀
    refine ⟨T₀, D ∘ G, D₀ ∘ G₀, f, f₀, hT₀, he, hel, he₀, hel₀, fun c => (hcr c).mono_left h2,
      fun c => (hcr₀ c).mono_left h2₀, fun x => hfr.isLocalDiffeomorphOn ⟨x, h3 x.2⟩,
      fun x => hfr₀.isLocalDiffeomorphOn ⟨x, h3₀ x.2⟩, fun x hx => hfr.preservesAt x (h3 hx),
      fun x hx => hfr₀.preservesAt x (h3₀ hx), hfr.injOn.mono h3, hfr₀.injOn.mono h3₀,
      univ_subset_iff.1 (hU.symm.subset.trans (union_subset_union (image_mono h4)
        (image_mono h4₀))), hGG, fun x hx y hy hxy => ?_, hc⟩
    -- a point of the first annulus determines the second point, and conversely
    have hfst {z : ℂ} (h1 : 1 / 2 < ‖z‖) (h2 : ‖z‖ ≤ 1) (hz : D (G z) = x) :
        D₀ (G₀ z⁻¹) = y := by
      refine hfr₀.injOn (hmem hD₀.isOpenEmbedding ((hG₀ _).2.1
        (one_half_lt_one.le.trans (norm_inv_bounds h1 h2).1))) (h3₀ hy) ?_
      rw [← hxy, ← hz]
      exact (hGG z h1 (h2.trans_lt one_lt_two)).symm
    rcases h5 x hx with hx' | ⟨z, hz1, hz2, hz⟩
    · rcases h5₀ y hy with hy' | ⟨w, hw1, hw2, hw⟩
      · obtain ⟨u, hu, hux⟩ := hI.subset ⟨⟨x, hx', rfl⟩, y, hy', hxy.symm⟩
        obtain ⟨z, hz, hzu⟩ := h6 u hu
        have h7 : u = x := hfr.injOn (hzu ▸ hmem hD.isOpenEmbedding ((hG z).2.1 (by norm_num [hz])))
          (h3 hx) hux
        have h8 : 1 / 2 < ‖z‖ := by norm_num [hz]
        exact ⟨z, h8, by norm_num [hz], hzu.trans h7, hfst h8 hz.le (hzu.trans h7)⟩
      · obtain ⟨h7, h8⟩ := norm_inv_bounds hw1 hw2.le
        replace h7 := one_half_lt_one.trans_le h7
        refine ⟨w⁻¹, h7, h8, hfr.injOn (hmem hD.isOpenEmbedding ((hG _).2.1 h7.le)) (h3 hx) ?_, ?_⟩
        · refine (hGG w⁻¹ h7 h8).trans ?_
          rw [inv_inv, hxy, ← hw]
          rfl
        · rw [inv_inv]
          exact hw
    · exact ⟨z, hz1, hz2.trans one_lt_two, hz, hfst hz1 hz2.le hz⟩

end Checks.Trisection
