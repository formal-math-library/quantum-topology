/-
The image of a labelled tangle in the standard box under a diffeomorphism.
-/
import Canon.Lemmas.AnnularIsotopy.AnnulusMarks
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Parts
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Pictures
import Canon.Lemmas.Planar.NetworkImage

/-!
# Images of tangles in the standard box

An orientation-preserving diffeomorphism of the plane that fixes the boundary of the standard box
carries planar tangles onto planar tangles.

## Main results

* `Checks.BoxTangle.isPlanarTangle_image`: the image of a planar tangle.
* `Checks.BoxTangle.ConsistsOf.exists_image`: the image of a labelled tangle.
-/

open Set Filter Topology PlanarAlgebra
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

universe u

/-- The corner `(0, 0)` of the standard box lies on its boundary. -/
theorem zero_mem_frontier (k : ℕ) : (0 : ℂ) ∈ frontier (standardBox k) := by
  rw [mem_frontier_standardBox' rfl]
  simp
  positivity

variable {k : ℕ} {ψ : ℂ ≃ₜ ℂ} (hψ : IsOrientedDiffeo ψ)
  (hk : ∀ z ∈ frontier (standardBox k), ψ z = z)
include hψ hk

/-- A diffeomorphism that fixes the boundary of the standard box fixes the horizontal vectors at the
marked points. -/
theorem fderiv_mark_one {p : ℂ} (hp : p ∈ range (standardBoxMark k)) : fderiv ℝ ψ p 1 = 1 := by
  obtain ⟨⟨i, h1, h2, h3⟩, h4⟩ := ComparisonTheorems.AnnularIsotopy.mem_range_standardBoxMark.1 hp
  have h5 : ∀ᶠ r : ℝ in 𝓝 0, ψ (p + r) = p + r := by
    filter_upwards [Icc_mem_nhds neg_one_lt_zero one_pos] with r hr
    have h6 : (1 : ℝ) ≤ i ∧ (i : ℝ) ≤ k := ⟨mod_cast h1, mod_cast h2⟩
    refine hk _ ((mem_frontier_standardBox' rfl).2 ?_)
    rw [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero, h3]
    refine ⟨⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩, by tauto⟩
    rcases h4 with h4 | h4 <;> simp [h4]
  have h6 : HasDerivAt (fun r : ℝ => p + r) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add p
  exact (HasFDerivAt.comp_hasDerivAt_of_eq 0 (hψ.1.differentiable (by simp) p).hasFDerivAt h6
    (by simp)).unique (h6.congr_of_eventuallyEq h5)

omit hψ in
theorem image_standardBox : ψ '' standardBox k = standardBox k :=
  image_eq_of_fix_frontier (isCompact_convex_standardBox k).2 (isCompact_convex_standardBox k).1 hk

/-- **The image of a planar tangle** under a diffeomorphism that fixes the boundary of the standard
box is a planar tangle. -/
theorem isPlanarTangle_image {N : PlanarNetwork} {T : Set ℂ} (h : N.IsPlanarTangle k T) :
    (N.image hψ).IsPlanarTangle k (ψ '' T) := by
  obtain ⟨rfl, h1, h2, h3, P, h4, h5⟩ := h
  have hcar : (N.image hψ).carrier = ψ '' N.carrier := by
    rw [PlanarNetwork.carrier, PlanarNetwork.carrier, image_union, ← boxUnion_trans,
      ← N.curves.support_image hψ]
    rfl
  have hfix : ∀ A ⊆ frontier (standardBox k), ψ '' A = A := fun A hA =>
    (image_congr fun z hz => hk z (hA hz)).trans (image_id' A)
  have hmark : range (standardBoxMark k) ⊆ frontier (standardBox k) := h1 ▸ inter_subset_left
  refine ⟨?_, ?_, ?_, fun s t ht hp => ?_, ψ '' P, h4.image hψ N.interior, 0, h5,
    hk 0 (zero_mem_frontier k)⟩
  · rw [hcar, image_inter ψ.injective, image_standardBox hk]
  · conv_lhs => rw [hcar, ← hfix _ subset_rfl, ← image_inter ψ.injective, h1, hfix _ hmark]
  · rw [← hfix _ hmark]
    refine (image_mono h2).trans ?_
    rw [image_sdiff ψ.injective, ← N.curves.support_image hψ, ← N.curves.range_endpoint_image hψ]
    rfl
  · obtain ⟨j, hj⟩ := hp
    have hj' := ψ.injective ((hk _ (hmark ⟨j, rfl⟩)).trans hj)
    have h6 := im_conj_map_mul (fderiv ℝ ψ (N.curves.curve s t)).toLinearMap 1
      (deriv (N.curves.curve s) t)
    have h7 : deriv ((N.image hψ).curves.curve s) t = _ :=
      (hψ.hasDerivAt_curve (C := N.curves) s t).deriv
    rw [ContinuousLinearMap.coe_coe, fderiv_mark_one hψ hk ⟨j, hj'⟩, map_one, one_mul,
      one_mul] at h6
    rw [h7, h6]
    exact mul_ne_zero (hψ.2.2 _).ne' (h3 s t ht ⟨j, hj'⟩)

/-- **The image of a labelled tangle** under a diffeomorphism that fixes the boundary of the
standard box consists of the images of its parts. -/
theorem ConsistsOf.exists_image {L : ℕ → Type u} {T : LabelledBoxTangle L k} {ι : Type}
    {f : ι → Sigma L} {c : ι → ℂ ≃ₜ ℂ} {A : Set ℂ} (h : ConsistsOf T f c A) :
    ∃ T' : LabelledBoxTangle L k, ConsistsOf T' f (fun i => (c i).trans ψ) (ψ '' A) := by
  obtain ⟨rfl, τ, hτ⟩ := h
  have hsub : ∀ i, (T.chart i).trans ψ '' standardBox (T.size i) ⊆ standardBox k ↔
      T.chart i '' standardBox (T.size i) ⊆ standardBox k := fun i => by
    have h1 := image_subset_image_iff (s := T.chart i '' standardBox (T.size i))
      (t := standardBox k) ψ.injective
    rwa [image_image, image_standardBox hk] at h1
  have h := isPlanarTangle_image hψ hk T.isPlanarTangle
  refine ⟨{ T.toPlanarNetwork.image hψ with
    label := T.label
    isPlanarTangle := h.1 ▸ h
    nonempty := fun i hi => T.nonempty i ((hsub i).1 hi) }, ?_,
    τ.trans (.subtypeEquivRight fun i => (hsub i).symm), fun i => ⟨(hτ i).1, ?_, ?_⟩⟩
  · change (T.curves.image hψ).support ∩ standardBox k = _
    rw [T.curves.support_image, LabelledBoxTangle.strings, image_inter ψ.injective,
      image_standardBox hk]
  · exact (image_comp ψ _ _).trans ((congrArg _ (hτ i).2.1).trans (image_comp ψ _ _).symm)
  · exact fun j j' hj => congrArg ψ ((hτ i).2.2 j j' hj)

end Checks.BoxTangle
