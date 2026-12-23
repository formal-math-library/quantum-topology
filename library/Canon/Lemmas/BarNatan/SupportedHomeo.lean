/-
Homeomorphisms that move only the points of a bounded set.
-/
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval

/-!
# Homeomorphisms that move only the points of a bounded set

## Main results

* `IsHomeomorph.of_eq_off_isCompact`: a continuous bijection that moves only points of a compact
  set is a homeomorphism.
* `Homeomorph.exists_isotopy_of_eq_off`: Alexander's trick.  A homeomorphism of a normed space
  that moves only points of a bounded convex set is the end of an isotopy that moves only points
  of this set.
-/

open Set Filter Topology unitInterval

/-- A continuous bijection of a Hausdorff space that moves only points of a compact set is a
homeomorphism. -/
theorem IsHomeomorph.of_eq_off_isCompact {X : Type*} [TopologicalSpace X] [T2Space X] {f : X → X}
    (hf : Continuous f) (hb : Function.Bijective f) {K : Set X} (hK : IsCompact K)
    (h : ∀ p ∉ K, f p = p) : IsHomeomorph f := by
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hf, fun A hA => ?_, hb⟩
  have hfix : ∀ p ∈ closure Kᶜ, f p = p := fun p hp =>
    (isClosed_eq hf continuous_id).closure_subset_iff.2 (fun q hq => h q hq) hp
  have : f '' A = f '' (A ∩ K) ∪ (A ∩ closure Kᶜ) := by
    conv_lhs => rw [← inter_union_compl A K, image_union]
    refine Subset.antisymm (union_subset_union_right _ ?_) (union_subset subset_union_left ?_)
    · rintro _ ⟨p, hp, rfl⟩
      rw [h p hp.2]
      exact ⟨hp.1, subset_closure hp.2⟩
    · rintro p ⟨hpA, hp⟩
      rw [← image_union, inter_union_compl]
      exact ⟨p, hpA, hfix p hp⟩
  rw [this]
  exact ((hK.inter_left hA).image hf).isClosed.union (hA.inter isClosed_closure)

namespace Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Alexander's trick**: a homeomorphism `h` of a normed space that moves only points of a
bounded convex set `U` is the end of an isotopy that starts at the identity and moves only points
of `U`.  At the time `s` the isotopy is `h` shrunk by the factor `s` towards a point of `U`. -/
theorem exists_isotopy_of_eq_off (h : E ≃ₜ E) {U : Set E} (hU : Convex ℝ U)
    (hb : Bornology.IsBounded U) (hs : ∀ p ∉ U, h p = p) :
    ∃ H : I → E ≃ₜ E, Continuous (fun x : I × E => H x.1 x.2) ∧ (∀ p, H 0 p = p) ∧
      (∀ s, ∀ p ∉ U, H s p = p) ∧ H 1 = h := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · refine ⟨fun _ => Homeomorph.refl E, continuous_snd, fun _ => rfl, fun _ _ _ => rfl, ?_⟩
    ext p
    exact (hs p (notMem_empty p)).symm
  have hmem : ∀ p ∈ U, h p ∈ U := fun p hp => by
    by_contra hn
    exact hn ((h.injective (hs _ hn)).symm ▸ hp)
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  have hd : ∀ p, ‖h p - p‖ ≤ 2 * max M 0 := fun p => by
    by_cases hp : p ∈ U
    · have h1 := (hM _ (hmem p hp)).trans (le_max_left M 0)
      have h2 := (hM _ hp).trans (le_max_left M 0)
      exact (norm_sub_le _ _).trans (by linarith)
    · rw [hs p hp, sub_self, norm_zero]
      positivity
  let a : ∀ s : I, (s : ℝ) ≠ 0 → E ≃ₜ E := fun s h0 =>
    (Homeomorph.addRight (-c)).trans ((Homeomorph.smulOfNeZero (s : ℝ) h0).trans
      (Homeomorph.addRight c))
  have ha : ∀ s h0 p, a s h0 p = (s : ℝ) • (p + -c) + c := fun _ _ _ => rfl
  have ha' : ∀ s h0 p, (a s h0).symm p = (s : ℝ)⁻¹ • (p + -c) + c := fun s h0 p => by
    rw [Homeomorph.symm_apply_eq, ha, add_neg_cancel_right, smul_inv_smul₀ h0,
      neg_add_cancel_right]
  classical
  let H : I → E ≃ₜ E := fun s =>
    if h0 : (s : ℝ) = 0 then Homeomorph.refl E else (a s h0).symm.trans (h.trans (a s h0))
  have hH : ∀ s p, H s p = p + (s : ℝ) • (h ((s : ℝ)⁻¹ • (p + -c) + c) -
      ((s : ℝ)⁻¹ • (p + -c) + c)) := fun s p => by
    by_cases h0 : (s : ℝ) = 0
    · simp only [H, h0, dite_true, zero_smul, add_zero, Homeomorph.refl_apply, id]
    · simp only [H, h0, dite_false, Homeomorph.trans_apply, ha, ha']
      rw [smul_sub, smul_add (s : ℝ) _ c, smul_inv_smul₀ h0, smul_add, smul_neg]
      abel
  refine ⟨H, ?_, fun p => ?_, fun s p hp => ?_, ?_⟩
  · have hfun : (fun x : I × E => H x.1 x.2) = fun x => x.2 + (x.1 : ℝ) •
        (h ((x.1 : ℝ)⁻¹ • (x.2 + -c) + c) - ((x.1 : ℝ)⁻¹ • (x.2 + -c) + c)) :=
      funext fun x => hH x.1 x.2
    rw [hfun]
    refine continuous_snd.add (continuous_iff_continuousAt.2 fun x => ?_)
    have hval : ContinuousAt (fun x : I × E => (x.1 : ℝ)) x :=
      (continuous_subtype_val.comp continuous_fst).continuousAt
    by_cases h0 : (x.1 : ℝ) = 0
    · have ht : Tendsto (fun x : I × E => (x.1 : ℝ)) (𝓝 x) (𝓝 0) := h0 ▸ hval
      have := ht.zero_smul_isBoundedUnder_le (g := fun x : I × E =>
        h ((x.1 : ℝ)⁻¹ • (x.2 + -c) + c) - ((x.1 : ℝ)⁻¹ • (x.2 + -c) + c))
        (isBoundedUnder_of ⟨2 * max M 0, fun y => hd _⟩)
      unfold ContinuousAt
      beta_reduce
      rwa [h0, zero_smul]
    · have hq : ContinuousAt (fun x : I × E => (x.1 : ℝ)⁻¹ • (x.2 + -c) + c) x :=
        ((hval.inv₀ h0).smul (continuousAt_snd.add continuousAt_const)).add continuousAt_const
      exact hval.smul ((h.continuous.continuousAt.comp hq).sub hq)
  · rw [hH, Icc.coe_zero, zero_smul, add_zero]
  · rw [hH]
    by_cases h0 : (s : ℝ) = 0
    · rw [h0, zero_smul, add_zero]
    · rw [hs, sub_self, smul_zero, add_zero]
      intro hq
      refine hp ?_
      have := hU hq hc s.2.1 (sub_nonneg.2 s.2.2) (add_sub_cancel _ _)
      rwa [smul_add, smul_inv_smul₀ h0, add_assoc, ← add_smul, add_sub_cancel, one_smul,
        neg_add_cancel_right] at this
  · ext p
    rw [hH, Icc.coe_one, inv_one, one_smul, one_smul, neg_add_cancel_right, add_sub_cancel]

end Homeomorph
