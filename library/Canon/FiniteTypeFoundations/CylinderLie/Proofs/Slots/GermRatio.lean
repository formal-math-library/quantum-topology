/-
Two germs for one tangle differ by a germ for the straight one.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.GermMoves
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# The ratio of two germs

A germ maps its domain onto an open set with a smooth inverse.  Hence two germs for one tangle
differ by a germ for the straight tangle, and a homeomorphism of space supported in the domain of
a germ is carried by it to one supported in the image.

## Main results

* `FiniteTypeFoundations.Slots.IsLineGerm.exists_ratio`: the quotient of two germs.
* `FiniteTypeFoundations.Slots.IsLineGerm.exists_conj`: the transported homeomorphism.
-/

open Set Function Filter Topology TopManifold FiniteTypeFoundations.LocalDegree
open Canon (SlabTangle)
open Canon.SlabTangle (straight)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.Slots

variable {m : ℕ} {γ : SlabTangle m 0} {h h' : Space → Space} {U U' : Set Space}

namespace IsLineGerm

/-- The image of the domain of a germ is open and the inverse is smooth on it. -/
theorem contDiffOn_invFunOn (hh : IsLineGerm γ h U) :
    IsOpen (h '' U) ∧ ContDiffOn ℝ ∞ (invFunOn h U) (h '' U) :=
  Manifold.contDiffOn_invFunOn_of_bijective_fderiv hh.isOpen hh.contDiffOn hh.injOn fun x hx =>
    ((fderiv ℝ h x).toContinuousLinearEquivOfDetNeZero (hh.det_pos x hx).ne').bijective

/-- A germ is an open embedding of its domain. -/
theorem isOpenEmbedding (hh : IsLineGerm γ h U) : IsOpenEmbedding (U.domRestrict h) := by
  refine .of_continuous_injective_isOpenMap hh.contDiffOn.continuousOn.domRestrict
    hh.injOn.injective fun A hA => ?_
  have hA' : IsOpen (Subtype.val '' A : Set Space) :=
    hh.isOpen.isOpenMap_subtype_val A hA
  have hAU : (Subtype.val '' A : Set Space) ⊆ U := image_subset_iff.2 fun x _ => x.2
  rw [show U.domRestrict h '' A = h '' (Subtype.val '' A) by rw [image_image]; rfl]
  exact (Manifold.contDiffOn_invFunOn_of_bijective_fderiv hA' (hh.contDiffOn.mono hAU)
    (hh.injOn.mono hAU) fun x hx =>
      ((fderiv ℝ h x).toContinuousLinearEquivOfDetNeZero
        (hh.det_pos x (hAU hx)).ne').bijective).1

/-- Two germs for one tangle differ, near the lines and far away, by a germ for the straight
tangle. -/
theorem exists_ratio (hh : IsLineGerm γ h U) (hh' : IsLineGerm γ h' U') :
    ∃ (ψ : Space → Space) (W : Set Space), IsLineGerm (straight m 0) ψ W ∧ W ⊆ U' ∧
      MapsTo ψ W U ∧ EqOn (h ∘ ψ) h' W := by
  obtain ⟨ho, hs⟩ := hh.contDiffOn_invFunOn
  set W := U' ∩ h' ⁻¹' (h '' U) with hWdef
  set ψ := invFunOn h U ∘ h' with hψdef
  have hW : IsOpen W := hh'.contDiffOn.continuousOn.isOpen_inter_preimage hh'.isOpen ho
  have hψU : MapsTo ψ W U := fun x hx => invFunOn_mem hx.2
  have heq : EqOn (h ∘ ψ) h' W := fun x hx => invFunOn_eq hx.2
  have hψs : ContDiffOn ℝ ∞ ψ W := hs.comp (hh'.contDiffOn.mono inter_subset_left) fun x hx => hx.2
  have hlW : lineTubes m 0 ⊆ W := fun x hx => by
    refine ⟨hh'.lines_subset hx, ?_⟩
    have h1 : h' x ∈ h '' lineTubes m 0 :=
      hh.image_lineTubes.symm ▸ hh'.image_lineTubes ▸ mem_image_of_mem h' hx
    exact image_mono hh.lines_subset h1
  refine ⟨ψ, W, ⟨hW, hlW, hψs, fun x hx => ?_, fun x hx y hy e => ?_, ?_, fun i => ?_⟩,
    inter_subset_left, hψU, heq⟩
  · have hψd : DifferentiableAt ℝ ψ x :=
      (hψs.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
    have hhd : DifferentiableAt ℝ h (ψ x) :=
      (hh.contDiffOn.contDiffAt (hh.isOpen.mem_nhds (hψU hx))).differentiableAt (by simp)
    have e : (fderiv ℝ h (ψ x)).comp (fderiv ℝ ψ x) = fderiv ℝ h' x := by
      rw [← fderiv_comp x hhd hψd]
      exact ((heq.eventuallyEq_of_mem (hW.mem_nhds hx))).fderiv_eq
    have h1 : (fderiv ℝ h (ψ x)).det * (fderiv ℝ ψ x).det = (fderiv ℝ h' x).det := by
      rw [← e]
      exact (LinearMap.det_comp _ _).symm
    have h2 := hh'.det_pos x hx.1
    rw [← h1] at h2
    exact (pos_iff_pos_of_mul_pos h2).1 (hh.det_pos _ (hψU hx))
  · exact hh'.injOn hx.1 hy.1 (by rw [← heq hx, ← heq hy, comp_apply, comp_apply, e])
  · obtain ⟨C, hC, hCU, hid⟩ := hh.eventually_id
    obtain ⟨C', hC', hCU', hid'⟩ := hh'.eventually_id
    refine ⟨C ∪ C', hC.union hC', fun x hx => ?_, fun x hx => ?_⟩ <;>
      obtain ⟨h1, h2⟩ : x ∉ C ∧ x ∉ C' := not_or.1 hx
    · exact ⟨hCU' h2, x, hCU h1, (hid x h1).trans (hid' x h2).symm⟩
    · rw [hψdef, comp_apply, hid' x h2]
      conv_lhs => rw [← hid x h1]
      exact hh.injOn.leftInvOn_invFunOn (hCU h1)
  · have hsub : range ((straight m 0).toFun i) ⊆ lineTubes m 0 :=
      (lineTubes_zero_eq_iUnion m).ge.trans' (subset_iUnion_of_subset i Subset.rfl)
    rw [hψdef, image_comp, hh'.image_line i, ← hh.image_line i]
    exact (hh.injOn.leftInvOn_invFunOn).image_image' (hsub.trans hh.lines_subset)

/-- **A homeomorphism supported in the domain of a germ, carried by the germ.** -/
theorem exists_conj (hh : IsLineGerm γ h U) (H : Space ≃ₜ Space)
    (hH : ∀ x, Carries spaceClass spaceClass H x) {C : Set Space} (hC : IsCompact C)
    (hCU : C ⊆ U) (hid : ∀ x ∉ C, H x = x) :
    ∃ Ψ : Space ≃ₜ Space, (∀ y, Carries spaceClass spaceClass Ψ.symm y) ∧
      (∀ x ∈ U, Ψ (h x) = h (H x)) ∧ ∀ y ∉ h '' C, Ψ y = y := by
  classical
  obtain ⟨ho, hs⟩ := hh.contDiffOn_invFunOn
  have hCcl : IsClosed (h '' C) :=
    (hC.image_of_continuousOn (hh.contDiffOn.continuousOn.mono hCU)).isClosed
  have hinv : ∀ x ∈ U, invFunOn h U (h x) = x := fun x hx => hh.injOn.leftInvOn_invFunOn hx
  have hid' : ∀ x ∉ C, H.symm x = x := fun x hx => H.symm_apply_eq.2 (hid x hx).symm
  let P : (Space → Space) → Space → Space := fun K y =>
    if y ∈ h '' U then h (K (invFunOn h U y)) else y
  have key : ∀ K : Space ≃ₜ Space, (∀ x ∉ C, K x = x) →
      MapsTo K U U ∧ Continuous (P K) ∧ (∀ x ∈ U, P K (h x) = h (K x)) ∧
      ∀ y ∉ h '' C, P K y = y := by
    intro K hK
    have hKU : MapsTo K U U := fun x hx => by
      by_contra hn
      have h1 : K (K x) = K x := hK _ fun hm => hn (hCU hm)
      exact hn ((K.injective h1).symm ▸ hx)
    have hPU : ∀ x ∈ U, P K (h x) = h (K x) := fun x hx => by
      simp only [P, if_pos (mem_image_of_mem h hx), hinv x hx]
    have hout : ∀ y ∉ h '' C, P K y = y := fun y hy => by
      by_cases hyU : y ∈ h '' U
      · obtain ⟨x, hx, rfl⟩ := hyU
        rw [hPU x hx, hK x fun hm => hy ⟨x, hm, rfl⟩]
      · exact if_neg hyU
    refine ⟨hKU, continuous_iff_continuousAt.2 fun y => ?_, hPU, hout⟩
    by_cases hy : y ∈ h '' U
    · refine ContinuousAt.congr ?_
        (eventually_of_mem (ho.mem_nhds hy) fun z hz => (if_pos hz).symm)
      have hx : K (invFunOn h U y) ∈ U := hKU (invFunOn_mem hy)
      have h1 : ContinuousAt (K ∘ invFunOn h U) y :=
        K.continuous.continuousAt.comp (hs.continuousOn.continuousAt (ho.mem_nhds hy))
      exact (hh.contDiffOn.continuousOn.continuousAt (hh.isOpen.mem_nhds hx)).comp
        (f := K ∘ invFunOn h U) h1
    · exact continuousAt_id.congr (eventually_of_mem (hCcl.isOpen_compl.mem_nhds fun hm =>
        hy (image_mono hCU hm)) fun z hz => (hout z hz).symm)
  obtain ⟨hHU, hHc, hHh, hHo⟩ := key H hid
  obtain ⟨hSU, hSc, hSh, hSo⟩ := key H.symm hid'
  have hcancel : ∀ K L : Space ≃ₜ Space, MapsTo K U U → (∀ x ∈ U, P K (h x) = h (K x)) →
      (∀ x ∈ U, P L (h x) = h (L x)) → (∀ y ∉ h '' C, P K y = y) → (∀ y ∉ h '' C, P L y = y) →
      (∀ x, L (K x) = x) → ∀ y, P L (P K y) = y := by
    intro K L hKU hK hL hKo hLo hLK y
    by_cases hy : y ∈ h '' U
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [hK x hx, hL _ (hKU hx), hLK]
    · rw [hKo y fun hm => hy (image_mono hCU hm), hLo y fun hm => hy (image_mono hCU hm)]
  let Ψ : Space ≃ₜ Space :=
    { toFun := P H
      invFun := P H.symm
      left_inv := hcancel H H.symm hHU hHh hSh hHo hSo H.symm_apply_apply
      right_inv := hcancel H.symm H hSU hSh hHh hSo hHo H.apply_symm_apply
      continuous_toFun := hHc
      continuous_invFun := hSc }
  have hcar : ∀ y, Carries spaceClass spaceClass Ψ y := by
    intro y
    by_cases hy : y ∈ h '' U
    · obtain ⟨x, hx, rfl⟩ := hy
      refine Carries.of_comp hh.isOpen hx hh.isOpenEmbedding (hh.carries hx) ?_
      refine ((hH x).comp (hh.carries (hHU hx))).congr ?_
      exact eventually_of_mem (hh.isOpen.mem_nhds hx) fun z hz => (hHh z hz).symm
    · exact (Carries.self spaceClass y).congr (eventually_of_mem (hCcl.isOpen_compl.mem_nhds
        fun hm => hy (image_mono hCU hm)) fun z hz => (hHo z hz).symm)
  refine ⟨Ψ, fun y => ?_, hHh, hHo⟩
  have h1 := Carries.of_comp (f := Ψ) (g := Ψ.symm) (x := Ψ.symm y) isOpen_univ (mem_univ _)
    (Ψ.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) (hcar _)
    ((Carries.self spaceClass _).congr (Eventually.of_forall fun z => (Ψ.symm_apply_apply z).symm))
  rwa [Ψ.apply_symm_apply] at h1

end IsLineGerm

end FiniteTypeFoundations.Slots

end
