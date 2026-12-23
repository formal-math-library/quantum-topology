/-
The bend of a birth and a standard stabilisation differ by a map homotopic to the identity.
-/
import Canon.Lemmas.Topology.ChartSupportedHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.BirthBend
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.Retraction

/-!
# The bend of a birth up to homotopy

`Canon.IsBirthBend.exists_isStabilisation` compares a bend with a standard stabilisation by a
homeomorphism but does not say how far this is from the identity. The straightening lives in a
ball of one chart, so it is homotopic to the identity, as recorded here.

* `Gauge.SplittingTorsion.exists_homotopic_isStabilisation`.
-/

open Set Filter Topology Metric
open Canon Canon.CassonHeegaard
open Canon.BirthModel (Space flat height)
open scoped Manifold

noncomputable section

namespace Gauge.SplittingTorsion

variable {M : Type*} [TopologicalSpace M] {U V : Set M}

/-- A bend has a chart in which the signs of the birth are `1` and `-1`. -/
theorem exists_chart_bend (h : IsBirthBend U V) :
    ∃ ψ : OpenPartialHomeomorph M Space, closedBall 0 128 ⊆ ψ.target ∧
      (∀ x ∈ ψ.source, (x ∈ U ↔ flat 1 (-1) (ψ x) < 0) ∧
        (x ∈ V ↔ height 1 (-1) 0 (ψ x) < 0)) ∧ ∀ x ∉ ψ.source, (x ∈ V ↔ x ∈ U) := by
  obtain ⟨ψ, a, b, ha, hb, hab, hball, hin, hout⟩ := h
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) := by
    rcases sq_eq_one_iff.1 ha with rfl | rfl <;> rcases sq_eq_one_iff.1 hb with rfl | rfl <;>
      simp_all
  · exact ⟨ψ, hball, hin, hout⟩
  have hnorm : ∀ p : Space, ‖swapCoord p‖ ^ 2 = ‖p‖ ^ 2 := fun p => by
    simp [norm_sq_space, swapCoord]
    ring
  refine ⟨ψ.transHomeomorph swapCoord, fun p hp => ?_, fun x hx => ?_, hout⟩
  · refine hball (mem_closedBall_zero_iff.2 ?_)
    have := mem_closedBall_zero_iff.1 hp
    exact le_of_eq_of_le ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (hnorm p))
      this
  · obtain ⟨h₁, h₂⟩ := hin x hx
    simp only [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply]
    constructor
    · rw [h₁]
      simp [flat, swapCoord, add_comm]
    · rw [h₂]
      simp only [height, BirthModel.coeff, BirthModel.cutoff, hnorm]
      simp [swapCoord, add_comm]

variable [T2Space M]

/-- In the chart of a bend there is a handle that stabilises the closed sides in the standard way;
its points are those of the solid torus over the flat boundary. -/
theorem exists_handle_stabilisation {ψ : OpenPartialHomeomorph M Space}
    (hball : closedBall 0 128 ⊆ ψ.target)
    (hU : ∀ x ∈ ψ.source, x ∈ U ↔ flat 1 (-1) (ψ x) < 0) :
    ∃ Hd : Set M, IsClosed Hd ∧ Hd ⊆ ψ.source ∧
      IsStabilisation (closure U) Uᶜ (closure U ∪ Hd) (closure (Uᶜ \ Hd)) ∧
      ∀ x ∈ ψ.source,
        x ∈ Hd ↔ 0 ≤ flat 1 (-1) (ψ x) ∧ torusHeight (ψ x 0, ψ x 2) (ψ x 1 ^ 2) ≤ 0 := by
  obtain ⟨hc, hinj, hbound, hflat, himage⟩ := handleCoord_spec
  have htarget : ∀ z, handleCoord z ∈ ψ.target := fun z => hball (hbound z)
  let j : Space → M := fun z => ψ.symm (handleCoord z)
  have hj : IsOpenEmbedding j := by
    have hopen : IsOpenMap handleCoord := fun O hO =>
      isOpen_image_of_continuousOn_injOn hO hc.continuousOn hinj.injOn
    refine .of_continuous_injective_isOpenMap (ψ.continuousOn_symm.comp_continuous hc htarget)
      (fun z z' e => hinj (ψ.symm.injOn (htarget z) (htarget z') e)) fun O hO => ?_
    rw [show j '' O = ψ.symm '' (handleCoord '' O) from image_comp ψ.symm handleCoord O]
    exact ψ.isOpen_image_symm_of_subset_target (hopen O hO)
      (image_subset_iff.2 fun z _ => htarget z)
  have hψj : ∀ z, ψ (j z) = handleCoord z := fun z => ψ.right_inv (htarget z)
  have hjs : ∀ z, j z ∈ ψ.source := fun z => ψ.map_target (htarget z)
  obtain ⟨-, hmono, hid, -⟩ := squeezeLine_spec
  have h0 : CassonHeegaard.squeezeLine 0 = 0 := hid 0 (by norm_num)
  refine ⟨j '' unknottedHandle, (isCompact_unknottedHandle.image hj.continuous).isClosed,
    image_subset_iff.2 fun z _ => hjs z, ⟨j, hj, ?_, ?_, rfl, rfl⟩, fun x hx => ?_⟩
  · ext z
    rw [mem_preimage, mem_closure_iff_chart (BirthModel.contDiff_flat 1 (-1)).continuous
      (fun _ => mem_closure_flat_neg) hU (hjs z), hψj, hflat, mem_ofPred_eq, ← h0,
      hmono.le_iff_le, h0]
  · ext z
    rw [mem_preimage, mem_compl_iff, hU _ (hjs z), hψj, hflat, not_lt, mem_ofPred_eq, ← h0,
      hmono.le_iff_le, h0]
  · rw [← himage]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hψj z).symm⟩
    · rintro ⟨z, hz, e⟩
      exact ⟨z, hz, (congrArg ψ.symm e).trans (ψ.left_inv hx)⟩

/-- A bend of a birth is the image of a standard stabilisation by a homeomorphism homotopic to the
identity. -/
theorem exists_homotopic_isStabilisation (h : IsBirthBend U V)
    (hU : closure (closure U)ᶜ = Uᶜ) :
    ∃ φ : M ≃ₜ M, (⟨φ, φ.continuous⟩ : C(M, M)).Homotopic (ContinuousMap.id M) ∧
      ∃ U₁ V₁, IsStabilisation (closure U) Uᶜ U₁ V₁ ∧ φ '' U₁ = closure V ∧
        φ '' V₁ = closure (closure V)ᶜ := by
  obtain ⟨ψ, hball, hin, hout⟩ := exists_chart_bend h
  obtain ⟨Hd, hHd, hHds, hst, hmem⟩ :=
    exists_handle_stabilisation hball fun x hx => (hin x hx).1
  obtain ⟨H, hrest, hH⟩ := CassonHeegaard.exists_straighten
  have hH' : ∀ p ∉ closedBall (0 : Space) 100, H p = p := fun p hp => hrest p <| by
    by_contra! hb
    refine hp (mem_closedBall_zero_iff.2 ?_)
    nlinarith [norm_sq_space p, norm_nonneg p, sq_abs (p 0), sq_abs (p 1), sq_abs (p 2),
      abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2)]
  obtain ⟨φ, hhom, hφψ, hφout⟩ := ψ.exists_homeomorph_homotopic_id (isCompact_closedBall 0 100)
    (convex_closedBall 0 100) ((closedBall_subset_closedBall (by norm_num)).trans hball) H hH'
  -- outside the chart the closures agree, as the bend moves only a compact part of it
  have hfar : ∀ x ∉ ψ.source, x ∈ closure V ↔ x ∈ closure U := fun x hx => by
    have hsub : closedBall (0 : Space) 46 ⊆ ψ.target :=
      (closedBall_subset_closedBall (by norm_num)).trans hball
    have hK : IsClosed (ψ.symm '' closedBall (0 : Space) 46) :=
      ((isCompact_closedBall (0 : Space) 46).image_of_continuousOn
        (ψ.continuousOn_symm.mono hsub)).isClosed
    rw [mem_closure_iff_frequently, mem_closure_iff_frequently]
    refine frequently_congr ?_
    filter_upwards [hK.isOpen_compl.eventually_mem
      (mem_compl fun ⟨p, hp, e⟩ => hx (e ▸ ψ.map_target (hsub hp)))] with y hy
    by_cases hys : y ∈ ψ.source
    · rw [(hin y hys).1, (hin y hys).2, BirthModel.height_zero_eq_flat]
      by_contra! hlt
      exact hy ⟨ψ y, mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg (ψ y)]),
        ψ.left_inv hys⟩
    · exact hout y hys
  have hkey : ∀ x, x ∈ closure U ∪ Hd ↔ φ x ∈ closure V := fun x => by
    by_cases hx : x ∈ ψ.source
    · obtain ⟨hs, he⟩ := hφψ x hx
      rw [mem_closure_iff_chart (BirthModel.contDiff_height 1 (-1) 0).continuous
          (fun _ => mem_closure_height_neg) (fun y hy => (hin y hy).2) hs, he,
        height_eq_bentHeight, ← hH, handleHeight, min_le_iff, ← flat_eq_flatHeight, mem_union,
        mem_closure_iff_chart (BirthModel.contDiff_flat 1 (-1)).continuous
          (fun _ => mem_closure_flat_neg) (fun y hy => (hin y hy).1) hx, hmem x hx]
      rcases le_or_gt (flat 1 (-1) (ψ x)) 0 with hle | hgt
      · simp [hle]
      · simp [hgt.le, hgt.not_ge]
    · rw [hφout x hx, hfar x hx]
      exact or_iff_left fun hh => hx (hHds hh)
  have hUV : φ '' (closure U ∪ Hd) = closure V := by
    rw [show closure U ∪ Hd = φ ⁻¹' closure V from ext hkey, φ.image_preimage]
  have hVc : closure (Uᶜ \ Hd) = closure (closure U ∪ Hd)ᶜ := by
    refine subset_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono ?_)
    · rintro x ⟨hxU, hxH⟩
      refine closure_mono (fun y hy => ?_)
        (hHd.isOpen_compl.inter_closure ⟨hxH, hU.symm ▸ hxU⟩)
      exact not_or.2 ⟨hy.2, hy.1⟩
    · intro x hx
      exact ⟨fun h' => hx (.inl (subset_closure h')), fun h' => hx (.inr h')⟩
  exact ⟨φ, hhom, _, _, hst, hUV, by rw [hVc, φ.image_closure, image_compl_eq φ.bijective, hUV]⟩

end Gauge.SplittingTorsion
