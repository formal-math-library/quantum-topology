import Canon.Bridge.Proofs.Knot.Cobordism
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.CollaredMovie

/-!
# Images under isotopies fixed near the ends

An isotopy of space-time fixed near the ends carries a cobordism to one isotopic to it whose
surface in the slab is the image surface.

## Main results

* `Knot.LinkCobordism.exists_isotopicB_toSlab_eq`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Knot.LinkCobordism

open Canon (SpaceTime)

variable {n₀ n₁ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- A cobordism whose surface in the slab is carried by an isotopy fixed near the ends is
isotopic to one with the image surface. -/
theorem exists_isotopicB_toSlab_eq (S : LinkCobordism L₀ L₁)
    {G : Canon.LinkCobordism L₀.toPeriodOne L₁.toPeriodOne}
    (h : S.toSlab.IsIsotopicRelCollars G) :
    ∃ S' : LinkCobordism L₀ L₁, S.IsotopicB S' ∧ S'.toSlab = G := by
  obtain ⟨F, hF, hF', h0, ⟨ε, hε, hfix⟩, himg, hpos⟩ := h
  let ψ : ℝ → SpaceTime ≃ₘ⟮𝓘(ℝ, SpaceTime), 𝓘(ℝ, SpaceTime)⟯ SpaceTime := fun s =>
    { toEquiv := F s
      contMDiff_toFun :=
        contMDiff_iff_contDiff.2 (hF.comp (contDiff_const.prodMk contDiff_id))
      contMDiff_invFun :=
        contMDiff_iff_contDiff.2 (hF'.comp (contDiff_const.prodMk contDiff_id)) }
  have he : ContDiff ℝ ∞ (F 1) := hF.comp (contDiff_const.prodMk contDiff_id)
  have he' : ContDiff ℝ ∞ (F 1).symm := hF'.comp (contDiff_const.prodMk contDiff_id)
  have hed := he.differentiable (by simp)
  have he'd := he'.differentiable (by simp)
  have hout : ∀ p : SpaceTime, p.2 ∉ Icc ε (1 - ε) → (F 1).symm p = p := fun p hp =>
    (F 1).symm_apply_eq.2 (hfix 1 p hp).symm
  have hslab : ∀ p : SpaceTime, (F 1 p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1 := fun p => by
    refine ⟨fun h1 => by_contra fun h2 => h2 ?_, fun h1 => by_contra fun h2 => h2 ?_⟩
    · rwa [hfix 1 p fun hp => h2 ⟨by linarith [hp.1], by linarith [hp.2]⟩] at h1
    · rwa [(F 1).injective (hfix 1 (F 1 p) fun hp => h2 ⟨by linarith [hp.1], by linarith [hp.2]⟩)]
  let c : SpaceTime → (SpaceTime →L[ℝ] ℝ) × (SpaceTime →L[ℝ] ℝ) := fun p =>
    ((S.coframe ((F 1).symm p)).1.comp (fderiv ℝ (F 1).symm p),
      (S.coframe ((F 1).symm p)).2.comp (fderiv ℝ (F 1).symm p))
  have hsame : ∀ p : SpaceTime, p.2 ∉ Icc ε (1 - ε) →
      (p ∈ F 1 '' S.carrier ↔ p ∈ S.carrier) ∧ c p = S.coframe p := fun p hp => by
    refine ⟨by rw [mem_image_equiv, hout p hp], ?_⟩
    have hd : fderiv ℝ (F 1).symm p = ContinuousLinearMap.id ℝ SpaceTime := by
      rw [Filter.EventuallyEq.fderiv_eq (f := id) (eventually_of_mem
        ((isClosed_Icc.preimage continuous_snd).isOpen_compl.mem_nhds hp) hout), fderiv_id]
    simp [c, hout p hp, hd]
  have hchart : ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
      IsPositiveChart (F 1 '' S.carrier) c V (F 1 ∘ φ) := fun V φ hφ =>
    hφ.comp_homeomorph (ψ 1).toHomeomorph he fun q hq => by
      show 0 < wedge (c (F 1 (φ q))) (fderiv ℝ (F 1) (φ q) _) (fderiv ℝ (F 1) (φ q) _)
      have hinv := Canon.EndFixed.fderiv_symm_fderiv hed he'd (φ q)
      simpa [c, wedge, hinv] using hφ.wedge_pos hq
  let S' : LinkCobordism L₀ L₁ :=
    { carrier := F 1 '' S.carrier
      coframe := c
      exists_chart' := by
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨V, φ, hφ, q, hq, rfl⟩ := S.exists_chart' p hp
        exact ⟨V, _, hchart V φ hφ, q, hq, rfl⟩
      isCompact' := by
        suffices e : F 1 '' S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} =
            F 1 '' (S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) from e ▸ S.isCompact'.image he.continuous
        ext q
        constructor
        · rintro ⟨⟨p, hp, rfl⟩, hq⟩
          exact ⟨p, ⟨hp, (hslab p).1 hq⟩, rfl⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨mem_image_of_mem _ hp.1, (hslab p).2 hp.2⟩
      bottom' := by
        obtain ⟨ε', hε', hb⟩ := S.bottom'
        refine ⟨min ε ε', lt_min hε hε', fun t ht => ?_⟩
        have hns : t ∉ Icc ε (1 - ε) := fun hm => by linarith [hm.1, min_le_left ε ε']
        obtain ⟨h1, h2⟩ := hb t (ht.trans_le (min_le_right _ _))
        exact ⟨fun x => ((hsame (x, t) hns).1).trans (h1 x),
          fun i s => ((hsame (L₀ i s, t) hns).2).trans (h2 i s)⟩
      top' := by
        obtain ⟨ε', hε', hb⟩ := S.top'
        refine ⟨min ε ε', lt_min hε hε', fun t ht => ?_⟩
        have hns : t ∉ Icc ε (1 - ε) := fun hm => by linarith [hm.2, min_le_left ε ε', ht.lt]
        obtain ⟨h1, h2⟩ := hb t (show 1 - ε' < t by linarith [min_le_right ε ε', ht.lt])
        exact ⟨fun x => ((hsame (x, t) hns).1).trans (h1 x),
          fun i s => ((hsame (L₁ i s, t) hns).2).trans (h2 i s)⟩ }
  refine ⟨S', ⟨ψ, hF, fun p => by show F 0 p = p; rw [h0]; rfl,
    fun u p hp => hfix u p fun hm => by rcases hp with hp | hp <;> linarith [hm.1, hm.2],
    rfl, hchart⟩, ?_⟩
  have hcar : S'.toSlab.carrier = F 1 '' S.toSlab.carrier := by
    show F 1 '' S.carrier ∩ {p | p.2 ∈ Icc (0 : ℝ) 1} = F 1 '' S.surface
    ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      exact ⟨p, ⟨hp, (hslab p).1 hq⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_image_of_mem _ hp.1, (hslab p).2 hp.2⟩
  refine Canon.LinkCobordism.eq_of_image_eq hed he'd hcar himg.symm (fun p u v hp => ?_) hpos
  have hpS : p ∈ S.surface := hp.1
  obtain ⟨V, φ, hφ, q, hq, rfl⟩ := S.exists_chart' p hpS.1
  obtain ⟨z, w, rfl, rfl, hzw⟩ := (S.isPositiveFrame_toSlab_iff hφ hq hpS).1 hp
  refine (S'.isPositiveFrame_toSlab_iff (hchart V φ hφ) hq ?_).2 ⟨z, w, ?_, ?_, hzw⟩
  · exact ⟨mem_image_of_mem _ hpS.1, (hslab _).2 hpS.2⟩
  all_goals
    rw [fderiv_comp q (hed _) (hφ.differentiableAt hq)]
    rfl

end Knot.LinkCobordism

end
