/-
Graphs with the same cores off finitely many points.
-/
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Cores

/-!
# Cores that agree off finitely many points

A strand of a ribbon graph that runs in another graph runs, near a point off the coupons, in one
strand of that graph with a smooth change of parameter.  So when the two agree in colour and
direction off finitely many such points, they agree there too.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_parameterGerm`: the change of parameter.
* `Canon.EmbeddedRibbonGraph.coresLie_of_off_finite`: agreement off a finite set is agreement.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {T G : EmbeddedRibbonGraph κ Coupon I M}

/-- Near a common point off the coupons of `G`, a strand of `T` inside `G` is a strand of `G`
after a smooth change of parameter. -/
theorem exists_parameterGerm {e : T.Strand} (hsub : ∀ u ∈ T.domain e, T.curve e u ∈ G.image)
    {t : ℝ} (ht : t ∈ T.domain e) (hoff : ∀ c, T.curve e t ∉ G.coupon c '' Icc (0 : ℝ × ℝ) 1)
    {e' : G.Strand} {t' : ℝ} (ht' : t' ∈ G.domain e') (hc : G.curve e' t' = T.curve e t) :
    ∃ ψ : ℝ → ℝ, ψ t = t' ∧ ContinuousWithinAt ψ (T.domain e) t ∧
      ContinuousWithinAt (derivWithin ψ (T.domain e)) (T.domain e) t ∧
      (∀ᶠ u in 𝓝[T.domain e] t, ψ u ∈ G.domain e' ∧ G.curve e' (ψ u) = T.curve e u ∧
        (T.velocity e u : E) = derivWithin ψ (T.domain e) u • G.velocity e' (ψ u) ∧
        ∀ e₁, ∀ t₁ ∈ G.domain e₁, G.curve e₁ t₁ = T.curve e u → e₁ = e') := by
  obtain ⟨L, N, hN, hxN, hL, hLc, honly⟩ := G.exists_localParameter e' ht'
  let ψ : ℝ → ℝ := fun u => L (T.curve e u)
  have hcont := (T.contMDiffOn_curve e).continuousOn
  -- an interval about `t` on which the strand stays in the domain of the parameter, off coupons
  have hC : IsClosed (⋃ c, G.coupon c '' Icc (0 : ℝ × ℝ) 1) :=
    isClosed_iUnion_of_finite fun c =>
      (isCompact_Icc.image (G.smooth_coupon c).continuous).isClosed
  have hnb : N ∩ (⋃ c, G.coupon c '' Icc (0 : ℝ × ℝ) 1)ᶜ ∈ 𝓝 (T.curve e t) :=
    inter_mem (hN.mem_nhds (hc ▸ hxN)) (hC.isOpen_compl.mem_nhds fun h => by
      obtain ⟨c, hcc⟩ := mem_iUnion.1 h
      exact hoff c hcc)
  obtain ⟨U, hU, htU, hUN⟩ := mem_nhdsWithin.1 ((hcont t ht).preimage_mem_nhdsWithin hnb)
  have hkey : ∀ u ∈ T.domain e ∩ U, ψ u ∈ G.domain e' ∧ G.curve e' (ψ u) = T.curve e u ∧
      ∀ e₁, ∀ t₁ ∈ G.domain e₁, G.curve e₁ t₁ = T.curve e u → e₁ = e' := by
    rintro u ⟨hu, huU⟩
    obtain ⟨huN, huC⟩ := hUN ⟨huU, hu⟩
    rcases hsub u hu with h | h
    · obtain ⟨e₁, hm⟩ := mem_iUnion.1 h
      obtain ⟨t₁, ht₁, h₁⟩ := hm
      obtain ⟨-, hd, hb⟩ := honly e₁ t₁ ht₁ (by rw [h₁]; exact huN)
      refine ⟨by rwa [h₁] at hd, ?_, fun e₂ t₂ ht₂ h₂ =>
        (honly e₂ t₂ ht₂ (by rw [h₂]; exact huN)).1⟩
      rw [h₁] at hb
      exact (congrArg (fun z : TangentBundle I M => z.proj) hb).trans h₁
    · exact absurd h huC
  have hψd : ContDiffOn ℝ ∞ ψ (T.domain e ∩ U) :=
    ContMDiffOn.contDiffOn (hL.comp ((T.contMDiffOn_curve e).mono inter_subset_left)
      fun u hu => (hUN ⟨hu.2, hu.1⟩).1)
  have hud : UniqueDiffOn ℝ (T.domain e ∩ U) :=
    (uniqueMDiffOn_iff_uniqueDiffOn.1 (T.uniqueMDiffOn_domain e)).inter hU
  have hnhds : T.domain e ∩ U ∈ 𝓝[T.domain e] t :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds htU))
  have hdeq : ∀ u ∈ U, derivWithin ψ (T.domain e ∩ U) u = derivWithin ψ (T.domain e) u :=
    fun u hu => derivWithin_inter (hU.mem_nhds hu)
  refine ⟨ψ, ?_, ((hψd.continuousOn) t ⟨ht, htU⟩).mono_of_mem_nhdsWithin hnhds, ?_, ?_⟩
  · show L (T.curve e t) = t'
    rw [← hc]
    exact hLc.self_of_nhdsWithin ht'
  · refine (((hψd.continuousOn_derivWithin hud (by simp)) t ⟨ht, htU⟩).mono_of_mem_nhdsWithin
      hnhds).congr_of_eventuallyEq ?_ (hdeq t htU).symm
    filter_upwards [hnhds] with u hu
    exact (hdeq u hu.2).symm
  · filter_upwards [hnhds] with u hu
    obtain ⟨hd, hcu, honly'⟩ := hkey u hu
    refine ⟨hd, hcu, ?_, honly'⟩
    rw [← hdeq u hu.2]
    have hev : ∀ᶠ v in 𝓝[T.domain e ∩ U] u, ψ v ∈ G.domain e' ∧
        T.curve e v = G.curve e' (ψ v) :=
      eventually_nhdsWithin_of_forall fun v hv => ⟨(hkey v hv).1, (hkey v hv).2.1.symm⟩
    have hv := mfderivWithin_curve_of_eventuallyEq
      (((G.contMDiffOn_curve e') _ hd).mdifferentiableWithinAt (by simp))
      ((hψd.differentiableOn (by simp)) u hu) (hud u hu) hu hev
    rw [mfderivWithin_inter (hU.mem_nhds hu.2)] at hv
    exact hv

/-- Near a parameter a strand passes each point once. -/
theorem eventually_curve_ne (e : T.Strand) {t : ℝ} (ht : t ∈ T.domain e) :
    ∀ᶠ u in 𝓝[T.domain e] t, u ≠ t → T.curve e u ≠ T.curve e t := by
  obtain ⟨L, -, -, -, -, hLc, -⟩ := T.exists_localParameter e ht
  filter_upwards [hLc] with u hu hne h
  exact hne (hu.symm.trans ((congrArg L h).trans (hLc.self_of_nhdsWithin ht)))

/-- **Agreement off a finite set is agreement.** -/
theorem coresLie_of_off_finite (hsub : ∀ e, ∀ t ∈ T.domain e, T.curve e t ∈ G.image)
    {F : Set M} (hF : F.Finite) (hFc : ∀ x ∈ F, ∀ c, x ∉ G.coupon c '' Icc (0 : ℝ × ℝ) 1)
    (h : ∀ e, ∀ t ∈ T.domain e, T.curve e t ∉ F →
      ∃ (e' : G.Strand) (t' : ℝ), t' ∈ G.domain e' ∧ G.curve e' t' = T.curve e t ∧
        G.strandColour e' = T.strandColour e ∧
        ∃ r : ℝ, 0 < r ∧ (T.velocity e t : E) = r • G.velocity e' t') :
    T.CoresLie G := by
  intro e t ht
  by_cases hx : T.curve e t ∈ F
  swap
  · exact h e t ht hx
  obtain ⟨e', t', ht', hc⟩ : ∃ e' t', t' ∈ G.domain e' ∧ G.curve e' t' = T.curve e t := by
    rcases hsub e t ht with h' | h'
    · obtain ⟨e', t', ht', hc⟩ := mem_iUnion.1 h'
      exact ⟨e', t', ht', hc⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h'
      exact absurd hc (hFc _ hx c)
  obtain ⟨ψ, hψt, -, hψ', hev⟩ :=
    exists_parameterGerm (hsub e) ht (hFc _ hx) ht' hc
  have hne : (𝓝[T.domain e \ {t}] t).NeBot := by
    rcases e with i | i
    · refine (show (T.domain (Sum.inl i) \ {t} : Set ℝ) = {t}ᶜ by ext; simp [domain]) ▸ ?_
      infer_instance
    · refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      have hd : T.domain (Sum.inr i) = Icc (0 : ℝ) 1 := rfl
      rw [hd] at ht ⊢
      rcases ht.2.lt_or_eq with h1 | h1
      · refine closure_mono (s := Ioo t 1) (t := Icc (0 : ℝ) 1 \ {t})
          (fun u hu => ⟨⟨ht.1.trans hu.1.le, hu.2.le⟩, hu.1.ne'⟩)
          ?_
        rw [closure_Ioo h1.ne]
        exact left_mem_Icc.2 h1.le
      · refine closure_mono (s := Ioo 0 t) (t := Icc (0 : ℝ) 1 \ {t})
          (fun u hu => ⟨⟨hu.1.le, hu.2.le.trans ht.2⟩, hu.2.ne⟩)
          ?_
        rw [closure_Ioo (by rw [h1]; exact zero_ne_one)]
        exact right_mem_Icc.2 ht.1
  have hsmall : ∀ᶠ u in 𝓝[T.domain e \ {t}] t, T.curve e u ∉ F := by
    have hcl : IsClosed (F \ {T.curve e t}) := (hF.sdiff).isClosed
    have h1 := ((T.contMDiffOn_curve e).continuousOn t ht).preimage_mem_nhdsWithin
      (hcl.isOpen_compl.mem_nhds (fun h' => h'.2 rfl))
    filter_upwards [(eventually_curve_ne e ht).filter_mono (nhdsWithin_mono _ sdiff_subset),
      nhdsWithin_mono t sdiff_subset h1, self_mem_nhdsWithin] with u hu hu' hud hF'
    exact hu' ⟨hF', hu hud.2⟩
  have hgood : ∀ᶠ u in 𝓝[T.domain e \ {t}] t,
      0 < derivWithin ψ (T.domain e) u ∧ G.strandColour e' = T.strandColour e := by
    filter_upwards [hev.filter_mono (nhdsWithin_mono _ sdiff_subset), hsmall,
      self_mem_nhdsWithin] with u ⟨hd, hcu, hv, honly⟩ hu hud
    obtain ⟨e₁, t₁, ht₁, hc₁, hcol, r, hr, hv₁⟩ := h e u hud.1 hu
    obtain rfl := honly e₁ t₁ ht₁ hc₁
    rw [G.velocity_eq_of_curve_eq ht₁ hd (hc₁.trans hcu.symm)] at hv₁
    exact ⟨(smul_left_injective ℝ ((G.linearIndependent_band e₁ hd).ne_zero (0 : Fin 2))
      (hv.symm.trans hv₁)).symm ▸ hr, hcol⟩
  obtain ⟨hd, hcu, hv, -⟩ := hev.self_of_nhdsWithin ht
  rw [hψt] at hd hcu hv
  refine ⟨e', t', hd, hcu, (hgood.exists).choose_spec.2, derivWithin ψ (T.domain e) t,
    lt_of_le_of_ne ?_ fun h0 => ?_, hv⟩
  · exact ge_of_tendsto ((hψ'.mono sdiff_subset).tendsto) (hgood.mono fun u hu => hu.1.le)
  · rw [← h0, zero_smul] at hv
    exact (T.linearIndependent_band e ht).ne_zero (0 : Fin 2) hv

end Canon.EmbeddedRibbonGraph

end
