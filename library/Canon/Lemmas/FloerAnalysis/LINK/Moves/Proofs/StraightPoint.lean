/-
A placed link made a line of the collar at one further point.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Placed
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SurfaceFlow
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StraightEnds

/-!
# A straight crossing of a placed link

A homeomorphism which fixes the surface and keeps both sides carries a placed link to a placed
one, when on the link it agrees with the new parametrisation.  An end move gives one, so a placed
link is isotopic to a placed one which runs down the collar at a given further point.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.map_homeomorph`: placed links move along.
* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_straightened_at`: a straight crossing.
-/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier}

/-- A homeomorphism which fixes the surface and keeps both sides carries a placed link to a placed
link. -/
theorem IsPlacedFor.map_homeomorph (h : P.IsPlacedFor L comp U e)
    {L' : Knot.Link (𝓡 3) M.carrier r} (T : M.carrier ≃ₜ M.carrier) (hTe : ∀ x, T (e x) = e x)
    (hU : ∀ y, T y ∈ U ↔ y ∈ U) (hcl : ∀ y, T y ∈ closure U ↔ y ∈ closure U)
    (hL : ∀ j u, L'.toCircle j u = T (L.toCircle j u)) : P.IsPlacedFor L' comp U e := by
  have hrange : ∀ j, range (L'.toCircle j) = T '' range (L.toCircle j) := fun j => by
    rw [← range_comp]
    exact congrArg range (funext (hL j))
  have hcar : L'.carrier = T '' L.carrier := by
    simp only [Knot.Link.carrier_eq_iUnion_range_toCircle, image_iUnion, hrange]
  have hoff : ∀ {c : Fin r} {x : M.carrier}, x ∈ offOthers L c → T x ∈ offOthers L' c :=
    fun hx j hj hm => hx j hj (T.injective.mem_set_image.1 (hrange j ▸ hm))
  have hco : ∀ y, T y ∈ Uᶜ ↔ y ∈ Uᶜ := fun y => not_congr (hU y)
  have hdisc : ∀ {A : Set M.carrier} {c : Circle → P.D.Surface}, (∀ y, T y ∈ A ↔ y ∈ A) →
      (∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ L.carrier ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (c u)) →
      ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ L'.carrier ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (c u) := by
    rintro A c hA ⟨F, hF, hFc⟩
    refine ⟨(⟨T, T.continuous⟩ : C(M.carrier, M.carrier)).comp F, ?_,
      fun ζ u hu => (congrArg T (hFc ζ u hu)).trans (hTe _)⟩
    rintro - ⟨ζ, rfl⟩
    obtain ⟨h1, h2⟩ := hF (mem_range_self ζ)
    exact ⟨(hA _).2 h1, fun hm => h2 (T.injective.mem_set_image.1 (hcar ▸ hm))⟩
  have hshadow : ∀ {A : Set M.carrier} {avoid : Set P.D.Surface} {c : Fin r} {θ θ' : ℝ},
      (∀ y, T y ∈ A ↔ y ∈ A) →
      BP.HasShadow (L.toCircle c) (A ∩ offOthers L c) e avoid θ θ' →
        BP.HasShadow (L'.toCircle c) (A ∩ offOthers L' c) e avoid θ θ' := by
    rintro A avoid c θ θ' hA ⟨σ, G, hσ, hG, hav, he, hc, hGA, hoffK⟩
    exact ⟨σ, T ∘ G, hσ, T.continuous.comp_continuousOn hG, hav,
      fun s hs => ⟨(congrArg T (he s hs).1).trans (hTe _),
        (congrArg T (he s hs).2).trans (hL c _).symm⟩,
      fun t ht => ⟨(congrArg T (hc t ht).1).trans (hL c _).symm,
        (congrArg T (hc t ht).2).trans (hL c _).symm⟩,
      fun p hp => ⟨(hA _).2 (hGA p hp).1, hoff (hGA p hp).2⟩,
      fun s hs t ht hm => hoffK s hs t ht (T.injective.mem_set_image.1 (hrange c ▸ hm))⟩
  have hmark : ∀ {j : Fin r} {u : Circle} {x : P.D.Surface}, L.toCircle j u = e x →
      L'.toCircle j u = e x := fun {j u x} hx => by rw [hL, hx, hTe]
  refine
    { isEmbedding := h.isEmbedding
      contMDiff := h.contMDiff
      injective_mfderiv := h.injective_mfderiv
      range_eq := h.range_eq
      oriented := h.oriented
      lower_null := fun i => hdisc hcl (h.lower_null i)
      upper_null := fun i => hdisc hco (h.upper_null i)
      isSide := h.isSide
      crossesOut := fun i => ?_
      crossesIn := fun i => ?_
      inter_eq := ?_
      z_injective := h.z_injective
      lower_arc := fun i => ?_
      upper_arc := fun i => ?_ }
  · obtain ⟨θ, hθ, hev⟩ := h.crossesOut i
    exact ⟨θ, hmark hθ, hev.mono fun u hu => by rw [hL, hL, hcl, hU]; exact hu⟩
  · obtain ⟨θ, hθ, hev⟩ := h.crossesIn i
    exact ⟨θ, hmark hθ, hev.mono fun u hu => by rw [hL, hL, hcl, hU]; exact hu⟩
  · rw [← h.inter_eq, hcar]
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      obtain ⟨z, hz⟩ := h.range_eq.ge hy
      have hxz : x = e z := T.injective (hz.symm.trans (hTe z).symm)
      rw [hxz, hTe]
      exact ⟨hxz ▸ hx, h.range_eq.le (mem_range_self z)⟩
    · rintro ⟨hy, hy'⟩
      obtain ⟨z, rfl⟩ := h.range_eq.ge hy'
      exact ⟨⟨e z, hy, hTe z⟩, hy'⟩
  · obtain ⟨θ, θ', hlt, hz, hw, hin, hs⟩ := h.lower_arc i
    exact ⟨θ, θ', hlt, hmark hz, hmark hw,
      fun s hs' => by rw [hL, hU]; exact hin s hs', hshadow hcl hs⟩
  · obtain ⟨θ, θ', hlt, ⟨x, hx, hxe⟩, hw, hin, hs⟩ := h.upper_arc i
    exact ⟨θ, θ', hlt, ⟨x, hx, (hmark hxe.symm).symm⟩, hmark hw,
      fun s hs' => by rw [hL, hcl]; exact hin s hs', hshadow hco hs⟩

/-- **A straight crossing.**  A diffeomorphism isotopic to the identity carries a placed link to a
placed one which near the further point of the pair `i` is exactly the line of a collar over it, run
downwards. -/
theorem IsPlacedFor.exists_straightened_at (h : P.IsPlacedFor L comp U e) (i : Fin k) :
    ∃ (C : P.D.Surface × ℝ → M.carrier) (L₁ : Knot.Link (𝓡 3) M.carrier r) (θ₀ a b η : ℝ)
      (τ : ℝ → ℝ) (W : Set P.D.Surface),
      IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) ∞ C ∧ Injective C ∧ (∀ x, C (x, 0) = e x) ∧
      (∀ x t, C (x, t) ∈ U ↔ t < 0) ∧ (∀ x t, C (x, t) ∈ closure U ↔ t ≤ 0) ∧
      (∃ φ : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M.carrier => φ p.1 p.2) ∧
          (∀ x, φ 0 x = x) ∧ L.mapDiffeo (φ 1) = L₁) ∧ P.IsPlacedFor L₁ comp U e ∧
      θ₀ ∈ Ioo a b ∧ b < a + 2 * Real.pi ∧ τ θ₀ = 0 ∧ 0 < η ∧ η < τ a ∧ τ b < -η ∧
      ContinuousOn τ (Icc a b) ∧ StrictAntiOn τ (Icc a b) ∧
      (∀ θ ∈ Icc a b, L₁ (comp i) θ = C (P.z i, τ θ)) ∧ IsOpen W ∧ P.z i ∈ W ∧
      ∀ x ∈ W, ∀ t ∈ Icc (-η) η, C (x, t) ∈ L₁.carrier ↔ x = P.z i := by
  have := h.isEmbedding.t2Space
  obtain ⟨C, hC, hCi, hC0, hCU⟩ := exists_collar_of_embedding h.isSide h.isEmbedding h.contMDiff
    h.injective_mfderiv h.range_eq
  have hCo : IsOpenMap C := hC.isOpenMap
  have hcl : ∀ x t, C (x, t) ∈ closure U ↔ t ≤ 0 := fun x t => by
    refine ⟨fun hm => ?_, fun ht => ?_⟩
    · by_contra! hpos
      obtain ⟨y, ⟨⟨x', t'⟩, ht', rfl⟩, hy⟩ := mem_closure_iff.1 hm _
        (hCo _ (isOpen_univ.prod isOpen_Ioi)) ⟨(x, t), ⟨mem_univ _, hpos⟩, rfl⟩
      exact lt_irrefl (0 : ℝ) (ht'.2.trans ((hCU x' t').1 hy))
    · rcases ht.lt_or_eq with hlt | rfl
      · exact subset_closure ((hCU x t).2 hlt)
      · rw [hC0]
        exact frontier_subset_closure (h.range_eq.le (mem_range_self x))
  obtain ⟨χ, hzχ, hχ0, -, hχt, hχs, hχsymm, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint (I := 𝓘(ℝ, ℂ))
      (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv)
      (BoundarylessManifold.isInteriorPoint (x := P.z i)) univ_mem
  set D : EuclideanSpace ℝ (Fin 2) → P.D.Surface := ⇑χ.symm
  have hD0 : D 0 = P.z i := by rw [← hχ0]; exact χ.left_inv hzχ
  have hDi : Injective D := fun v w hvw => χ.symm.injOn (show v ∈ χ.target by simp [hχt])
    (show w ∈ χ.target by simp [hχt]) hvw
  have hDloc : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ D := fun v =>
    ⟨{ toPartialEquiv := χ.symm.toPartialEquiv
       open_source := χ.symm.open_source
       open_target := χ.symm.open_target
       contMDiffOn_toFun := hχsymm.contMDiffOn
       contMDiffOn_invFun := hχs }, show v ∈ χ.target by simp [hχt], fun _ _ => rfl⟩
  set u : EuclideanSpace ℝ (Fin 2) × ℝ → M.carrier := fun p => C (D p.1, p.2) with hu
  have hul : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u := fun p =>
    IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier
      ((hDloc p.1).prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph p.2)) (hC _)
  have hui : Injective u := fun p p' hp => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hCi hp)
    exact Prod.ext (hDi h1) h2
  set c := comp i
  obtain ⟨θ₀, hθ₀, hev⟩ := h.crossesIn i
  have hθu : L.component c 0 θ₀ = u (0, 0) := by
    show L c θ₀ = _
    rw [← L.toCircle_exp, hθ₀, hu]
    simp [hD0, hC0]
  have hpass : PassesAt (closure U) Uᶜ (L.component c 0) θ₀ (-1) :=
    ⟨Or.inr rfl, hev.mono fun v hv => by
      show L c (θ₀ + -1 * v) ∉ closure U ∧ L c (θ₀ - -1 * v) ∉ Uᶜ
      simpa only [Knot.Link.toCircle_exp, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add,
        mem_compl_iff, not_not] using And.intro hv.2 hv.1⟩
  set O : Set M.carrier := (⋃ j ∈ ({c}ᶜ : Set (Fin r)), range (L.toCircle j))ᶜ
  have hO : IsOpen O := (((toFinite _).isClosed_biUnion fun j _ =>
    (isCompact_range (L.contMDiff_toCircle j).continuous).isClosed)).isOpen_compl
  have hzO : u (0, 0) ∈ O := by
    rw [← hθu]
    show L c θ₀ ∈ O
    intro hm
    obtain ⟨j, hj, v, hv⟩ := mem_iUnion₂.1 hm
    obtain ⟨w, rfl⟩ := Circle.exp_surjective v
    rw [L.toCircle_exp] at hv
    exact hj (L.injective hv).1
  obtain ⟨Φ, T, hm, hst⟩ := exists_endMove_point hul hui (fun q t => hcl _ t)
    (fun q t => (not_congr (hCU _ t)).trans not_lt) hpass hθu hO hzO
  obtain ⟨φ, hφ, hφ0, hφ1, -⟩ := hm.isotopic
  set L₁ := L.mapDiffeo Φ with hL₁
  have hL : ∀ j v, L₁.toCircle j v = T (L.toCircle j v) := fun j v => by
    obtain ⟨w, rfl⟩ := Circle.exp_surjective v
    rw [Knot.Link.toCircle_exp, Knot.Link.toCircle_exp]
    show Φ (L j w) = T (L j w)
    by_cases hj : j = c
    · subst hj
      exact (hm.eq_on w).symm
    · have hout : L j w ∉ O := fun hm' => hm' (mem_iUnion₂.2 ⟨j, hj, _, L.toCircle_exp j w⟩)
      rw [(hm.eq_self _ hout).1, (hm.eq_self _ hout).2]
  have hpl : P.IsPlacedFor L₁ comp U e := h.map_homeomorph T
    (fun x => hm.fix _ ⟨hC0 x ▸ (hcl x 0).2 le_rfl, hC0 x ▸ ((hCU x 0).not.2 (lt_irrefl 0))⟩)
    (fun y => not_iff_not.1 (hm.mem_snd y)) hm.mem_fst hL
  -- the parameter interval
  have hCe : IsOpenEmbedding C :=
    .of_continuous_injective_isOpenMap hC.contMDiff.continuous hCi hCo
  have hθ₁ : L₁ c θ₀ = C (P.z i, 0) := by
    have h1 : L₁.toCircle c (Circle.exp θ₀) = e (P.z i) := by
      rw [hL, hθ₀]
      exact hm.fix _ ⟨hC0 (P.z i) ▸ (hcl _ 0).2 le_rfl,
        hC0 (P.z i) ▸ ((hCU _ 0).not.2 (lt_irrefl 0))⟩
    rwa [Knot.Link.toCircle_exp, ← hC0] at h1
  obtain ⟨V, hV, η₁, hη₁, heq⟩ := hst
  have hopen : u '' (interior V ×ˢ Ioo (-η₁) η₁) ∈ 𝓝 (L₁ c θ₀) := by
    refine (hul.isOpenMap _ (isOpen_interior.prod isOpen_Ioo)).mem_nhds ?_
    exact ⟨(0, 0), ⟨mem_interior_iff_mem_nhds.2 hV, by simp [hη₁]⟩, by simp [hu, hD0, hθ₁]⟩
  obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.mem_nhds_iff.1
    ((L₁.contMDiff c).continuous.continuousAt.preimage_mem_nhds hopen)
  set δ := min (δ₁ / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hδ₁) one_pos
  have hline : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), ∃ t, L₁ c θ = C (P.z i, t) := fun θ hθ => by
    obtain ⟨⟨v, t⟩, hvt, hvθ⟩ := hsub (show θ ∈ ball θ₀ δ₁ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hθ.1, hθ.2, min_le_left (δ₁ / 2) 1])
    obtain ⟨⟨v', t'⟩, ⟨hv', -⟩, hvt'⟩ := heq.le
      ⟨⟨θ, hvθ.symm⟩, (v, t), ⟨interior_subset hvt.1, hvt.2⟩, rfl⟩
    rw [mem_singleton_iff] at hv'
    subst hv'
    refine ⟨t', ?_⟩
    rw [← hvθ, ← hvt', hu]
    simp [hD0]
  set τ : ℝ → ℝ := fun θ => (invFun C (L₁ c θ)).2 with hτdef
  have hτ : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), L₁ c θ = C (P.z i, τ θ) := fun θ hθ => by
    obtain ⟨t, ht⟩ := hline θ hθ
    simp [hτdef, ht, leftInverse_invFun hCi _]
  have hτc : ContinuousOn τ (Icc (θ₀ - δ) (θ₀ + δ)) := by
    refine continuous_snd.comp_continuousOn ?_
    rw [ContinuousOn]
    intro θ hθ
    have h1 : ContinuousAt (invFun C) (L₁ c θ) := by
      rw [hτ θ hθ]
      refine (hC _).localInverse_contMDiffAt.continuousAt.congr ?_
      filter_upwards [(hC (P.z i, τ θ)).localInverse_eventuallyEq_right] with y hy
      exact ((congrArg (invFun C) hy).symm.trans (leftInverse_invFun hCi _)).symm
    exact (h1.comp (L₁.contMDiff c).continuous.continuousAt).continuousWithinAt
  have hτi : InjOn τ (Icc (θ₀ - δ) (θ₀ + δ)) := fun θ hθ θ' hθ' he => by
    obtain ⟨-, n, hn⟩ := L₁.injective ((hτ θ hθ).trans (he ▸ (hτ θ' hθ').symm))
    have h2 : |θ - θ'| ≤ 2 := abs_le.2
      ⟨by linarith [hθ.1, hθ'.2, min_le_right (δ₁ / 2) 1],
        by linarith [hθ.2, hθ'.1, min_le_right (δ₁ / 2) 1]⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · linarith [show θ - θ' = 0 by rw [hn]; simp]
    · have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      rw [hn, abs_mul, abs_of_pos Real.two_pi_pos] at h2
      nlinarith [Real.pi_gt_three]
  have hτ0 : τ θ₀ = 0 := by simp [hτdef, hθ₁, leftInverse_invFun hCi _]
  obtain ⟨θ₁, hθ₁mem, hθ₁neg⟩ : ∃ θ₁ ∈ Ioc θ₀ (θ₀ + δ), τ θ₁ < 0 := by
    obtain ⟨θ', hθ', hev'⟩ := hpl.crossesIn i
    rw [Knot.Link.toCircle_exp, ← hC0] at hθ'
    obtain ⟨-, n, hn⟩ := L₁.injective (hθ'.trans hθ₁.symm)
    obtain ⟨v, hv, hvδ⟩ := (hev'.and (Ioo_mem_nhdsGT hδ)).exists
    refine ⟨θ₀ + v, ⟨by linarith [hvδ.1], by linarith [hvδ.2]⟩, (hCU (P.z i) _).1 ?_⟩
    rw [← hτ _ ⟨by linarith [hvδ.1], by linarith [hvδ.2]⟩,
      show θ₀ + v = θ' + v - n * (2 * Real.pi) by linarith, (L₁.periodic c).sub_int_mul_eq n]
    simpa only [Knot.Link.toCircle_exp] using hv.1
  have hanti : StrictAntiOn τ (Icc (θ₀ - δ) (θ₀ + δ)) := by
    rcases hτc.strictMonoOn_of_injOn_Icc' (by linarith) hτi with hmono | hanti
    · have := hmono ⟨by linarith, by linarith⟩ ⟨by linarith [hθ₁mem.1], hθ₁mem.2⟩ hθ₁mem.1
      linarith
    · exact hanti
  have ha : 0 < τ (θ₀ - δ) := hτ0 ▸ hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
    (by linarith)
  have hb : τ (θ₀ + δ) < 0 := hτ0 ▸ hanti ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
    (by linarith)
  set η := min (τ (θ₀ - δ)) (-τ (θ₀ + δ)) / 2 with hηdef
  have hη : 0 < η := half_pos (lt_min ha (neg_pos.2 hb))
  have hηa : η < τ (θ₀ - δ) := by
    linarith [hηdef, min_le_left (τ (θ₀ - δ)) (-τ (θ₀ + δ))]
  have hηb : τ (θ₀ + δ) < -η := by
    linarith [hηdef, min_le_right (τ (θ₀ - δ)) (-τ (θ₀ + δ))]
  have hivt : ∀ t ∈ Icc (-η) η, ∃ θ ∈ Ioo (θ₀ - δ) (θ₀ + δ), τ θ = t := fun t ht => by
    obtain ⟨θ, hθ, hθt⟩ := intermediate_value_Icc' (by linarith) hτc
      (show t ∈ Icc (τ (θ₀ + δ)) (τ (θ₀ - δ)) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    refine ⟨θ, ⟨lt_of_le_of_ne hθ.1 fun he => ?_, lt_of_le_of_ne hθ.2 fun he => ?_⟩, hθt⟩
    · rw [← he] at hθt; linarith [ht.2]
    · rw [he] at hθt; linarith [ht.1]
  set K : Set M.carrier := (⋃ j ∈ ({c}ᶜ : Set (Fin r)), range (L₁.toCircle j)) ∪
    L₁ c '' Icc (θ₀ + δ) (θ₀ - δ + 2 * Real.pi)
  have hK : IsClosed K := (((toFinite _).isClosed_biUnion fun j _ =>
    (isCompact_range (L₁.contMDiff_toCircle j).continuous).isClosed)).union
      (isCompact_Icc.image (L₁.contMDiff c).continuous).isClosed
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hnotK : ∀ θ ∈ Ioo (θ₀ - δ) (θ₀ + δ), L₁ c θ ∉ K := by
    rintro θ hθ (hm' | ⟨θ', hθ', he⟩)
    · obtain ⟨j, hj, v, hv⟩ := mem_iUnion₂.1 hm'
      obtain ⟨w, rfl⟩ := Circle.exp_surjective v
      rw [L₁.toCircle_exp] at hv
      exact hj (L₁.injective hv).1
    · obtain ⟨-, n, hn⟩ := L₁.injective he
      have h1 : 0 < (n : ℝ) := by
        by_contra! hle
        nlinarith [Real.two_pi_pos, hθ.2, hθ'.1]
      have h2 : (n : ℝ) < 1 := by
        by_contra! hge
        nlinarith [Real.two_pi_pos, hθ.1, hθ'.2]
      have h1' : (0 : ℤ) < n := by exact_mod_cast h1
      have h2' : n < (1 : ℤ) := by exact_mod_cast h2
      omega
  obtain ⟨W, V', hW, -, hzW, hηV', hWsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := P.z i)) (isCompact_Icc (a := -η) (b := η))
    (hK.isOpen_compl.preimage hC.contMDiff.continuous) (by
      rintro ⟨x, t⟩ ⟨rfl, ht⟩
      obtain ⟨θ, hθ, rfl⟩ := hivt t ht
      show C (P.z i, τ θ) ∉ K
      rw [← hτ θ (Ioo_subset_Icc_self hθ)]
      exact hnotK θ hθ)
  refine ⟨C, L₁, θ₀, θ₀ - δ, θ₀ + δ, η, τ, W, hC, hCi, hC0, hCU, hcl, ⟨φ, hφ, hφ0, hφ1 ▸ rfl⟩, hpl,
    ⟨by linarith, by linarith⟩, by linarith [Real.pi_gt_three], hτ0, hη, hηa, hηb, hτc, hanti, hτ,
    hW, hzW rfl, fun x hx t ht => ⟨fun hm' => ?_, ?_⟩⟩
  · have hnK : C (x, t) ∉ K := hWsub ⟨hx, hηV' ht⟩
    obtain ⟨j, w, hw⟩ := mem_iUnion.1 hm'
    by_cases hj : j = c
    · subst hj
      set n := ⌊(w - (θ₀ - δ)) / (2 * Real.pi)⌋ with hn
      have e1 := Int.floor_le ((w - (θ₀ - δ)) / (2 * Real.pi))
      have e2 := Int.lt_floor_add_one ((w - (θ₀ - δ)) / (2 * Real.pi))
      rw [le_div_iff₀ Real.two_pi_pos, ← hn] at e1
      rw [div_lt_iff₀ Real.two_pi_pos, ← hn] at e2
      have hper : L₁ c (w - n * (2 * Real.pi)) = C (x, t) :=
        ((L₁.periodic c).sub_int_mul_eq n).trans hw
      have hlt : w - n * (2 * Real.pi) < θ₀ + δ := by
        by_contra! hge
        exact hnK (.inr ⟨_, ⟨hge, by nlinarith⟩, hper⟩)
      rw [hτ _ ⟨by linarith, hlt.le⟩] at hper
      exact (Prod.ext_iff.1 (hCi hper)).1.symm
    · exact absurd (.inl (mem_iUnion₂.2 ⟨j, hj, Circle.exp w,
        (L₁.toCircle_exp j w).trans hw⟩)) hnK
  · rintro rfl
    obtain ⟨θ, hθ, rfl⟩ := hivt t ht
    exact mem_iUnion.2 ⟨c, θ, hτ θ (Ioo_subset_Icc_self hθ)⟩

end FloerAnalysis.Link.LinkPointed

end
