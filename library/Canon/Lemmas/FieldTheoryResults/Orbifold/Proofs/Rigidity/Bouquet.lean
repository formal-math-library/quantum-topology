/-
Motions of a box with framed arcs attached to it, carried by diffeomorphisms of space.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Motion
import Canon.RibbonGraph.Diagram

/-!
# Motions of a box with legs

A compact piece `B` of space, carried by a moving chart `b`, and finitely many framed arcs, each
fixed in the chart near its start, move through space without meeting except where the arcs start.
Then a diffeomorphism of space with compact support and positive Jacobian carries the first
position to the last, the piece with all vectors at its points and the arcs with their velocities
and framings.  This moves a coupon with the legs at it; the arcs do not move in the chart where
they leave the coupon, so orders of contact are kept.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_bouquet_motion`.
-/

open Set Filter Function
open scoped Topology ContDiff Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

/-- Two independent vectors of space are two columns of an invertible map. -/
theorem exists_bijective_frame {v f : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![v, f]) :
    ∃ n : ℝ × ℝ × ℝ, Bijective fun x : ℝ × ℝ × ℝ => x.1 • v + x.2.1 • f + x.2.2 • n := by
  set S := Submodule.span ℝ (Set.range ![v, f])
  have hS : Module.finrank ℝ S = 2 := by simpa using finrank_span_eq_card h
  obtain ⟨n, hn⟩ : ∃ n, n ∉ S := by
    by_contra! hall
    rw [Submodule.eq_top_iff'.2 hall, finrank_top, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_self] at hS
    norm_num at hS
  refine ⟨n, ?_⟩
  let L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ :=
    { toFun := fun x => x.1 • v + x.2.1 • f + x.2.2 • n
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun c x => by simp [smul_add, smul_smul] }
  have hker : ∀ x, L x = 0 → x = 0 := by
    rintro ⟨a, b, c⟩ hx
    change a • v + b • f + c • n = 0 at hx
    have hv : v ∈ S := Submodule.subset_span ⟨0, rfl⟩
    have hf : f ∈ S := Submodule.subset_span ⟨1, rfl⟩
    have hc : c = 0 := by
      by_contra hc
      refine hn ?_
      have hm : c • n ∈ S := by
        rw [eq_neg_of_add_eq_zero_right hx]
        exact S.neg_mem (S.add_mem (S.smul_mem _ hv) (S.smul_mem _ hf))
      simpa [smul_smul, inv_mul_cancel₀ hc] using S.smul_mem c⁻¹ hm
    subst hc
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 h a b (by simpa using hx)
    simp [ha, hb]
  have hinj : Injective L := (injective_iff_map_eq_zero L).2 hker
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- **A box with legs moves by a diffeomorphism.**  During the unit interval the chart `b` moves
the compact piece `B`, and the arcs `γ i` with framings `φ i` are the curves `σ i` of the chart,
framed by `ξ i`, near their starts.  Nothing meets except an arc and the piece at the start of the
arc, and what leaves the compact set `K₀` rests.  Then a diffeomorphism, the identity outside `K`
and with positive Jacobian, carries the first position to the last. -/
theorem exists_bouquet_motion {ι : Type*} [Finite ι] {K K₀ : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K)
    (hK₀ : IsCompact K₀) (hsub : K₀ ⊆ interior K)
    {b : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ} (hb : ContDiff ℝ ∞ b) {B : Set (ℝ × ℝ × ℝ)}
    (hB : IsCompact B)
    (hbbij : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ B, Bijective (fderiv ℝ (fun w => b (s, w)) w))
    (hbinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun w => b (s, w)) B)
    (hbin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ B, b (s, w) ∈ K₀)
    {γ φ : ι → ℝ × ℝ → ℝ × ℝ × ℝ} (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hind : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ u ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![deriv (fun v => γ i (s, v)) u, φ i (s, u)])
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i', ∀ u' ∈ Icc (0 : ℝ) 1,
      γ i (s, u) = γ i' (s, u') → i = i' ∧ u = u')
    {σ ξ : ι → ℝ → ℝ × ℝ × ℝ} (hσ : ∀ i, ContDiff ℝ ∞ (σ i)) {η : ℝ} (hη : 0 < η)
    (hgerm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ u ∈ Icc 0 η, γ i (s, u) = b (s, σ i u) ∧
      deriv (fun v => γ i (s, v)) u = fderiv ℝ (fun w => b (s, w)) (σ i u) (deriv (σ i) u) ∧
      φ i (s, u) = fderiv ℝ (fun w => b (s, w)) (σ i u) (ξ i u))
    (hmeet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ B,
      γ i (s, u) = b (s, w) → u = 0 ∧ w = σ i 0)
    (hrest : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc (0 : ℝ) 1, γ i (s, u) ∈ K₀) ∨
      ∀ s ∈ Icc (0 : ℝ) 1, γ i (s, u) = γ i (0, u) ∧
        deriv (fun v => γ i (s, v)) u = deriv (fun v => γ i (0, v)) u ∧
        φ i (s, u) = φ i (0, u)) :
    ∃ F : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      (∀ x ∉ K, F x = x) ∧ (∀ x, 0 < (fderiv ℝ F x).det) ∧
      (∀ w ∈ B, F (b (0, w)) = b (1, w) ∧ ∀ a,
        fderiv ℝ F (b (0, w)) (fderiv ℝ (fun w => b (0, w)) w a) =
          fderiv ℝ (fun w => b (1, w)) w a) ∧
      ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, F (γ i (0, u)) = γ i (1, u) ∧
        fderiv ℝ F (γ i (0, u)) (deriv (fun v => γ i (0, v)) u) =
          deriv (fun v => γ i (1, v)) u ∧
        fderiv ℝ F (γ i (0, u)) (φ i (0, u)) = φ i (1, u) := by
  classical
  let pos : ℝ → (B × (ℝ × ℝ × ℝ)) ⊕ (ι × Icc (0 : ℝ) 1 × Bool) → ℝ × ℝ × ℝ := fun s =>
    Sum.elim (fun p => b (s, p.1)) (fun p => γ p.1 (s, p.2.1))
  let vec : ℝ → (B × (ℝ × ℝ × ℝ)) ⊕ (ι × Icc (0 : ℝ) 1 × Bool) → ℝ × ℝ × ℝ := fun s =>
    Sum.elim (fun p => fderiv ℝ (fun w => b (s, w)) p.1 p.2)
      (fun p => if p.2.2 then φ p.1 (s, p.2.1) else deriv (fun v => γ p.1 (s, v)) p.2.1)
  have hbs : ∀ s, Continuous fun w => b (s, w) := fun s =>
    hb.continuous.comp (continuous_const.prodMk continuous_id)
  have hγs : ∀ i s, Continuous fun u => γ i (s, u) := fun i s =>
    (hγ i).continuous.comp (continuous_const.prodMk continuous_id)
  suffices h : _ ∧ _ by
    obtain ⟨F, hF₁, hF₂, hF₃⟩ := exists_motion pos vec hK hK₀ hsub h.1 h.2
    exact ⟨F, hF₁, hF₂, fun w hw => ⟨(hF₃ (.inl (⟨w, hw⟩, 0))).1,
      fun a => (hF₃ (.inl (⟨w, hw⟩, a))).2⟩, fun i u hu =>
      ⟨(hF₃ (.inr (i, ⟨u, hu⟩, false))).1, (hF₃ (.inr (i, ⟨u, hu⟩, false))).2,
        (hF₃ (.inr (i, ⟨u, hu⟩, true))).2⟩⟩
  refine ⟨fun p => ?_, fun s₀ hs₀ x _ => ?_⟩
  · rcases p with ⟨⟨w, hw⟩, a⟩ | ⟨i, ⟨u, hu⟩, c⟩
    · exact Or.inl fun s hs => hbin s hs w hw
    · refine (hrest i u hu).imp id fun h s hs => ⟨(h s hs).1, ?_⟩
      cases c
      · exact (h s hs).2.1
      · exact (h s hs).2.2
  -- the displacement near `x` at the time `s₀`
  set bB : Set (ℝ × ℝ × ℝ) := (fun w => b (s₀, w)) '' B with hbB
  have hbBc : IsCompact bB := hB.image (hbs s₀)
  have hlegc : ∀ i (A : Set ℝ), IsCompact A → IsCompact ((fun u => γ i (s₀, u)) '' A) :=
    fun i A hA => hA.image (hγs i s₀)
  by_cases hxB : x ∈ bB
  · -- on the piece: the moving chart
    obtain ⟨w₀, hw₀, rfl⟩ := hxB
    obtain ⟨U, hU, V, hVo, hwV, -, G, hG, hG0, -, -, hGj⟩ :=
      exists_displacement_of_chart isOpen_univ (hb.contDiffOn) (mem_univ w₀) (hbbij s₀ hs₀ w₀ hw₀)
    set η' := min η 1
    have hη' : 0 < η' := lt_min hη one_pos
    set bad : Set (ℝ × ℝ × ℝ) := (fun w => b (s₀, w)) '' (B \ V) ∪
      ⋃ i, ((fun u => γ i (s₀, u)) '' Icc η' 1 ∪
        (fun u => γ i (s₀, u)) '' (Icc 0 η' ∩ σ i ⁻¹' Vᶜ)) with hbad
    have hbadc : IsClosed bad := ((hB.diff hVo).image (hbs s₀)).isClosed.union
      (isClosed_iUnion_of_finite fun i => (hlegc i _ isCompact_Icc).isClosed.union
        (hlegc i _ (isCompact_Icc.inter_right
          (hVo.isClosed_compl.preimage (hσ i).continuous))).isClosed)
    have hnot : b (s₀, w₀) ∉ bad := by
      rintro (⟨w, ⟨hw, hwV'⟩, he⟩ | hm)
      · exact hwV' (hbinj s₀ hs₀ hw hw₀ he ▸ hwV)
      · obtain ⟨i, hm | hm⟩ := mem_iUnion.1 hm
        · obtain ⟨u, hu, he⟩ := hm
          have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hη'.le.trans hu.1, hu.2⟩
          exact (hη'.trans_le hu.1).ne' (hmeet s₀ hs₀ i u hu1 w₀ hw₀ he).1
        · obtain ⟨u, ⟨hu, huV⟩, he⟩ := hm
          have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
          obtain ⟨rfl, rfl⟩ := hmeet s₀ hs₀ i u hu1 w₀ hw₀ he
          exact huV hwV
    refine ⟨U ∩ badᶜ, inter_mem hU (hbadc.isOpen_compl.mem_nhds hnot), G,
      hG.mono (prod_mono_right inter_subset_left), fun y hy => hG0 y hy.1, fun s hs p hp => ?_⟩
    obtain ⟨-, hpb⟩ := hp
    rcases p with ⟨⟨w, hw⟩, a⟩ | ⟨i, ⟨u, hu⟩, c⟩
    · have hwV' : w ∈ V := by_contra fun h => hpb (Or.inl ⟨w, ⟨hw, h⟩, rfl⟩)
      exact ⟨(hGj s w hwV').1, (hGj s w hwV').2 a⟩
    · have huη : u < η' := by
        by_contra! h
        exact hpb (Or.inr (mem_iUnion.2 ⟨i, Or.inl ⟨u, ⟨h, hu.2⟩, rfl⟩⟩))
      have hwV' : σ i u ∈ V := by_contra fun h =>
        hpb (Or.inr (mem_iUnion.2 ⟨i, Or.inr ⟨u, ⟨⟨hu.1, huη.le⟩, h⟩, rfl⟩⟩))
      have huI : u ∈ Icc 0 η := ⟨hu.1, huη.le.trans (min_le_left _ _)⟩
      obtain ⟨e1, e2, e3⟩ := hgerm s hs i u huI
      obtain ⟨e1', e2', e3'⟩ := hgerm s₀ hs₀ i u huI
      simp only [pos, vec, Sum.elim_inr, e1, e1']
      refine ⟨(hGj s _ hwV').1, ?_⟩
      cases c
      · simp only [Bool.false_eq_true, if_false, e2, e2']
        exact (hGj s _ hwV').2 _
      · simp only [if_true, e3, e3']
        exact (hGj s _ hwV').2 _
  by_cases hxL : ∃ i, x ∈ (fun u => γ i (s₀, u)) '' Icc 0 1
  · -- on an arc: the chart of the framed arc
    obtain ⟨i, u₀, hu₀, rfl⟩ := hxL
    obtain ⟨n, hn⟩ := exists_bijective_frame (hind s₀ hs₀ i u₀ hu₀)
    let H : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun z =>
      γ i (z.1, z.2.1) + z.2.2.1 • φ i (z.1, z.2.1) + z.2.2.2 • n
    have hH : ContDiff ℝ ∞ H :=
      (((hγ i).comp (contDiff_fst.prodMk contDiff_snd.fst)).add (contDiff_snd.snd.fst.smul
        ((hφ i).comp (contDiff_fst.prodMk contDiff_snd.fst)))).add
          (contDiff_snd.snd.snd.smul contDiff_const)
    have hHd : ∀ s u, ∀ a, fderiv ℝ (fun w => H (s, w)) (u, 0, 0) a =
        a.1 • deriv (fun v => γ i (s, v)) u + a.2.1 • φ i (s, u) + a.2.2 • n := by
      intro s u a
      have hg : HasDerivAt (fun v => γ i (s, v)) (deriv (fun v => γ i (s, v)) u)
          ((u, (0 : ℝ), (0 : ℝ)) : ℝ × ℝ × ℝ).1 :=
        (((hγ i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) u).hasDerivAt
      have hf : DifferentiableAt ℝ (fun v => φ i (s, v)) u :=
        ((hφ i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) u
      have h1 := hg.hasFDerivAt.comp (u, (0 : ℝ), (0 : ℝ))
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (u, (0 : ℝ), (0 : ℝ))))
      have hy : HasFDerivAt (fun w : ℝ × ℝ × ℝ => w.2.1)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
          (u, 0, 0) := hasFDerivAt_fst.comp _ hasFDerivAt_snd
      have hz : HasFDerivAt (fun w : ℝ × ℝ × ℝ => w.2.2)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
          (u, 0, 0) := hasFDerivAt_snd.comp _ hasFDerivAt_snd
      have hf' : DifferentiableAt ℝ (fun v => φ i (s, v))
          ((u, (0 : ℝ), (0 : ℝ)) : ℝ × ℝ × ℝ).1 := hf
      have h2 := hy.smul (hf'.hasDerivAt.hasFDerivAt.comp (u, (0 : ℝ), (0 : ℝ))
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (u, (0 : ℝ), (0 : ℝ)))))
      have h3 := hz.smul_const n
      have e := ((h1.add h2).add h3).fderiv
      change fderiv ℝ (fun w => H (s, w)) (u, 0, 0) = _ at e
      rw [e]
      simp
    have hbij : Bijective (fderiv ℝ (fun w => H (s₀, w)) (u₀, 0, 0)) := by
      rw [show ⇑(fderiv ℝ (fun w => H (s₀, w)) (u₀, 0, 0)) = _ from funext (hHd s₀ u₀)]
      exact hn
    obtain ⟨U, hU, V, hVo, hwV, -, G, hG, hG0, -, -, hGj⟩ :=
      exists_displacement_of_chart isOpen_univ hH.contDiffOn (mem_univ (u₀, 0, 0)) hbij
    have hline : Continuous fun u : ℝ => ((u, 0, 0) : ℝ × ℝ × ℝ) :=
      continuous_id.prodMk (continuous_const.prodMk continuous_const)
    set bad : Set (ℝ × ℝ × ℝ) := bB ∪
      ⋃ j, (fun u => γ j (s₀, u)) ''
        (Icc 0 1 ∩ {u | j = i → ((u, 0, 0) : ℝ × ℝ × ℝ) ∉ V}) with hbad
    have hbadc : IsClosed bad := hbBc.isClosed.union (isClosed_iUnion_of_finite fun j => by
      refine (hlegc j _ (isCompact_Icc.inter_right ?_)).isClosed
      by_cases hj : j = i
      · simp only [hj, forall_const]
        exact hVo.isClosed_compl.preimage hline
      · simp [hj])
    have hx0 : γ i (s₀, u₀) ∉ bad := by
      rintro (h | h)
      · exact hxB h
      · obtain ⟨j, u, ⟨hu, huV⟩, he⟩ := mem_iUnion.1 h
        obtain ⟨rfl, rfl⟩ := hinj s₀ hs₀ j u hu i u₀ hu₀ he
        exact huV rfl hwV
    have hpos0 : ∀ s u, H (s, u, 0, 0) = γ i (s, u) := fun s u => by simp [H]
    have hx' : γ i (s₀, u₀) = H (s₀, u₀, 0, 0) := (hpos0 _ _).symm
    refine ⟨U ∩ badᶜ, inter_mem (by show U ∈ 𝓝 (γ i (s₀, u₀)); rw [hx']; exact hU) (hbadc.isOpen_compl.mem_nhds hx0), G,
      hG.mono (prod_mono_right inter_subset_left), fun y hy => hG0 y hy.1, fun s hs p hp => ?_⟩
    obtain ⟨-, hpb⟩ := hp
    rcases p with ⟨⟨w, hw⟩, a⟩ | ⟨j, ⟨u, hu⟩, c⟩
    · exact absurd (Or.inl ⟨w, hw, rfl⟩) hpb
    · obtain ⟨rfl, huV⟩ : j = i ∧ ((u, 0, 0) : ℝ × ℝ × ℝ) ∈ V := by
        by_contra h
        exact hpb (Or.inr (mem_iUnion.2 ⟨j, u, ⟨hu, fun hj hV => h ⟨hj, hV⟩⟩, rfl⟩))
      simp only [pos, vec, Sum.elim_inr]
      refine ⟨by simpa [hpos0] using (hGj s _ huV).1, ?_⟩
      cases c
      · simpa [hpos0, hHd] using (hGj s _ huV).2 (1, 0, 0)
      · simpa [hpos0, hHd] using (hGj s _ huV).2 (0, 1, 0)
  -- off everything: rest
  set bad : Set (ℝ × ℝ × ℝ) := bB ∪ ⋃ i, (fun u => γ i (s₀, u)) '' Icc 0 1
  have hbadc : IsClosed bad := hbBc.isClosed.union
    (isClosed_iUnion_of_finite fun i => (hlegc i _ isCompact_Icc).isClosed)
  refine ⟨badᶜ, hbadc.isOpen_compl.mem_nhds ?_, fun _ => 0, contDiffOn_const, fun _ _ => rfl,
    fun s hs p hp => ?_⟩
  · rintro (h | h)
    · exact hxB h
    · exact hxL (mem_iUnion.1 h)
  · rcases p with ⟨⟨w, hw⟩, a⟩ | ⟨i, ⟨u, hu⟩, c⟩
    · exact absurd (Or.inl ⟨w, hw, rfl⟩ : pos s₀ _ ∈ bad) hp
    · exact absurd (Or.inr (mem_iUnion.2 ⟨i, u, hu, rfl⟩) : pos s₀ _ ∈ bad) hp

end FieldTheoryResults.Orbifold.Rigidity

end
