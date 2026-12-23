/-
The moves for two fingers with one capping.
-/
import Canon.DGGPR.Proofs.LawsHold.SupportClosed
import Canon.DGGPR.StateSpace.Proofs.Linking.Lift

/-!
# Moves for two fingers with one capping

When an identification of bordisms carries one figure with a finger to another, with the finger
at the same plane, one ball move and one squeeze serve both figures: each gets a finger at a
second site, and the identification conjugated by the squeezes respects the collar there.

## Main results

* `FieldTheoryResults.DGGPR.exists_commonMoves`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set Filter
open Function Manifold DGGPR DGGPR.Finger

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} {R S : DecoratedSurface C} {W : BordismB R.surface S.surface}

/-- Interior points are not at height `0` of the collars. -/
theorem notMem_interior_of_mem_boundary {x : W.carrier}
    (hx : x ∈ W.inCollar '' {p | (p.1).1 0 = 0} ∪ W.outCollar '' {p | (p.1).1 0 = 0}) :
    x ∉ (𝓡∂ (2 + 1)).interior W.carrier := fun hi =>
  (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hi
    (show x ∈ (𝓡∂ (2 + 1)).boundary W.carrier from W.boundary_eq.symm ▸ hx)

/-- A compact set of interior points misses a small collar. -/
theorem exists_disjoint_collarBelow {K : Set W.carrier} (hK : IsCompact K)
    (hKi : K ⊆ (𝓡∂ (2 + 1)).interior W.carrier) :
    ∃ δ > (0 : ℝ), Disjoint K (collarBelow W δ) := by
  have hc : Continuous fun q : ℝ × S.surface.carrier => W.outCollar (halfLineMk q.1, q.2) :=
    W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd)
  have h : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ y ∈ (univ : Set S.surface.carrier),
      W.outCollar (halfLineMk u, y) ∉ K :=
    isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
      hc.continuousAt.eventually_mem (hK.isClosed.isOpen_compl.mem_nhds fun hy =>
        notMem_interior_of_mem_boundary
          (Or.inr ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩) (hKi hy))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 h
  refine ⟨δ, hδ, disjoint_left.2 fun x hx ⟨q, (hq : halfLineCoord q.1 < δ), e⟩ => ?_⟩
  have := hball (show halfLineCoord q.1 ∈ Metric.ball (0 : ℝ) δ by
    rwa [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg (halfLineCoord_nonneg _)]) q.2
      (mem_univ _)
  rw [halfLineMk_coord] at this
  exact this (e.symm ▸ hx)

variable [Category.{v} C]

/-- Near the end a figure with a finger does not come to the window of a disjoint plane. -/
theorem outWindow_ne_fst (σ τ : Site S) (hd : ∀ a a', σ.plane a ≠ τ.plane a') {L : ℝ}
    {Φ : BordismFigure C W.carrier} (hΦ : MatchesBelow W Φ L (cleanRibbons σ W L)) {p : E3}
    (h0 : 0 ≤ p 2) (hp : p 2 < L) {z} (hz : z ∈ Φ.1) : z.1 ≠ τ.outWindow W p := fun e => by
  rcases hΦ.1.subset ⟨hz, e ▸ (τ.outWindow_mem_iff h0).2 hp⟩ with h | h
  · obtain ⟨m, hm, t, -, ht⟩ := fst_of_mem_straightRibbons h
    exact τ.plane_ne hm _ (congrArg Prod.snd (W.injective_outCollar (e.symm.trans ht)))
  · obtain ⟨b, -, hb, -⟩ := fst_of_mem_archBand h
    exact hd _ _ (congrArg Prod.snd (W.injective_outCollar (e.symm.trans hb))).symm

omit [Category.{v} C] in
/-- The window at positive heights is open. -/
theorem isOpen_image_outWindow (τ : Site S) (W : BordismB R.surface S.surface) :
    IsOpen (τ.outWindow W '' {p | 0 < p 2}) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, (hp : 0 < p 2), rfl⟩
  rw [← (τ.isLocalDiffeomorphAt_outWindow W hp).1.map_nhds_eq']
  exact image_mem_map ((isOpen_Ioi.preimage
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mem_nhds hp)

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The points over the window of a moved graph below its arch lie on countably many curves. -/
theorem exists_curves (τ : Site S) (X : CobordismGraph (S := R) (S' := S) W)
    (hne : X.nhd.Nonempty) (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier)
    {K : Set W.carrier} (hKi : K ⊆ (𝓡∂ (2 + 1)).interior W.carrier) (hψ : ∀ x ∉ K, ψ x = x)
    (hKX : ∀ w ∈ X.figure.2, Disjoint (range w.1) K)
    (hX : ∀ w ∈ X.figure.2, Disjoint (range w.1) (collarBelow W longTop)) :
    ∃ (D : Fin X.diagram.graph.ribbons → Set ℝ) (c : Fin X.diagram.graph.ribbons → ℝ → E3),
      (∀ r, IsOpen (D r)) ∧ (∀ r, ContDiffOn ℝ 1 (c r) (D r)) ∧
      ∀ p ∈ τ.outWindow W ⁻¹' (ψ '' X.support), 0 < p 2 → p 2 < 2 / 3 →
        ∃ r, ∃ s ∈ D r, c r s = p := by
  set O := τ.outWindow W '' {p | 0 < p 2}
  have hinj : InjOn (τ.outWindow W) {p | 0 < p 2} :=
    (τ.injOn_outWindow W).mono fun p (hp : 0 < p 2) => hp.le
  refine ⟨fun r => X.diagram.strand r ⁻¹' (X.nhd ∩ (ψ ∘ X.chart hne) ⁻¹' O),
    fun r s => invFunOn (τ.outWindow W) {p | 0 < p 2} (ψ (X.chart hne (X.diagram.strand r s))),
    fun r => ((ψ.continuous.comp_continuousOn (X.contMDiffOn_chart hne).continuousOn
      ).isOpen_inter_preimage X.isOpen_nhd (isOpen_image_outWindow τ W)).preimage
      (X.diagram.strand_contDiff r).continuous, fun r s hs => ?_, ?_⟩
  · obtain ⟨hsN, p, (hp : 0 < p 2), e⟩ := hs
    have hinv := contMDiffAt_invFunOn (isOpen_Ioi.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous) hinj hp
      (τ.isLocalDiffeomorphAt_outWindow W hp).1
    rw [e] at hinv
    exact ((contMDiffAt_iff_contDiffAt.1 (hinv.comp s ((ψ.contMDiff.contMDiffAt).comp s
      (((X.contMDiffOn_chart hne).contMDiffAt (X.isOpen_nhd.mem_nhds hsN)).comp s
        (X.diagram.strand_contDiff r).contMDiff.contMDiffAt)))).of_le
      (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt
  rintro p ⟨x, hx, e⟩ hp0 hp
  have hml := moveTop_lt_longTop
  have hlong : p 2 < longTop := by linarith [five_le_shortTop, shortTop_lt_moveTop]
  unfold CobordismGraph.support at hx
  rw [X.iUnion_chart_image_support_eq] at hx
  rcases hx with ((⟨z, hz, rfl⟩ | hc) | ⟨y, -, rfl⟩) | ⟨y, -, rfl⟩
  · obtain ⟨hne', _, ⟨r, s, hs, α, -, β, -, γ, rfl⟩, hcube, hzw⟩ := (X.mem_figure_fst_iff z).1 hz
    have hzs : X.chart hne (X.diagram.strand r s) = z.1 := congrArg Sigma.fst hzw
    have hsN : X.diagram.strand r s ∈ X.nhd :=
      X.support_subset_nhd ⟨X.diagram.strand_mem_support r hs, hcube⟩
    refine ⟨r, s, ⟨hsN, p, hp0, ?_⟩, ?_⟩
    · show τ.outWindow W p = ψ (X.chart hne (X.diagram.strand r s))
      rw [hzs, e]
    · show invFunOn _ _ (ψ (X.chart hne (X.diagram.strand r s))) = p
      rw [hzs, e]
      exact hinj.leftInvOn_invFunOn hp0
  · obtain ⟨w, hw, hw'⟩ := mem_iUnion₂.1 hc
    rw [hψ _ (disjoint_left.1 (hKX w hw) hw')] at e
    exact absurd ((τ.outWindow_mem_iff hp0.le).2 hlong)
      (e ▸ disjoint_left.1 (hX w hw) hw')
  · replace e : ψ (W.inCollar (halfLineMk 0, y)) = τ.outWindow W p := e
    rw [hψ _ fun h => notMem_interior_of_mem_boundary
      (Or.inl ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩) (hKi h)] at e
    exact absurd e (W.inCollar_ne_outCollar _ _)
  · replace e : ψ (W.outCollar (halfLineMk 0, y)) = τ.outWindow W p := e
    rw [hψ _ fun h => notMem_interior_of_mem_boundary
      (Or.inr ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩) (hKi h)] at e
    have h := congrArg halfLineCoord (Prod.ext_iff.1 (W.injective_outCollar e)).1
    rw [halfLineCoord_mk_of_nonneg le_rfl, halfLineCoord_mk_of_nonneg hp0.le] at h
    linarith

/-- **Common moves.**  For an identification `h` of two figures with a finger at one plane, which
respects a small collar and the window of a second site near the axis. -/
theorem exists_commonMoves (σ σ' τ : Site S) (hσ : ∀ a, σ'.plane a = σ.plane a)
    (hd : ∀ a a', σ.plane a ≠ τ.plane a') (hcol : τ.spot.colour = σ.spot.colour)
    (hc : τ.spot.pt ∈ connectedComponent σ.spot.pt) {W' : BordismB R.surface S.surface}
    (X : CobordismGraph (S := R) (S' := S) W)
    (hX : MatchesBelow W X.figure longTop (cleanRibbons σ W longTop))
    {Φ : BordismFigure C W'.carrier} (hΦ : MatchesBelow W' Φ longTop (cleanRibbons σ' W' longTop))
    (h : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier) (he : CGP.IsBordismEquiv W W' h)
    (hh : X.figure.map h = Φ) {ε : ℝ} (hε : 0 < ε)
    (hlow : ∀ q, halfLineCoord q.1 < ε → h (W.outCollar q) = W'.outCollar q)
    (hwin : ∀ p : E3, ‖planePart p‖ ≤ 2 → 0 ≤ p 2 → p 2 ≤ shortTop →
      h (τ.outWindow W p) = τ.outWindow W' p) :
    ∃ (F : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (k : ℝ → ℝ) (B : Set E3)
      (D ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier) (K : Set W.carrier)
      (D' ψ' : W'.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier) (K' : Set W'.carrier),
      IsArchSqueeze F k B ∧ IsLiftMove τ X.figure D ψ K F B ∧ IsLiftMove τ Φ D' ψ' K' F B ∧
      (∀ x, ψ' (h x) = h (ψ x)) ∧
      ∀ q, halfLineCoord q.1 < shortTop → q.2 ∈ range τ.plane →
        D'.symm (h (D (W.outCollar q))) = W'.outCollar q := by
  have h5 := five_le_shortTop
  have hsm := shortTop_lt_moveTop
  have hml := moveTop_lt_longTop
  have hd' : ∀ a a', σ'.plane a ≠ τ.plane a' := fun a a' => (hσ a).symm ▸ hd a a'
  have hcore : ∀ p ∈ core, 0 ≤ p 2 ∧ p 2 ≤ 2 / 3 := by
    rintro _ ⟨t, ht, rfl⟩
    simpa using ht
  have hpos : ∀ b : ℝ, 0 < arch b 2 := fun b =>
    lt_of_lt_of_le (by norm_num) (two_thirds_le_arch_height b)
  have hmid : ∀ p : E3, p = arch 0 → 0 ≤ p 2 ∧ p 2 ≤ shortTop ∧ ‖planePart p‖ ≤ 2 := by
    rintro p rfl
    rw [arch_zero]
    refine ⟨by simp; norm_num, by simp; linarith, ?_⟩
    rw [show planePart (!₂[0, 0, 2 / 3] : E3) = 0 by ext i; fin_cases i <;> simp]
    simp
  -- the core of the other finger
  set Γ : Set W.carrier := h.symm '' (σ'.outWindow W' '' core)
  have hΓc : IsClosed Γ :=
    ((isCompact_core.image (σ'.continuous_outWindow W')).image h.symm.continuous).isClosed
  obtain ⟨ψ, K, B, hψe, hK, hKi, hψK, hKσ, hKΓ, hKX, hB, hBmid, hBp, hband⟩ :=
    exists_ballMove σ τ hd hcol hc X hX hΓc (D := Ioi 0) isOpen_Ioi
      (c := fun t => h.symm (σ'.outWindow W' !₂[0, 0, t])) (fun t (ht : 0 < t) => by
        have hv : ContDiff ℝ ∞ fun t : ℝ => (!₂[0, 0, t] : E3) := by
          refine contDiff_euclidean.2 fun i => ?_
          fin_cases i <;> simp <;> fun_prop
        have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞
            (σ'.outWindow W' ∘ fun t : ℝ => (!₂[0, 0, t] : E3)) t :=
          (σ'.isLocalDiffeomorphAt_outWindow W' (p := !₂[0, 0, t])
            (by simpa using ht)).1.contMDiffAt.comp t hv.contMDiff.contMDiffAt
        exact ((h.symm.contMDiff.contMDiffAt.comp t h2).of_le
          (WithTop.coe_le_coe.2 le_top)).contMDiffWithinAt) (by
        rintro _ ⟨⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩, hy⟩
        refine ⟨t, lt_of_le_of_ne ht.1 fun e => ?_, rfl⟩
        refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hy ?_
        set q : EuclideanHalfSpace 1 × S.surface.carrier :=
          (halfLineMk ((!₂[0, 0, t] : E3) 2), σ'.plane (planePart !₂[0, 0, t]))
        have hq : halfLineCoord q.1 = 0 := by
          show halfLineCoord (halfLineMk ((!₂[0, 0, t] : E3) 2)) = 0
          rw [show (!₂[0, 0, t] : E3) 2 = 0 by simpa using e.symm]
          exact halfLineCoord_mk_of_nonneg le_rfl
        show h.symm (W'.outCollar q) ∈ (𝓡∂ (2 + 1)).boundary W.carrier
        rw [← hlow q (hq.trans_lt hε), h.symm_apply_apply]
        exact W.boundary_eq.symm ▸ Or.inr ⟨q, hq, rfl⟩) (by
        rintro ⟨_, ⟨p, hp, rfl⟩, e⟩
        obtain ⟨h1, h2, h3⟩ := hmid _ rfl
        have e' := (congrArg h e).symm.trans (h.apply_symm_apply _)
        rw [hwin _ h3 h1 h2] at e'
        exact hd' _ _ (congrArg Prod.snd (W'.injective_outCollar e')).symm) (by
        intro b b' hb hb' hbΓ hb'Γ
        have key : ∀ c, arch c 2 < longTop → σ.outWindow W (arch c) ∈ Γ →
            h (σ.outWindow W (arch c)) = σ'.outWindow W' (arch 0) := by
          rintro c hc' ⟨_, ⟨p, hp, rfl⟩, e⟩
          have e' : h (σ.outWindow W (arch c)) = σ'.outWindow W' p := by
            rw [← e, h.apply_symm_apply]
          obtain ⟨z, hz, hzc⟩ : ∃ z ∈ X.figure.1, z.1 = σ.outWindow W (arch c) :=
            ⟨_, (hX.1.ge (Or.inr (show (⟨σ.outWindow W (arch c), _⟩ : Σ y : W.carrier,
              TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C) ∈ _ from
                ⟨c, hc', 1, one_pos, 1, one_pos, 0, rfl⟩))).1, rfl⟩
          obtain ⟨h1, h2⟩ := hcore p hp
          have hz' : ∃ w ∈ Φ.1, w.1 = σ'.outWindow W' p := by
            rw [← hh]
            exact ⟨_, ⟨z, hz, rfl⟩, (congrArg h hzc).trans e'⟩
          obtain ⟨w, hw, hwp⟩ := hz'
          rcases hΦ.1.subset ⟨hw, hwp ▸ (σ'.outWindow_mem_iff h1).2 (by linarith)⟩ with hw | hw
          · obtain ⟨m, hm, t, -, ht⟩ := fst_of_mem_straightRibbons hw
            exact absurd (congrArg Prod.snd (W'.injective_outCollar (hwp.symm.trans ht)))
              (σ'.plane_ne hm _)
          · obtain ⟨d, -, hwd, -⟩ := fst_of_mem_archBand hw
            have hpd : arch d = p :=
              σ'.injOn_outWindow W' (hpos d).le h1 (hwd.symm.trans hwp)
            rw [e', ← hpd, eq_zero_of_arch_mem_core (show arch d ∈ core from hpd.symm ▸ hp)]
        exact injective_arch (σ.injOn_outWindow W (hpos b).le (hpos b').le
          (h.injective ((key b hb hbΓ).trans (key b' hb' hb'Γ).symm))))
  -- the height below which nothing moves
  obtain ⟨δ₀, hδ₀, hKδ⟩ := exists_disjoint_collarBelow hK hKi
  set δ := min δ₀ (min ε (1 / 4))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hε (by norm_num))
  have hδε : δ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hKlow : ∀ q, halfLineCoord q.1 < δ → W.outCollar q ∉ K ∧ W'.outCollar q ∉ h '' K :=
    fun q hq => by
      have h1 : W.outCollar q ∉ K := fun hq' => disjoint_left.1 hKδ hq'
        ⟨q, hq.trans_le (min_le_left _ _), rfl⟩
      refine ⟨h1, ?_⟩
      rintro ⟨x, hx, e⟩
      rw [← hlow q (hq.trans_le hδε)] at e
      exact h1 (h.injective e ▸ hx)
  -- the squeezes
  have hη : 0 < min (δ / 4) (1 / 16) := lt_min (by linarith) (by norm_num)
  set η := min (δ / 4) (1 / 16)
  have hηδ : 4 * η ≤ δ := by linarith [min_le_left (δ / 4) (1 / 16 : ℝ)]
  obtain ⟨φ, hφd, hφfix, hφle, hsqN, hsqF⟩ := exists_columnSqueeze hη (min_le_right _ _)
  obtain ⟨z₀, hz₀, -⟩ : ∃ z ∈ X.figure.1, z.1 = σ.outWindow W (arch 0) :=
    ⟨_, (hX.1.ge (Or.inr (show (⟨σ.outWindow W (arch 0), _⟩ : Σ y : W.carrier,
      TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C) ∈ _ from
        ⟨0, (hmid _ rfl).2.1.trans_lt (hsm.trans hml), 1, one_pos, 1, one_pos, 0, rfl⟩))).1, rfl⟩
  obtain ⟨hne, -⟩ := (X.mem_figure_fst_iff _).1 hz₀
  obtain ⟨Dc, cv, hDc, hcv, hFc⟩ := exists_curves τ X hne ψ hKi hψK hKX hX.2
  set K' := h '' K
  set N : Set E3 := σ.outWindow W ⁻¹' Kᶜ ∩ σ'.outWindow W' ⁻¹' K'ᶜ
  have hK' : IsCompact K' := hK.image h.continuous
  obtain ⟨R₁, A, KA, hKA, hKAb, hAK, -, hAmain, -, hAarch⟩ := hsqN N
    ((hK.isClosed.isOpen_compl.preimage (σ.continuous_outWindow W)).inter
      (hK'.isClosed.isOpen_compl.preimage (σ'.continuous_outWindow W')))
    fun p hp => ⟨hKσ p hp, fun ⟨x, hx, e⟩ =>
      disjoint_left.1 hKΓ hx ⟨_, ⟨p, hp, e.symm⟩, h.symm_apply_apply x⟩⟩
  obtain ⟨R₂, A', KA', k, hKA', hKAb', hAK', -, hA'main, -, ⟨hks, hkd, hksurj⟩, hk, hA'a, hkB⟩ :=
    hsqF δ hηδ hδ1 B (τ.outWindow W ⁻¹' (ψ '' X.support)) hB hBmid
      ((ψ.toHomeomorph.isClosedMap _ X.isClosed_support).preimage (τ.continuous_outWindow W))
      _ Dc hDc cv hcv hFc
  set F := (vertical φ).trans A'
  have ha : 0 < η / 4 := by linarith
  obtain ⟨D, hDe, hDσ, hDτ, hDσw, hDoff, hDhigh⟩ := exists_columnMove σ τ hd W φ hφd ha hφfix
    A A' hKA hKA' (fun p hp => (hKAb p hp).1) (fun p hp => (hKAb' p hp).1) hAK hAK' hAarch
  obtain ⟨D', hD'e, hD'σ, hD'τ, hD'σw, hD'off, hD'high⟩ := exists_columnMove σ' τ hd' W' φ hφd
    ha hφfix A A' hKA hKA' (fun p hp => (hKAb p hp).1) (fun p hp => (hKAb' p hp).1) hAK hAK' hAarch
  have hFlt : ∀ p : E3, 0 ≤ p 2 → p 2 ≤ shortTop → F p 2 < longTop := fun p _ hp => by
    show A' (vertical φ p) 2 < longTop
    rcases hA'main p hp with h1 | h1 | ⟨-, h1, -⟩
    · linarith
    · linarith [(hBp _ h1).2.1]
    · linarith
  -- `h` respects the window where the squeeze goes
  have hhF : ∀ p : E3, 0 ≤ p 2 → p 2 ≤ shortTop →
      h (τ.outWindow W (F p)) = τ.outWindow W' (F p) := fun p hp0 hp => by
    have h0 : 0 ≤ F p 2 := (hDτ p hp0).1
    show h (τ.outWindow W (A' (vertical φ p))) = τ.outWindow W' (A' (vertical φ p))
    rcases hA'main p hp with h1 | h1 | ⟨-, h1, h2⟩
    · exact hlow _ (show halfLineCoord (halfLineMk (F p 2)) < ε by
        rw [halfLineCoord_mk_of_nonneg h0]; exact h1.trans_le hδε)
    · obtain ⟨-, h2, h3⟩ := hBp _ h1
      exact hwin _ h3.le h0 h2.le
    · exact hwin _ h2.le h0 (by linarith)
  have hcases : ∀ p : E3, 0 ≤ p 2 → p 2 ≤ shortTop →
      ∀ z ∈ (X.figure.map ψ).1, z.1 = τ.outWindow W (F p) → F p ∈ B := by
    rintro p hp0 hp _ ⟨z, hz, rfl⟩ (e : ψ z.1 = τ.outWindow W (F p))
    have h0 : 0 ≤ F p 2 := (hDτ p hp0).1
    rcases hA'main p hp with h1 | h1 | ⟨h1, -, -⟩
    · have hn : τ.outWindow W (F p) ∉ K := (hKlow _ (show halfLineCoord (halfLineMk (F p 2)) < δ by
        rw [halfLineCoord_mk_of_nonneg h0]; exact h1)).1
      exact absurd (ψ.injective (e.trans (hψK _ hn).symm))
        (outWindow_ne_fst σ τ hd hX h0 (hFlt p hp0 hp) hz)
    · exact h1
    · exact absurd ⟨z.1, (X.fst_mem_of_mem_figure hz).1, e⟩ h1
  -- off the plane the squeezed collar misses the supports
  have hoff : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord q.1 < shortTop →
      q.2 ∉ range τ.plane → D (W.outCollar q) ∉ K ∧ D' (W'.outCollar q) ∉ K' := fun q hq hqτ => by
    by_cases hqσ : q.2 ∈ range σ.plane
    · have hqσ' : q.2 ∈ range σ'.plane := by
        rwa [show σ'.plane = σ.plane from funext hσ]
      obtain ⟨p, hp0, hp2, hpe⟩ := exists_outWindow_eq (W := W) σ hqσ
      obtain ⟨p', hp0', hp2', hpe'⟩ := exists_outWindow_eq (W := W') σ' hqσ'
      obtain rfl : p = p' := by
        have e := hpe.symm.trans (congrArg W.outCollar
          (W'.injective_outCollar hpe' : q = _))
        refine σ.injOn_outWindow W hp0 hp0' (e.trans ?_)
        rw [Site.outWindow, hσ]
      rw [hpe, hpe', (hDσw p hp0).2, (hD'σw p hp0).2]
      rcases hAmain p (hp2.trans_le hq.le) with h1 | h1
      · exact h1
      · have h0 : halfLineCoord (halfLineMk (A (vertical φ p) 2)) < δ := by
          rw [halfLineCoord_mk_of_nonneg (hDσw p hp0).1]
          linarith
        exact ⟨(hKlow _ h0).1, (hKlow _ h0).2⟩
    · have hqσ' : q.2 ∉ range σ'.plane := by
        rwa [show σ'.plane = σ.plane from funext hσ]
      rw [hDoff q hqσ hqτ, hD'off q hqσ' hqτ]
      refine hKlow (halfLineMap φ q.1, q.2) ?_
      show halfLineCoord (halfLineMap φ q.1) < δ
      have e : halfLineMap φ q.1 = halfLineMk (φ (halfLineCoord q.1)) := by
        conv_lhs => rw [← halfLineMk_coord q.1, halfLineMap_mk _ (halfLineCoord_nonneg _)]
      rw [e, halfLineCoord_mk]
      exact max_lt (by linarith [hφle _ hq.le]) hδ
  set ψ' := h.symm.trans (ψ.trans h)
  have hψ' : ∀ x, ψ' (h x) = h (ψ x) := fun x => by
    show h (ψ (h.symm (h x))) = _
    rw [h.symm_apply_apply]
  have hmap : Φ.map ψ' = (X.figure.map ψ).map h := by
    rw [← hh, BordismFigure.map_map_eq _ _ _ (h.mdifferentiable (by simp))
      (ψ'.mdifferentiable (by simp)), BordismFigure.map_map_eq _ _ _ (ψ.mdifferentiable (by simp))
      (h.mdifferentiable (by simp)), show ⇑ψ' ∘ ⇑h = ⇑h ∘ ⇑ψ from funext hψ']
  refine ⟨F, k, B, D, ψ, K, D', ψ', K',
    ⟨hks.differentiable (by simp), hkd, hksurj, hk, hA'a, hkB, hFlt⟩,
    ⟨hK.isClosed, hψK, ⟨hDe, hψe⟩, hKX, hDσ _ hX, fun q hq hq' => (hoff q hq hq').1, hDhigh,
      hDτ, hband, hcases⟩, ?_, hψ', fun q hq hq' => ?_⟩
  · refine ⟨hK'.isClosed, fun x hx => ?_, ⟨hD'e, he.symm.trans (hψe.trans he)⟩, fun w hw => ?_,
      hD'σ _ hΦ, fun q hq hq' => (hoff q hq hq').2, hD'high, hD'τ, fun z hz => ?_,
      fun p hp0 hp z hz e => ?_⟩
    · show h (ψ (h.symm x)) = x
      rw [hψK _ fun hx' => hx ⟨_, hx', h.apply_symm_apply x⟩, h.apply_symm_apply]
    · rw [← hh] at hw
      obtain ⟨w₀, hw₀, rfl⟩ := hw
      rw [disjoint_left]
      rintro _ ⟨c, rfl⟩ ⟨x, hx, e⟩
      exact disjoint_left.1 (hKX w₀ hw₀) (mem_range_self c) (h.injective e ▸ hx)
    · rw [hmap]
      obtain ⟨p, hp, e⟩ := hz
      obtain ⟨hp1, hp2, hp3⟩ := hBp p hp
      have hbandB : ∀ p ∈ B, h (τ.outWindow W p) = τ.outWindow W' p := fun p hp =>
        hwin p (hBp p hp).2.2.le (hBp p hp).1.le (hBp p hp).2.1.le
      have himage := image_archBand (Ψ := τ.outWindow W) (Ψ' := τ.outWindow W') (j := h)
        τ.spot.colour (I := {b | arch b ∈ B})
        (fun b _ => (τ.isLocalDiffeomorphAt_outWindow W (hpos b)).1.mdifferentiableAt (by simp))
        (fun b _ => h.mdifferentiable (by simp) _) fun b hb => by
          filter_upwards [hB.mem_nhds (show arch b ∈ B from hb)] with y hy using hbandB y hy
      constructor
      · rintro ⟨z₁, hz₁, rfl⟩
        have e' : z₁.1 = τ.outWindow W p :=
          h.injective (e.symm.trans (hbandB p hp).symm)
        exact himage.subset ⟨z₁, (hband z₁ ⟨p, hp, e'.symm⟩).1 hz₁, rfl⟩
      · intro hz
        obtain ⟨z₁, hz₁, rfl⟩ := himage.ge hz
        obtain ⟨b, hb, hzb, -⟩ := fst_of_mem_archBand hz₁
        exact ⟨z₁, (hband z₁ ⟨_, hb, hzb.symm⟩).2 hz₁, rfl⟩
    · rw [hmap] at hz
      obtain ⟨z₁, hz₁, rfl⟩ := hz
      exact hcases p hp0 hp z₁ hz₁ (h.injective (e.trans (hhF p hp0 hp).symm))
  · obtain ⟨p, hp0, hp2, hpe⟩ := exists_outWindow_eq (W := W) τ hq'
    have hpe' : W'.outCollar q = τ.outWindow W' p :=
      congrArg W'.outCollar (W.injective_outCollar hpe : q = _)
    rw [hpe, hpe', (hDτ p hp0).2]
    show D'.symm (h (τ.outWindow W (F p))) = _
    rw [hhF p hp0 (hp2.trans_le hq.le),
      show τ.outWindow W' (F p) = D' (τ.outWindow W' p) from (hD'τ p hp0).2.symm]
    exact D'.symm_apply_apply _

end FieldTheoryResults.DGGPR

end
