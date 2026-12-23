/-
Fingers of ribbons in the component of a site can be pushed down.
-/
import Canon.Lemmas.DGGPR.LawsHold.CollarAbsorption
import Canon.DGGPR.Proofs.Spanning.Finger.Push

/-!
# Fingers can be pushed down

When a ribbon of the colour of a site runs in the component of the site, the decorated cobordism
is diffeomorphic to one with a finger pushed down at the site.

## Main results

* `DGGPR.DecoratedCobordism.IsAdmissible.of_isDiffeomorphic`: admissibility goes along
  diffeomorphisms.
* `DGGPR.Finger.Placement.exists_isPushedDown`: a placed ribbon can be pushed down.
* `DGGPR.Finger.exists_isPushedDown`: so can every ribbon of that colour in the component.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set Filter Function
  Manifold

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S : DecoratedSurface C}

/-- Admissibility goes along diffeomorphisms. -/
theorem DecoratedCobordism.IsAdmissible.of_isDiffeomorphic {M M' : DecoratedCobordism R S}
    (hM : M.IsAdmissible) (h : M.IsDiffeomorphic M') : M'.IsAdmissible := by
  obtain ⟨ψ, hψ, hfig, -⟩ := h
  refine (M'.isAdmissible_iff).2 fun x hx => ?_
  have hcomp : ∀ {y}, y ∈ connectedComponent (ψ.symm x) → ψ y ∈ connectedComponent x := fun hy => by
    have := ψ.continuous.image_connectedComponent_subset (ψ.symm x) (mem_image_of_mem ψ hy)
    rwa [ψ.apply_symm_apply] at this
  obtain ⟨z, hz, hzc, hP⟩ := (M.isAdmissible_iff).1 hM (ψ.symm x) (disjoint_left.2 fun y hy => by
    rintro ⟨a, rfl⟩
    exact disjoint_left.1 hx (hcomp hy) ⟨a, (hψ.apply_inEnd a).symm⟩)
  have hmem : (⟨ψ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ z.1 z.2.2.1, z.2.2.2⟩ : Σ y : M'.toBordismB.carrier,
        TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C) ∈
      (M.graph.figure.map ψ).1 := ⟨z, hz, rfl⟩
  rw [hfig] at hmem
  exact ⟨_, hmem, hcomp hzc, hP⟩

namespace Finger

variable {σ : Site S} {W : DecoratedCobordism R S}

/-- **A placed ribbon can be pushed down.** -/
theorem Placement.exists_isPushedDown (P : Placement σ W.graph) :
    ∃ T : DecoratedCobordism R S, T.IsDiffeomorphic W ∧ σ.IsPushedDown T.graph := by
  obtain ⟨M, G, k⟩ := W
  obtain ⟨ε, hε, hεc, Φ, K, s, hK, hKs, hΦ, hs, hs', hseg, hcont⟩ := P.exists_fingerMove
  have hε1 : ε ≤ 1 := by linarith [P.clear_lt, P.radius_pos, P.level_add_lt]
  have hεl : ε < P.level + P.radius := by linarith [P.clear_lt, P.radius_pos]
  set H := vertical (archScale ε hε)
  set Q := P.column
  set o := outward (G.diagram.graph.dir P.ribbon)
  have ho : o * o = 1 := by
    cases h : G.diagram.graph.dir P.ribbon <;> simp [o, h, outward]
  -- the push of the drawing
  obtain ⟨g, hgo, hg, hgfix⟩ := exists_diffeomorph_extend_ball P.isLocalDiffeomorph_column
    P.injective_column Φ hK hΦ
  have hm : G.IsDrawingMove g (Q '' K) :=
    ⟨hK.image (contDiff_windowMap P.contDiff_height).continuous,
      image_subset_iff.2 fun p hp => P.column_mem_openCube (hKs hp).1,
      fun c q hq ⟨p, _, e⟩ => P.plaque_ne c q hq p e.symm, hgfix, hgo⟩
  -- the push of the bordism
  obtain ⟨γ, hγo, hγ, hγfix⟩ := exists_extend_slab
    (fun p hp => (σ.isLocalDiffeomorphAt_and_preservesAt_outWindow M hp).1)
    ((σ.injOn_outWindow M).mono fun p hp => hp.1.le) Φ hK hKs hΦ
  have hLc : IsCompact (σ.outWindow M '' K) := hK.image (σ.continuous_outWindow M)
  have hint : σ.outWindow M '' K ⊆ (𝓡∂ (2 + 1)).interior M.carrier := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hl, A, hA, -⟩ := σ.isLocalDiffeomorphAt_and_preservesAt_outWindow M (hKs hp)
    refine MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv
      (hl.mdifferentiableAt (by simp)) ?_ BoundarylessManifold.isInteriorPoint
    rw [show ⇑(mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (σ.outWindow M) p) = A from
      funext fun v => (hA v).symm]
    exact A.surjective
  have hγe : CGP.IsBordismEquiv M M γ := isBordismEquiv_of_eq_off γ (hγo _) hLc hint hγfix
  -- the change of height of the collar
  obtain ⟨χ, hχm, hχd, hχ0, hχa, hχR⟩ := exists_heightTwist hε hε1
  have hχz : χ 0 = 0 := hχ0 0 (by linarith)
  let ψ := collarTwistOfDiffeomorph M.isLocalDiffeomorph_outCollar M.injective_outCollar χ hχm hχz
    hχR
  have hψc : ∀ u, 0 ≤ u → ∀ x, ψ (M.outCollar (halfLineMk u, x)) =
      M.outCollar (halfLineMk (χ u), x) := fun u hu x => by
    show collarTwist M.outCollar χ _ = _
    rw [collarTwist_apply M.injective_outCollar, halfLineMap_mk _ hu]
  have hψe : CGP.IsBordismEquiv M M ψ :=
    ⟨M.orientation.preserves_collarTwistOfDiffeomorph M.isLocalDiffeomorph_outCollar
        M.injective_outCollar χ hχm hχz hχR,
      ⟨1, one_pos, fun p _ => collarTwist_of_notMem_range
        (fun h => disjoint_left.1 M.disjoint_range ⟨p, rfl⟩ h) _⟩,
      ⟨ε / 8, by linarith, fun p hp => collarTwist_apply_of_eq M.injective_outCollar
        (hχ0 _ (le_of_lt hp))⟩⟩
  -- the new graph
  set T₁ := (G.move hm).map γ hγe
  set T := T₁.map ψ hψe
  have hdiff : (DecoratedCobordism.mk M T k).IsDiffeomorphic ⟨M, G, k⟩ :=
    DecoratedCobordism.IsDiffeomorphic.symm <| DecoratedCobordism.IsDiffeomorphic.trans
      (M' := ⟨M, T₁, k⟩)
      ⟨γ, hγe, by
        show G.figure.map γ = T₁.figure
        rw [CobordismGraph.figure_map, CobordismGraph.figure_move], rfl⟩
      ⟨ψ, hψe, (T₁.figure_map ψ hψe).symm, rfl⟩
  have hsupp : T.support = ψ '' (γ '' G.support) := by
    rw [CobordismGraph.support_map, CobordismGraph.support_map, CobordismGraph.support_move]
  -- the window and the scaled window
  have hχH : ∀ p : E3, rise.symm (p 2) ∈ Icc (1 / 4 : ℝ) 1 →
      ψ (σ.outWindow M (H p)) = σ.outWindow M p := by
    intro p hp
    show ψ (M.outCollar (halfLineMk (H p 2), σ.plane (planePart (H p)))) = _
    rw [show H p 2 = ε * rise.symm (p 2) by simp [H, vertical_apply, archScale_apply],
      hψc _ (mul_nonneg hε.le ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans hp.1)),
      hχa _ ⟨by nlinarith [hp.1], by nlinarith [hp.2]⟩, mul_div_cancel_left₀ _ hε.ne',
      rise.apply_symm_apply, planePart_vertical]
    rfl
  have hHarch : ∀ b : ℝ, b ^ 2 ≤ 1 → ψ (σ.outWindow M (H (arch b))) = σ.outWindow M (arch b) :=
    fun b hb => hχH _ (by
      rw [arch_apply_two, rise.symm_apply_apply]
      constructor <;> nlinarith [sq_nonneg b])
  have haxis : ∀ b : ℝ, b ^ 2 ≤ 1 →
      |(!₂[0, s b, P.level] : E3) 0| < P.radius ∧ |(!₂[0, s b, P.level] : E3) 1| < P.radius ∧
      |(!₂[0, s b, P.level] : E3) 2 - P.level| < P.radius ∧
      (!₂[0, s b, P.level] : E3) ∈ slab := fun b hb => by
    refine ⟨by simpa using P.radius_pos, by simpa using (hseg b hb).1,
      by simpa using P.radius_pos, ?_⟩
    have h := P.clear_pos
    simp only [slab, mem_ofPred_eq, Matrix.cons_val, mem_Ioo]
    constructor <;> linarith [P.clear_lt, P.radius_pos, P.level_add_lt]
  have harch : ∀ b : ℝ, b ^ 2 ≤ 1 → γ (σ.outWindow M !₂[0, s b, P.level]) =
      σ.outWindow M (H (arch b)) := fun b hb => by
    rw [hγ _ (haxis b hb).2.2.2, (hseg b hb).2.1]
  set u₅ := χ.symm 5
  have hu₅ : χ u₅ = 5 := χ.apply_symm_apply 5
  have hu₅ε : u₅ ≤ ε := by
    refine hχm.le_iff_le.1 ?_
    rw [hu₅, hχa ε ⟨by linarith, le_rfl⟩, div_self hε.ne']
    exact five_le_rise (by norm_num)
  have hu₅0 : 0 ≤ u₅ := hχm.le_iff_le.1 (by rw [hu₅, hχz]; norm_num)
  -- the points of the graph that come low
  have hkey : ∀ x ∈ G.support, ∀ q, halfLineCoord q.1 < 5 → ψ (γ x) = M.outCollar q →
      (∃ b : ℝ, b ^ 2 ≤ 1 ∧ x = σ.outWindow M !₂[0, s b, P.level] ∧
        M.outCollar q = σ.outWindow M (arch b)) ∨
      (q.2 ∈ MarkedPoint.pt '' S.marks ∧ γ x = x ∧
        x = M.outCollar (halfLineMk (χ.symm (halfLineCoord q.1)), q.2) ∧
        χ.symm (halfLineCoord q.1) ∈ Ico 0 u₅) := by
    intro x hx q hq e
    set u := χ.symm (halfLineCoord q.1)
    have hu : χ u = halfLineCoord q.1 := χ.apply_symm_apply _
    have hu0 : 0 ≤ u := hχm.le_iff_le.1 (by rw [hu, hχz]; exact halfLineCoord_nonneg _)
    have hu5 : u < u₅ := hχm.lt_iff_lt.1 (by rwa [hu, hu₅])
    have hγx : γ x = M.outCollar (halfLineMk u, q.2) := by
      refine ψ.injective ?_
      show ψ (γ x) = ψ _
      rw [e, hψc u hu0, hu, halfLineMk_coord]
    by_cases hxK : x ∈ σ.outWindow M '' K
    · obtain ⟨p, hp, rfl⟩ := hxK
      rw [hγ p (hKs hp)] at hγx
      have hu' := congrArg (fun w => halfLineCoord w.1) (M.injective_outCollar hγx)
      have hp0 : 0 ≤ Φ p 2 := (hKs (mem_of_eq_off Φ.injective hΦ hp)).1.le
      rw [halfLineCoord_mk_of_nonneg hp0, halfLineCoord_mk_of_nonneg hu0] at hu'
      obtain ⟨b, hb, rfl⟩ := hcont p (Or.inl ⟨(hKs hp).1.le, hx⟩)
        (hu'.trans_le (hu5.le.trans hu₅ε))
      exact Or.inl ⟨b, hb, rfl, by rw [← e, harch b hb, hHarch b hb]⟩
    · have hfix := hγfix x hxK
      rw [hfix] at hγx
      refine Or.inr ⟨?_, hfix, hγx, hu0, hu5⟩
      rw [hγx] at hx
      refine (P.isStraightBelow.1 (halfLineMk u, q.2) ?_).1 hx
      show halfLineCoord (halfLineMk u) < P.clear
      rw [halfLineCoord_mk_of_nonneg hu0]
      linarith
  have hmark : ∀ u, ∀ y ∈ MarkedPoint.pt '' S.marks,
      M.outCollar (halfLineMk u, y) ∉ σ.outWindow M '' K := by
    rintro u _ ⟨m, hm', rfl⟩ ⟨p, -, e⟩
    exact σ.plane_ne hm' _ (congrArg Prod.snd (M.injective_outCollar e))
  have hsup : ∀ q, halfLineCoord q.1 < 5 → (M.outCollar q ∈ T.support ↔
      q.2 ∈ MarkedPoint.pt '' S.marks ∨ ∃ b, M.outCollar q = σ.outWindow M (arch b)) := by
    intro q hq
    rw [hsupp]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
      rcases hkey x hx q hq e with ⟨b, -, -, hb⟩ | ⟨hmk, -⟩
      exacts [Or.inr ⟨b, hb⟩, Or.inl hmk]
    · rintro (hmk | ⟨b, hb⟩)
      · set u := χ.symm (halfLineCoord q.1)
        have hu : χ u = halfLineCoord q.1 := χ.apply_symm_apply _
        have hu0 : 0 ≤ u := hχm.le_iff_le.1 (by rw [hu, hχz]; exact halfLineCoord_nonneg _)
        have hu5 : u < u₅ := hχm.lt_iff_lt.1 (by rwa [hu, hu₅])
        refine ⟨_, ⟨M.outCollar (halfLineMk u, q.2), ?_, rfl⟩, ?_⟩
        · refine (P.isStraightBelow.1 _ ?_).2 hmk
          show halfLineCoord (halfLineMk u) < P.clear
          rw [halfLineCoord_mk_of_nonneg hu0]
          linarith
        · rw [hγfix _ (hmark u _ hmk), hψc u hu0, hu, halfLineMk_coord]
      · have hb5 : arch b 2 < 5 := by
          have h := congrArg (fun w => halfLineCoord w.1) (M.injective_outCollar hb)
          rw [halfLineCoord_mk_of_nonneg (by linarith [two_thirds_le_arch_height b])] at h
          linarith
        have hb1 : b ^ 2 ≤ 1 := by linarith [sq_lt_of_arch_height_lt hb5]
        refine ⟨_, ⟨σ.outWindow M !₂[0, s b, P.level], ?_, rfl⟩, ?_⟩
        · obtain ⟨h0, h1, h2, -⟩ := haxis b hb1
          exact (P.window_mem_iff h0 h1 h2).2.2 ⟨by simp, by simp⟩
        · rw [harch b hb1, hHarch b hb1, hb]
  -- the column
  set height : ℝ → ℝ := P.height ∘ archScale ε hε
  have hQ' : ∀ p, windowMap P.center P.width height p = Q (H p) := fun p => by
    simp [Q, Placement.column, windowMap, height, H, vertical_apply, planePart_eq]
  have hhs : ContDiff ℝ ∞ height :=
    P.contDiff_height.comp (archScale ε hε).contMDiff.contDiff
  have hhd : ∀ u, deriv height u < 0 := fun u => by
    rw [deriv_comp u (P.contDiff_height.differentiable (by simp) _)
      ((archScale ε hε).contMDiff.contDiff.differentiable (by simp) u)]
    exact mul_neg_of_neg_of_pos (P.deriv_height_neg _) (deriv_archScale_pos ε hε u)
  have hgQ : ∀ q, g (Q q) = Q (Φ q) := hg
  have hnear : ∀ b : ℝ, arch b 2 < 5 → ∀ᶠ p in 𝓝 (arch b),
      ∃ q : E3, |q 0| < P.radius ∧ |q 1| < P.radius ∧ |q 2 - P.level| < P.radius ∧
        Φ q = H p ∧ rise.symm (p 2) ∈ Icc (1 / 4 : ℝ) 1 := by
    intro b hb
    have hb1 : b ^ 2 ≤ 1 := by linarith [sq_lt_of_arch_height_lt hb]
    have e0 : Φ.symm (H (arch b)) = !₂[0, s b, P.level] := by
      rw [← (hseg b hb1).2.1, Φ.symm_apply_apply]
    obtain ⟨h0, h1, h2, -⟩ := haxis b hb1
    rw [← e0] at h0 h1 h2
    have hc : Continuous fun p => Φ.symm (H p) := Φ.symm.continuous.comp H.continuous
    have hbox : ∀ {f : E3 → ℝ}, Continuous f → ∀ {r : ℝ}, f (Φ.symm (H (arch b))) < r →
        ∀ᶠ p in 𝓝 (arch b), f (Φ.symm (H p)) < r := fun hf _ h =>
      (hf.comp hc).continuousAt.eventually (Iio_mem_nhds h)
    have hr : ∀ᶠ p in 𝓝 (arch b), rise.symm (p 2) ∈ Icc (1 / 4 : ℝ) 1 := by
      refine ((rise.symm.continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).continuousAt.eventually_mem
          (Icc_mem_nhds ?_ ?_))
      all_goals
        show _ < _
        simp only [Function.comp_apply, EuclideanSpace.coe_proj, arch_apply_two,
          rise.symm_apply_apply]
        nlinarith [sq_lt_of_arch_height_lt hb, sq_nonneg b]
    filter_upwards [hbox (f := fun q => |q 0|) (by fun_prop) h0,
      hbox (f := fun q => |q 1|) (by fun_prop) h1,
      hbox (f := fun q => |q 2 - P.level|) (by fun_prop) h2, hr] with p h0 h1 h2 hr
    exact ⟨_, h0, h1, h2, Φ.apply_symm_apply _, hr⟩
  have hne : T.nhd.Nonempty := ⟨g P.nonempty_nhd.some, by
    show g.symm (g _) ∈ G.nhd
    rw [g.symm_apply_apply]
    exact P.nonempty_nhd.some_mem⟩
  have hchart : ∀ b : ℝ, arch b 2 < 5 → ∀ᶠ p in 𝓝 (arch b),
      windowMap P.center P.width height p ∈ T.nhd ∧
        T.chart hne (windowMap P.center P.width height p) = σ.outWindow M p := by
    intro b hb
    filter_upwards [hnear b hb] with p hp
    obtain ⟨q, h0, h1, h2, eq, hr⟩ := hp
    obtain ⟨hN, hc⟩ := P.chart_window q h0 h1 h2
    rw [hQ', ← eq, ← hgQ]
    refine ⟨?_, ?_⟩
    · show g.symm (g (Q q)) ∈ G.nhd
      rwa [g.symm_apply_apply]
    · show ψ (γ (G.chart _ (g.symm (g (Q q))))) = _
      rw [g.symm_apply_apply, hc, hγ q ⟨?_, ?_⟩, eq, hχH p hr]
      · linarith [(abs_lt.1 h2).1, P.clear_lt, P.clear_pos]
      · linarith [(abs_lt.1 h2).2, P.level_add_lt]
  set time : ℝ → ℝ := fun b => P.base + o * s b
  have htime : ∀ b, HasDerivAt time (o * deriv s b) b := fun b =>
    (((hs.differentiable (by simp) b).hasDerivAt).const_mul o).const_add P.base
  have hmem : ∀ {r : Fin T.diagram.graph.ribbons} {t : ℝ} {p : E3}, t ∈ Icc (0 : ℝ) 1 → p 2 < 5 →
      T.diagram.strand r t = windowMap P.center P.width height p →
        r = P.ribbon ∧ ∃ b : ℝ, b ^ 2 < 19 / 25 ∧ p = arch b ∧ t = time b := by
    intro r t p ht hp e
    set q := Φ.symm (H p)
    have eq : Φ q = H p := Φ.apply_symm_apply _
    have e' : G.diagram.strand r t = Q q := by
      refine g.injective ?_
      show g _ = g (Q q)
      rw [hgQ, eq, ← hQ']
      exact e
    have hlow : Φ q 2 ≤ ε := by
      rw [eq, show H p 2 = ε * rise.symm (p 2) by simp [H, vertical_apply, archScale_apply]]
      have h1 : rise.symm (p 2) ≤ 22 / 25 := strictMono_rise.le_iff_le.1
        (by rw [rise.apply_symm_apply]; exact hp.le.trans (five_le_rise le_rfl))
      nlinarith
    obtain ⟨b, hb, hq⟩ := hcont q
      (Or.inr (show Q q ∈ G.diagram.support from e' ▸ G.diagram.strand_mem_support r ht)) hlow
    have hp' : p = arch b := H.injective (show H p = H (arch b) by rw [← eq, hq, (hseg b hb).2.1])
    obtain ⟨h0, h1, h2, -⟩ := haxis b hb
    obtain ⟨rfl, -, -, ht'⟩ := P.strand_box _ h0 h1 h2 r t ht (hq ▸ e')
    exact ⟨rfl, b, sq_lt_of_arch_height_lt (hp' ▸ hp), hp', by simpa [time] using ht'⟩
  have hstrand : ∀ b : ℝ, b ^ 2 ≤ 1 →
      T.diagram.strand P.ribbon (time b) = windowMap P.center P.width height (arch b) ∧
      T.diagram.framing P.ribbon (time b) =
        fderiv ℝ (windowMap P.center P.width height) (arch b) acrossDir := by
    intro b hb
    obtain ⟨h1, h2⟩ := P.strand_axis (s b) (hseg b hb).1
    have hd : ∀ x, DifferentiableAt ℝ Q x := fun x =>
      (contDiff_windowMap P.contDiff_height).differentiable (by simp) x
    have hpt : g (G.diagram.strand P.ribbon (time b)) = Q (H (arch b)) := by
      show g (G.diagram.strand P.ribbon (P.base + o * s b)) = _
      rw [h1, hgQ, (hseg b hb).2.1]
    refine ⟨hpt.trans (hQ' _).symm, ?_⟩
    show fderiv ℝ g (G.diagram.strand P.ribbon (P.base + o * s b))
      (G.diagram.framing P.ribbon (P.base + o * s b)) = _
    rw [h1, h2, show windowMap P.center P.width height = Q ∘ H from funext hQ',
      fderiv_comp _ (hd _) (H.contDiff.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply, fderiv_vertical_acrossDir]
    have hc := fderiv_comp !₂[0, s b, P.level] (g.contMDiff.contDiff.differentiable (by simp) _)
      (hd !₂[0, s b, P.level])
    rw [show (⇑g ∘ Q) = Q ∘ Φ from funext hgQ,
      fderiv_comp _ (hd _) (Φ.contDiff.differentiable (by simp) _)] at hc
    have := DFunLike.congr_fun hc acrossDir
    simp only [ContinuousLinearMap.comp_apply, (hseg b hb).2.2, (hseg b hb).2.1] at this
    exact this.symm
  have col : Column σ T :=
    { center := P.center, width := P.width, width_pos := P.width_pos
      height := height, contDiff_height := hhs, deriv_height_neg := hhd
      height_zero := by simp [height, archScale_zero, P.height_zero]
      height_pos := fun u => P.height_pos _
      mem_openSquare := P.mem_openSquare
      nonempty_nhd := hne
      eventually_chart := hchart
      ribbon := P.ribbon
      time := time
      contDiff_time := contDiff_const.add (contDiff_const.mul hs)
      outward_mul_deriv_time_pos := fun b => by
        rw [(htime b).deriv]
        show 0 < o * (o * deriv s b)
        rw [← mul_assoc, ho, one_mul]
        exact hs' b
      time_mem := fun b hb => P.base_mem _ (hseg b (by linarith)).1
      colour_ribbon := P.colour_ribbon
      strand_time := fun b hb => hstrand b (by linarith)
      strand_mem := fun r t ht p hp e => hmem ht hp e
      plaque_ne := fun c q hq p _ e => by
        have e' : g (G.diagram.plaque c q) = Q (H p) := (show g _ = _ from e).trans (hQ' p)
        rw [hgfix _ (hm.plaque_notMem c q hq)] at e'
        exact P.plaque_ne c q hq _ e' }
  -- the straight part
  have hstr := P.isStraightBelow.mono (hu₅ε.trans hεc.le)
  have hrib := image_ribbonsOver_collarLine M.isLocalDiffeomorph_outCollar true S.marks hχm
    (fun t => ⟨_, hχd t, (χ.contMDiff.contDiff.differentiable (by simp) t).hasDerivAt⟩) hu₅0
    hχz.ge (fun u _ x => ψ.mdifferentiable (by simp) _) (fun u hu x => hψc u hu.1.le x)
  rw [hχz, hu₅] at hrib
  have hfix1 : ∀ (z : Σ x : M.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
      TangentSpace (𝓡∂ (2 + 1)) x × C), z.1 ∉ σ.outWindow M '' K →
      (⟨γ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) γ z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) γ z.1 z.2.2.1, z.2.2.2⟩ : Σ x : M.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) = z := fun z hz =>
    BordismFigure.map_point_eq_self z
      (eventually_of_mem (hLc.isClosed.isOpen_compl.mem_nhds hz) fun y hy => hγfix y hy)
  have hfig₁ : T₁.figure = G.figure.map γ := by
    rw [CobordismGraph.figure_map, CobordismGraph.figure_move]
  -- the band
  set Q' := windowMap P.center P.width height
  have hband : ∀ b : ℝ, arch b 2 < 5 →
      {w ∈ T.diagram.figure.1 | w.1 = Q' (arch b)} = cubeBand Q' σ.spot.colour {b} := by
    intro b hb
    have hb2 := sq_lt_of_arch_height_lt hb
    have hd0 : o * deriv s b ≠ 0 := by
      refine mul_ne_zero (fun h => ?_) (hs' b).ne'
      rw [h, zero_mul] at ho
      exact one_ne_zero ho.symm
    have hst : HasStrictDerivAt time (o * deriv s b) b := by
      have h := (contDiff_const.add (contDiff_const.mul hs) : ContDiff ℝ ∞ time).contDiffAt
        (x := b) |>.hasStrictDerivAt (by simp)
      rwa [(htime b).deriv] at h
    set τ := hst.localInverse time _ b hd0
    have hτb : τ (time b) = b := hst.hasStrictFDerivAt_equiv hd0 |>.localInverse_apply_image
    have hright : ∀ᶠ t in 𝓝 (time b), time (τ t) = t :=
      (hst.hasStrictFDerivAt_equiv hd0).eventually_right_inverse
    have hτd : HasDerivAt τ (o * deriv s b)⁻¹ (time b) :=
      (hst.to_localInverse hd0).hasDerivAt
    have hγν : T.diagram.strand P.ribbon =ᶠ[𝓝 (time b)] fun t => Q' (arch (τ t)) := by
      have hnb : ∀ᶠ t in 𝓝 (time b), τ t ^ 2 < 1 := by
        refine (hτd.continuousAt.pow 2).eventually_lt continuousAt_const ?_
        show τ (time b) ^ 2 < 1
        rw [hτb]
        linarith
      filter_upwards [hright, hnb] with t h1 h2
      conv_lhs => rw [← h1]
      exact (hstrand _ h2.le).1
    have key := strandPoints_eq_cubeBand (Q := Q') (γ := T.diagram.strand P.ribbon)
      (ν := T.diagram.framing P.ribbon) (o := o) σ.spot.colour
      ((contDiff_windowMap hhs).differentiable (by simp) _) hτd
      (by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (fun h => by simp [h] at ho), one_mul]
          exact inv_pos.2 (hs' b))
      hγν (by rw [hτb]; exact (hstrand b (by linarith)).2)
    rw [hτb] at key
    rw [← key]
    ext w
    constructor
    · rintro ⟨⟨r, t, ht, a, ha, β, hβ, c, rfl⟩, e⟩
      obtain ⟨rfl, b', -, e1, rfl⟩ := hmem ht hb e
      obtain rfl := injective_arch e1.symm
      exact ⟨a, ha, β, hβ, c, congrArg (fun X => (_, _, _, X)) P.colour_ribbon⟩
    · rintro ⟨a, ha, β, hβ, c, rfl⟩
      refine ⟨⟨P.ribbon, time b, Ioo_subset_Icc_self (P.base_mem _ (hseg b (by linarith)).1),
        a, ha, β, hβ, c,
        congrArg (fun X => (_, _, _, X)) P.colour_ribbon.symm⟩, ?_⟩
      exact (hstrand b (by linarith)).1
  have hI : pushPoint (T.chart hne) '' cubeBand Q' σ.spot.colour {b | arch b 2 < 5} =
      archBand (σ.outWindow M) σ.spot.colour {b | arch b 2 < 5} :=
    image_pushPoint_cubeBand σ.spot.colour
      (fun b _ => (contDiff_windowMap hhs).differentiable (by simp) _)
      (fun b hb => T.mdifferentiableAt_chart hne (hchart b hb).self_of_nhds.1)
      (fun b hb => (hchart b hb).mono fun p hp => hp.2)
  have hcube : ∀ b : ℝ, arch b 2 < 5 → Q' (arch b) ∈ openCube := fun b hb => by
    rw [show Q' (arch b) = Q (H (arch b)) from hQ' _]
    refine P.column_mem_openCube ?_
    rw [show H (arch b) 2 = ε * ((1 + b ^ 2) / 2) by
      simp [H, vertical_apply, archScale_arch]]
    positivity
  refine ⟨⟨M, T, k⟩, hdiff, hsup, ?_, ?_, ⟨col⟩⟩
  · -- the figure
    ext z
    constructor
    · rintro ⟨hz, q, hq, hqz⟩
      have hzs : M.outCollar q ∈ T.support := hqz ▸ (T.fst_mem_of_mem_figure hz).1
      rcases (hsup q hq).1 hzs with hmk | ⟨b, hb⟩
      · refine Or.inl (hrib.subset ?_)
        have hz' : z ∈ ((T₁.map ψ hψe).figure).1 := hz
        rw [CobordismGraph.figure_map, hfig₁] at hz'
        obtain ⟨_, ⟨z₀, hz₀, rfl⟩, rfl⟩ := hz'
        rcases hkey z₀.1 (G.fst_mem_of_mem_figure hz₀).1 q hq hqz.symm with
          ⟨b, -, -, hb⟩ | ⟨-, hfix, hx, hu⟩
        · obtain ⟨m, hm', e⟩ := hmk
          exact absurd (congrArg Prod.snd (M.injective_outCollar hb)).symm
            (fun h => σ.plane_ne hm' _ (h.trans e.symm))
        · refine ⟨z₀, ?_, ?_⟩
          · rw [← hstr.2.1]
            refine ⟨hz₀, _, ?_, hx.symm⟩
            show halfLineCoord (halfLineMk _) < u₅
            rw [halfLineCoord_mk_of_nonneg hu.1]
            exact hu.2
          · have hf := hfix1 z₀ (by rw [hx]; exact hmark _ _ hmk)
            exact congrArg (fun z : Σ x : M.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
              TangentSpace (𝓡∂ (2 + 1)) x × C => (⟨ψ z.1,
                mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ z.1 z.2.1,
                mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ z.1 z.2.2.1, z.2.2.2⟩ : Σ x : M.carrier,
                TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) hf.symm
      · have hb5 : arch b 2 < 5 := by
          have h := congrArg (fun w => halfLineCoord w.1) (M.injective_outCollar hb)
          rw [halfLineCoord_mk_of_nonneg (by linarith [two_thirds_le_arch_height b])] at h
          exact h ▸ hq
        refine Or.inr (hI.subset ?_)
        obtain ⟨h, w, hw, hwc, rfl⟩ := (T.mem_figure_fst_iff z).1 hz
        refine ⟨w, ?_, rfl⟩
        rw [cubeBand_eq_iUnion, mem_iUnion₂]
        refine ⟨b, hb5, (hband b hb5).subset ⟨hw, ?_⟩⟩
        obtain ⟨hN, hc⟩ := (hchart b hb5).self_of_nhds
        exact T.injOn_chart h (T.support_subset_nhd
          ⟨T.diagram.mem_support_of_mem_figure_fst hw, hwc⟩) hN
          ((show T.chart h w.1 = σ.outWindow M (arch b) from hqz.symm.trans hb).trans hc.symm)
    · rintro (hz | hz)
      · obtain ⟨z₁, hz₁, rfl⟩ := hrib.ge hz
        obtain ⟨m, hm', v, hv, hzc⟩ := mem_ribbonsOver_iff.1 hz₁
        have hv' : -outward true * v ∈ Ioo 0 u₅ := hv
        have hpt := fst_of_mem_coreFigure hzc
        have hG₁ : z₁ ∈ G.figure.1 := (hstr.2.1.ge hz₁).1
        refine ⟨?_, (halfLineMk (χ (-outward true * v)), m.pt), ?_, ?_⟩
        · show _ ∈ (T₁.map ψ hψe).figure.1
          rw [CobordismGraph.figure_map, hfig₁]
          refine ⟨z₁, ⟨z₁, hG₁, hfix1 z₁ ?_⟩, rfl⟩
          rw [hpt]
          exact hmark _ _ ⟨m, hm', rfl⟩
        · show halfLineCoord (halfLineMk _) < 5
          rw [halfLineCoord_mk, max_lt_iff, ← hu₅]
          exact ⟨hχm hv'.2, by rw [hu₅]; norm_num⟩
        · show _ = ψ z₁.1
          rw [hpt]
          exact (hψc _ hv'.1.le _).symm
      · obtain ⟨b, hb5, e, -⟩ := fst_of_mem_archBand hz
        obtain ⟨w, hw, rfl⟩ := hI.ge hz
        rw [cubeBand_eq_iUnion, mem_iUnion₂] at hw
        obtain ⟨b', hb', hw⟩ := hw
        obtain ⟨hwf, hw1⟩ := (hband b' hb').ge hw
        refine ⟨(T.mem_figure_fst_iff _).2 ⟨hne, w, hwf, hw1 ▸ hcube b' hb', rfl⟩, ?_⟩
        rw [e]
        refine ⟨_, ?_, rfl⟩
        show halfLineCoord (halfLineMk (arch b 2)) < 5
        rw [halfLineCoord_mk_of_nonneg (by linarith [two_thirds_le_arch_height b])]
        exact hb5
  · -- the coupons
    intro w hw
    have hw' : w ∈ ((T₁.map ψ hψe).figure).2 := hw
    rw [CobordismGraph.figure_map, hfig₁] at hw'
    obtain ⟨_, ⟨w₀, hw₀, rfl⟩, rfl⟩ := hw'
    rw [disjoint_left]
    rintro _ ⟨y, rfl⟩ ⟨q, hq, e⟩
    have hx : w₀.1 y ∈ G.support := by
      refine Or.inl (Or.inl ?_)
      rw [G.iUnion_chart_image_support_eq]
      exact Or.inr (mem_iUnion₂.2 ⟨w₀, hw₀, y, rfl⟩)
    refine disjoint_left.1 (P.disjoint_coupon w₀ hw₀) (mem_range_self y) ?_
    rcases hkey _ hx q hq e.symm with ⟨b, -, hxe, -⟩ | ⟨-, -, hxe, hu⟩
    · refine ⟨_, ?_, hxe.symm⟩
      show halfLineCoord (halfLineMk ((!₂[0, s b, P.level] : E3) 2)) < _
      rw [halfLineCoord_mk, max_lt_iff]
      simp only [Matrix.cons_val]
      constructor <;> linarith [P.radius_pos, P.clear_pos, P.clear_lt]
    · refine ⟨_, ?_, hxe.symm⟩
      show halfLineCoord (halfLineMk _) < _
      rw [halfLineCoord_mk_of_nonneg hu.1]
      linarith [hu.2]

/-- **Fingers can be pushed down.**  When a ribbon of the colour of a site runs in the component
of the site, a diffeomorphic cobordism has a finger pushed down at the site; it is admissible when
the cobordism is. -/
theorem exists_isPushedDown (W : DecoratedCobordism R S) (hW : W.IsAdmissible) (σ : Site S)
    (hσ : W.HasStrandAt σ.spot.colour σ.spot.pt) :
    ∃ T : DecoratedCobordism R S,
      T.IsAdmissible ∧ T.IsDiffeomorphic W ∧ σ.IsPushedDown T.graph := by
  obtain ⟨T₀, h₀, ⟨P⟩⟩ := exists_placement W σ hσ
  obtain ⟨T, h, hT⟩ := P.exists_isPushedDown
  have hTW := h.trans h₀
  exact ⟨T, hW.of_isDiffeomorphic hTW.symm, hTW, hT⟩

end Finger

end DGGPR

end
