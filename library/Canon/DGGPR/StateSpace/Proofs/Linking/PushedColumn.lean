/-
Fingers seen in a figure are pushed down in some drawing.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.Place
import Canon.DGGPR.StateSpace.Proofs.Linking.ArchGerm
import Canon.DGGPR.StateSpace.Proofs.Linking.CleanMoves
import Canon.DGGPR.StateSpace.Proofs.Linking.ColumnSqueeze

/-!
# Pushed down fingers from figures

When the figure of a graph near the end at a site is the straight ribbons and the arch, the graph
has a drawing with the same figure in which the finger is pushed down.  The middle of the arch is
moved in the cube into a free column, and the window is squeezed onto a core which avoids the
rest of the drawing, so that the whole finger is seen in the column.

## Main results

* `FieldTheoryResults.DGGPR.exists_column`: the column of a long finger.
* `FieldTheoryResults.DGGPR.exists_isPushedDown_of_matchesBelow`: pushed down fingers.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set Filter
open Function Manifold DGGPR DGGPR.Finger

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S : DecoratedSurface C} {W : BordismB R.surface S.surface} {σ : Site S}

/-- These parameters are below `shortTop`. -/
theorem arch_le_shortTop {b : ℝ} (hb : b ^ 2 < 19 / 25) : arch b 2 ≤ shortTop := by
  rw [arch_apply_two]
  exact strictMono_rise.monotone (by linarith)

/-- A column with falling heights is a parametrisation of its points which reverses the
orientation of space. -/
theorem isLocalDiffeomorphAt_windowMap {c : ℝ × ℝ} {w : ℝ} {h : ℝ → ℝ} (hw : 0 < w)
    (hh : ContDiff ℝ ∞ h) (hd : ∀ u, deriv h u < 0) (p : E3) :
    IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (windowMap c w h) p ∧
      (Manifold.Orientation.euclidean 3).PreservesAt spaceReversed (windowMap c w h) p := by
  have h1 := preservesAt_windowMap (c := c) hw hh (hd (p 2))
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun z => (contDiff_windowMap hh).contMDiff.contMDiffAt) ?_, h1⟩
  obtain ⟨A, hA, -⟩ := h1
  rw [show ⇑(mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (windowMap c w h) p) = A from
    funext fun v => (hA v).symm]
  exact A.bijective

/-- **The column of a finger.**  A graph whose figure below `longTop` is the straight ribbons
and the arch has a drawing with the same figure and a column which shows the arch. -/
theorem exists_column (G : CobordismGraph (S := R) (S' := S) W)
    (h : MatchesBelow W G.figure longTop (cleanRibbons σ W longTop)) :
    ∃ T : CobordismGraph (S := R) (S' := S) W, T.figure = G.figure ∧ Nonempty (Column σ T) := by
  have h5 := five_le_shortTop
  have hsm := shortTop_lt_moveTop
  have hml := moveTop_lt_longTop
  have harch0 : arch 0 2 = 2 / 3 := by
    rw [arch_apply_two]
    norm_num
    rw [rise_of_mem ⟨by norm_num, by norm_num⟩]
    norm_num
  obtain ⟨T₁, hne, ρ, κ, r, hr, hfig₁, hcol, hκs, hκd, hgerm⟩ :=
    exists_archGerm (σ := σ) (show arch 0 2 < longTop by linarith) h
  rw [← hfig₁] at h
  obtain ⟨c, w, hh, hw, hhs, hhd, hh0, hhp, hsq, havoid⟩ := exists_column_avoiding T₁.diagram
  set Q := windowMap c w hh with hQ
  have hQs : ContDiff ℝ ∞ Q := contDiff_windowMap hhs
  have hQinj : Function.Injective Q := injective_windowMap (strictAnti_of_deriv_neg hhd).injective
  have hQl := isLocalDiffeomorphAt_windowMap (c := c) hw hhs hhd
  have hQcube : ∀ p : E3, 0 < p 2 → Q p ∈ openCube := fun p hp =>
    ⟨hsq (planePart p), hhp _, hh0 ▸ (strictAnti_of_deriv_neg hhd) hp⟩
  set j := chartWindow σ T₁ hne
  have hcz : Continuous fun p : E3 => p 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  -- the domain of the move in the cube
  set U := openCube \ ⋃ c, T₁.diagram.plaque c '' unitSquare
  have hcube_open : IsOpen openCube :=
    ((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      (isOpen_Ioo.preimage continuous_snd.snd)
  have hUo : IsOpen U := hcube_open.sdiff (isCompact_iUnion fun c =>
    (isCompact_Icc.prod isCompact_Icc).image (T₁.diagram.plaque_contDiff c).continuous).isClosed
  obtain ⟨hκ0, hpt0, hj0, -⟩ := hgerm 0 (by simpa using hr)
  have hN0 : T₁.diagram.strand ρ (κ 0) ∈ T₁.nhd ∧ T₁.diagram.strand ρ (κ 0) ∈ U := by
    have hcube := T₁.diagram.strand_mem_openCube ρ (κ 0) (Ioo_subset_Icc_self hκ0) fun e _ he => by
      cases e <;> simp [level] at he <;> linarith [hκ0.1, hκ0.2]
    refine ⟨T₁.support_subset_nhd
      ⟨T₁.diagram.strand_mem_support ρ (Ioo_subset_Icc_self hκ0), hcube⟩, hcube, fun hm => ?_⟩
    obtain ⟨cp, q, hq, e⟩ := mem_iUnion.1 hm
    obtain ⟨e', -, -, hs, -⟩ :=
      T₁.diagram.strand_plaque ρ cp (κ 0) q (Ioo_subset_Icc_self hκ0) hq e.symm
    cases e' <;> simp [level] at hs <;> linarith [hκ0.1, hκ0.2]
  have hp0 : (0 : ℝ) < arch 0 2 := by linarith
  obtain ⟨-, hjl, -, hjev⟩ := chartWindow_spec (G := T₁) (hne := hne) hp0 hN0.1 hpt0
  obtain ⟨Tax, hTax, hTarch, -⟩ := exists_axisCoordinates
  have hTax0 : Tax 0 = arch 0 := by
    rw [← hTarch 0]
    congr 1
    ext i; fin_cases i <;> simp
  have hgood : ∀ᶠ p in 𝓝 (arch 0), 0 < p 2 ∧ p 2 < shortTop ∧ j p ∈ T₁.nhd ∧
      T₁.chart hne (j p) = σ.outWindow W p ∧ j p ∈ U := by
    filter_upwards [hcz.continuousAt.eventually (Ioi_mem_nhds hp0),
      hcz.continuousAt.eventually (Iio_mem_nhds (show arch 0 2 < shortTop by linarith)), hjev,
      hjl.contMDiffAt.continuousAt.eventually_mem (hUo.mem_nhds (show j (arch 0) ∈ U by
        rw [← hj0]; exact hN0.2))] with p h1 h2 h3 h4
    exact ⟨h1, h2, h3.1, h3.2, h4⟩
  obtain ⟨r₂, hr₂, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((Tax.continuous.continuousAt (x := (0 : E3))).tendsto.eventually
      (show ∀ᶠ p in 𝓝 (Tax 0), _ from hTax0.symm ▸ hgood))
  obtain ⟨β, hβ, hβinj, hβo, hβr, -, hβimg⟩ := exists_ballParam hr₂
  have hgd : ∀ v, 0 < Tax (β v) 2 ∧ Tax (β v) 2 < shortTop ∧ j (Tax (β v)) ∈ T₁.nhd ∧
      T₁.chart hne (j (Tax (β v))) = σ.outWindow W (Tax (β v)) ∧ j (Tax (β v)) ∈ U :=
    fun v => hball _ (hβr v)
  have hjv : ∀ v, IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ j (Tax (β v)) ∧
      (Manifold.Orientation.euclidean 3).PreservesAt spaceReversed j (Tax (β v)) := fun v => by
    obtain ⟨h1, -, h3, h4, -⟩ := hgd v
    obtain ⟨-, h6, h7, -⟩ := chartWindow_spec (G := T₁) (hne := hne) h1 h3 h4
    exact ⟨h6, h7⟩
  have hTβ : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (⇑Tax ∘ β) v ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        (⇑Tax ∘ β) v := fun v =>
    ⟨(hβ v).comp (hg := Tax.isLocalDiffeomorph (β v)),
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _
        (det_fderiv_axisCoordinates_pos hTax (β v))).comp
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hβo v)
        ((Tax.isLocalDiffeomorph _).mdifferentiableAt (by simp))
        ((hβ v).mdifferentiableAt (by simp))⟩
  obtain ⟨g, hgo, ⟨K, hK, hKU, hgK⟩, hg⟩ := exists_diffeomorph_eqOn_ball_of_isPreconnected
    spaceReversed hUo (isPreconnected_cube_sdiff_plaques T₁.diagram)
    (fun x _ => BoundarylessManifold.isInteriorPoint)
    (i := j ∘ (⇑Tax ∘ β)) (i' := Q ∘ (⇑Tax ∘ β))
    (fun v => (hTβ v).1.comp (hg := (hjv v).1))
    (fun a b e => by
      have e' : σ.outWindow W (Tax (β a)) = σ.outWindow W (Tax (β b)) :=
        (hgd a).2.2.2.1.symm.trans ((congrArg (T₁.chart hne) e).trans (hgd b).2.2.2.1)
      exact hβinj (Tax.injective (σ.injOn_outWindow W (hgd a).1.le (hgd b).1.le e')))
    (Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v =>
      Manifold.Orientation.PreservesAt.comp (f := ⇑Tax ∘ β) (hjv v).2 (hTβ v).2
        ((hjv v).1.mdifferentiableAt (by simp))
        ((hTβ v).1.mdifferentiableAt (by simp)))
    (fun v => (hgd v).2.2.2.2)
    (fun v => (hTβ v).1.comp (hg := (hQl _).1))
    (fun a b e => hβinj (Tax.injective (hQinj e)))
    (Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v =>
      Manifold.Orientation.PreservesAt.comp (f := ⇑Tax ∘ β) (hQl _).2 (hTβ v).2
        ((hQl _).1.mdifferentiableAt (by simp))
        ((hTβ v).1.mdifferentiableAt (by simp)))
    (fun v => ⟨hQcube _ (hgd v).1, fun hm => by
      obtain ⟨cp, q, hq, e⟩ := mem_iUnion.1 hm
      exact havoid _ (Or.inr (mem_iUnion.2 ⟨cp, q, hq, e⟩))⟩)
  have hm₁ : T₁.IsDrawingMove g K := ⟨hK, fun x hx => (hKU hx).1,
    fun cp q hq hx => (hKU hx).2 (mem_iUnion.2 ⟨cp, q, hq, rfl⟩), hgK, hgo⟩
  -- a box about the middle of the arch
  obtain ⟨O, hOsub, hOo, hO0⟩ := mem_nhds_iff.1 hβimg
  set B : Set E3 := Tax '' (O ∩ {q | |q 1| < r})
  have hBo : IsOpen B := Tax.toHomeomorph.isOpenMap _ (hOo.inter
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs) continuous_const))
  have hmid : (!₂[0, 0, 2 / 3] : E3) ∈ B := by
    refine ⟨0, ⟨hO0, by simpa using hr⟩, ?_⟩
    have e := axis_eq_core hTax (le_refl (0 : ℝ))
    rw [show (!₂[0, 0, (0 : ℝ)] : E3) = 0 by ext i; fin_cases i <;> simp] at e
    rw [e, rise_of_mem ⟨by norm_num, by norm_num⟩]
    norm_num
  have hB : ∀ p ∈ B, 0 < p 2 ∧ p 2 < shortTop ∧ g (j p) = Q p ∧ j p ∈ T₁.nhd ∧
      T₁.chart hne (j p) = σ.outWindow W p := by
    rintro _ ⟨q, ⟨hqO, -⟩, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hOsub hqO
    obtain ⟨h1, h2, h3, h4, -⟩ := hgd v
    exact ⟨h1, h2, hg v hv, h3, h4⟩
  have hBarch : ∀ b, arch b ∈ B → |b| < r := fun b hb => by
    obtain ⟨q, ⟨-, hq⟩, e⟩ := hb
    obtain rfl : q = !₂[0, b, 0] := Tax.injective (e.trans (hTarch b).symm)
    simpa using hq
  -- a height below which nothing moves
  obtain ⟨δ, hδ, hδ1, hδK⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 / 4 ∧ ∀ p : E3, p 2 < δ → Q p ∉ K := by
    obtain ⟨b, hb, hbK⟩ : ∃ b < (1 : ℝ), ∀ x ∈ K, x.2.2 < b := by
      rcases K.eq_empty_or_nonempty with rfl | hne'
      · exact ⟨0, one_pos, by simp⟩
      obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne' (f := fun x : ℝ × ℝ × ℝ => x.2.2)
        (by fun_prop)
      refine ⟨(1 + x₀.2.2) / 2, by linarith [(hKU hx₀).1.2.2], fun x hx => ?_⟩
      have h1 : x.2.2 ≤ x₀.2.2 := hmax hx
      linarith [(hKU hx₀).1.2.2]
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
      (hhs.continuous.continuousAt.eventually_mem (Ioi_mem_nhds (show b < hh 0 by rwa [hh0])))
    refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), min_le_right _ _,
      fun p hp hK' => (hbK _ hK').not_ge ?_⟩
    show b ≤ hh (p 2)
    rcases le_or_gt (p 2) 0 with h0 | h0
    · have := (strictAnti_of_deriv_neg hhd).antitone h0
      rw [hh0] at this
      linarith
    · exact (hδ' (show dist (p 2) 0 < δ by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos h0]
        exact hp.trans_le (min_le_left _ _))).le
  have hlow : ∀ (r' : Fin T₁.diagram.graph.ribbons), ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : E3, p 2 < δ →
      g (T₁.diagram.strand r' s) ≠ Q p := fun r' s hs p hp e => by
    refine havoid p ?_
    rw [← g.injective (e.trans (hgK _ (hδK p hp)).symm)]
    exact T₁.diagram.strand_mem_support r' hs
  have hgplq : ∀ cp, ∀ q ∈ unitSquare, ∀ p : E3,
      g (T₁.diagram.plaque cp q) = T₁.diagram.plaque cp q ∧ T₁.diagram.plaque cp q ≠ Q p :=
    fun cp q hq p => ⟨hm₁.eq_off _ (hm₁.plaque_notMem cp q hq), fun e =>
      havoid p (e ▸ T₁.diagram.plaque_mem_support cp hq)⟩
  -- the curves of the moved drawing in the column
  have hsupp : IsCompact T₁.diagram.support := by
    refine (isCompact_iUnion fun r' => isCompact_Icc.image
      (T₁.diagram.strand_contDiff r').continuous).union (isCompact_iUnion fun cp => ?_)
    exact (isCompact_Icc.prod isCompact_Icc).image (T₁.diagram.plaque_contDiff cp).continuous
  set F : Set E3 := Q ⁻¹' (g '' T₁.diagram.support)
  have hFc : IsClosed F := (hsupp.image g.continuous).isClosed.preimage hQs.continuous
  set D : Fin T₁.diagram.graph.ribbons → Set ℝ := fun r' =>
    (fun s => g (T₁.diagram.strand r' s)) ⁻¹' range Q
  have hDo : ∀ r', IsOpen (D r') := fun r' => by
    refine IsOpen.preimage (g.continuous.comp (T₁.diagram.strand_contDiff r').continuous) ?_
    exact IsLocalDiffeomorph.isOpen_range fun p => (hQl p).1
  set cv : Fin T₁.diagram.graph.ribbons → ℝ → E3 := fun r' s =>
    invFunOn Q univ (g (T₁.diagram.strand r' s))
  have hcv : ∀ r', ContDiffOn ℝ 1 (cv r') (D r') := fun r' s hs => by
    obtain ⟨p, hp⟩ := hs
    have hinv := contMDiffAt_invFunOn isOpen_univ hQinj.injOn (mem_univ p) (hQl p).1
    rw [hp] at hinv
    exact ((contMDiffAt_iff_contDiffAt.1 (hinv.comp s ((g.contMDiff.contMDiffAt).comp s
      (T₁.diagram.strand_contDiff r').contMDiff.contMDiffAt))).of_le
        (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt
  have hFcv : ∀ p ∈ F, 0 < p 2 → p 2 < 2 / 3 → ∃ r', ∃ s ∈ D r', cv r' s = p := by
    rintro p ⟨x, hx | hx, e⟩ - -
    · obtain ⟨r', s, -, rfl⟩ := mem_iUnion.1 hx
      refine ⟨r', s, ⟨p, e.symm⟩, ?_⟩
      show invFunOn Q univ (g (T₁.diagram.strand r' s)) = p
      rw [e]
      exact hQinj.injOn.leftInvOn_invFunOn (mem_univ p)
    · obtain ⟨cp, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact absurd ((hgplq cp q hq p).1.symm.trans e) (hgplq cp q hq p).2
  -- the squeeze
  set η := min (δ / 4) (1 / 16)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  obtain ⟨φ, hφd, hφfix, -, -, hsqz⟩ := exists_columnSqueeze hη (min_le_right _ _)
  obtain ⟨RA, A, KA, k, hKA, hKAb, hAK, -, hmain, -, ⟨hks, hkd, hksurj⟩, hk, hAacross, hkB⟩ :=
    hsqz δ (by linarith [min_le_left (δ / 4) (1 / 16 : ℝ)]) hδ1 B F hBo hmid hFc _ D hDo cv hcv
      hFcv
  have hφ0 : φ 0 = 0 := hφfix 0 fun h => by linarith [h.1]
  have hφm : StrictMono φ := strictMono_of_deriv_pos hφd
  have hvnn : ∀ p : E3, 0 ≤ p 2 → 0 ≤ vertical φ p 2 := fun p hp => by
    simpa [vertical_apply] using hφ0.symm.trans_le (hφm.monotone hp)
  have hA' : ∀ p ∉ KA, A.symm p = p := fun p hp => by
    conv_lhs => rw [← hAK p hp, A.symm_apply_apply]
  obtain ⟨g₂, hg₂o, hg₂, hg₂fix⟩ := exists_diffeomorph_extend_ball
    (fun p => (hQl p).1) hQinj A.symm hKA hA'
  replace hg₂ : ∀ v, g₂ (Q v) = Q (A.symm v) := hg₂
  set T₂ := T₁.move hm₁
  have hm₂ : T₂.IsDrawingMove g₂ (Q '' KA) :=
    ⟨hKA.image hQs.continuous, image_subset_iff.2 fun p hp =>
        hQcube p (lt_of_lt_of_le (by linarith) (hKAb p hp).1.1),
      fun cp q hq ⟨p, _, e⟩ => by
        have e' : Q p = g (T₁.diagram.plaque cp q) := e
        rw [(hgplq cp q hq p).1] at e'
        exact (hgplq cp q hq p).2 e'.symm, hg₂fix, hg₂o⟩
  set T₃ := T₂.move hm₂
  have hg₂' : ∀ p, g₂.symm (Q p) = Q (A p) := fun p =>
    g₂.injective ((g₂.apply_symm_apply _).trans
      ((congrArg Q (A.symm_apply_apply p)).symm.trans (hg₂ (A p)).symm))
  -- the move of the bordism
  obtain ⟨e, hee, he, he'⟩ := exists_windowExtend σ W A hKA
    (fun p hp => lt_of_lt_of_le (by linarith) (hKAb p hp).1.1) hAK
  obtain ⟨γ, hγe, hγ, hγ'⟩ := exists_collarEquiv W φ hφm (show 0 < η / 4 by linarith)
    (fun t ht => hφfix t fun h => h.1.not_ge ht) (fun t ht => hφfix t fun h => h.2.not_ge ht)
  set Dm := γ.trans e
  have hDe : CGP.IsBordismEquiv W W Dm := hγe.trans hee
  set T := T₃.map Dm.symm hDe.symm
  have hDfig : (T₁.figure.map γ).map e = T₁.figure :=
    map_eq_self_of_move σ (by linarith) hml h γ e φ hφd hφ0
      (fun t ht => hφfix t fun hh' => hh'.2.not_ge ht) hγ hγ' A hKA
      (fun p hp => ⟨lt_of_lt_of_le (by linarith) (hKAb p hp).1.1, (hKAb p hp).1.2⟩) hAK he he'
      (hks.differentiable (by simp)) hkd hksurj hk hAacross
  have hTfig : T.figure = T₁.figure := by
    rw [CobordismGraph.figure_map, CobordismGraph.figure_move, CobordismGraph.figure_move]
    conv_lhs => rw [← hDfig]
    rw [BordismFigure.map_map_eq _ _ _ (γ.mdifferentiable (by simp)) (e.mdifferentiable (by simp)),
      BordismFigure.map_map_eq _ _ _ ((e.mdifferentiable (by simp)).comp
        (γ.mdifferentiable (by simp))) (Dm.symm.mdifferentiable (by simp)),
      show ⇑Dm.symm ∘ (⇑e ∘ ⇑γ) = id from funext Dm.symm_apply_apply]
    exact BordismFigure.map_id_eq _
  have hQh : ∀ p : E3, windowMap c w (hh ∘ φ) p = Q (vertical φ p) := fun p => by
    simp only [hQ, windowMap, planePart_vertical]
    simp [vertical_apply]
  have hDwin : ∀ p : E3, 0 ≤ p 2 →
      Dm (σ.outWindow W p) = σ.outWindow W (A (vertical φ p)) := fun p hp => by
    show e (γ (W.outCollar _)) = _
    rw [hγ, halfLineMap_mk _ hp]
    refine (congrArg e ?_).trans (he _ (hvnn p hp))
    show W.outCollar _ = W.outCollar (_, σ.plane (planePart (vertical φ p)))
    rw [planePart_vertical]
    simp [vertical_apply]
  have hnhd : T.nhd.Nonempty := by
    refine ⟨Q (vertical φ (arch 0)), ?_⟩
    show g.symm (g₂.symm (Q (vertical φ (arch 0)))) ∈ T₁.nhd
    obtain ⟨-, -, h3, h4, -⟩ := hB _ (hkB 0 (by linarith))
    rw [hg₂', hk, ← h3, g.symm_apply_apply]
    exact h4
  refine ⟨T, hTfig.trans hfig₁, ⟨{
    center := c, width := w, width_pos := hw, height := hh ∘ φ
    contDiff_height := hhs.comp φ.contMDiff.contDiff
    deriv_height_neg := fun u => ?_
    height_zero := by rw [Function.comp_apply, hφ0, hh0]
    height_pos := fun u => hhp _
    mem_openSquare := hsq
    nonempty_nhd := hnhd
    eventually_chart := fun b hb => ?_
    ribbon := ρ
    time := κ ∘ k
    contDiff_time := hκs.comp hks
    outward_mul_deriv_time_pos := fun b => ?_
    time_mem := fun b hb => (hgerm _ (hBarch _ (hkB b (arch_le_shortTop hb)))).1
    colour_ribbon := hcol
    strand_time := fun b hb => ?_
    strand_mem := fun r' s hs p hp hsp => ?_
    plaque_ne := fun cp q hq p _ hsp => ?_ }⟩⟩
  · rw [deriv_comp _ (hhs.differentiable (by simp) _)
      (φ.contMDiff.contDiff.differentiable (by simp) _)]
    exact mul_neg_of_neg_of_pos (hhd _) (hφd _)
  · have hb' : arch b 2 ≤ shortTop := by linarith
    have hmem : A (vertical φ (arch b)) ∈ B := by rw [hk]; exact hkB b hb'
    filter_upwards [(A.continuous.comp (vertical φ).continuous).continuousAt.eventually_mem
      (hBo.mem_nhds hmem), hcz.continuousAt.eventually (Ioi_mem_nhds
        (show (0 : ℝ) < arch b 2 by linarith [two_thirds_le_arch_height b]))] with p hp hp0'
    obtain ⟨-, -, h3, h4, h5'⟩ := hB (A (vertical φ p)) hp
    rw [hQh]
    refine ⟨?_, ?_⟩
    · show g.symm (g₂.symm (Q (vertical φ p))) ∈ T₁.nhd
      rw [hg₂', ← h3, g.symm_apply_apply]
      exact h4
    · show Dm.symm (T₁.chart hne (g.symm (g₂.symm (Q (vertical φ p))))) = _
      rw [hg₂', ← h3, g.symm_apply_apply, h5', ← hDwin p (le_of_lt hp0'), Dm.symm_apply_apply]
  · rw [deriv_comp _ (hκs.differentiable (by simp) _) (hks.differentiable (by simp) _),
      ← mul_assoc]
    exact mul_pos (hκd _) (hkd _)
  · have hmem := hkB b (arch_le_shortTop hb)
    obtain ⟨hκb, -, hsj, hfj⟩ := hgerm _ (hBarch _ hmem)
    obtain ⟨-, -, h3, -⟩ := hB _ hmem
    have hpt : g₂ (Q (arch (k b))) = Q (vertical φ (arch b)) := by
      rw [hg₂, ← hk b, A.symm_apply_apply]
    refine ⟨?_, ?_⟩
    · show g₂ (g (T₁.diagram.strand ρ (κ (k b)))) = _
      rw [hQh, hsj, h3, hpt]
    · show fderiv ℝ g₂ (g (T₁.diagram.strand ρ (κ (k b))))
        (fderiv ℝ g (T₁.diagram.strand ρ (κ (k b))) (T₁.diagram.framing ρ (κ (k b)))) = _
      have hdg : ∀ (f : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)) x,
          DifferentiableAt ℝ f x := fun f x => f.contMDiff.contDiff.differentiable (by simp) x
      have hAd : DifferentiableAt ℝ (⇑A ∘ vertical φ) (arch b) :=
        ((A.contDiff.comp (vertical φ).contDiff).differentiable (by simp)) _
      obtain ⟨-, hjd, -, -⟩ := chartWindow_spec (G := T₁) (hne := hne)
        (show (0 : ℝ) < arch (k b) 2 from (hB _ hmem).1) (hB _ hmem).2.2.2.1 (hB _ hmem).2.2.2.2
      have hjd' : DifferentiableAt ℝ j (arch (k b)) :=
        mdifferentiableAt_iff_differentiableAt.1 (hjd.mdifferentiableAt (by simp))
      have e1 : fderiv ℝ g (j (arch (k b))) (fderiv ℝ j (arch (k b)) acrossDir) =
          fderiv ℝ Q (arch (k b)) acrossDir := by
        have hev : ⇑g ∘ j =ᶠ[𝓝 (arch (k b))] Q :=
          eventually_of_mem (hBo.mem_nhds hmem) fun p hp => (hB p hp).2.2.1
        rw [← hev.fderiv_eq, fderiv_comp _ (hdg g _) hjd']
        rfl
      have hwf : windowMap c w (hh ∘ φ) = ⇑g₂ ∘ (Q ∘ (⇑A ∘ vertical φ)) := funext fun p => by
        simp only [Function.comp_apply]
        rw [hQh, hg₂, A.symm_apply_apply]
      rw [hsj, hfj, e1, h3, hwf, fderiv_comp _ (hdg g₂ _) ((hQs.differentiable (by simp) _).comp _
        hAd), fderiv_comp _ (hQs.differentiable (by simp) _) hAd]
      simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, hAacross b, hk b]
  · have hsp' : g₂ (g (T₁.diagram.strand r' s)) = Q (vertical φ p) := hsp.trans (hQh p)
    have hq : g (T₁.diagram.strand r' s) = Q (A (vertical φ p)) := by
      rw [← g₂.symm_apply_apply (g (T₁.diagram.strand r' s)), hsp', hg₂']
    rcases hmain p (by linarith) with hlt | hmem | ⟨hF', -, -⟩
    · exact absurd hq (hlow r' s hs _ hlt)
    · obtain ⟨hpos', hq2, h3, h4, h5'⟩ := hB _ hmem
      have hsj : T₁.diagram.strand r' s = j (A (vertical φ p)) := g.injective (hq.trans h3.symm)
      set z := pushPoint (T₁.chart hne) (T₁.diagram.strand r' s,
        (1 * outward (T₁.diagram.graph.dir r')) • deriv (T₁.diagram.strand r') s,
        (1 : ℝ) • T₁.diagram.framing r' s + (0 : ℝ) • deriv (T₁.diagram.strand r') s,
        T₁.diagram.colouring.ribbon r')
      have hcube : T₁.diagram.strand r' s ∈ openCube := by
        refine T₁.diagram.strand_mem_openCube r' s hs fun e'' hfree hse => ?_
        obtain ⟨top, a', -, -, -, hend⟩ := T₁.diagram.free_end (r', e'') hfree
        have hs2 : (T₁.diagram.strand r' s).2.2 = level top := by
          rw [hse]; exact congrArg (·.2.2) hend.1
        obtain ⟨v, hv, hv'⟩ : ∃ v, v ∈ Metric.closedBall (0 : E3) 1 ∧
            Tax (β v) = A (vertical φ p) := by
          obtain ⟨q', ⟨hqO, -⟩, eq'⟩ := hmem
          obtain ⟨v, hv, rfl⟩ := hOsub hqO
          exact ⟨v, hv, eq'⟩
        have hin : j (A (vertical φ p)) ∈ openCube := (hv' ▸ (hgd v).2.2.2.2).1
        rw [← hsj] at hin
        have := hin.2
        rw [hs2] at this
        cases top <;> simp [level] at this
      have hz : z ∈ T₁.figure.1 := (T₁.mem_figure_fst_iff z).2
        ⟨hne, _, ⟨r', s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hcube, rfl⟩
      have hz1 : z.1 = σ.outWindow W (A (vertical φ p)) := by
        show T₁.chart hne (T₁.diagram.strand r' s) = _
        rw [hsj, h5']
      rcases h.1.subset ⟨hz, (show z.1 ∈ collarBelow W longTop from
        hz1 ▸ (σ.outWindow_mem_iff hpos'.le).2 (by linarith))⟩ with hzs | hzb
      · obtain ⟨m, hm, t, -, hzt⟩ := fst_of_mem_straightRibbons hzs
        exact absurd (congrArg Prod.snd (W.injective_outCollar (hz1.symm.trans hzt)))
          (σ.plane_ne hm _)
      · obtain ⟨b', -, hzb', -⟩ := fst_of_mem_archBand hzb
        have hqb : A (vertical φ p) = arch b' :=
          σ.injOn_outWindow W hpos'.le (le_trans (by norm_num) (two_thirds_le_arch_height b'))
            (hz1.symm.trans hzb')
        obtain ⟨b, rfl⟩ := hksurj b'
        have hpb : p = arch b := (vertical φ).injective (A.injective (hqb.trans (hk b).symm))
        obtain ⟨hκb, -, hjb, -⟩ := hgerm (k b) (hBarch _ (hqb ▸ hmem))
        obtain ⟨hrρ, hst⟩ := T₁.diagram.strand_injective r' ρ s (κ (k b)) hs
          (Ioo_subset_Icc_self hκb) (by rw [hsj, hqb, ← hjb])
        refine ⟨hrρ, b, sq_lt_of_arch_height_lt (hpb ▸ hp), hpb, hst.resolve_right ?_⟩
        rintro ⟨-, h1⟩
        rcases abs_cases (s - κ (k b)) with ⟨e'', -⟩ | ⟨e'', -⟩ <;>
          linarith [hs.1, hs.2, hκb.1, hκb.2]
    · exact absurd ⟨_, T₁.diagram.strand_mem_support r' hs, hq⟩ hF'
  · have e1 : g₂ (g (T₁.diagram.plaque cp q)) = Q (vertical φ p) := hsp.trans (hQh p)
    rw [(hgplq cp q hq p).1] at e1
    have e2 : T₁.diagram.plaque cp q = Q (A (vertical φ p)) := by
      rw [← g₂.symm_apply_apply (T₁.diagram.plaque cp q), e1, hg₂']
    exact (hgplq cp q hq _).2 e2

/-- **A finger seen in the figure is pushed down in some drawing.** -/
theorem exists_isPushedDown_of_matchesBelow (σ : Site S)
    (G : CobordismGraph (S := R) (S' := S) W)
    (h : MatchesBelow W G.figure shortTop (cleanRibbons σ W shortTop)) :
    ∃ T : CobordismGraph (S := R) (S' := S) W, T.figure = G.figure ∧ σ.IsPushedDown T := by
  obtain ⟨γ, a, hγ, ha, hγfix, hstretch⟩ := exists_stretch σ W
  obtain ⟨T₀, hfig₀, ⟨Q⟩⟩ := exists_column (σ := σ) (G.map γ hγ)
    (by rw [G.figure_map γ hγ]; exact hstretch _ h)
  have hfig : (T₀.map γ.symm hγ.symm).figure = G.figure := by
    rw [CobordismGraph.figure_map, hfig₀, CobordismGraph.figure_map,
      BordismFigure.map_map_eq _ _ _ (γ.mdifferentiable (by simp))
        (γ.symm.mdifferentiable (by simp)),
      show ⇑γ.symm ∘ ⇑γ = id from funext γ.symm_apply_apply]
    exact BordismFigure.map_id_eq _
  have h5 : MatchesBelow W (T₀.map γ.symm hγ.symm).figure 5 (cleanRibbons σ W 5) := by
    rw [hfig]
    exact h.clean_mono five_le_shortTop
  refine ⟨T₀.map γ.symm hγ.symm, hfig, ?_, h5.1, h5.2, ⟨{
    center := Q.center, width := Q.width, width_pos := Q.width_pos, height := Q.height
    contDiff_height := Q.contDiff_height, deriv_height_neg := Q.deriv_height_neg
    height_zero := Q.height_zero, height_pos := Q.height_pos, mem_openSquare := Q.mem_openSquare
    nonempty_nhd := Q.nonempty_nhd
    eventually_chart := fun b hb => ?_
    ribbon := Q.ribbon, time := Q.time, contDiff_time := Q.contDiff_time
    outward_mul_deriv_time_pos := Q.outward_mul_deriv_time_pos, time_mem := Q.time_mem
    colour_ribbon := Q.colour_ribbon, strand_time := Q.strand_time, strand_mem := Q.strand_mem
    plaque_ne := Q.plaque_ne }⟩⟩
  · intro q hq
    rw [mem_support_of_matchesBelow h5 hq]
    constructor
    · rintro (⟨z, hz | hz, he⟩ | ⟨-, hy⟩)
      · obtain ⟨m, hm, t, -, ht⟩ := fst_of_mem_straightRibbons hz
        exact Or.inl ⟨m, hm, congrArg Prod.snd (W.injective_outCollar (ht.symm.trans he))⟩
      · obtain ⟨b, -, hzb, -⟩ := fst_of_mem_archBand hz
        exact Or.inr ⟨b, he.symm.trans hzb⟩
      · exact Or.inl hy
    · rintro (⟨m, hm, he⟩ | ⟨b, hb⟩)
      · rcases (halfLineCoord_nonneg q.1).eq_or_lt with h0 | h0
        · exact Or.inr ⟨h0.symm, m, hm, he⟩
        · obtain ⟨z, hz⟩ :=
            coreFigure_nonempty (collarLine W.outCollar true) m (-halfLineCoord q.1)
          refine Or.inl ⟨z, Or.inl (mem_ribbonsOver_iff.2
            ⟨m, hm, _, by simpa [outward] using ⟨h0, hq⟩, hz⟩), ?_⟩
          rw [fst_of_mem_coreFigure hz, collarLine]
          simp [outward, he]
      · have hmem : W.outCollar q ∈ collarBelow W 5 := mem_image_of_mem _ hq
        rw [hb] at hmem
        have hlt : arch b 2 < 5 := (outWindow_arch_mem_iff σ).1 hmem
        exact Or.inl ⟨⟨σ.outWindow W (arch b), _⟩,
          Or.inr ⟨b, hlt, 1, one_pos, 1, one_pos, 0, rfl⟩, hb.symm⟩
  · filter_upwards [Q.eventually_chart b hb,
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).continuousAt.eventually
        (Iio_mem_nhds (show arch b 2 < a by linarith))] with p hp hpa
    refine ⟨hp.1, ?_⟩
    show γ.symm (T₀.chart Q.nonempty_nhd _) = _
    rw [hp.2]
    conv_rhs => rw [← γ.symm_apply_apply (σ.outWindow W p)]
    refine congrArg γ.symm (hγfix _ ?_).symm
    rw [halfLineCoord_mk]
    exact max_lt hpa (by linarith)

end FieldTheoryResults.DGGPR

end
