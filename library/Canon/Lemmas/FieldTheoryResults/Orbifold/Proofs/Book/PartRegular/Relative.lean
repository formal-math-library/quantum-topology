/-
Systems of tetrahedra made regular relative to a closed set.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Regular

/-!
# Regular systems relative to a closed set

An oriented system that is a product with the collars at its free faces, and whose tetrahedra and
sewn charts are smooth over a closed set, is made regular by an isotopy that keeps this set and
the boundary.

Route: the smoothing of a family of charts keeping a closed set
(`DefectTQFT.exists_regular_family`), for the charts of the system alone.

## Main results

* `FieldTheoryResults.Orbifold.exists_regular_relative`: the relative regularisation of a product.
-/

open Set Filter Function Topology Metric DefectTQFT
open DefectTQFT.TetraSystem
open scoped Manifold ContDiff
open BordismB RibbonGraphB

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {P Q : ClosedOrientedManifold 2} {V : BordismB P Q}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- On a short piece of the leg at a free face a product with a collar is smooth. -/
theorem exists_regular_legs (hprod : ∀ a, T.mate a = none → ∃ δ > 0,
    (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
      ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
        T.chart a.1 (inward a.2 u v s) = V.inCollar (Manifold.halfLineMk s, g (u, v))) ∨
    ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
      ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
        T.chart a.1 (inward a.2 u v s) = V.outCollar (Manifold.halfLineMk s, g (u, v))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a, T.mate a = none → ∀ σ, 0 < σ → σ ≤ ε →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (T.chart a.1) (inward a.2 0 0 σ) := by
  refine eventually_all.2 fun a => ?_
  by_cases ha : T.mate a = none
  · obtain ⟨δ, hδ, ⟨g, hg, he⟩ | ⟨g, hg, he⟩⟩ := hprod a ha
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with ε hε _ σ h0 hσ
      exact exists_regular_ray V.isLocalDiffeomorph_inCollar hg a he h0 (hσ.trans_lt hε)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with ε hε _ σ h0 hσ
      exact exists_regular_ray V.isLocalDiffeomorph_outCollar hg a he h0 (hσ.trans_lt hε)
  · exact Eventually.of_forall fun _ h => absurd h ha

/-- Products at the free faces are kept by a map that fixes everything outside a compact set
clear of the boundary. -/
theorem eventually_fixed_faceMap {h : V.carrier ≃ₜ V.carrier} {R : Set V.carrier}
    (hR : IsClosed R) (hfix : ∀ x ∉ R, h x = x)
    (hRB : ∀ x ∈ R, x ∉ (𝓡∂ (2 + 1)).boundary V.carrier) {a : Fin T.card × Fin 4}
    (ha : T.mate a = none) :
    ∃ η > 0, ∀ u v s : ℝ, |u| < η → |v| < η → 0 ≤ s → s < η →
      h (T.chart a.1 (inward a.2 u v s)) = T.chart a.1 (inward a.2 u v s) := by
  have hx : T.faceMap a 0 ∈ Rᶜ := fun hx => hRB _ hx ((T.chart_mem_iff
    (faceDiffeo_mem_openStar a.2 (w := 0) (mem_ball_self (by norm_num)) le_rfl)).2
      ⟨a.2, by rw [bary_faceDiffeo_self]; simp, ha⟩)
  have hev : ∀ᶠ w in 𝓝[{w : ℝ × ℝ × ℝ | 0 ≤ w.2.2}] 0, T.faceMap a w ∈ Rᶜ := by
    have h' := T.continuousOn_faceMap a 0
      ⟨mem_ball_self (by norm_num), (le_refl 0 : (0 : ℝ) ≤ 0)⟩
    exact (continuousWithinAt_inter (ball_mem_nhds 0 (by norm_num)) |>.1
      (inter_comm (ball (0 : ℝ × ℝ × ℝ) (1 / 12)) _ ▸ h')).preimage_mem_nhdsWithin
        (hR.isOpen_compl.mem_nhds hx)
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨η, hη, fun u v s hu hv h0 hs => ?_⟩
  have hw : ((u, v, s) : ℝ × ℝ × ℝ) ∈ ball 0 η := by
    simp [Prod.norm_def, abs_of_nonneg h0, hu, hv, hs]
  have he : T.faceMap a (u, v, s) ∉ R := hsub ⟨hw, h0⟩
  rw [faceMap, faceDiffeo_apply] at he
  exact hfix _ he

/-- **Systems made regular relative to a closed set.**  An oriented system that is a product with
the collars at its free faces and is smooth over the closed set `F`, inside its tetrahedra and near
the centres of the glued faces, becomes regular by an isotopy that keeps `F` and the boundary. -/
theorem exists_regular_relative (hT : T.IsOriented V.orientation)
    (hprod : ∀ a, T.mate a = none → ∃ δ > 0,
      (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          T.chart a.1 (inward a.2 u v s) = V.inCollar (Manifold.halfLineMk s, g (u, v))) ∨
      ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          T.chart a.1 (inward a.2 u v s) = V.outCollar (Manifold.halfLineMk s, g (u, v)))
    {ρ : ℝ} (hρ : 0 < ρ) {F : Set V.carrier} (hF : IsClosed F)
    (hFchart : ∀ t, ∀ p ∈ DualModel.openTetrahedron, T.chart t p ∈ F →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (T.chart t) p)
    (hFsew : ∀ a b, T.mate a = some b → ∀ p ∈ ball (0 : ℝ × ℝ × ℝ) ρ, T.sew a b p ∈ F →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (T.sew a b) p) :
    ∃ (h : V.carrier ≃ₜ V.carrier)
      (hB : h '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier),
      Canon.IsIsotopicToIdRel ((𝓡∂ (2 + 1)).boundary V.carrier ∪ F) h ∧
        (T.map h hB).IsRegular := by
  classical
  set r : ℝ := min ρ (1 / 12)
  have hr0 : 0 < r := lt_min hρ (by norm_num)
  obtain ⟨ε, hεray, hε0, hεr⟩ := ((exists_regular_legs hprod).and
    (eventually_nhdsWithin_of_forall (fun ε (h : (0 : ℝ) < ε) => h) |>.and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
        (lt_min hr0 (show (0 : ℝ) < 1 / 10 by norm_num)))))).exists
  obtain ⟨hεr, hε10⟩ := lt_min_iff.1 hεr
  have hball : ball (0 : ℝ × ℝ × ℝ) r ⊆ ball 0 (1 / 12) := ball_subset_ball (min_le_right _ _)
  let φ : Fin T.card ⊕ {e : (Fin T.card × Fin 4) × (Fin T.card × Fin 4) //
      T.mate e.1 = some e.2} → (ℝ × ℝ × ℝ) → V.carrier :=
    Sum.elim (fun t => T.chart t) fun e => T.sew e.1.1 e.1.2
  let D := Sum.elim (fun _ : Fin T.card => DualModel.openTetrahedron)
    fun _ : {e : (Fin T.card × Fin 4) × (Fin T.card × Fin 4) // T.mate e.1 = some e.2} =>
      ball (0 : ℝ × ℝ × ℝ) r
  let C := Sum.elim (fun _ : Fin T.card =>
      DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Icc (0 : ℝ) (1 - ε))
    fun _ : {e : (Fin T.card × Fin 4) × (Fin T.card × Fin 4) // T.mate e.1 = some e.2} =>
      (fun s : ℝ => ((0 : ℝ), (0 : ℝ), s)) '' Icc (-ε) ε
  set L := ⋃ a ∈ {a | T.mate a = none}, T.legPoint a '' Icc (1 - ε) 1
  have hLc : IsClosed L := (IsCompact.isClosed ((Set.toFinite _).isCompact_biUnion fun a _ =>
    isCompact_Icc.image_of_continuousOn ((T.continuousOn_chart a.1).comp
      (DualModel.contDiff_leg a.2).continuous.continuousOn fun s hs =>
        (exists_piece_coords (leg_mem_piece a.2 ⟨by linarith [hs.1], hs.2⟩)).1)))
  set K := (⋃ i, φ i '' D i) ∩ (F ∪ L)
  have hint : ∀ i, MapsTo (φ i) (D i) ((𝓡∂ (2 + 1)).boundary V.carrier)ᶜ := by
    rintro (t | e)
    · intro p hp hB
      obtain ⟨j, hj, -⟩ := (T.chart_mem_iff (DualModel.openTetrahedron_subset_openStar hp)).1 hB
      exact (hp j).ne' hj
    · exact fun w hw => sew_notMem e.2 (hball hw)
  have hcomp : ∀ i j, ∀ p ∈ D i, ∀ q ∈ D j, φ i p = φ j q →
      SmoothlyRelated (φ i) (φ j) p q := by
    rintro (t | e) (t' | e') p hp q hq he
    exacts [chart_related_chart hp hq he, chart_related_sew hp (hball hq) he,
      (chart_related_sew hq (hball hp) he.symm).symm,
      sew_related_sew e.2 e'.2 (hball hp) (hball hq) he]
  have hleg : ∀ j, ∀ s ∈ Ico (0 : ℝ) 1, DualModel.leg j s ∈ DualModel.openTetrahedron :=
    fun j s hs => DualModel.leg_mem_openTetrahedron j hs
  have hKreg : ∀ i, ∀ p ∈ D i, φ i p ∈ K →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (φ i) p := by
    rintro i p hp ⟨-, hpF | hpL⟩
    · rcases i with t | e
      exacts [hFchart t p hp hpF, hFsew _ _ e.2 p (ball_subset_ball (min_le_left _ _) hp) hpF]
    obtain ⟨a, ha, s, hs, he⟩ := mem_iUnion₂.1 hpL
    have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h1 => hint i hp (by
      rw [← he, h1, legPoint_eq_faceMap a (by norm_num)]
      refine (T.chart_mem_iff (faceDiffeo_mem_openStar a.2
        (w := (0, 0, 17 / 20 * (1 - 1))) (by simp) (by simp))).2 ⟨a.2, ?_, ha⟩
      rw [bary_faceDiffeo_self]
      simp)
    refine (hcomp i (Sum.inl a.1) p hp _ (hleg a.2 s ⟨by linarith [hs.1], hs1⟩)
      he.symm).isLocalDiffeomorphAt ?_
    show IsLocalDiffeomorphAt _ _ _ (T.chart a.1) (DualModel.leg a.2 s)
    rw [leg_eq_inward (by linarith [hs.1])]
    exact hεray a ha _ (by linarith) (by linarith [hs.1])
  obtain ⟨S, R, hRc, hRsub, hS, hSreg⟩ := exists_regular_family φ D
    (by rintro (t | e); exacts [DualModel.isOpen_openTetrahedron, isOpen_ball])
    (by
      rintro (t | e)
      exacts [(T.continuousOn_chart t).mono fun p hp => openTetrahedron_mem_stdSimplex hp,
        (continuousOn_sew e.2).mono hball])
    (by rintro (t | e); exacts [T.injOn_chart t, (injOn_sew e.2).mono hball])
    (fun i p hp => by rw [← ModelWithCorners.compl_boundary]; exact hint i hp) hcomp C
    (by
      rintro (t | e)
      exacts [(isCompact_Icc.prod isCompact_Icc |>.image DualModel.contDiff_square.continuous).union
        (isCompact_iUnion fun j => isCompact_Icc.image (DualModel.contDiff_leg j).continuous),
        isCompact_Icc.image (by fun_prop)])
    (by
      rintro (t | e)
      · refine union_subset ?_ (iUnion_subset fun j => ?_)
        · rintro _ ⟨q, hq, rfl⟩
          exact DualModel.square_mem_openTetrahedron hq
        · rintro _ ⟨s, hs, rfl⟩
          exact hleg j s ⟨hs.1, by linarith [hs.2]⟩
      · rintro _ ⟨s, hs, rfl⟩
        show _ ∈ ball (0 : ℝ × ℝ × ℝ) r
        simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, abs_zero, max_lt_iff]
        exact ⟨hr0, hr0, lt_of_le_of_lt (abs_le.2 ⟨hs.1, hs.2⟩) hεr⟩)
    (K := K)
    (fun x hx => ⟨hx.2, (hF.union hLc).closure_subset (closure_mono inter_subset_right hx.1)⟩)
    inter_subset_left hKreg
  have hBR : ∀ x ∈ R, x ∉ (𝓡∂ (2 + 1)).boundary V.carrier := fun x hxR hx => by
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 (hRsub hxR)
    exact hint i hp hx
  have hFR : (𝓡∂ (2 + 1)).boundary V.carrier ∪ F ⊆ Rᶜ ∪ K := fun x hx => by
    by_cases hxR : x ∈ R
    · rcases hx with hx | hx
      exacts [absurd hx (hBR x hxR), Or.inr ⟨hRsub hxR, Or.inl hx⟩]
    · exact Or.inl hxR
  obtain ⟨H, -, hH⟩ := hS.exists_homotopy
  have hfix : ∀ x ∉ R, S x = x := fun x hx => (H.apply_one x).symm.trans (hH 1 x (Or.inl hx))
  have hSB : S '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier :=
    (image_congr fun x hx => hfix x fun h => hBR x h hx).trans (image_id' _)
  have hor : (T.map S hSB).IsOriented V.orientation :=
    hT.map_of_homotopy S hSB H fun t x hx => (hH t x (hFR (Or.inl hx))).symm ▸ hx
  have hchart : ∀ t, (T.map S hSB).chart t = S ∘ T.chart t := fun t =>
    funext (T.chart_map S hSB t)
  refine ⟨S, hSB, hS.mono hFR, fun t p hp => ?_, fun a b hab => ?_, fun a ha => ?_⟩
  · obtain ⟨hd, hpo⟩ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (S ∘ T.chart t) p ∧
        p ∈ DualModel.openTetrahedron := by
      rcases hp with ⟨q, hq, rfl⟩ | hp
      · exact ⟨hSreg (Sum.inl t) _ (DualModel.square_mem_openTetrahedron hq)
          (Or.inl (Or.inl ⟨q, hq, rfl⟩)), DualModel.square_mem_openTetrahedron hq⟩
      obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hp
      refine ⟨?_, hleg j s hs⟩
      rcases le_or_gt s (1 - ε) with hle | hgt
      · exact hSreg (Sum.inl t) _ (hleg j s hs)
          (Or.inl (Or.inr (mem_iUnion.2 ⟨j, s, ⟨hs.1, hle⟩, rfl⟩)))
      cases hm : T.mate (t, j) with
      | none =>
        exact hSreg (Sum.inl t) _ (hleg j s hs) (Or.inr ⟨mem_iUnion.2 ⟨Sum.inl t, _, hleg j s hs,
          rfl⟩, Or.inr (mem_iUnion₂.2 ⟨(t, j), hm, s, ⟨hgt.le, hs.2.le⟩, rfl⟩)⟩)
      | some b =>
        set σ := 17 / 20 * (1 - s) with hσ
        have hσ0 : 0 ≤ σ := by rw [hσ]; linarith [hs.2]
        have hmem : ((0 : ℝ), (0 : ℝ), -σ) ∈
            (fun s : ℝ => ((0 : ℝ), (0 : ℝ), s)) '' Icc (-ε) ε :=
          ⟨-σ, ⟨by rw [hσ]; linarith, by linarith⟩, rfl⟩
        have hb : ((0 : ℝ), (0 : ℝ), -σ) ∈ ball (0 : ℝ × ℝ × ℝ) r := by
          simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, abs_zero, max_lt_iff,
            abs_neg, abs_of_nonneg hσ0]
          exact ⟨hr0, hr0, by rw [hσ]; linarith⟩
        have he : T.chart t (DualModel.leg j s) = T.sew (t, j) b (0, 0, -σ) := by
          rw [T.sew_of_le (t, j) b (show (-σ : ℝ) ≤ 0 by linarith)]
          show T.chart t _ = T.faceMap (t, j) (0, 0, - -σ)
          rw [neg_neg]
          exact legPoint_eq_faceMap (T := T) (t, j) (t := s) (by linarith [hgt])
        exact ((hcomp (Sum.inl t) (Sum.inr ⟨((t, j), b), hm⟩) _ (hleg j s hs) _ hb he).comp_left
          S).isLocalDiffeomorphAt (hSreg (Sum.inr ⟨((t, j), b), hm⟩) _ hb (Or.inl hmem))
    rw [← hchart t] at hd
    exact ⟨hd, hor.preservesAt t hpo hd⟩
  · have := hSreg (Sum.inr ⟨(a, b), hab⟩) 0 (mem_ball_self hr0)
      (Or.inl ⟨0, ⟨by linarith, by linarith⟩, rfl⟩)
    rwa [show (T.map S hSB).sew a b = S ∘ T.sew a b from funext (T.sew_map S hSB a b)]
  · obtain ⟨δ, hδ, hclause⟩ := hprod a ha
    obtain ⟨η, hη, hS0⟩ :=
      eventually_fixed_faceMap (T := T) hRc.isClosed hfix hBR ha
    refine ⟨min δ η, lt_min hδ hη, ?_⟩
    rcases hclause with ⟨g, hg, he⟩ | ⟨g, hg, he⟩
    · refine Or.inl ⟨g, hg, fun u v s hu hv h0 hs => ?_⟩
      rw [lt_min_iff] at hu hv hs
      refine (T.chart_map S hSB a.1 _).trans ?_
      exact (hS0 u v s hu.2 hv.2 h0 hs.2).trans (he u v s hu.1 hv.1 h0 hs.1)
    · refine Or.inr ⟨g, hg, fun u v s hu hv h0 hs => ?_⟩
      rw [lt_min_iff] at hu hv hs
      refine (T.chart_map S hSB a.1 _).trans ?_
      exact (hS0 u v s hu.2 hv.2 h0 hs.2).trans (he u v s hu.1 hv.1 h0 hs.1)

end FieldTheoryResults.Orbifold
