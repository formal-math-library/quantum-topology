/-
Oriented systems of tetrahedra made regular by isotopies that keep the boundary.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Collar
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Family
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Map
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Transitions

/-!
# Regular systems by isotopy

An oriented system in a bordism whose free faces are smooth in the ends near their barycentres is
carried to a regular one by an isotopy that keeps the boundary.  Finitely many further charts in
the interior, compatible with the system near its dual graph, become smooth by the same isotopy.

## Main results

* `DefectTQFT.TetraSystem.exists_regular_charts`, `DefectTQFT.TetraSystem.exists_regular`.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff
open BordismB RibbonGraphB

noncomputable section

namespace DefectTQFT

namespace TetraSystem

variable {P Q : ClosedOrientedManifold 2} {V : BordismB P Q}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

theorem legPoint_eq_faceMap (a : Fin T.card × Fin 4) {t : ℝ} (ht : 4 / 5 ≤ t) :
    T.legPoint a t = T.faceMap a (0, 0, 17 / 20 * (1 - t)) :=
  congrArg (T.chart a.1) (leg_eq_inward ht)

/-- A product with a collar is smooth on a short piece of the leg. -/
theorem exists_regular_ray {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {c : EuclideanHalfSpace 1 × F → V.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) {g : ℝ × ℝ → F}
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0) (a : Fin T.card × Fin 4) {δ : ℝ}
    (h : ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
      T.chart a.1 (inward a.2 u v s) = c (Manifold.halfLineMk s, g (u, v)))
    {σ : ℝ} (h0 : 0 < σ) (hσ : σ < δ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (T.chart a.1) (inward a.2 0 0 σ) := by
  have hw : ((0 : ℝ), (0 : ℝ), σ) ∈ ball (0 : ℝ × ℝ × ℝ) δ ∩ {w | 0 < w.2.2} := by
    refine ⟨?_, h0⟩
    simp [Prod.norm_def, abs_of_pos h0, h0.trans hσ, hσ]
  have hev : T.chart a.1 ∘ faceDiffeo a.2 =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ), σ)] collarChart c g := by
    filter_upwards [(isOpen_ball.inter (isOpen_lt continuous_const
      (by fun_prop : Continuous fun w : (ℝ × ℝ × ℝ) => w.2.2))).mem_nhds hw] with w hw
    obtain ⟨hb, hp⟩ := hw
    simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs] at hb
    exact h _ _ _ hb.1 hb.2.1 (le_of_lt hp) ((le_abs_self _).trans_lt hb.2.2)
  refine SmoothlyRelated.isLocalDiffeomorphAt (SmoothlyRelated.symm
    (SmoothlyRelated.of_diffeomorph (ψ := T.chart a.1) (faceDiffeo a.2) ?_))
    (isLocalDiffeomorphAt_collarChart hc (p := ((0 : ℝ), (0 : ℝ), σ)) hg h0)
  exact hev.symm

/-- A system that is a product with the collars at its free faces is made regular by an isotopy
that keeps the boundary, together with given charts. -/
theorem exists_regular_of_product (hT : T.IsOriented V.orientation)
    (hprod : ∀ a, T.mate a = none → ∃ δ > 0,
      (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          T.chart a.1 (inward a.2 u v s) = V.inCollar (Manifold.halfLineMk s, g (u, v))) ∨
      ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          T.chart a.1 (inward a.2 u v s) = V.outCollar (Manifold.halfLineMk s, g (u, v)))
    {κ : Type} [Finite κ] (c : κ → (ℝ × ℝ × ℝ) → V.carrier) (U C : κ → Set (ℝ × ℝ × ℝ))
    (hU : ∀ k, IsOpen (U k))
    (hc : ∀ k, ContinuousOn (c k) (U k)) (hcinj : ∀ k, InjOn (c k) (U k))
    (hcint : ∀ k, MapsTo (c k) (U k) ((𝓡∂ (2 + 1)).boundary V.carrier)ᶜ)
    (hC : ∀ k, IsCompact (C k)) (hCU : ∀ k, C k ⊆ U k)
    (O : Fin T.card → Set (ℝ × ℝ × ℝ)) (hO : ∀ t, IsOpen (O t))
    (hpiece : ∀ t, DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1 ⊆ O t)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hchart : ∀ k t, ∀ p ∈ U k, ∀ q ∈ O t ∩ DualModel.openTetrahedron, c k p = T.chart t q →
      SmoothlyRelated (c k) (T.chart t) p q)
    (hsew : ∀ k a b, T.mate a = some b → ∀ p ∈ U k, ∀ q ∈ ball (0 : ℝ × ℝ × ℝ) ρ,
      c k p = T.sew a b q → SmoothlyRelated (c k) (T.sew a b) p q)
    (hself : ∀ k k', ∀ p ∈ U k, ∀ q ∈ U k', c k p = c k' q →
      SmoothlyRelated (c k) (c k') p q) :
    ∃ (h : V.carrier ≃ₜ V.carrier)
      (hB : h '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier),
      Canon.IsIsotopicToIdRel ((𝓡∂ (2 + 1)).boundary V.carrier) h ∧ (T.map h hB).IsRegular ∧
        ∀ k, ∀ p ∈ C k, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (h ∘ c k) p := by
  classical
  -- a common length on the legs
  have hray : ∀ a, ∀ᶠ ε in 𝓝[>] (0 : ℝ), T.mate a = none → ∀ σ, 0 < σ → σ ≤ ε →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (T.chart a.1) (inward a.2 0 0 σ) := fun a => by
    by_cases ha : T.mate a = none
    · obtain ⟨δ, hδ, ⟨g, hg, he⟩ | ⟨g, hg, he⟩⟩ := hprod a ha <;>
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with ε hε _ σ h0 hσ
      · exact exists_regular_ray V.isLocalDiffeomorph_inCollar hg a he h0 (hσ.trans_lt hε)
      · exact exists_regular_ray V.isLocalDiffeomorph_outCollar hg a he h0 (hσ.trans_lt hε)
    · exact Eventually.of_forall fun _ h => absurd h ha
  set r : ℝ := min ρ (1 / 12) with hr
  have hr0 : 0 < r := lt_min hρ (by norm_num)
  obtain ⟨ε, hεray, hε0, hεr⟩ := ((eventually_all.2 hray).and
    (eventually_nhdsWithin_of_forall (fun ε (h : (0 : ℝ) < ε) => h) |>.and
      (mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (lt_min hr0 (show (0 : ℝ) < 1 / 10 by norm_num)))))).exists
  have hεr' : ε < r := lt_of_lt_of_le hεr (min_le_left _ _)
  have hε10 : ε < 1 / 10 := lt_of_lt_of_le hεr (min_le_right _ _)
  have hrball : ball (0 : ℝ × ℝ × ℝ) r ⊆ ball 0 (1 / 12) := ball_subset_ball (min_le_right _ _)
  -- the charts
  let ι := Fin T.card ⊕ {e : (Fin T.card × Fin 4) × (Fin T.card × Fin 4) //
    T.mate e.1 = some e.2} ⊕ κ
  let φ : ι → (ℝ × ℝ × ℝ) → V.carrier :=
    Sum.elim (fun t => T.chart t) (Sum.elim (fun e => T.sew e.1.1 e.1.2) c)
  let D : ι → Set (ℝ × ℝ × ℝ) :=
    Sum.elim (fun t => O t ∩ DualModel.openTetrahedron) (Sum.elim (fun _ => ball 0 r) U)
  let Cs : ι → Set (ℝ × ℝ × ℝ) :=
    Sum.elim (fun _ => DualModel.square '' unitSquare ∪
        ⋃ j, DualModel.leg j '' Icc (0 : ℝ) (1 - ε))
      (Sum.elim (fun _ => (fun s : ℝ => ((0 : ℝ), (0 : ℝ), s)) '' Icc (-ε) ε) C)
  set K : Set V.carrier := ⋃ a ∈ {a | T.mate a = none}, T.legPoint a '' Ico (1 - ε) 1 with hK
  have hint : ∀ i, MapsTo (φ i) (D i) ((𝓡∂ (2 + 1)).boundary V.carrier)ᶜ := by
    rintro (t | e | k)
    · intro p hp hB
      obtain ⟨j, hj, -⟩ := (T.chart_mem_iff
        (DualModel.openTetrahedron_subset_openStar hp.2)).1 hB
      exact (hp.2 j).ne' hj
    · exact fun w hw => sew_notMem e.2 (hrball hw)
    · exact hcint k
  have hcomp : ∀ i j, ∀ p ∈ D i, ∀ q ∈ D j, φ i p = φ j q →
      SmoothlyRelated (φ i) (φ j) p q := by
    rintro (t | e | k) (t' | e' | k') p hp q hq he
    · exact chart_related_chart hp.2 hq.2 he
    · exact chart_related_sew hp.2 (hrball hq) he
    · exact (hchart k' t q hq p hp he.symm).symm
    · exact (chart_related_sew hq.2 (hrball hp) he.symm).symm
    · exact sew_related_sew e.2 e'.2 (hrball hp) (hrball hq) he
    · exact (hsew k' _ _ e.2 q hq p (ball_subset_ball (min_le_left _ _) hp) he.symm).symm
    · exact hchart k t' p hp q hq he
    · exact hsew k _ _ e'.2 p hp q (ball_subset_ball (min_le_left _ _) hq) he
    · exact hself k k' p hp q hq he
  have hleg : ∀ (t : Fin T.card) j, ∀ s ∈ Ico (0 : ℝ) 1,
      DualModel.leg j s ∈ O t ∩ DualModel.openTetrahedron := fun t j s hs =>
    ⟨hpiece t (Or.inr (mem_iUnion.2 ⟨j, s, hs, rfl⟩)), DualModel.leg_mem_openTetrahedron j hs⟩
  have hKD : K ⊆ ⋃ i, φ i '' D i := by
    refine iUnion₂_subset fun a _ => ?_
    rintro _ ⟨s, hs, rfl⟩
    exact mem_iUnion.2 ⟨Sum.inl a.1, _, hleg a.1 a.2 s ⟨by linarith [hs.1], hs.2⟩, rfl⟩
  have hKreg : ∀ i, ∀ p ∈ D i, φ i p ∈ K →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (φ i) p := by
    intro i p hp hpK
    obtain ⟨a, ha, s, hs, he⟩ := mem_iUnion₂.1 hpK
    refine (hcomp i (Sum.inl a.1) p hp _ (hleg a.1 a.2 s ⟨by linarith [hs.1], hs.2⟩)
      he.symm).isLocalDiffeomorphAt ?_
    show IsLocalDiffeomorphAt _ _ _ (T.chart a.1) (DualModel.leg a.2 s)
    rw [leg_eq_inward (by linarith [hs.1])]
    exact hεray a ha _ (by linarith [hs.2]) (by linarith [hs.1])
  have hKcl : closure K ∩ ⋃ i, φ i '' D i ⊆ K := by
    have hcl : closure K ⊆ ⋃ a ∈ {a | T.mate a = none}, T.legPoint a '' Icc (1 - ε) 1 := by
      refine closure_minimal (iUnion₂_mono fun a _ => image_mono Ico_subset_Icc_self)
        (IsCompact.isClosed ((Set.toFinite _).isCompact_biUnion fun a _ =>
          isCompact_Icc.image_of_continuousOn ((T.continuousOn_chart a.1).comp
            (DualModel.contDiff_leg a.2).continuous.continuousOn fun s hs => ?_)))
      exact (exists_piece_coords (leg_mem_piece a.2 ⟨by linarith [hs.1], hs.2⟩)).1
    rintro x ⟨hx, hxD⟩
    obtain ⟨a, ha, s, hs, rfl⟩ := mem_iUnion₂.1 (hcl hx)
    rcases hs.2.lt_or_eq with hlt | rfl
    · exact mem_iUnion₂.2 ⟨a, ha, s, ⟨hs.1, hlt⟩, rfl⟩
    · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 hxD
      refine absurd ?_ (hint i hp)
      rw [he, legPoint_eq_faceMap a (by norm_num)]
      refine (T.chart_mem_iff (faceDiffeo_mem_openStar a.2
        (w := (0, 0, 17 / 20 * (1 - 1))) (by simp) (by simp))).2 ⟨a.2, ?_, ha⟩
      rw [bary_faceDiffeo_self]
      simp
  obtain ⟨S, R, hRc, hRsub, hS, hSreg⟩ := exists_regular_family φ D
    (by
      rintro (t | e | k)
      exacts [(hO t).inter DualModel.isOpen_openTetrahedron, isOpen_ball, hU k])
    (by
      rintro (t | e | k)
      exacts [(T.continuousOn_chart t).mono fun p hp => openTetrahedron_mem_stdSimplex hp.2,
        (continuousOn_sew e.2).mono hrball, hc k])
    (by
      rintro (t | e | k)
      exacts [(T.injOn_chart t).mono inter_subset_right, (injOn_sew e.2).mono hrball, hcinj k])
    (fun i p hp => by rw [← ModelWithCorners.compl_boundary]; exact hint i hp)
    hcomp Cs
    (by
      rintro (t | e | k)
      · exact (isCompact_Icc.prod isCompact_Icc |>.image DualModel.contDiff_square.continuous).union
          (isCompact_iUnion fun j => isCompact_Icc.image (DualModel.contDiff_leg j).continuous)
      · exact isCompact_Icc.image (by fun_prop)
      · exact hC k)
    (by
      rintro (t | e | k)
      · refine union_subset ?_ (iUnion_subset fun j => ?_)
        · rintro _ ⟨q, hq, rfl⟩
          exact ⟨hpiece t (Or.inl ⟨q, hq, rfl⟩), DualModel.square_mem_openTetrahedron hq⟩
        · rintro _ ⟨s, hs, rfl⟩
          exact hleg t j s ⟨hs.1, by linarith [hs.2]⟩
      · rintro _ ⟨s, hs, rfl⟩
        show _ ∈ ball (0 : ℝ × ℝ × ℝ) r
        simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, abs_zero, max_lt_iff]
        exact ⟨hr0, hr0, lt_of_le_of_lt (abs_le.2 ⟨hs.1, hs.2⟩) hεr'⟩
      · exact hCU k)
    hKcl hKD hKreg
  have hBR : (𝓡∂ (2 + 1)).boundary V.carrier ⊆ Rᶜ := fun x hx hxR => by
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 (hRsub hxR)
    exact hint i hp hx
  have hfix : ∀ x ∈ Rᶜ, S x = x := fun x hx => by
    obtain ⟨H, -, hH⟩ := hS.exists_homotopy
    exact (H.apply_one x).symm.trans (hH 1 x (Or.inl hx))
  have hSB : S '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier :=
    (image_congr fun x hx => hfix x (hBR hx)).trans (image_id' _)
  refine ⟨S, hSB, hS.mono fun x hx => Or.inl (hBR hx), ?_,
    fun k p hp => hSreg (Sum.inr (Sum.inr k)) p (hCU k hp) (Or.inl hp)⟩
  have hor : (T.map S hSB).IsOriented V.orientation := by
    obtain ⟨H, -, hH⟩ := hS.exists_homotopy
    exact hT.map_of_homotopy S hSB H fun t x hx => (hH t x (Or.inl (hBR hx))).symm ▸ hx
  have hchartmap : ∀ t, (T.map S hSB).chart t = S ∘ T.chart t := fun t =>
    funext (T.chart_map S hSB t)
  refine ⟨fun t p hp => ?_, fun a b hab => ?_, fun a ha => ?_⟩
  · have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (S ∘ T.chart t) p := by
      rcases hp with hp | hp
      · obtain ⟨q, hq, rfl⟩ := hp
        exact hSreg (Sum.inl t) _
          ⟨hpiece t (Or.inl ⟨q, hq, rfl⟩), DualModel.square_mem_openTetrahedron hq⟩
          (Or.inl (Or.inl ⟨q, hq, rfl⟩))
      obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hp
      rcases le_or_gt s (1 - ε) with hle | hgt
      · exact hSreg (Sum.inl t) _ (hleg t j s hs)
          (Or.inl (Or.inr (mem_iUnion.2 ⟨j, s, ⟨hs.1, hle⟩, rfl⟩)))
      cases hm : T.mate (t, j) with
      | none =>
        exact hSreg (Sum.inl t) _ (hleg t j s hs)
          (Or.inr (mem_iUnion₂.2 ⟨(t, j), hm, s, ⟨hgt.le, hs.2⟩, rfl⟩))
      | some b =>
        set σ := 17 / 20 * (1 - s) with hσ
        have hσ0 : 0 ≤ σ := by rw [hσ]; linarith [hs.2]
        have hσε : σ ≤ ε := by rw [hσ]; linarith [hs.2]
        have hmem : ((0 : ℝ), (0 : ℝ), -σ) ∈
            (fun s : ℝ => ((0 : ℝ), (0 : ℝ), s)) '' Icc (-ε) ε :=
          ⟨-σ, ⟨by linarith, by linarith⟩, rfl⟩
        have hball : ((0 : ℝ), (0 : ℝ), -σ) ∈ ball (0 : ℝ × ℝ × ℝ) r := by
          simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, abs_zero, max_lt_iff,
            abs_neg, abs_of_nonneg hσ0]
          exact ⟨hr0, hr0, hσε.trans_lt hεr'⟩
        have he : T.chart t (DualModel.leg j s) = T.sew (t, j) b (0, 0, -σ) := by
          rw [T.sew_of_le (t, j) b (show (-σ : ℝ) ≤ 0 by linarith)]
          show T.chart t _ = T.faceMap (t, j) (0, 0, - -σ)
          rw [neg_neg]
          exact legPoint_eq_faceMap (T := T) (t, j) (t := s) (by linarith [hgt])
        exact ((hcomp (Sum.inl t) (Sum.inr (Sum.inl ⟨((t, j), b), hm⟩)) _ (hleg t j s hs) _
          hball he).comp_left S).isLocalDiffeomorphAt
            (hSreg (Sum.inr (Sum.inl ⟨((t, j), b), hm⟩)) _ hball (Or.inl hmem))
    have hpo : p ∈ DualModel.openTetrahedron := by
      rcases hp with ⟨q, hq, rfl⟩ | hp
      · exact DualModel.square_mem_openTetrahedron hq
      · obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hp
        exact DualModel.leg_mem_openTetrahedron j hs
    rw [← hchartmap t] at hd
    exact ⟨hd, hor.preservesAt t hpo hd⟩
  · have := hSreg (Sum.inr (Sum.inl ⟨(a, b), hab⟩)) 0 (mem_ball_self hr0)
      (Or.inl ⟨0, ⟨by linarith, by linarith⟩, rfl⟩)
    rwa [show (T.map S hSB).sew a b = S ∘ T.sew a b from funext (T.sew_map S hSB a b)]
  · obtain ⟨δ, hδ, hclause⟩ := hprod a ha
    have hx : T.faceMap a 0 ∈ Rᶜ := hBR ((T.chart_mem_iff (faceDiffeo_mem_openStar a.2
      (w := 0) (mem_ball_self (by norm_num)) le_rfl)).2
        ⟨a.2, by rw [bary_faceDiffeo_self]; simp, ha⟩)
    have hev : ∀ᶠ w in 𝓝[ball (0 : ℝ × ℝ × ℝ) (1 / 12) ∩ {w | 0 ≤ w.2.2}] 0, T.faceMap a w ∈ Rᶜ :=
      (T.continuousOn_faceMap a 0 ⟨mem_ball_self (by norm_num), (le_refl 0 : (0 : ℝ) ≤ 0)⟩)
        (hRc.isClosed.isOpen_compl.mem_nhds hx)
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
    have hS0 : ∀ u v s : ℝ, |u| < min δ (min η (1 / 12)) → |v| < min δ (min η (1 / 12)) →
        0 ≤ s → s < min δ (min η (1 / 12)) →
        (T.map S hSB).chart a.1 (inward a.2 u v s) = T.chart a.1 (inward a.2 u v s) := by
      intro u v s hu hv h0 hs
      simp only [lt_min_iff] at hu hv hs
      have hb : ∀ e, |u| < e → |v| < e → s < e → ((u, v, s) : (ℝ × ℝ × ℝ)) ∈ ball 0 e :=
        fun e h₁ h₂ h₃ =>
        by simp [Prod.norm_def, abs_of_nonneg h0, h₁, h₂, h₃]
      refine (T.chart_map S hSB a.1 _).trans ?_
      have he : T.faceMap a (u, v, s) ∈ Rᶜ :=
        hsub ⟨hb η hu.2.1 hv.2.1 hs.2.1, hb _ hu.2.2 hv.2.2 hs.2.2, h0⟩
      change T.chart a.1 (faceDiffeo a.2 (u, v, s)) ∈ Rᶜ at he
      exact hfix _ he
    refine ⟨min δ (min η (1 / 12)), lt_min hδ (lt_min hη (by norm_num)), ?_⟩
    rcases hclause with ⟨g, hg, he⟩ | ⟨g, hg, he⟩
    · exact Or.inl ⟨g, hg, fun u v s hu hv h0 hs => (hS0 u v s hu hv h0 hs).trans
        (he u v s (hu.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _)) h0
          (hs.trans_le (min_le_left _ _)))⟩
    · exact Or.inr ⟨g, hg, fun u v s hu hv h0 hs => (hS0 u v s hu hv h0 hs).trans
        (he u v s (hu.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _)) h0
          (hs.trans_le (min_le_left _ _)))⟩

/-- **Systems made regular, with charts.**  An oriented system whose free faces are smooth in the
ends near their barycentres becomes regular by an isotopy that keeps the boundary, which also
makes given charts in the interior smooth along compact sets, when these agree smoothly with the
system near its dual graph and with each other. -/
theorem exists_regular_charts (hT : T.IsOriented V.orientation)
    (hfree : ∀ a, T.mate a = none →
      (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (g z)) ∨
      ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart a.1 (inward a.2 z.1 z.2 0) = V.outEnd (g z))
    {κ : Type} [Finite κ] (c : κ → (ℝ × ℝ × ℝ) → V.carrier) (U C : κ → Set (ℝ × ℝ × ℝ))
    (hU : ∀ k, IsOpen (U k))
    (hc : ∀ k, ContinuousOn (c k) (U k)) (hcinj : ∀ k, InjOn (c k) (U k))
    (hcint : ∀ k, MapsTo (c k) (U k) ((𝓡∂ (2 + 1)).boundary V.carrier)ᶜ)
    (hC : ∀ k, IsCompact (C k)) (hCU : ∀ k, C k ⊆ U k)
    (O : Fin T.card → Set (ℝ × ℝ × ℝ)) (hO : ∀ t, IsOpen (O t))
    (hpiece : ∀ t, DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1 ⊆ O t)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hchart : ∀ k t, ∀ p ∈ U k, ∀ q ∈ O t ∩ DualModel.openTetrahedron, c k p = T.chart t q →
      SmoothlyRelated (c k) (T.chart t) p q)
    (hsew : ∀ k a b, T.mate a = some b → ∀ p ∈ U k, ∀ q ∈ ball (0 : ℝ × ℝ × ℝ) ρ,
      c k p = T.sew a b q → SmoothlyRelated (c k) (T.sew a b) p q)
    (hself : ∀ k k', ∀ p ∈ U k, ∀ q ∈ U k', c k p = c k' q →
      SmoothlyRelated (c k) (c k') p q) :
    ∃ (h : V.carrier ≃ₜ V.carrier)
      (hB : h '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier),
      Canon.IsIsotopicToIdRel ((𝓡∂ (2 + 1)).boundary V.carrier) h ∧ (T.map h hB).IsRegular ∧
        ∀ k, ∀ p ∈ C k, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (h ∘ c k) p := by
  obtain ⟨h, hh, hp⟩ := exists_collar_product hfree
  obtain ⟨H, -, hH⟩ := hh.exists_homotopy
  have hfix : ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier, h x = x := fun x hx =>
    (H.apply_one x).symm.trans (hH 1 x hx)
  have hB : h '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier :=
    (image_congr hfix).trans (image_id' _)
  have hchartmap : ∀ t, (T.map h hB).chart t = h ∘ T.chart t := fun t =>
    funext (T.chart_map h hB t)
  have hsewmap : ∀ a b, (T.map h hB).sew a b = h ∘ T.sew a b := fun a b =>
    funext (T.sew_map h hB a b)
  obtain ⟨S, hSB, hS, hreg, hcreg⟩ := exists_regular_of_product (T := T.map h hB)
    (hT.map_of_homotopy h hB H fun t x hx => (hH t x hx).symm ▸ hx)
    (fun a ha => by
      obtain ⟨δ, hδ, ⟨g, hg, he⟩ | ⟨g, hg, he⟩⟩ := hp a ha
      exacts [⟨δ, hδ, Or.inl ⟨g, hg, fun u v s h₁ h₂ h₃ h₄ =>
          (T.chart_map h hB a.1 _).trans (he u v s h₁ h₂ h₃ h₄)⟩⟩,
        ⟨δ, hδ, Or.inr ⟨g, hg, fun u v s h₁ h₂ h₃ h₄ =>
          (T.chart_map h hB a.1 _).trans (he u v s h₁ h₂ h₃ h₄)⟩⟩])
    (fun k => h ∘ c k) U C hU (fun k => h.continuous.comp_continuousOn (hc k))
    (fun k => h.injective.comp_injOn (hcinj k))
    (fun k p hp hb => hcint k hp (by rwa [← h.injective (hfix _ hb)]))
    hC hCU O hO hpiece hρ
    (fun k t p hp q hq e => by
      rw [hchartmap] at e ⊢
      exact (hchart k t p hp q hq (h.injective e)).comp_left h)
    (fun k a b hab p hp q hq e => by
      rw [hsewmap] at e ⊢
      exact (hsew k a b hab p hp q hq (h.injective e)).comp_left h)
    (fun k k' p hp q hq e => (hself k k' p hp q hq (h.injective e)).comp_left h)
  refine ⟨h.trans S, ?_, hh.trans hS, hreg, hcreg⟩
  show (S ∘ h) '' _ = _
  rw [image_comp, hB, hSB]

/-- **Systems made regular.**  An oriented system whose free faces are smooth in the ends near
their barycentres becomes regular by an isotopy that keeps the boundary. -/
theorem exists_regular (hT : T.IsOriented V.orientation)
    (hfree : ∀ a, T.mate a = none →
      (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (g z)) ∨
      ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart a.1 (inward a.2 z.1 z.2 0) = V.outEnd (g z)) :
    ∃ (h : V.carrier ≃ₜ V.carrier)
      (hB : h '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier),
      Canon.IsIsotopicToIdRel ((𝓡∂ (2 + 1)).boundary V.carrier) h ∧ (T.map h hB).IsRegular := by
  obtain ⟨h, hB, hh, hr, -⟩ := exists_regular_charts hT hfree (κ := Empty) Empty.elim Empty.elim
    Empty.elim (fun k => k.elim) (fun k => k.elim) (fun k => k.elim) (fun k => k.elim)
    (fun k => k.elim) (fun k => k.elim) (fun _ => univ) (fun _ => isOpen_univ)
    (fun _ => subset_univ _) one_pos (fun k => k.elim) (fun k => k.elim) (fun k => k.elim)
  exact ⟨h, hB, hh, hr⟩

end TetraSystem

end DefectTQFT
