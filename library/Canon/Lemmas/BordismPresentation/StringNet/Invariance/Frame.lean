import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Straighten
import Canon.Lemmas.BordismPresentation.StringNet.Value.Straight

/-!
# The part of a graph near the sides of a disc

Near the sides a graph with legs consists of a straight stretch at each leg.  A linked move makes
all these stretches point to the centre of the square.

## Main results

* `BordismPresentation.StringNets.exists_rays`: the stretches at the legs.
* `BordismPresentation.StringNets.exists_linked_radial`: they are turned towards the centre.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  [T2Space S] {σ : SurfaceOrientation S} {P : Set S} {h : ℂ → S}

/-- A point of the frontier of the square lies in the square and not in the open square. -/
theorem mem_of_mem_frontier_unitSquare {z : ℂ} (hz : z ∈ frontier unitSquare) :
    z ∈ unitSquare ∧ z ∉ openUnitSquare :=
  ⟨isPiece_unitSquare.frontier_subset hz, fun h => hz.2 (interior_unitSquare ▸ h)⟩

/-- Towards the centre the distance to the sides grows at least half as fast as the parameter. -/
theorem half_mul_le_rimDist {w : ℂ} (hw : w ∈ unitSquare) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t / 2 ≤ rimDist (w + t • (squareCentre - w)) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hw
  refine le_rimDist_of_mem ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.sub_re,
      Complex.sub_im, smul_eq_mul, squareCentre] <;>
    nlinarith [ht.1, ht.2]

/-- **Near the sides a graph with legs is a straight stretch at each leg.** -/
theorem exists_rays {U : Set S} (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ univ h)
    {L : List (Leg C)} (H : HasLegs G.toGraphData h unitSquare L) :
    ∃ (η : ℝ) (u : ℂ → ℂ), 0 < η ∧
      (∀ x ∈ L, ∀ t ∈ Ioc (0 : ℝ) 1, x.point + t • u x.point ∈ openUnitSquare) ∧
      (∀ x ∈ L, ∀ t ∈ Icc (0 : ℝ) 1, h (x.point + t • u x.point) ∈ G.support) ∧
      (∀ v, ∀ y ∈ unitSquare, G.vertex v = h y → η ≤ rimDist y) ∧
      ∀ y ∈ unitSquare, rimDist y < η → h y ∈ G.support →
        ∃ x ∈ L, ∃ t ∈ Icc (0 : ℝ) 1, y = x.point + t • u x.point := by
  have ht := isTransverse_of_hasLegs G hd isPiece_unitSquare
    ⟨_, squareCentre_mem_interior⟩ H
  have hray : ∀ z ∈ L.map Leg.point, ∃ d : ℂ, ∃ r > (0 : ℝ),
      (∀ t ∈ Ioc (0 : ℝ) 1, z + t • d ∈ openUnitSquare) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, h (z + t • d) ∈ G.support) ∧
      ∀ y ∈ unitSquare, dist y z < r → h y ∈ G.support →
        ∃ t ∈ Icc (0 : ℝ) 1, y = z + t • d := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    have hzf := H.mem_frontier x hx
    obtain ⟨e, τ, hτ, he, -⟩ := H.isLegAt x hx
    obtain ⟨d, ς, ε, hε, hς, hgerm⟩ := ht.2.2 e τ hτ x.point hzf he
    obtain ⟨ε', hε', hεε, hεI⟩ : ∃ ε' > 0, ε' ≤ ε ∧ Icc (τ - ε') (τ + ε') ⊆ Ioo 0 1 := by
      refine ⟨min ε (min τ (1 - τ) / 2), lt_min hε (by
        have := lt_min hτ.1 (sub_pos.2 hτ.2); linarith), min_le_left _ _, fun t ht => ?_⟩
      have h1 := min_le_right ε (min τ (1 - τ) / 2)
      have h2 := min_le_left τ (1 - τ)
      have h3 := min_le_right τ (1 - τ)
      have h4 := lt_min hτ.1 (sub_pos.2 hτ.2)
      constructor <;> linarith [ht.1, ht.2]
    let K : Set S := range G.vertex ∪
      ⋃ e', G.edge e' '' (Icc 0 1 \ {t | e' = e ∧ |t - τ| < ε'})
    have hK : IsClosed K := by
      refine (finite_range _).isClosed.union (isClosed_iUnion_of_finite fun e' => ?_)
      refine ((IsCompact.diff isCompact_Icc ?_).image_of_continuousOn
        ((continuousOn_graph_edge G e').mono sdiff_subset)).isClosed
      by_cases hee : e' = e
      · simp only [hee, true_and]
        exact isOpen_lt (by fun_prop) continuous_const
      · simp [hee]
    have hzK : h x.point ∉ K := by
      rintro (⟨v, hv⟩ | hmem)
      · exact H.vertex_ne _ hzf v hv
      · obtain ⟨e', t, ⟨ht', hnot⟩, hte⟩ := mem_iUnion.1 hmem
        obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G hτ ht' (he.trans hte.symm)
        exact hnot ⟨rfl, by simpa using hε'⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1
      (continuousOn_disc hd _ (mem_of_mem_frontier_unitSquare hzf).1 (hK.isOpen_compl.mem_nhds hzK))
    have hpt : ∀ t : ℝ, x.point + t • ((ε' : ℂ) * d) = x.point + ((t * ε' : ℝ) : ℂ) * d :=
      fun t => by rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    refine ⟨(ε' : ℂ) * d, r, hr, fun t ht => ?_, fun t ht => ?_, fun y hy hyr hys => ?_⟩
    · rw [hpt, ← interior_unitSquare]
      exact (hgerm _ ⟨mul_pos ht.1 hε', (mul_le_of_le_one_left hε'.le ht.2).trans hεε⟩).1
    · rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [zero_smul, add_zero, ← he]
        exact .inr (mem_iUnion.2 ⟨e, τ, Ioo_subset_Icc_self hτ, rfl⟩)
      · have hle := mul_le_of_le_one_left hε'.le ht.2
        rw [hpt, ← (hgerm _ ⟨mul_pos ht0 hε', hle.trans hεε⟩).2.1]
        refine .inr (mem_iUnion.2 ⟨e, _, Ioo_subset_Icc_self (hεI ?_), rfl⟩)
        have := mul_pos ht0 hε'
        rcases hς with rfl | rfl <;> constructor <;> linarith
    · have hnK : h y ∉ K := hball ⟨hyr, hy⟩
      rcases hys with hv | hedge
      · exact absurd (Or.inl hv) hnK
      obtain ⟨e', t, ht', hte⟩ := mem_iUnion.1 hedge
      obtain ⟨rfl, hlt⟩ : e' = e ∧ |t - τ| < ε' := by_contra fun hnot =>
        hnK (.inr (mem_iUnion.2 ⟨e', t, ⟨ht', hnot⟩, hte⟩))
      have hinjs := hd.injOn
      rcases eq_or_ne t τ with rfl | htτ
      · refine ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
        rw [zero_smul, add_zero]
        exact hinjs hy (mem_of_mem_frontier_unitSquare hzf).1 (hte.symm.trans he)
      have hs : 0 < |t - τ| / ε' := div_pos (abs_pos.2 (sub_ne_zero.2 htτ)) hε'
      obtain ⟨g1, g2, g3⟩ := hgerm |t - τ| ⟨abs_pos.2 (sub_ne_zero.2 htτ), hlt.le.trans hεε⟩
      have hside : t = τ + ς * |t - τ| := by
        by_contra hne
        refine g3 ⟨y, hy, ?_⟩
        rw [← hte]
        congr 1
        rcases hς with rfl | rfl <;> rcases abs_cases (t - τ) with ⟨e1, -⟩ | ⟨e1, -⟩ <;>
          rw [e1] at hne ⊢ <;> first | linarith | exact absurd (by ring) hne
      refine ⟨|t - τ| / ε', ⟨hs.le, (div_le_one hε').2 hlt.le⟩, ?_⟩
      rw [hpt, div_mul_cancel₀ _ hε'.ne']
      exact hinjs hy (interior_subset g1) (hte.symm.trans ((congrArg _ hside).trans g2))
  choose! u r hr hin hsupp hnear using hray
  let Y : Set ℂ := (unitSquare ∩ h ⁻¹' G.support) \ ⋃ x ∈ L, Metric.ball x.point (r x.point)
  have hY : IsCompact Y := IsCompact.diff (isCompact_unitSquare.of_isClosed_subset
    ((continuousOn_disc hd).preimage_isClosed_of_isClosed isCompact_unitSquare.isClosed
      (isClosed_support G)) inter_subset_left) (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  have hYpos : ∀ y ∈ Y, 0 < rimDist y := fun y hy => rimDist_pos_iff.2 (by
    by_contra hn
    obtain ⟨x, hx, hxy⟩ := H.exists_leg y
      ⟨subset_closure hy.1.1, fun hi => hn (interior_unitSquare ▸ hi)⟩ hy.1.2
    exact hy.2 (mem_iUnion₂.2 ⟨x, hx, hxy ▸ Metric.mem_ball_self
      (hr _ (List.mem_map_of_mem hx))⟩))
  obtain ⟨η₁, hη₁, hYη⟩ : ∃ η > (0 : ℝ), ∀ y ∈ Y, η ≤ rimDist y := by
    rcases Y.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => absurd hy (he ▸ notMem_empty y)⟩
    · obtain ⟨m, hm, hmin⟩ := hY.exists_isMinOn hne isTameFun_rimDist.continuous.continuousOn
      exact ⟨rimDist m, hYpos m hm, fun y hy => hmin hy⟩
  obtain ⟨η₂, hη₂, hvη⟩ := exists_pos_le_of_finite
    (Z := unitSquare ∩ h ⁻¹' range G.vertex) (φ := rimDist)
    (((finite_range G.vertex).image (invFunOn h unitSquare)).subset fun x hx =>
      ⟨h x, hx.2, invFunOn_disc_eq hd hx.1⟩) fun y ⟨hy, v, hv⟩ => rimDist_pos_iff.2 (by
        by_contra hn
        exact H.vertex_ne y ⟨subset_closure hy, fun hi => hn (interior_unitSquare ▸ hi)⟩ v hv)
  refine ⟨min η₁ η₂, u, lt_min hη₁ hη₂, fun x hx => hin _ (List.mem_map_of_mem hx),
    fun x hx => hsupp _ (List.mem_map_of_mem hx),
    fun v y hy hv => (min_le_right _ _).trans (hvη y ⟨hy, v, hv⟩), fun y hy hyη hys => ?_⟩
  by_cases hyY : y ∈ Y
  · exact absurd ((min_le_left η₁ η₂).trans (hYη y hyY)) hyη.not_ge
  · simp only [Y, Set.mem_sdiff, mem_inter_iff, hy, mem_preimage, hys, and_self, true_and, not_not,
      mem_iUnion, Metric.mem_ball] at hyY
    obtain ⟨x, hx, hd'⟩ := hyY
    exact ⟨x, hx, hnear _ (List.mem_map_of_mem hx) y hy hd' hys⟩

variable {M : Type w}

/-- **A linked move turns all first stretches towards the centre.** -/
theorem exists_linked_radial (hd : IsEmbeddedDisc σ univ h) (hP : P.Finite)
    {s : ColouredGraph C σ Pᶜ → M} (hinv : IsMoveInvariant σ P h s) (G : ColouredGraph C σ Pᶜ)
    (hrim : ∀ z ∈ unitSquare, h z ∈ P → z ∈ openUnitSquare)
    {L : List (Leg C)} (H : HasLegs G.toGraphData h unitSquare L) :
    ∃ F : ℂ ≃ₜ ℂ, IsPlaneAut F ∧ Linked s h G (Homeomorph.refl ℂ) F ∧
      (∀ p ∈ punctures h P, h (F.symm p) ∉ G.support) ∧
      ∃ η > (0 : ℝ), (∀ v, ∀ y ∈ unitSquare, discMap h F (G.vertex v) = h y → η ≤ rimDist y) ∧
        (∀ y ∈ unitSquare, rimDist y < η → h (F.symm y) ∈ G.support →
          ∃ x ∈ L, y ∈ segment ℝ x.point squareCentre) ∧
        ∀ x ∈ L, ∀ y ∈ segment ℝ x.point squareCentre, rimDist y < η →
          h (F.symm y) ∈ G.support := by
  classical
  obtain ⟨η, u, hη, hin, hsupp, hvert, hrays⟩ := exists_rays G hd H
  let Z : Finset ℂ := (L.map Leg.point).toFinset
  have hZ : ∀ {z}, z ∈ Z ↔ ∃ x ∈ L, x.point = z := by simp [Z]
  have hZf : ∀ {z}, z ∈ Z → z ∈ unitSquare ∧ z ∉ openUnitSquare := fun hz => by
    obtain ⟨x, hx, rfl⟩ := hZ.1 hz
    exact mem_of_mem_frontier_unitSquare (H.mem_frontier x hx)
  -- small boxes about the legs
  obtain ⟨η₂, hη₂, hpη⟩ := exists_pos_le_of_finite (finite_punctures hd hP) (φ := rimDist)
    fun p hp => rimDist_pos_iff.2 (hrim p hp.1 hp.2)
  obtain ⟨κ, hκ, hsep⟩ := exists_pos_le_of_finite (Z := (↑Z : Set ℂ).offDiag)
    Z.finite_toSet.offDiag (φ := fun q => boxDist q.1 q.2) fun q hq =>
      (boxDist_nonneg _ _).lt_of_ne fun e0 => hq.2.2 (dist_le_zero.1
        ((dist_le_two_mul_boxDist q.2 q.1).trans (by rw [boxDist_comm]; linarith)))
  let R : ℝ := min (min η η₂ / 4) (κ / 2)
  have hR : 0 < R := lt_min (by have := lt_min hη hη₂; linarith) (half_pos hκ)
  have hrim' : ∀ {z}, z ∈ Z → ∀ y, boxDist z y < R → rimDist y < min η η₂ := fun {z} hz y hy => by
    have h1 := isTameFun_rimDist.1.dist_le_mul y z
    rw [rimDist_eq_zero_of_notMem (hZf hz).2, Real.dist_eq, sub_zero,
      abs_of_nonneg (rimDist_nonneg y)] at h1
    have h2 : R ≤ min η η₂ / 4 := min_le_left _ _
    simp only [NNReal.coe_one, one_mul] at h1
    linarith [dist_le_two_mul_boxDist z y, lt_min hη hη₂]
  -- the turns, one leg after another
  suffices hmain : ∀ Z' ⊆ Z, ∃ F : ℂ ≃ₜ ℂ, IsPlaneAut F ∧ Linked s h G (Homeomorph.refl ℂ) F ∧
      (∀ y, (∀ z ∈ Z', R ≤ boxDist z y) → F y = y) ∧
      ∀ z ∈ Z', ∀ᶠ t : ℝ in 𝓝[>] 0, F (z + t • u z) = z + t • (squareCentre - z) by
    obtain ⟨F, hF, hl, hfix, hturn⟩ := hmain Z subset_rfl
    refine ⟨F, hF, hl, fun p hp => ?_, ?_⟩
    · have e : F p = p := hfix p fun z hz => not_lt.1 fun hlt =>
        (hrim' hz p hlt).not_ge ((min_le_right _ _).trans (hpη p hp))
      rw [show F.symm p = p from F.symm_apply_eq.2 e.symm]
      exact fun hmem => (disjoint_support_of_compl G).le_bot ⟨hmem, hp.2⟩
    · have hall : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 ∧ ∀ z ∈ Z,
        F (z + t • u z) = z + t • (squareCentre - z) :=
        Eventually.and ((eventually_le_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono
          nhdsWithin_le_nhds) ((Z.eventually_all).2 hturn)
      obtain ⟨t₀, ht₀, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall
      -- far along the stretches the distance to the sides is bounded below
      let Far : Set ℂ :=
          (fun p : ℂ × ℝ => p.1 + p.2 • u p.1) '' ((↑Z : Set ℂ) ×ˢ Icc (min (t₀ / 2) 1) 1)
      have hFar : IsCompact Far := by
        have : Far = ⋃ z ∈ Z, (fun t : ℝ => z + t • u z) '' Icc (min (t₀ / 2) 1) 1 := by
          ext y; simp [Far, and_assoc]
        rw [this]
        exact Z.finite_toSet.isCompact_biUnion fun z _ => isCompact_Icc.image (by fun_prop)
      obtain ⟨η₃, hη₃, hFη⟩ : ∃ η₃ > (0 : ℝ), ∀ y ∈ F '' Far, η₃ ≤ rimDist y := by
        rcases (F '' Far).eq_empty_or_nonempty with he | hne
        · exact ⟨1, one_pos, fun y hy => absurd hy (he ▸ notMem_empty y)⟩
        obtain ⟨m, hm, hmin⟩ := (hFar.image F.continuous).exists_isMinOn hne
          isTameFun_rimDist.continuous.continuousOn
        refine ⟨rimDist m, rimDist_pos_iff.2 ?_, fun y hy => hmin hy⟩
        obtain ⟨_, ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩, rfl⟩ := hm
        obtain ⟨x, hx, rfl⟩ := hZ.1 hz
        exact hF.isSquareMove.mapsTo F.injective |>.1
          (hin x hx t ⟨lt_of_lt_of_le (lt_min (half_pos (mem_Ioi.1 ht₀)) one_pos) ht.1, ht.2⟩)
      refine ⟨min (min η η₂) (min η₃ (t₀ / 4)),
        lt_min (lt_min hη hη₂) (lt_min hη₃ (by linarith [mem_Ioi.1 ht₀])), fun v y hy hvy => ?_,
        fun y hy hyη hys => ?_, fun x hx y hy hyη => ?_⟩
      · by_cases hq : G.vertex v ∈ h '' unitSquare
        · obtain ⟨y₀, hy₀, hy₀e⟩ := hq
          have h1 := hvert v y₀ hy₀ hy₀e.symm
          rw [← hy₀e, discMap_apply hd _ hy₀, hfix y₀ fun z hz => not_lt.1 fun hlt =>
            ((hrim' hz y₀ hlt).trans_le (min_le_left _ _)).not_ge h1] at hvy
          rw [← hd.injOn hy₀ hy hvy]
          exact ((min_le_left _ _).trans (min_le_left _ _)).trans h1
        · rw [discMap_of_notMem hq] at hvy
          exact absurd ⟨y, hy, hvy.symm⟩ hq
      · set y₀ := F.symm y with hy₀
        have hy₀s : y₀ ∈ unitSquare := hF.symm.mapsTo_unitSquare hy
        have hyy : F y₀ = y := F.apply_symm_apply y
        have hy₀η : rimDist y₀ < η := by
          by_cases hmove : ∀ z ∈ Z, R ≤ boxDist z y₀
          · rw [← hfix y₀ hmove, hyy]
            exact hyη.trans_le ((min_le_left _ _).trans (min_le_left _ _))
          · push Not at hmove
            obtain ⟨z, hz, hzy⟩ := hmove
            exact (hrim' hz y₀ hzy).trans_le (min_le_left _ _)
        obtain ⟨x, hx, t, ht, hyt⟩ := hrays y₀ hy₀s hy₀η hys
        refine ⟨x, hx, ?_⟩
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · rw [zero_smul, add_zero] at hyt
          rw [← hyy, hyt, hF.fixed _ (hZf (hZ.2 ⟨x, hx, rfl⟩)).2]
          exact left_mem_segment ℝ _ _
        by_cases htt : t < t₀
        · obtain ⟨ht1, htz⟩ := hsmall ⟨ht0, htt⟩
          rw [← hyy, hyt, htz _ (hZ.2 ⟨x, hx, rfl⟩), segment_eq_image']
          exact ⟨t, ⟨ht0.le, ht1⟩, rfl⟩
        · refine absurd (hFη y ⟨y₀, ⟨(x.point, t), ⟨hZ.2 ⟨x, hx, rfl⟩, ?_, ht.2⟩, hyt.symm⟩, hyy⟩)
            (hyη.trans_le ((min_le_right _ _).trans (min_le_left _ _))).not_ge
          exact (min_le_left _ _).trans (by linarith [mem_Ioi.1 ht₀])
      · rw [segment_eq_image'] at hy
        obtain ⟨t, ht, rfl⟩ := hy
        have hz := hZ.2 ⟨x, hx, rfl⟩
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simp only [zero_smul, add_zero]
          rw [show F.symm x.point = x.point from
            F.symm_apply_eq.2 (hF.fixed _ (hZf hz).2).symm]
          simpa using hsupp x hx 0 (left_mem_Icc.2 zero_le_one)
        have htt : t < t₀ := by
          have h1 := half_mul_le_rimDist (hZf hz).1 ht
          have h2 := hyη.trans_le ((min_le_right _ _).trans (min_le_right η₃ (t₀ / 4)))
          linarith [mem_Ioi.1 ht₀]
        obtain ⟨-, htz⟩ := hsmall ⟨ht0, htt⟩
        show h (F.symm (x.point + t • (squareCentre - x.point))) ∈ G.support
        rw [← htz _ hz, F.symm_apply_apply]
        exact hsupp x hx t ht
  intro Z'
  induction Z' using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨Homeomorph.refl ℂ, IsPlaneAut.refl, Linked.refl s h G _, fun _ _ => rfl,
      by simp⟩
  | @insert z Z' hzZ ih =>
    intro hsub
    obtain ⟨hz, hsub'⟩ := Finset.insert_subset_iff.1 hsub
    obtain ⟨F, hF, hl, hfix, hturn⟩ := ih hsub'
    obtain ⟨x, hx, rfl⟩ := hZ.1 hz
    have hfar : ∀ z' ∈ Z', ∀ y, boxDist z' y < R → R ≤ boxDist x.point y := fun z' hz' y hy => by
      have h1 := hsep (x.point, z') ⟨hz, hsub' hz', fun e : x.point = z' => hzZ (e ▸ hz')⟩
      have h2 : R ≤ κ / 2 := min_le_right _ _
      have h3 := boxDist_triangle x.point y z'
      rw [boxDist_comm y z'] at h3
      linarith
    have hkeep : ∀ v, ∀ y ∈ unitSquare, discMap h F (G.vertex v) = h y →
        R ≤ boxDist x.point y ∧ y ∉ punctures h P := fun v y hy hvy => by
      by_cases hq : G.vertex v ∈ h '' unitSquare
      · obtain ⟨y₀, hy₀, hy₀e⟩ := hq
        have h1 := hvert v y₀ hy₀ hy₀e.symm
        have hout : ∀ z' ∈ Z, R ≤ boxDist z' y₀ := fun z' hz' => not_lt.1 fun hlt =>
          ((hrim' hz' y₀ hlt).trans_le (min_le_left _ _)).not_ge h1
        rw [← hy₀e, discMap_apply hd _ hy₀, hfix y₀ fun z' hz' => hout z' (hsub' hz')] at hvy
        obtain rfl := hd.injOn hy₀ hy hvy
        refine ⟨hout _ hz, fun hp => ?_⟩
        exact G.vertex_mem v (hy₀e ▸ hp.2)
      · rw [discMap_of_notMem hq] at hvy
        exact absurd ⟨y, hy, hvy.symm⟩ hq
    obtain ⟨F', hF', hl', hfix', hturn'⟩ := exists_linked_turn hd hP hinv G hF
      (w := x.point) (d := u x.point) (e := squareCentre - x.point) (hZf hz).1 (hZf hz).2
      one_pos (hin x hx) (fun t ht => by
        have := (isPiece_unitSquare.convex.combo_self_interior_mem_interior (hZf hz).1
          squareCentre_mem_interior (sub_nonneg.2 ht.2) ht.1 (by ring : (1 - t) + t = 1))
        rw [← interior_unitSquare]
        convert this using 1
        module) hR hkeep
    refine ⟨F.trans F', hF.trans hF', hl.trans hd hP hF hl', fun y hy => ?_, fun z' hz' => ?_⟩
    · rw [Homeomorph.trans_apply, hfix y fun z' hz' => hy z' (Finset.mem_insert_of_mem hz'),
        hfix' y (hy _ (Finset.mem_insert_self _ _))]
    · simp only [Homeomorph.trans_apply]
      have hsm : ∀ z'' ∈ Z, ∀ d : ℂ, ∀ᶠ t : ℝ in 𝓝[>] 0, boxDist z'' (z'' + t • d) < R :=
        fun z'' _ d => (((((isTameFun_boxDist z'').continuous).comp
          (by fun_prop : Continuous fun t : ℝ => z'' + t • d)).tendsto' 0 0
            (by simp [boxDist])).eventually (eventually_lt_nhds hR)).filter_mono nhdsWithin_le_nhds
      rcases Finset.mem_insert.1 hz' with rfl | hz'
      · filter_upwards [hturn', hsm _ hz (u x.point)] with t h1 h2
        rw [hfix _ fun z'' hz'' => not_lt.1 fun hlt => (hfar z'' hz'' _ hlt).not_gt h2, h1]
      · filter_upwards [hturn z' hz', hsm _ (hsub' hz') (squareCentre - z')] with t h1 h2
        rw [h1, hfix' _ (hfar z' hz' _ h2)]

end BordismPresentation.StringNets
