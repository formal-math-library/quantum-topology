/-
Coordinates at the points of the line of the module ribbons.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Boundary
import Canon.Lemmas.DefectTQFT.FRS.Net.SegmentExistence
import Canon.Lemmas.DefectTQFT.FRS.Net.Tail
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.CollarMap
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.DepthChart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Region

/-!
# Coordinates at pushed boundary points

At a pushed boundary point of a star there are positive coordinates whose first one is `1` minus
the depth, in which the inner rays go upwards, as does the boundary against its orientation, and
the line of the collar goes down steeply.

## Main definitions

* `DefectTQFT.FRS.IsBoundaryChart`: these coordinates, with the rays and the line of the collar.

## Main results

* `DefectTQFT.FRS.exists_isBoundaryChart`: they exist in any neighbourhood of the point.
-/

open CategoryTheory MonoidalCategory Set Metric Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc dir polar upper)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- The map `Φ` gives coordinates at the pushed centre of the star `W` on the boundary.

* It is a positive drawing map of a square, the first coordinate is `1` minus the depth.
* The ray `j` is the curve `γ j`, up to the radius `r`, and the net has no other points in the
  square; `up` and `lo` are the halves of the boundary, `up` against its orientation; the others
  go upwards beyond the line, with a slope bounded by `M`.
* The line of the collar is the graph of `g`, which falls with slope at least `1`. -/
structure IsBoundaryChart (P : Model D) (G : Set X.carrier) (W : Disc X.carrier) {n : ℕ}
    (θ : Fin n → ℝ → ℝ) (Φ : Plane → X.carrier) (δ r M : ℝ) (up lo : Fin n)
    (γ : Fin n → ℝ → Plane) (g : ℝ → ℝ) : Prop where
  pos : 0 < δ
  radius : r ∈ Ioc 0 W.radius
  slope : 0 < M
  drawing : IsDrawingMap Φ (chartBox δ)
  positive : ∀ z ∈ chartBox δ, ∀ a b : Plane, 0 < area a b →
    IsPositivePair X.orientation (Φ z) (drawDeriv Φ (chartBox δ) z a)
      (drawDeriv Φ (chartBox δ) z b)
  depth_eq : ∀ z ∈ chartBox δ, P.depth (Φ z) = 1 - z 0
  zero : Φ 0 = P.push W.centrePt
  subset : ∀ z ∈ chartBox δ, Φ z ∈ P.openReach (1 / 2) W.openPart
  near : ∀ y ∈ G, P.push y ∈ Φ '' chartBox δ →
    y = W.centrePt ∨ ∃ j, ∃ ρ ∈ Ioc 0 r, y = W.rayCurve θ j ρ
  ne : up ≠ lo
  ray : ∀ j, γ j 0 = 0 ∧ ContDiffOn ℝ ∞ (γ j) (Icc 0 r) ∧
    ∀ ρ ∈ Icc 0 r, (γ j ρ ∈ chartBox δ → Φ (γ j ρ) = P.push (W.rayCurve θ j ρ)) ∧
      ∀ z ∈ chartBox δ, Φ z = P.push (W.rayCurve θ j ρ) → z = γ j ρ
  upwards : ∀ j, j ≠ lo → ∀ ρ ∈ Icc 0 r, 0 < derivWithin (γ j) (Icc 0 r) ρ 1
  downwards : ∀ ρ ∈ Icc 0 r, derivWithin (γ lo) (Icc 0 r) ρ 1 < 0
  line : ∀ j, j = up ∨ j = lo → ∀ ρ ∈ Icc 0 r,
    γ j ρ 0 = 0 ∧ W.rayCurve θ j ρ ∈ (𝓡∂ 2).boundary X.carrier
  inner : ∀ j, j ≠ up → j ≠ lo → ∀ ρ ∈ Ioc 0 r,
    γ j ρ 0 < 0 ∧ -γ j ρ 0 ≤ M * γ j ρ 1 ∧ W.rayCurve θ j ρ ∈ (𝓡∂ 2).interior X.carrier
  side : ∀ u, (!₂[0, u] : Plane) ∈ chartBox δ →
    (P.proj (Φ !₂[0, u]) = W.centrePt → u = 0) ∧
    ∀ v : TangentSpace (𝓡∂ 2) W.centrePt, IsBoundaryPositive X.orientation W.centrePt v →
      (0 < u → (extChartAt (𝓡∂ 2) W.centrePt (P.proj (Φ !₂[0, u])) 1 -
        extChartAt (𝓡∂ 2) W.centrePt W.centrePt 1) * tangentCoord v 1 < 0) ∧
      (u < 0 → 0 < (extChartAt (𝓡∂ 2) W.centrePt (P.proj (Φ !₂[0, u])) 1 -
        extChartAt (𝓡∂ 2) W.centrePt W.centrePt 1) * tangentCoord v 1)
  collar_smooth : g 0 = 0 ∧ ContDiffOn ℝ ∞ g (Icc 0 δ) ∧
    ∀ t ∈ Icc 0 δ, derivWithin g (Icc 0 δ) t ≤ -1
  collar : ∀ z ∈ chartBox δ, 0 ≤ z 0 → (P.proj (Φ z) = W.centrePt ↔ z 1 = g (z 0))

/-- In a star on the boundary one ray is each half of the boundary line. -/
theorem exists_line_ray {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    {G : Set X} {W : Disc X} {n : ℕ} {θ : Fin n → ℝ → ℝ}
    (h : Net.IsStar G W θ) (hG : (𝓡∂ 2).boundary X ⊆ G) (h0 : W.centre 0 = 0) {e : Plane}
    (he : e 0 = 0) (he1 : ‖e‖ = 1) :
    ∃ j, ∀ ρ ∈ Icc 0 W.radius, dir (θ j ρ) = e := by
  set R := W.radius
  have hR := W.radius_pos
  have hsome : ∀ ρ ∈ Ioc 0 R, ∃ j, dir (θ j ρ) = e := by
    intro ρ hρ
    set z : Plane := W.centre + ρ • e with hz
    have hzd : dist z W.centre = ρ := by
      simp [hz, norm_smul, he1, abs_of_pos hρ.1]
    have hz0 : z 0 = 0 := by simp [hz, h0, he]
    have ht := W.mem_target (mem_closedBall.2 (hzd.le.trans hρ.2)) (show 0 ≤ z 0 from hz0.ge)
    have hsrc : W.coord.symm z ∈ W.chart.source := W.coord_source ▸ W.coord.map_target ht
    have hcar : W.coord.symm z ∈ W.carrier :=
      ⟨hsrc, by rw [mem_preimage, W.coord.right_inv ht]; exact mem_closedBall.2 (hzd.le.trans hρ.2)⟩
    have hb : W.coord.symm z ∈ G := hG ((Net.isBoundaryPoint_iff_zero W.chart hsrc).2 (by
      rw [show W.chart.extend (𝓡∂ 2) (W.coord.symm z) = z from W.coord.right_inv ht, hz0]))
    have hm := (h.mem_iff hcar).1 hb
    rw [W.coord.right_inv ht] at hm
    rcases mem_insert_iff.1 hm with hc | hm
    · exact absurd (by rw [← hzd, hc, dist_self]) hρ.1.ne'
    · obtain ⟨j, σ, hσ, e'⟩ := mem_iUnion.1 hm
      have hσρ : σ = ρ := by
        rw [← hzd, ← e', Net.dist_polar, abs_of_nonneg hσ.1]
      subst hσρ
      exact ⟨j, smul_right_injective Plane hρ.1.ne' (add_left_cancel e')⟩
  obtain ⟨j, hj⟩ := hsome R ⟨hR, le_rfl⟩
  set S : Set ℝ := {ρ | dir (θ j ρ) = e} with hS
  have hSc : IsClosed S := isClosed_eq (Net.continuous_dir.comp (h.continuous j)) continuous_const
  set T : Set ℝ := ⋃ i ∈ {i | i ≠ j}, {ρ | dir (θ i ρ) = e} with hT
  have hTc : IsClosed T := (toFinite _).isClosed_biUnion fun i _ =>
    isClosed_eq (Net.continuous_dir.comp (h.continuous i)) continuous_const
  have hsub : Ioc 0 R ⊆ S := by
    intro ρ hρ
    by_contra hρS
    have hcover : Ioc 0 R ⊆ S ∪ T := fun σ hσ => by
      obtain ⟨i, hi⟩ := hsome σ hσ
      by_cases hij : i = j
      · exact Or.inl (by subst hij; exact hi)
      · exact Or.inr (mem_biUnion hij hi)
    have hρT : ρ ∈ T := (hcover hρ).resolve_left hρS
    obtain ⟨σ, hσ, hσS, hσT⟩ := isPreconnected_closed_iff.1 isPreconnected_Ioc S T hSc hTc hcover
      ⟨R, ⟨hR, le_rfl⟩, hj⟩ ⟨ρ, hρ, hρT⟩
    obtain ⟨i, hij, hi⟩ := mem_iUnion₂.1 hσT
    exact hij (h.separated σ (Ioc_subset_Icc_self hσ) (show dir (θ i σ) = dir (θ j σ) from
      (show dir (θ i σ) = e from hi).trans (show dir (θ j σ) = e from hσS).symm))
  refine ⟨j, fun ρ hρ => ?_⟩
  have := hSc.closure_subset_iff.2 hsub
  rw [closure_Ioc hR.ne] at this
  exact this hρ

/-- A function with positive derivative at the left end is increasing near it. -/
theorem exists_pos_derivWithin {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ f (Icc 0 R)) (h : 0 < derivWithin f (Icc 0 R) 0) :
    ∃ r ∈ Ioc 0 R, ∀ r' ∈ Ioc 0 r, ∀ ρ ∈ Icc 0 r', 0 < derivWithin f (Icc 0 r') ρ := by
  have hc := (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hR) (by simp)) 0
    (left_mem_Icc.2 hR.le)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hc.preimage_mem_nhdsWithin
    (Ioi_mem_nhds h))
  refine ⟨min (ε / 2) R, ⟨lt_min (half_pos hε) hR, min_le_right _ _⟩, fun r' hr' ρ hρ => ?_⟩
  have hρR : ρ ∈ Icc 0 R := ⟨hρ.1, hρ.2.trans (hr'.2.trans (min_le_right _ _))⟩
  have hρε : ρ ∈ ball (0 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hρ.1]
    linarith [hρ.2, hr'.2, min_le_left (ε / 2) R]
  have hd := ((hf.differentiableOn (by simp) ρ hρR).hasDerivWithinAt.mono
    (Icc_subset_Icc_right (hr'.2.trans (min_le_right _ _)))).derivWithin
      (uniqueDiffOn_Icc hr'.1 ρ hρ)
  rw [hd]
  exact hsub ⟨hρε, hρR⟩

set_option maxHeartbeats 1000000 in
-- one long construction, with several changes of coordinates
/-- **Coordinates at a pushed boundary point**, inside a given neighbourhood of it. -/
theorem exists_isBoundaryChart (P : Model D) {G : Set X.carrier}
    (hG : (𝓡∂ 2).boundary X.carrier ⊆ G) {W : Disc X.carrier} {n : ℕ} {θ : Fin n → ℝ → ℝ}
    (h : Net.IsStar G W θ) (hb : W.centrePt ∈ (𝓡∂ 2).boundary X.carrier) {O : Set X.carrier}
    (hO : O ∈ 𝓝 (P.push W.centrePt)) :
    ∃ Φ δ r M up lo γ g, IsBoundaryChart P G W θ Φ δ r M up lo γ g ∧ Φ '' chartBox δ ⊆ O := by
  classical
  set y₀ := W.centrePt with hy₀
  set p := P.push y₀ with hp
  obtain ⟨hp1, hpπ⟩ := P.push_boundary y₀ hb
  have hpi : p ∈ (𝓡∂ 2).interior X.carrier := by
    rw [← ModelWithCorners.compl_boundary]
    intro hpb
    linarith [(P.isCollar.1.eq_zero_iff p).2 hpb]
  have h0 : W.centre 0 = 0 := W.isBoundaryPoint_centrePt_iff.1 hb
  obtain ⟨η, Ψ, hΨ⟩ := exists_isCollarMap X.orientation P.isCollar hb
  -- coordinates with the depth
  have hdneg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun x => -P.depth x :=
    P.isCollar.1.contMDiff.neg
  have hdne : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun x => -P.depth x) p ≠ 0 := by
    obtain ⟨v, hv⟩ := P.exists_mfderiv_depth_neg hp1.le
    intro he
    have h1 := ((P.isCollar.1.contMDiff.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt).neg
    rw [show (fun x => -P.depth x) = -P.depth from rfl, h1.mfderiv] at he
    exact hv.ne (neg_eq_zero.1 (congrArg (fun L => L v) he))
  obtain ⟨δ₁, hδ₁, Φ₁, F₁, V₁, hV₁, hpV₁, hΦ₁, hΦ₁0, hΦ₁V, hF₁V⟩ :=
    exists_adaptedChart hdneg hpi hdne
  have hF₁p : F₁ p = 0 := by
    rw [← hΦ₁0]
    exact (hΦ₁V 0 (zero_mem_chartBox hδ₁)).2
  obtain ⟨σ, hσ, hsign⟩ := hΦ₁.exists_sign X.orientation
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
  -- the rays in these coordinates
  obtain ⟨rK, hrK, hrKW, hrKV⟩ : ∃ rK, 0 < rK ∧ rK ≤ W.radius ∧
      ∀ z ∈ closedBall W.centre rK ∩ upper, P.push (W.coord.symm z) ∈ V₁ := by
    have hd := isDrawingMap_halfDisc P.contMDiff_push P.injective_push P.injective_mfderiv_push
      (W := W) W.radius_pos le_rfl
    have hcK : W.centre ∈ closedBall W.centre W.radius ∩ upper :=
      ⟨mem_closedBall_self W.radius_pos.le, h0.ge⟩
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 ((hd.smooth.continuousOn _ hcK
      ).preimage_mem_nhdsWithin (hV₁.mem_nhds hpV₁))
    refine ⟨min (ε / 2) W.radius, lt_min (half_pos hε) W.radius_pos, min_le_right _ _,
      fun z hz => hsub ⟨mem_ball.2 ?_, mem_closedBall.2 ?_, hz.2⟩⟩
    · linarith [mem_closedBall.1 hz.1, min_le_left (ε / 2) W.radius]
    · exact (mem_closedBall.1 hz.1).trans (min_le_right _ _)
  set K := closedBall W.centre rK ∩ upper with hK
  have hcK : W.centre ∈ K := ⟨mem_closedBall_self hrK.le, h0.ge⟩
  have hdK := isDrawingMap_halfDisc P.contMDiff_push P.injective_push P.injective_mfderiv_push
    (W := W) hrK hrKW
  set Q : Plane → Plane := fun z => F₁ (P.push (W.coord.symm z)) with hQ
  have hKu : UniqueDiffOn ℝ K := hdK.uniqueDiffOn
  have hQs : ContDiffOn ℝ ∞ Q K := fun z hz => contMDiffWithinAt_iff_contDiffWithinAt.1
    ((hF₁V _ (hrKV z hz)).2.2.2.1.comp_contMDiffWithinAt z (hdK.smooth z hz))
  have hQinj : ∀ z ∈ K, Function.Injective (fderivWithin ℝ Q K z) := by
    intro z hz
    have h1 := ((hF₁V _ (hrKV z hz)).2.2.2.1.mdifferentiableAt (by simp)
      ).hasMFDerivAt.comp_hasMFDerivWithinAt z (hdK.hasMFDerivWithinAt hz)
    have h2 := h1.mfderivWithin (hKu z hz).uniqueMDiffWithinAt
    rw [mfderivWithin_eq_fderivWithin] at h2
    rw [show fderivWithin ℝ Q K z = _ from h2]
    exact (hF₁V _ (hrKV z hz)).2.2.2.2.comp (hdK.injective_drawDeriv hz)
  have hQc : Q W.centre = 0 := by
    show F₁ (P.push W.centrePt) = 0
    exact hF₁p
  have hQ0 : ∀ z ∈ K, Q z 0 = 1 - P.depth (P.push (W.coord.symm z)) := fun z hz => by
    rw [(hF₁V _ (hrKV z hz)).2.2.1, hp1]
    ring
  set L := fderivWithin ℝ Q K W.centre with hL
  have hLd : HasFDerivWithinAt Q L K W.centre :=
    (hQs.differentiableOn (by simp) _ hcK).hasFDerivWithinAt
  -- curves from the centre in the half disc
  have hcurve : ∀ a : Plane, 0 ≤ a 0 → ∃ s : ℝ, 0 < s ∧
      (∀ ρ ∈ Icc 0 s, W.centre + ρ • a ∈ K) ∧
      HasDerivWithinAt (fun ρ : ℝ => Q (W.centre + ρ • a)) (L a) (Icc 0 s) 0 := by
    intro a ha
    set s := rK / (‖a‖ + 1) with hs
    have hs0 : 0 < s := by positivity
    have hmem : ∀ ρ ∈ Icc 0 s, W.centre + ρ • a ∈ K := fun ρ hρ => by
      refine ⟨mem_closedBall_iff_norm.2 ?_, show 0 ≤ (W.centre + ρ • a) 0 from ?_⟩
      · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ.1]
        have h1 : ρ * ‖a‖ ≤ s * ‖a‖ := mul_le_mul_of_nonneg_right hρ.2 (norm_nonneg a)
        have h2 : s * (‖a‖ + 1) = rK := by rw [hs]; field_simp
        nlinarith [norm_nonneg a]
      · simp [h0]
        exact mul_nonneg hρ.1 ha
    have hl : HasDerivWithinAt (fun ρ : ℝ => W.centre + ρ • a) a (Icc 0 s) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const a).const_add W.centre).hasDerivWithinAt
        (s := Icc 0 s)
    refine ⟨s, hs0, hmem, ?_⟩
    have h1 : HasFDerivWithinAt Q L K (W.centre + (0 : ℝ) • a) := by simpa using hLd
    exact h1.comp_hasDerivWithinAt (0 : ℝ) hl hmem
  have hL0 : ∀ a : Plane, 0 ≤ a 0 → L a 0 ≤ 0 ∧ (a 0 = 0 → L a 0 = 0) := by
    intro a ha
    obtain ⟨s, hs0, hmem, hd⟩ := hcurve a ha
    set f : ℝ → ℝ := fun ρ => Q (W.centre + ρ • a) 0 with hf
    have hfd : HasDerivWithinAt f (L a 0) (Icc 0 s) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt 0 hd
    have hf0 : f 0 = 0 := by simp [hf, hQc]
    refine ⟨?_, fun ha0 => ?_⟩
    · have hne' : (𝓝[Icc 0 s \ {0}] (0 : ℝ)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        have : Ioc 0 s ⊆ Icc 0 s \ {0} := fun ρ hρ => ⟨Ioc_subset_Icc_self hρ, hρ.1.ne'⟩
        refine closure_mono this ?_
        rw [closure_Ioc hs0.ne]
        exact left_mem_Icc.2 hs0.le
      refine le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.1 hfd) ?_
      · filter_upwards [self_mem_nhdsWithin] with ρ hρ
        have h1 : f ρ ≤ 0 := by
          rw [hf]
          simp only
          rw [hQ0 _ (hmem ρ hρ.1)]
          linarith [P.one_le_depth_push (W.coord.symm (W.centre + ρ • a))]
        rw [slope_def_field, hf0, sub_zero, sub_zero]
        exact div_nonpos_of_nonpos_of_nonneg h1 hρ.1.1
    · have hzero : ∀ ρ ∈ Icc 0 s, f ρ = 0 := fun ρ hρ => by
        rw [hf]
        simp only
        rw [hQ0 _ (hmem ρ hρ)]
        have hsrc : W.coord.symm (W.centre + ρ • a) ∈ W.chart.source := W.coord_source ▸
          W.coord.map_target (W.subset_target (inter_subset_inter_left _
            (closedBall_subset_closedBall hrKW) (hmem ρ hρ)))
        have hbd : W.coord.symm (W.centre + ρ • a) ∈ (𝓡∂ 2).boundary X.carrier := by
          refine (Net.isBoundaryPoint_iff_zero W.chart hsrc).2 ?_
          rw [show W.chart.extend (𝓡∂ 2) (W.coord.symm (W.centre + ρ • a)) = W.centre + ρ • a from
            W.coord.right_inv (W.subset_target (inter_subset_inter_left _
              (closedBall_subset_closedBall hrKW) (hmem ρ hρ)))]
          simp [h0, ha0]
        rw [(P.push_boundary _ hbd).1, sub_self]
      exact ((uniqueDiffOn_Icc hs0) 0 (left_mem_Icc.2 hs0.le)).eq_deriv _ hfd
        ((hasDerivWithinAt_const (0 : ℝ) (Icc 0 s) (0 : ℝ)).congr hzero
          (hzero 0 (left_mem_Icc.2 hs0.le)))
  set e₀ : Plane := EuclideanSpace.single 0 1
  set e₁ : Plane := EuclideanSpace.single 1 1
  have hsplit : ∀ a : Plane, L a 0 = a 0 * L e₀ 0 + a 1 * L e₁ 0 := fun a => by
    have ha : a = a 0 • e₀ + a 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
    conv_lhs => rw [ha]
    simp
  have hLe₁ : L e₁ 0 = 0 := (hL0 e₁ (by simp [e₁])).2 (by simp [e₁])
  have hLe₁1 : L e₁ 1 ≠ 0 := fun e => by
    have h1 : L e₁ = 0 := by ext i; fin_cases i <;> simp [hLe₁, e]
    have h2 := hQinj _ hcK (h1.trans (map_zero L).symm)
    simpa [e₁] using congrArg (fun v : Plane => v 1) h2
  have hLe₀ : L e₀ 0 < 0 := by
    refine lt_of_le_of_ne (hL0 e₀ (by simp [e₀])).1 fun e => ?_
    have h2 : L (e₀ - (L e₀ 1 / L e₁ 1) • e₁) = L 0 := by
      rw [map_zero, map_sub, map_smul]
      ext i
      fin_cases i
      · simp [e, hLe₁]
      · simp [div_mul_cancel₀ _ hLe₁1]
    simpa [e₀, e₁] using congrArg (fun v : Plane => v 0) (hQinj _ hcK h2)
  -- the halves of the boundary
  set τ : ℝ := if 0 < σ * L e₁ 1 then 1 else -1 with hτ
  have hτσ : 0 < τ * (σ * L e₁ 1) := by
    rw [hτ]
    split_ifs with hh
    · linarith
    · have : σ * L e₁ 1 ≠ 0 := mul_ne_zero (by rcases hσ with h | h <;> simp [h]) hLe₁1
      have := lt_of_le_of_ne (not_lt.1 hh) this
      linarith
  have hτ1 : ‖τ • e₁‖ = 1 := by rw [hτ]; split_ifs <;> simp [e₁]
  obtain ⟨up, hup⟩ := exists_line_ray h hG h0 (e := τ • e₁) (by simp [e₁]) hτ1
  obtain ⟨lo, hlo⟩ := exists_line_ray h hG h0 (e := -(τ • e₁)) (by simp [e₁]) (by
    rw [norm_neg]; exact hτ1)
  have hne : up ≠ lo := fun e => by
    have h1 := (hup 0 (left_mem_Icc.2 W.radius_pos.le)).symm.trans
      (e ▸ hlo 0 (left_mem_Icc.2 W.radius_pos.le))
    have h2 : τ • e₁ = 0 := by
      have h3 : (2 : ℝ) • (τ • e₁) = 0 := by rw [two_smul]; nth_rewrite 2 [h1]; exact add_neg_cancel _
      exact (smul_eq_zero.1 h3).resolve_left (by norm_num)
    rw [h2, norm_zero] at hτ1
    exact zero_ne_one hτ1
  set c : Fin n → ℝ → Plane := fun j ρ => Q (polar W.centre ρ (θ j ρ)) with hc
  have hcmaps : ∀ j, MapsTo (fun ρ => polar W.centre ρ (θ j ρ)) (Icc 0 rK) K := fun j ρ hρ => by
    have hm := h.mapsTo_polar j ⟨hρ.1, hρ.2.trans hrKW⟩
    exact ⟨mem_closedBall.2 (by rw [Net.dist_polar, abs_of_nonneg hρ.1]; exact hρ.2), hm.2⟩
  have hpolar : ∀ j, ContDiffOn ℝ ∞ (fun ρ => polar W.centre ρ (θ j ρ)) (Icc 0 rK) := fun j =>
    contDiffOn_const.add (contDiffOn_id.smul (Net.contDiff_dir.comp_contDiffOn
      ((h.smooth j).mono (Icc_subset_Icc_right hrKW))))
  have hcs : ∀ j, ContDiffOn ℝ ∞ (c j) (Icc 0 rK) := fun j => hQs.comp (hpolar j) (hcmaps j)
  have hcd : ∀ j, HasDerivWithinAt (c j) (L (dir (θ j 0))) (Icc 0 rK) 0 := by
    intro j
    have h1 : HasDerivWithinAt (fun ρ => polar W.centre ρ (θ j ρ)) (dir (θ j 0)) (Icc 0 rK) 0 := by
      have hd : DifferentiableWithinAt ℝ (fun ρ => dir (θ j ρ)) (Icc 0 rK) 0 :=
        (((Net.contDiff_dir.comp_contDiffOn ((h.smooth j).mono (Icc_subset_Icc_right hrKW)))
          ).differentiableOn (by simp)) 0 (left_mem_Icc.2 hrK.le)
      simpa [polar] using ((hasDerivWithinAt_id (0 : ℝ) (Icc 0 rK)).smul
        hd.hasDerivWithinAt).const_add W.centre
    have h2 : HasFDerivWithinAt Q L K (polar W.centre 0 (θ j 0)) := by simpa [polar] using hLd
    exact h2.comp_hasDerivWithinAt (0 : ℝ) h1 (hcmaps j)
  have hinner : ∀ j, j ≠ up → j ≠ lo → L (dir (θ j 0)) 0 < 0 := by
    intro j hju hjl
    have hd0 : 0 ≤ dir (θ j 0) 0 := by
      by_contra! hlt
      have hcont : ContinuousAt (fun ρ => dir (θ j ρ) 0) 0 :=
        ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp
          (Net.continuous_dir.comp (h.continuous j))).continuousAt
      obtain ⟨ρ, ⟨hρlt, hρ'⟩, hρ0 : (0 : ℝ) < ρ⟩ := ((((hcont.eventually (gt_mem_nhds hlt)).and
        (eventually_le_nhds hrK)).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      have := (hcmaps j ⟨hρ0.le, hρ'⟩).2
      simp [upper, polar, h0] at this
      simp at hρlt
      nlinarith
    refine lt_of_le_of_ne (hL0 _ hd0).1 fun e => ?_
    have hcos : dir (θ j 0) 0 = 0 := by
      rw [hsplit, hLe₁, mul_zero, add_zero, mul_eq_zero] at e
      exact e.resolve_right hLe₀.ne
    have hR0 : (0 : ℝ) ∈ Icc 0 W.radius := left_mem_Icc.2 W.radius_pos.le
    obtain ⟨i, hi⟩ := Net.exists_lineAngles hcos 0
    have hcases : dir (θ j 0) = τ • e₁ ∨ dir (θ j 0) = -(τ • e₁) := by
      rw [← hi]
      rcases (show τ = 1 ∨ τ = -1 by rw [hτ]; split_ifs <;> simp) with hτ' | hτ' <;>
        fin_cases i <;> simp only [Net.lineAngles, hτ'] <;>
        solve
          | (left; ext i; fin_cases i <;> simp [e₁])
          | (right; ext i; fin_cases i <;> simp [e₁])
    rcases hcases with e' | e'
    · exact hju (h.separated 0 hR0 (show dir (θ j 0) = dir (θ up 0) by rw [hup 0 hR0, e']))
    · exact hjl (h.separated 0 hR0 (show dir (θ j 0) = dir (θ lo 0) by rw [hlo 0 hR0, e']))
  -- the line of the collar in these coordinates
  have hmem1 : ∀ z ∈ collarBox η, z 0 = 1 → z 1 = 0 → Ψ z = p := fun z hz hz0 hz1 => by
    rw [P.eq_push_proj (show P.depth (Ψ z) = 1 by rw [hΨ.depth_eq z hz, hz0]),
      hΨ.proj_line z hz hz1]
  have h10 : (!₂[1, 0] : Plane) ∈ collarBox η := by
    constructor <;> simp [hΨ.pos]
  obtain ⟨ρΨ, hρΨ, hρΨV⟩ : ∃ ρΨ > 0, ∀ z ∈ collarBox η, dist z !₂[1, 0] < ρΨ → Ψ z ∈ V₁ := by
    have := (hΨ.drawing.smooth.continuousOn _ h10).preimage_mem_nhdsWithin
      (hV₁.mem_nhds (by rw [hmem1 _ h10 (by simp) (by simp)]; exact hpV₁))
    obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 this
    exact ⟨ρ, hρ, fun z hz hd => hsub ⟨hd, hz⟩⟩
  set η' := min (ρΨ / 2) (min η 1 / 2) with hη'
  have hη'0 : 0 < η' := lt_min (half_pos hρΨ) (half_pos (lt_min hΨ.pos one_pos))
  have hη'1 : η' < 1 := by linarith [min_le_right (ρΨ / 2) (min η 1 / 2), min_le_right η 1]
  have hη'η : η' < η := by
    linarith [min_le_right (ρΨ / 2) (min η 1 / 2), min_le_left η 1, hΨ.pos]
  have hline : ∀ t ∈ Icc 0 η', (!₂[1 - t, 0] : Plane) ∈ collarBox η ∧ Ψ !₂[1 - t, 0] ∈ V₁ := by
    intro t ht
    have hm : (!₂[1 - t, 0] : Plane) ∈ collarBox η := by
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [hΨ.pos] <;> linarith [ht.1, ht.2, hη'1]
    refine ⟨hm, hρΨV _ hm ?_⟩
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2, min_le_left (ρΨ / 2) (min η 1 / 2)]
  set Bx : Set Plane := collarBox η ∩ ball !₂[1, 0] ρΨ with hBx
  have hBxV : ∀ z ∈ Bx, Ψ z ∈ V₁ := fun z hz => hρΨV z hz.1 hz.2
  have hBxu : UniqueDiffOn ℝ Bx := hΨ.drawing.uniqueDiffOn.inter isOpen_ball
  have hGs : ContDiffOn ℝ ∞ (fun z => F₁ (Ψ z)) Bx := fun z hz =>
    contMDiffWithinAt_iff_contDiffWithinAt.1 ((hF₁V _ (hBxV z hz)).2.2.2.1.comp_contMDiffWithinAt z
      ((hΨ.drawing.smooth z hz.1).mono inter_subset_left))
  have h10' : (!₂[1, 0] : Plane) ∈ Bx := ⟨h10, mem_ball_self hρΨ⟩
  set N := fderivWithin ℝ (fun z => F₁ (Ψ z)) Bx !₂[1, 0] with hN
  have hNd : HasFDerivWithinAt (fun z => F₁ (Ψ z)) N Bx !₂[1, 0] :=
    (hGs.differentiableOn (by simp) _ h10').hasFDerivWithinAt
  have hF₁0 : ∀ z ∈ Bx, F₁ (Ψ z) 0 = 1 - z 0 := fun z hz => by
    rw [(hF₁V _ (hBxV z hz)).2.2.1, hp1, hΨ.depth_eq z hz.1]
    ring
  have hN0 : ∀ a, N a 0 = -a 0 := fun a => by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt
      (!₂[1, 0] : Plane) hNd)
    have h2 : HasFDerivWithinAt (fun z : Plane => 1 - z 0)
        (-(EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ)) Bx !₂[1, 0] :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivWithinAt).const_sub 1
    have h3 := (hBxu _ h10').eq h1 (h2.congr (fun z hz => hF₁0 z hz) (hF₁0 _ h10'))
    simpa using congrArg (fun M : Plane →L[ℝ] ℝ => M a) h3
  have hΨp : Ψ !₂[1, 0] = p := hmem1 _ h10 (by simp) (by simp)
  have hNσ : 0 < σ * area (N e₀) (N e₁) := by
    have hΨd := (hΨ.drawing.hasMFDerivWithinAt h10).mono (inter_subset_left : Bx ⊆ collarBox η)
    have h1 := ((hF₁V _ (hBxV _ h10')).2.2.2.1.mdifferentiableAt (by simp)
      ).hasMFDerivAt.comp_hasMFDerivWithinAt !₂[1, 0] hΨd
    have h2 := h1.mfderivWithin (hBxu _ h10').uniqueMDiffWithinAt
    rw [mfderivWithin_eq_fderivWithin] at h2
    have hNa : ∀ a, N a = mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) F₁ p
        (drawDeriv Ψ (collarBox η) !₂[1, 0] a) := fun a => by
      rw [← hΨp]
      exact congrArg (fun M : Plane →L[ℝ] Plane => M a) h2
    have hback : ∀ a, drawDeriv Φ₁ (chartBox δ₁) 0 (N a) =
        drawDeriv Ψ (collarBox η) !₂[1, 0] a := by
      intro a
      obtain ⟨-, h3⟩ := injective_mfderivWithin_of_left_inverse (F := F₁) (zero_mem_chartBox hδ₁)
        ((isOpen_chartBox δ₁).uniqueDiffWithinAt (zero_mem_chartBox hδ₁))
        ((hΦ₁.smooth 0 (zero_mem_chartBox hδ₁)).mdifferentiableWithinAt (by simp))
        ((hF₁V _ (hΦ₁0.symm ▸ hpV₁)).2.2.2.1.mdifferentiableAt (by simp))
        fun w hw => (hΦ₁V w hw).2
      refine (hF₁V p hpV₁).2.2.2.2 ?_
      have h4 := h3 (N a)
      rw [hΦ₁0] at h4
      exact h4.trans (hNa a)
    have hpos := (hΨ.positive _ h10 e₀ e₁).2 (by simp [area, e₀, e₁])
    rw [hΨp, ← hback e₀, ← hback e₁, ← hΦ₁0] at hpos
    exact (hsign 0 (zero_mem_chartBox hδ₁) _ _).1 hpos
  have hN1 : σ * N e₁ 1 < 0 := by
    simp only [area, hN0] at hNσ
    simp [e₀, e₁] at hNσ ⊢
    linarith
  -- the shear
  set q : ℝ → ℝ := fun t => σ * F₁ (Ψ !₂[1 - t, 0]) 1 with hq
  have hlineBx : ∀ t ∈ Icc 0 η', (!₂[1 - t, 0] : Plane) ∈ Bx := fun t ht => ⟨(hline t ht).1, by
    rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2, min_le_left (ρΨ / 2) (min η 1 / 2)]⟩
  have hqs : ContDiffOn ℝ ∞ q (Icc 0 η') := by
    have h1 : ContDiffOn ℝ ∞ (fun t : ℝ => (!₂[1 - t, 0] : Plane)) (Icc 0 η') := by
      rw [contDiffOn_euclidean]
      intro i
      fin_cases i
      · simpa using contDiffOn_const.sub contDiffOn_id
      · simpa using contDiffOn_const
    exact contDiffOn_const.mul (((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ
      ).contDiff.comp_contDiffOn (hGs.comp h1 hlineBx)))
  set q₀ := derivWithin q (Icc 0 η') 0 with hq₀
  set rest : Finset (Fin n) := Finset.univ.filter fun j => j ≠ up ∧ j ≠ lo with hrest
  set lam : ℝ := |q₀| + 2 + ∑ j ∈ rest, |σ * L (dir (θ j 0)) 1| / (-(L (dir (θ j 0)) 0)) with hlam
  have hlam0 : ∀ j ∈ rest, |σ * L (dir (θ j 0)) 1| / (-(L (dir (θ j 0)) 0)) + 1 < lam ∧
      0 < -(L (dir (θ j 0)) 0) := by
    intro j hj
    obtain ⟨-, hju, hjl⟩ := Finset.mem_filter.1 hj
    refine ⟨?_, neg_pos.2 (hinner j hju hjl)⟩
    have := Finset.single_le_sum (f := fun i => |σ * L (dir (θ i 0)) 1| / (-(L (dir (θ i 0)) 0)))
      (fun i hi => div_nonneg (abs_nonneg _) (neg_nonneg.2
        (hinner i (Finset.mem_filter.1 hi).2.1 (Finset.mem_filter.1 hi).2.2).le)) hj
    simp only at this
    linarith [abs_nonneg q₀]
  have hlamq : q₀ - lam ≤ -2 := by
    have : 0 ≤ ∑ j ∈ rest, |σ * L (dir (θ j 0)) 1| / (-(L (dir (θ j 0)) 0)) :=
      Finset.sum_nonneg fun i hi => div_nonneg (abs_nonneg _) (neg_nonneg.2
        (hinner i (Finset.mem_filter.1 hi).2.1 (Finset.mem_filter.1 hi).2.2).le)
    linarith [le_abs_self q₀]
  -- the final coordinates: `(w 0, σ * w 1 - lam * w 0)` of those of `F₁`
  set S := planeShear σ (-lam) with hS
  set T := planeShear σ (σ * lam) with hT
  have hST : ∀ z, S (T z) = z := fun z => by
    simp only [hS, hT, planeShear_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ext i
    fin_cases i <;> simp
    linear_combination (z 1 + lam * z 0) * hσσ
  have hTS : ∀ z, T (S z) = z := fun z => by
    simp only [hS, hT, planeShear_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ext i
    fin_cases i <;> simp
    linear_combination (z 1) * hσσ
  have hS0 : ∀ z, S z 0 = z 0 := fun z => by simp [hS, planeShear_apply]
  have hS1 : ∀ z, S z 1 = σ * z 1 - lam * z 0 := fun z => by
    simp [hS, planeShear_apply]; ring
  have hT0 : ∀ z, T z 0 = z 0 := fun z => by simp [hT, planeShear_apply]
  set Φ : Plane → X.carrier := fun z => Φ₁ (T z) with hΦ
  set γ : Fin n → ℝ → Plane := fun j ρ => S (c j ρ) with hγ
  set g : ℝ → ℝ := fun t => q t - lam * t with hg
  have hγs : ∀ j, ContDiffOn ℝ ∞ (γ j) (Icc 0 rK) := fun j => S.contDiff.comp_contDiffOn (hcs j)
  have hγd : ∀ j, HasDerivWithinAt (γ j) (S (L (dir (θ j 0)))) (Icc 0 rK) 0 := fun j =>
    S.hasFDerivAt.comp_hasDerivWithinAt 0 (hcd j)
  -- the directions at the centre
  have hsgn : ∀ j, (j ≠ lo → 0 < S (L (dir (θ j 0))) 1) ∧
      (j = lo → S (L (dir (θ j 0))) 1 < 0) := by
    intro j
    have hR0 : (0 : ℝ) ∈ Icc 0 W.radius := left_mem_Icc.2 W.radius_pos.le
    have hLτ : σ * L (τ • e₁) 1 - lam * L (τ • e₁) 0 = τ * (σ * L e₁ 1) := by
      simp [hLe₁]; ring
    refine ⟨fun hjl => ?_, fun hjl => ?_⟩
    · by_cases hju : j = up
      · rw [hju, hS1, hup 0 hR0, hLτ]
        exact hτσ
      · have hj : j ∈ rest := by simp [hrest, hju, hjl]
        obtain ⟨h1, h2⟩ := hlam0 j hj
        rw [hS1]
        have h3 : |σ * L (dir (θ j 0)) 1| + -(L (dir (θ j 0)) 0) <
            lam * -(L (dir (θ j 0)) 0) := by
          have := mul_lt_mul_of_pos_right h1 h2
          rwa [add_mul, div_mul_cancel₀ _ h2.ne', one_mul] at this
        nlinarith [neg_abs_le (σ * L (dir (θ j 0)) 1)]
    · rw [hjl, hS1, hlo 0 hR0]
      have : L (-(τ • e₁)) = -L (τ • e₁) := map_neg L _
      rw [this]
      simp only [PiLp.neg_apply]
      linarith [hLτ]
  -- radii at which these directions persist
  have hev : ∀ j, ∃ rj ∈ Ioc 0 rK, ∀ r' ∈ Ioc 0 rj, ∀ ρ ∈ Icc 0 r',
      (j ≠ lo → 0 < derivWithin (γ j) (Icc 0 r') ρ 1) ∧
      (j = lo → derivWithin (γ j) (Icc 0 r') ρ 1 < 0) := by
    intro j
    have hcomp : ∀ r' ∈ Ioc 0 rK, ∀ ρ ∈ Icc 0 r',
        derivWithin (fun ρ => γ j ρ 1) (Icc 0 r') ρ = derivWithin (γ j) (Icc 0 r') ρ 1 :=
      fun r' hr' ρ hρ => ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
        |>.comp_hasDerivWithinAt ρ ((((hγs j).mono (Icc_subset_Icc_right hr'.2)
          ).differentiableOn (by simp) ρ hρ).hasDerivWithinAt)).derivWithin
            (uniqueDiffOn_Icc hr'.1 ρ hρ)
    have hat : derivWithin (fun ρ => γ j ρ 1) (Icc 0 rK) 0 = S (L (dir (θ j 0))) 1 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt 0
        (hγd j)).derivWithin (uniqueDiffOn_Icc hrK 0 (left_mem_Icc.2 hrK.le))
    have h1s : ContDiffOn ℝ ∞ (fun ρ => γ j ρ 1) (Icc 0 rK) :=
      (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.comp_contDiffOn (hγs j)
    by_cases hj : j = lo
    · obtain ⟨rj, hrj, hpos⟩ := exists_pos_derivWithin hrK h1s.neg (by
        rw [derivWithin.fun_neg, hat]
        linarith [(hsgn j).2 hj])
      refine ⟨rj, hrj, fun r' hr' ρ hρ => ⟨fun hne => absurd hj hne, fun _ => ?_⟩⟩
      have := hpos r' hr' ρ hρ
      rw [derivWithin.fun_neg, hcomp r' ⟨hr'.1, hr'.2.trans hrj.2⟩ ρ hρ] at this
      linarith
    · obtain ⟨rj, hrj, hpos⟩ := exists_pos_derivWithin hrK h1s (hat ▸ (hsgn j).1 hj)
      refine ⟨rj, hrj, fun r' hr' ρ hρ => ⟨fun _ => ?_, fun he => absurd he hj⟩⟩
      rw [← hcomp r' ⟨hr'.1, hr'.2.trans hrj.2⟩ ρ hρ]
      exact hpos r' hr' ρ hρ
  -- the slopes of the inner rays
  set M : ℝ := 1 + ∑ j, |L (dir (θ j 0)) 0| / |S (L (dir (θ j 0))) 1| with hM
  have hM0 : 0 < M := by
    have : 0 ≤ ∑ j, |L (dir (θ j 0)) 0| / |S (L (dir (θ j 0))) 1| :=
      Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hev' : ∀ j, ∃ rj ∈ Ioc 0 rK, j ≠ up → j ≠ lo →
      ∀ ρ ∈ Ioc 0 rj, γ j ρ 0 < 0 ∧ -γ j ρ 0 ≤ M * γ j ρ 1 := by
    intro j
    by_cases hju : j = up
    · exact ⟨rK, ⟨hrK, le_rfl⟩, fun h _ => absurd hju h⟩
    by_cases hjl : j = lo
    · exact ⟨rK, ⟨hrK, le_rfl⟩, fun _ h => absurd hjl h⟩
    have hpos := (hsgn j).1 hjl
    have h0s : ContDiffOn ℝ ∞ (fun ρ => γ j ρ 0) (Icc 0 rK) :=
      (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.comp_contDiffOn (hγs j)
    have h1s : ContDiffOn ℝ ∞ (fun ρ => γ j ρ 1) (Icc 0 rK) :=
      (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.comp_contDiffOn (hγs j)
    have hd0 : HasDerivWithinAt (fun ρ => γ j ρ 0) (L (dir (θ j 0)) 0) (Icc 0 rK) 0 := by
      rw [← hS0 (L (dir (θ j 0)))]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt 0 (hγd j)
    have hd1 : HasDerivWithinAt (fun ρ => γ j ρ 1) (S (L (dir (θ j 0))) 1) (Icc 0 rK) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt 0 (hγd j)
    have hu := uniqueDiffOn_Icc hrK 0 (left_mem_Icc.2 hrK.le)
    obtain ⟨r₁, hr₁, hp₁⟩ := exists_pos_derivWithin hrK h0s.neg (by
      rw [derivWithin.fun_neg, hd0.derivWithin hu]
      linarith [hinner j hju hjl])
    obtain ⟨r₂, hr₂, hp₂⟩ := exists_pos_derivWithin hrK (f := fun ρ => M * γ j ρ 1 + γ j ρ 0)
      ((contDiffOn_const.mul h1s).add h0s) (by
      rw [((hd1.const_mul M).fun_add hd0).derivWithin hu]
      have h1 := Finset.single_le_sum (s := Finset.univ)
        (f := fun i => |L (dir (θ i 0)) 0| / |S (L (dir (θ i 0))) 1|)
        (fun i _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
      simp only at h1
      rw [abs_of_pos hpos, abs_of_neg (hinner j hju hjl)] at h1
      have h2 : -(L (dir (θ j 0)) 0) ≤ (M - 1) * S (L (dir (θ j 0))) 1 := by
        rw [hM, add_sub_cancel_left]
        exact (div_le_iff₀ hpos).1 h1
      nlinarith)
    refine ⟨min r₁ r₂, ⟨lt_min hr₁.1 hr₂.1, (min_le_left _ _).trans hr₁.2⟩, fun _ _ ρ hρ => ?_⟩
    have hz : γ j 0 = 0 := by simp [hγ, hc, hQc, polar]
    have hr' : min r₁ r₂ ∈ Ioc 0 r₁ ∧ min r₁ r₂ ∈ Ioc 0 r₂ :=
      ⟨⟨lt_min hr₁.1 hr₂.1, min_le_left _ _⟩, ⟨lt_min hr₁.1 hr₂.1, min_le_right _ _⟩⟩
    have hsub : Icc 0 (min r₁ r₂) ⊆ Icc 0 rK :=
      Icc_subset_Icc_right ((min_le_left _ _).trans hr₁.2)
    have hi : interior (Icc 0 (min r₁ r₂)) = Ioo 0 (min r₁ r₂) := interior_Icc
    have key : ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Icc 0 rK) →
        (∀ x ∈ Icc 0 (min r₁ r₂), 0 < derivWithin f (Icc 0 (min r₁ r₂)) x) → f 0 = 0 → 0 < f ρ := by
      intro f hf hd hf0
      have hmono : StrictMonoOn f (Icc 0 (min r₁ r₂)) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) (hf.continuousOn.mono hsub) fun x hx => by
          rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx)]
          exact hd x (interior_subset hx)
      rw [← hf0]
      exact hmono (left_mem_Icc.2 (lt_min hr₁.1 hr₂.1).le) ⟨hρ.1.le, hρ.2⟩ hρ.1
    have h1 := key _ h0s.neg (hp₁ _ hr'.1) (by simp [hz])
    have h2 := key _ ((contDiffOn_const.mul h1s).add h0s) (hp₂ _ hr'.2) (by simp [hz])
    exact ⟨by linarith, by linarith⟩
  choose rA hrA hA using hev
  choose rB hrB hB using hev'
  obtain ⟨r, hr, hrA', hrB'⟩ : ∃ r ∈ Ioc 0 rK, (∀ j, r ≤ rA j) ∧ ∀ j, r ≤ rB j := by
    have hu : (Finset.univ : Finset (Fin n)).Nonempty := ⟨up, Finset.mem_univ up⟩
    refine ⟨Finset.univ.inf' hu fun j => min (rA j) (rB j), ⟨?_, ?_⟩,
      fun j => (Finset.inf'_le _ (Finset.mem_univ j)).trans (min_le_left _ _),
      fun j => (Finset.inf'_le _ (Finset.mem_univ j)).trans (min_le_right _ _)⟩
    · exact (Finset.lt_inf'_iff _).2 fun j _ => lt_min (hrA j).1 (hrB j).1
    · exact (Finset.inf'_le _ (Finset.mem_univ up)).trans ((min_le_left _ _).trans (hrA up).2)
  -- the line of the collar
  have hgs : ContDiffOn ℝ ∞ g (Icc 0 η') := hqs.sub (contDiffOn_const.mul contDiffOn_id)
  obtain ⟨δg, hδg, hgd⟩ : ∃ δg ∈ Ioc 0 η', ∀ δ' ∈ Ioc 0 δg, ∀ t ∈ Icc 0 δ',
      derivWithin g (Icc 0 δ') t ≤ -1 := by
    obtain ⟨δg, hδg, hpos⟩ := exists_pos_derivWithin hη'0 (f := fun t => -g t - t)
      (hgs.neg.sub contDiffOn_id) (by
        have h1 : HasDerivWithinAt q q₀ (Icc 0 η') 0 :=
          (hqs.differentiableOn (by simp) 0 (left_mem_Icc.2 hη'0.le)).hasDerivWithinAt
        have h2 : HasDerivWithinAt (fun t => -g t - t) (-(q₀ - lam * 1) - 1) (Icc 0 η') 0 :=
          ((h1.sub ((hasDerivWithinAt_id 0 _).const_mul lam)).neg).sub (hasDerivWithinAt_id 0 _)
        rw [h2.derivWithin (uniqueDiffOn_Icc hη'0 0 (left_mem_Icc.2 hη'0.le))]
        linarith)
    refine ⟨δg, hδg, fun δ' hδ' t ht => ?_⟩
    have h1 := hpos δ' hδ' t ht
    have hdg := ((hgs.mono (Icc_subset_Icc_right (hδ'.2.trans hδg.2))).differentiableOn (by simp)
      t ht).hasDerivWithinAt
    have hd : HasDerivWithinAt (fun t => -g t - t)
        (-derivWithin g (Icc 0 δ') t - 1) (Icc 0 δ') t := hdg.neg.sub (hasDerivWithinAt_id t _)
    rw [hd.derivWithin (uniqueDiffOn_Icc hδ'.1 t ht)] at h1
    linarith
  -- sides of the boundary
  obtain ⟨u₀, hu₀, hside⟩ : ∃ u₀ > 0, ∀ u ∈ Ioo (-u₀) u₀, (!₂[1, u] : Plane) ∈ Bx ∧
      (0 < u → S (F₁ (Ψ !₂[1, u])) 1 < 0) ∧ (u < 0 → 0 < S (F₁ (Ψ !₂[1, u])) 1) := by
    set f : ℝ → ℝ := fun u => S (F₁ (Ψ !₂[1, u])) 1 with hf
    have hl : HasDerivAt (fun u : ℝ => (!₂[1, u] : Plane)) e₁ 0 := by
      rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
        hasFDerivWithinAt_euclidean]
      intro i
      fin_cases i
      · exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).hasFDerivAt.hasFDerivWithinAt).congr_fderiv
          (by ext; simp [e₁])
      · exact ((hasDerivAt_id (0 : ℝ)).hasFDerivAt.hasFDerivWithinAt).congr_fderiv
          (by ext; simp [e₁])
    have hev : ∀ᶠ u in 𝓝 (0 : ℝ), (!₂[1, u] : Plane) ∈ Bx := by
      filter_upwards [Ioo_mem_nhds (show -(min ρΨ η) < (0 : ℝ) by
        linarith [lt_min hρΨ hΨ.pos]) (lt_min hρΨ hΨ.pos)] with u hu
      have hu' : |u| < min ρΨ η := abs_lt.2 hu
      refine ⟨⟨by simp, ?_⟩, ?_⟩
      · simpa using abs_lt.1 (hu'.trans_le (min_le_right _ _))
      · rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [Real.sqrt_sq_eq_abs]
        exact hu'.trans_le (min_le_left _ _)
    have hfd : HasDerivAt f (σ * N e₁ 1) 0 := by
      have h2 : HasDerivWithinAt (fun u : ℝ => F₁ (Ψ !₂[1, u])) (N e₁)
          {u | (!₂[1, u] : Plane) ∈ Bx} 0 :=
        HasFDerivWithinAt.comp_hasDerivWithinAt (l := fun z => F₁ (Ψ z))
          (f := fun u : ℝ => (!₂[1, u] : Plane)) (t := Bx) (0 : ℝ) hNd hl.hasDerivWithinAt
          fun u hu => hu
      have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp (F₁ (Ψ !₂[1, 0]))
        S.hasFDerivAt).comp_hasDerivWithinAt (0 : ℝ) h2
      have h4 := h3.hasDerivAt hev
      have e : S (N e₁) 1 = σ * N e₁ 1 := by rw [hS1, hN0]; simp [e₁]
      rw [← e]
      exact h4
    have hf0 : f 0 = 0 := by simp [hf, hΨp, hF₁p]
    have hslope := hasDerivAt_iff_tendsto_slope.1 hfd
    have hneg : ∀ᶠ u in 𝓝[≠] (0 : ℝ), slope f 0 u < 0 := hslope.eventually (gt_mem_nhds hN1)
    obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1
      (hev.and (eventually_nhdsWithin_iff.1 hneg))
    refine ⟨ε, hε, fun u hu => ?_⟩
    have hd : dist u 0 < ε := by
      rw [Real.dist_eq, sub_zero]
      exact abs_lt.2 hu
    obtain ⟨h1, h2⟩ := hsub hd
    refine ⟨h1, fun hu0 => ?_, fun hu0 => ?_⟩
    · have := h2 hu0.ne'
      rw [slope_def_field, hf0, sub_zero, sub_zero, div_lt_iff₀ hu0, zero_mul] at this
      exact this
    · have := h2 hu0.ne
      rw [slope_def_field, hf0, sub_zero, sub_zero, div_lt_iff_of_neg hu0, zero_mul] at this
      exact this
  -- the square
  set Wr := W.shrink r hr.1 (hr.2.trans hrKW) with hWr
  have hWrsub : Wr.openPart ⊆ W.openPart :=
    inter_subset_inter_right _ (preimage_mono (ball_subset_ball (hr.2.trans hrKW)))
  have hopen : IsOpen (P.openReach (1 / 2) Wr.openPart) :=
    P.isOpen_openReach (by norm_num) Wr.isOpen_openPart
  have hpmem : p ∈ P.openReach (1 / 2) Wr.openPart :=
    P.push_mem_openReach_iff.2 Wr.centrePt_mem_openPart
  have hπmem : ∀ᶠ x in 𝓝 p, P.depth x ≤ 1 → 0 < P.depth x →
      ∃ u ∈ Ioo (-u₀) u₀, x = Ψ !₂[P.depth x, u] ∧ (P.proj x = y₀ → u = 0) := by
    have h1 : ∀ᶠ y in 𝓝 (P.proj p), ∀ x, 0 < P.depth x → P.depth x ≤ 1 → P.proj x = y →
        ∃ u ∈ Ioo (-η) η, x = Ψ !₂[P.depth x, u] ∧ (y = y₀ → u = 0) := by
      rw [hpπ]; exact hΨ.mem
    have h2 : ∀ᶠ x in 𝓝 p, |extChartAt (𝓡∂ 2) y₀ (P.proj x) 1 - extChartAt (𝓡∂ 2) y₀ y₀ 1| <
        u₀ := by
      have hcont : ContinuousAt (fun x => |extChartAt (𝓡∂ 2) y₀ (P.proj x) 1 -
          extChartAt (𝓡∂ 2) y₀ y₀ 1|) p := by
        have h3 : ContinuousAt (extChartAt (𝓡∂ 2) y₀) (P.proj p) := by
          rw [hpπ]
          exact continuousAt_extChartAt y₀
        exact (((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.continuousAt.comp
          (h3.comp (P.continuousAt_proj hp1.le))).sub continuousAt_const).abs
      refine hcont.eventually (gt_mem_nhds ?_)
      show |extChartAt (𝓡∂ 2) y₀ (P.proj p) 1 - extChartAt (𝓡∂ 2) y₀ y₀ 1| < u₀
      rw [hpπ, sub_self, abs_zero]
      exact hu₀
    filter_upwards [(P.continuousAt_proj hp1.le).eventually h1, h2] with x hx hx2 h₁ h₂
    obtain ⟨u, hu, hxe, hu0⟩ := hx x h₂ h₁ rfl
    refine ⟨u, ?_, hxe, hu0⟩
    have hz : (!₂[P.depth x, u] : Plane) ∈ collarBox η := ⟨by simpa using ⟨h₂, h₁⟩,
      by simpa using hu⟩
    have h3 := hΨ.place _ hz
    rw [← hxe] at h3
    have h4 : |u| < u₀ := by
      rw [show |u| = |(!₂[P.depth x, u] : Plane) 1| by simp, ← h3]
      exact hx2
    exact abs_lt.1 h4
  have hnhds : O ∩ V₁ ∩ P.openReach (1 / 2) Wr.openPart ∩
      {x | P.depth x ≤ 1 → 0 < P.depth x →
        ∃ u ∈ Ioo (-u₀) u₀, x = Ψ !₂[P.depth x, u] ∧ (P.proj x = y₀ → u = 0)} ∈ 𝓝 p :=
    inter_mem (inter_mem (inter_mem hO (hV₁.mem_nhds hpV₁)) (hopen.mem_nhds hpmem)) hπmem
  have hcontΦ : ContinuousAt Φ 0 := by
    have h1 : ContinuousAt Φ₁ (T 0) := by
      rw [map_zero]
      exact (hΦ₁.smooth.continuousOn 0 (zero_mem_chartBox hδ₁)).continuousAt
        ((isOpen_chartBox δ₁).mem_nhds (zero_mem_chartBox hδ₁))
    exact h1.comp T.continuous.continuousAt
  have hΦ00 : Φ 0 = p := by simp only [hΦ, map_zero, hΦ₁0]
  obtain ⟨δ₂, hδ₂, hδ₂sub⟩ := exists_chartBox_subset (inter_mem
    (hcontΦ.preimage_mem_nhds (hΦ00.symm ▸ hnhds))
    (T.continuous.continuousAt.preimage_mem_nhds (by
      rw [map_zero]; exact (isOpen_chartBox δ₁).mem_nhds (zero_mem_chartBox hδ₁))))
  set δ := min δ₂ δg with hδdef
  have hδ : 0 < δ := lt_min hδ₂ hδg.1
  have hbox : ∀ z ∈ chartBox δ, Φ z ∈ O ∧ Φ z ∈ V₁ ∧ Φ z ∈ P.openReach (1 / 2) Wr.openPart ∧
      (P.depth (Φ z) ≤ 1 → 0 < P.depth (Φ z) → ∃ u ∈ Ioo (-u₀) u₀,
        Φ z = Ψ !₂[P.depth (Φ z), u] ∧ (P.proj (Φ z) = y₀ → u = 0)) ∧
      T z ∈ chartBox δ₁ := fun z hz => by
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hδ₂sub (chartBox_subset_chartBox (min_le_left _ _) hz)
    exact ⟨h1, h2, h3, h4, h5⟩
  have hFΦ : ∀ z ∈ chartBox δ, S (F₁ (Φ z)) = z := fun z hz => by
    rw [hΦ, (hΦ₁V _ (hbox z hz).2.2.2.2).2, hST]
  have hdepth : ∀ z ∈ chartBox δ, P.depth (Φ z) = 1 - z 0 := fun z hz => by
    have h1 := (hF₁V _ (hbox z hz).2.1).2.2.1
    rw [hΦ, (hΦ₁V _ (hbox z hz).2.2.2.2).2, hT0, hp1] at h1
    linarith
  have hΦdraw : IsDrawingMap Φ (chartBox δ) := by
    refine ⟨convex_chartBox δ, by rw [(isOpen_chartBox δ).interior_eq]; exact ⟨0,
      zero_mem_chartBox hδ⟩, hΦ₁.smooth.comp T.contDiff.contMDiff.contMDiffOn
        fun z hz => (hbox z hz).2.2.2.2, fun z hz z' hz' e => by
          rw [← hFΦ z hz, ← hFΦ z' hz', e], fun z hz => ?_⟩
    have hu := (isOpen_chartBox δ).uniqueDiffWithinAt (𝕜 := ℝ) hz
    have h1 := (hΦ₁.hasMFDerivWithinAt (hbox z hz).2.2.2.2).comp z
      ((T.hasFDerivAt (x := z)).hasMFDerivAt.hasMFDerivWithinAt (s := chartBox δ))
      fun w hw => (hbox w hw).2.2.2.2
    rw [show mfderivWithin 𝓘(ℝ, Plane) (𝓡∂ 2) Φ (chartBox δ) z = _ from
      h1.mfderivWithin hu.uniqueMDiffWithinAt]
    exact (hΦ₁.injective_drawDeriv (hbox z hz).2.2.2.2).comp (Function.LeftInverse.injective hST)
  have hγK : ∀ j, ∀ ρ ∈ Icc 0 r, P.push (W.rayCurve θ j ρ) ∈ V₁ ∧
      S (F₁ (P.push (W.rayCurve θ j ρ))) = γ j ρ := fun j ρ hρ =>
    ⟨hrKV _ (hcmaps j ⟨hρ.1, hρ.2.trans hr.2⟩), rfl⟩
  have hγbox : ∀ j, ∀ ρ ∈ Icc 0 r, γ j ρ ∈ chartBox δ →
      Φ (γ j ρ) = P.push (W.rayCurve θ j ρ) := fun j ρ hρ _ => by
    rw [← (hγK j ρ hρ).2, hΦ]
    simp only [hTS]
    exact (hF₁V _ (hγK j ρ hρ).1).2.1
  refine ⟨Φ, δ, r, M, up, lo, γ, g, ⟨hδ, ⟨hr.1, hr.2.trans hrKW⟩, hM0, hΦdraw, ?_, hdepth, hΦ00,
    fun z hz => ?_, ?_, hne, fun j => ⟨?_, (hγs j).mono (Icc_subset_Icc_right hr.2),
      fun ρ hρ => ⟨hγbox j ρ hρ, fun z hz e => by rw [← hFΦ z hz, e, (hγK j ρ hρ).2]⟩⟩,
    fun j hj ρ hρ => (hA j r ⟨hr.1, hrA' j⟩ ρ hρ).1 hj,
    fun ρ hρ => (hA lo r ⟨hr.1, hrA' lo⟩ ρ hρ).2 rfl, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro z hz a b hab
    have hu := (isOpen_chartBox δ).uniqueDiffWithinAt (𝕜 := ℝ) hz
    have h1 := (hΦ₁.hasMFDerivWithinAt (hbox z hz).2.2.2.2).comp z
      ((T.hasFDerivAt (x := z)).hasMFDerivAt.hasMFDerivWithinAt (s := chartBox δ))
      fun w hw => (hbox w hw).2.2.2.2
    have e : ∀ w, drawDeriv Φ (chartBox δ) z w = drawDeriv Φ₁ (chartBox δ₁) (T z) (T w) :=
      fun w => congrArg (fun N : Plane →L[ℝ] Plane => N w)
        (h1.mfderivWithin hu.uniqueMDiffWithinAt)
    rw [e, e]
    refine (hsign (T z) (hbox z hz).2.2.2.2 _ _).2 ?_
    rw [hT, area_planeShear, ← mul_assoc, hσσ, one_mul]
    exact hab
  · rcases (hbox z hz).2.2.1 with ⟨y, hy, e⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨y, hWrsub hy, e⟩
    · exact Or.inr ⟨h1, h2, hWrsub h3⟩
  · rintro y hyG ⟨z, hz, e⟩
    have hy : y ∈ Wr.openPart := P.push_mem_openReach_iff.1 (e ▸ (hbox z hz).2.2.1)
    have hyW : y ∈ W.carrier := W.openPart_subset_carrier (hWrsub hy)
    rcases mem_insert_iff.1 ((h.mem_iff hyW).1 hyG) with hyc | hyr
    · left
      rw [← W.coord.left_inv (W.coord_source ▸ hyW.1 : y ∈ W.coord.source), hyc]
      rfl
    · obtain ⟨j, ρ, hρ, he⟩ := mem_iUnion.1 hyr
      have hye : y = W.rayCurve θ j ρ := by
        rw [← W.coord.left_inv (W.coord_source ▸ hyW.1 : y ∈ W.coord.source), ← he]
        rfl
      rcases hρ.1.eq_or_lt with hρ0 | hρ0
      · left
        rw [hye, ← hρ0]
        simp [Disc.rayCurve, polar]
        rfl
      refine Or.inr ⟨j, ρ, ⟨hρ0, ?_⟩, hye⟩
      have hd : dist (W.coord y) W.centre < r := hy.2
      rw [← he, Net.dist_polar, abs_of_pos hρ0] at hd
      exact hd.le
  · simp [hγ, hc, hQc, polar]
  · intro j hj ρ hρ
    have hρR : ρ ∈ Icc 0 W.radius := ⟨hρ.1, hρ.2.trans (hr.2.trans hrKW)⟩
    have hdir : dir (θ j ρ) 0 = 0 := by
      rcases hj with rfl | rfl
      · rw [hup ρ hρR]; simp [e₁]
      · rw [hlo ρ hρR]; simp [e₁]
    have hbd : W.rayCurve θ j ρ ∈ (𝓡∂ 2).boundary X.carrier := by
      have hm := (h.rayCurve_mem (j := j) hρR).2
      refine (Net.isBoundaryPoint_iff_zero W.chart hm.1).2 ?_
      rw [show W.chart.extend (𝓡∂ 2) (W.rayCurve θ j ρ) = polar W.centre ρ (θ j ρ) from
        h.coord_rayCurve hρR]
      simp [polar, h0] at hdir ⊢
      exact Or.inr hdir
    refine ⟨?_, hbd⟩
    rw [hγ]
    simp only [hS0, hc]
    rw [hQ0 _ (hcmaps j ⟨hρ.1, hρ.2.trans hr.2⟩),
      show P.depth (P.push (W.coord.symm (polar W.centre ρ (θ j ρ)))) = 1 from
        (P.push_boundary _ hbd).1, sub_self]
  · intro j hju hjl ρ hρ
    obtain ⟨h1, h2⟩ := hB j hju hjl ρ ⟨hρ.1, hρ.2.trans (hrB' j)⟩
    refine ⟨h1, h2, ?_⟩
    rw [← ModelWithCorners.compl_boundary]
    intro hbd
    rw [hγ] at h1
    simp only [hS0, hc] at h1
    rw [hQ0 _ (hcmaps j ⟨hρ.1.le, hρ.2.trans hr.2⟩),
      show P.depth (P.push (W.coord.symm (polar W.centre ρ (θ j ρ)))) = 1 from
        (P.push_boundary _ hbd).1] at h1
    linarith
  · intro u hu
    have hd := hdepth _ hu
    simp at hd
    obtain ⟨u', hu', hxe, hu'0⟩ := (hbox _ hu).2.2.2.1 hd.le (by rw [hd]; exact one_pos)
    rw [hd] at hxe
    have hS' : S (F₁ (Ψ !₂[1, u'])) 1 = u := by
      rw [← hxe, hFΦ _ hu]
      simp
    obtain ⟨hm, hpos, hneg⟩ := hside u' hu'
    have h0' : u' = 0 → u = 0 := fun e => by
      rw [← hS', e, hΨp, hF₁p, map_zero]
      simp
    refine ⟨fun he => h0' (hu'0 he), fun v hv => ⟨fun hu0 => ?_, fun hu0 => ?_⟩⟩
    · have : u' < 0 := by
        rcases lt_trichotomy u' 0 with h' | h' | h'
        · exact h'
        · linarith [h0' h']
        · linarith [hpos h']
      rw [hxe]
      exact (hΨ.side _ hm.1 v hv).2 (by simpa using this)
    · have : 0 < u' := by
        rcases lt_trichotomy u' 0 with h' | h' | h'
        · linarith [hneg h']
        · linarith [h0' h']
        · exact h'
      rw [hxe]
      exact (hΨ.side _ hm.1 v hv).1 (by simpa using this)
  · simp [hg, hq, hΨp, hF₁p]
  · exact hgs.mono (Icc_subset_Icc_right ((min_le_right _ _).trans hδg.2))
  · exact hgd δ ⟨hδ, min_le_right _ _⟩
  · intro z hz hz0
    have ht : z 0 ∈ Icc 0 η' := ⟨hz0, hz.1.2.le.trans ((min_le_right _ _).trans hδg.2)⟩
    obtain ⟨hzm, hzV⟩ := hline _ ht
    have hgz : g (z 0) = S (F₁ (Ψ !₂[1 - z 0, 0])) 1 := by
      rw [hS1, hF₁0 _ (hlineBx _ ht)]
      simp [hg, hq]
    have hd := hdepth z hz
    refine ⟨fun he => ?_, fun he => ?_⟩
    · obtain ⟨u, -, hxe, hu0⟩ := (hbox z hz).2.2.2.1 (by linarith)
        (by linarith [hz.1.2, min_le_right δ₂ δg, hδg.2, hη'1])
      rw [hu0 he, hd] at hxe
      rw [hgz, ← hxe, hFΦ z hz]
    · have hSF : S (F₁ (Ψ !₂[1 - z 0, 0])) = z := by
        ext i
        fin_cases i
        · simp only [Fin.zero_eta]
          rw [hS0, hF₁0 _ (hlineBx _ ht)]
          simp
        · simp only [Fin.mk_one]
          rw [← hgz, he]
      have hxe : Φ z = Ψ !₂[1 - z 0, 0] := by
        conv_lhs => rw [← hSF]
        simp only [hΦ, hTS]
        exact (hF₁V _ hzV).2.1
      rw [hxe]
      exact hΨ.proj_line _ hzm (by simp)
  · rintro _ ⟨z, hz, rfl⟩
    exact (hbox z hz).1

end DefectTQFT.FRS

end
