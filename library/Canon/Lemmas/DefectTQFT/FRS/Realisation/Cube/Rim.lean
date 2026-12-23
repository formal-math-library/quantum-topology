/-
Two networks that are nice in a disc show planar drawings with the same top in one column chart.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Annulus
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Circle
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Column
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.DiscPart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Charted

/-!
# The column chart of a disc

Two networks which are nice in a disc and agree outside it show, in one column chart around the
disc, planar drawings with the same straight lines over the top edge; if the two link the points of
the circle alike, they link the ends of the lines alike.

## Main results

* `DefectTQFT.FRS.exists_columnChart`: the chart.
-/

open CategoryTheory MonoidalCategory Set Filter Metric RibbonGraphB Function
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

/-- A map carries linked points to linked points. -/
theorem mem_connectedComponentIn_image {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {S : Set α} {T : Set β} (hf : ContinuousOn f S) (hmaps : MapsTo f S T) {x y : α}
    (h : y ∈ connectedComponentIn S x) : f y ∈ connectedComponentIn T (f x) := by
  have hx : x ∈ S := connectedComponentIn_nonempty_iff.1 ⟨y, h⟩
  exact (isPreconnected_connectedComponentIn.image f
    (hf.mono (connectedComponentIn_subset S x))).subset_connectedComponentIn
    (mem_image_of_mem f (mem_connectedComponentIn hx))
    (hmaps.mono_left (connectedComponentIn_subset S x)).image_subset (mem_image_of_mem f h)

/-- An injective map of a compact set has a continuous inverse on the image. -/
theorem continuousOn_invFunOn_image {α β : Type*} [TopologicalSpace α] [Nonempty α]
    [TopologicalSpace β] [T2Space β] {f : α → β} {K : Set α} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hinj : InjOn f K) : ContinuousOn (invFunOn f K) (f '' K) := by
  rw [continuousOn_iff_isClosed]
  refine fun t ht => ⟨f '' (K ∩ t),
    ((hK.inter_right ht).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, x, hx, rfl⟩
    rw [mem_preimage, hinj.leftInvOn_invFunOn hx] at hz
    exact ⟨⟨x, ⟨hx, hz⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, hx, rfl⟩, -⟩
    exact ⟨by rw [mem_preimage, hinj.leftInvOn_invFunOn hx.1]; exact hx.2, x, hx.1, rfl⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- Both networks are planar in the coordinates of a larger closed disc, where they have no
other coupons and no other ends than in the disc itself. -/
theorem exists_closedBall {W : Net.Disc X.carrier} (hW : W.carrier ⊆ (𝓡∂ 2).interior X.carrier)
    {N N' : Network X} (h : IsDiscPart N W) (h' : IsDiscPart N' W) :
    ∃ (R : ℝ) (U U' : Set X.carrier), W.radius < R ∧ N.IsPlanarIn U ∧ N'.IsPlanarIn U' ∧
      closedBall W.centre R ⊆ W.coord.target ∧
      ∀ z ∈ closedBall W.centre R, W.coord.symm z ∈ U ∩ U' ∩ (𝓡∂ 2).interior X.carrier ∧
        ∀ M : Network X, M = N ∨ M = N' →
          (∀ c, W.coord.symm z ∈ M.plaque c '' unitSquare →
            M.plaque c '' unitSquare ⊆ W.openPart) ∧
          ∀ b : Fin M.graph.ribbons × Bool, W.coord.symm z = (M.strand b.1 (level b.2)).1 → W.coord.symm z ∈ W.carrier := by
  classical
  obtain ⟨U, hUo, hWU, hU⟩ := h.planar
  obtain ⟨U', hU'o, hWU', hU'⟩ := h'.planar
  let bad : Network X → Set X.carrier := fun M =>
    (⋃ c ∈ {c | Disjoint (M.plaque c '' unitSquare) W.carrier}, M.plaque c '' unitSquare) ∪
      {x | x ∉ W.carrier ∧ x ∈ range fun b : Fin M.graph.ribbons × Bool =>
        (M.strand b.1 (level b.2)).1}
  have hbad : ∀ M, IsClosed (bad M) := fun M =>
    ((toFinite _).isClosed_biUnion fun c _ => (M.isCompact_image_plaque c).isClosed).union
      ((finite_range _).subset fun x hx => hx.2).isClosed
  have hbadW : ∀ M, Disjoint W.carrier (bad M) := fun M => disjoint_left.2 fun x hx hxb => by
    rcases hxb with hxb | hxb
    · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hxb
      exact hc.notMem_of_mem_left hxc hx
    · exact hxb.1 hx
  have hint : IsOpen ((𝓡∂ 2).interior X.carrier) := (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)
  set O := U ∩ U' ∩ (𝓡∂ 2).interior X.carrier ∩ (bad N ∪ bad N')ᶜ with hO
  have hOo : IsOpen O := ((hUo.inter hU'o).inter hint).inter
    ((hbad N).union (hbad N')).isOpen_compl
  have hWO : W.carrier ⊆ O := fun x hx => ⟨⟨⟨hWU hx, hWU' hx⟩, hW hx⟩, fun hb =>
    hb.elim ((hbadW N).notMem_of_mem_left hx) ((hbadW N').notMem_of_mem_left hx)⟩
  have hc0 : W.radius < W.centre 0 := W.centred.resolve_left fun h0 =>
    (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
      (hW (W.openPart_subset_carrier W.centrePt_mem_openPart))
      (W.isBoundaryPoint_centrePt_iff.2 h0)
  set T : Set Plane := {z | 0 < z 0} ∩ (𝓡∂ 2).symm ⁻¹' W.chart.target with hT
  have hTo : IsOpen T := (isOpen_lt continuous_const (by fun_prop)).inter
    (W.chart.open_target.preimage (𝓡∂ 2).continuous_symm)
  have hTt : T ⊆ W.coord.target := fun z hz => by
    show z ∈ (W.chart.extend (𝓡∂ 2)).target
    rw [W.chart.extend_target]
    refine ⟨hz.2, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (le_of_lt (show (0 : ℝ) < z 0 from hz.1) : (0 : ℝ) ≤ z 0)
  have hopen : IsOpen (T ∩ W.coord.symm ⁻¹' O) :=
    (W.chart.continuousOn_extend_symm.mono hTt).isOpen_inter_preimage hTo hOo
  have hball : closedBall W.centre W.radius ⊆ T ∩ W.coord.symm ⁻¹' O := fun z hz => by
    have hz0 : 0 < z 0 := by
      have hd := (abs_le.1 ((Real.dist_eq _ _).ge.trans
        ((PiLp.dist_apply_le (p := 2) z W.centre 0).trans (mem_closedBall.1 hz)))).1
      linarith
    have hzt := W.subset_target ⟨hz, (hz0.le : (0 : ℝ) ≤ z 0)⟩
    refine ⟨⟨hz0, ?_⟩, hWO ?_⟩
    · rw [W.chart.extend_target] at hzt
      exact hzt.1
    · rw [W.carrier_eq_image]
      exact mem_image_of_mem _ ⟨hz, hz0.le⟩
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_closedBall _ _).exists_cthickening_subset_open hopen hball
  rw [cthickening_closedBall hδ.le W.radius_pos.le] at hsub
  refine ⟨δ + W.radius, U, U', by linarith, hU, hU', fun z hz => hTt (hsub hz).1,
    fun z hz => ⟨(hsub hz).2.1, fun M hM => ⟨fun c hc => ?_, ?_⟩⟩⟩
  · have hd : IsDiscPart M W := hM.elim (fun e => e ▸ h) fun e => e ▸ h'
    refine (hd.coupon c).resolve_right fun hdis => (hsub hz).2.2 ?_
    have : W.coord.symm z ∈ bad M := Or.inl (mem_biUnion hdis hc)
    rcases hM with rfl | rfl
    exacts [Or.inl this, Or.inr this]
  · intro b hb
    by_contra hcon
    have : W.coord.symm z ∈ bad M := Or.inr ⟨hcon, b, hb.symm⟩
    rcases hM with rfl | rfl
    exacts [(hsub hz).2.2 (Or.inl this), (hsub hz).2.2 (Or.inr this)]

omit [RightRigidCategory C] in
/-- The inverse coordinates on an open ball of coordinates are a drawing map. -/
theorem isDrawingMap_coord_symm {W : Net.Disc X.carrier} {R : ℝ} (hR : 0 < R)
    (ht : closedBall W.centre R ⊆ W.coord.target) :
    IsDrawingMap W.coord.symm (ball W.centre R) := by
  have hmem : ∀ z ∈ ball W.centre R, z ∈ W.coord.target := fun z hz =>
    ht (ball_subset_closedBall hz)
  have hsmooth : ContMDiffOn 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ W.coord.symm (ball W.centre R) :=
    (contMDiffOn_extend_symm W.chart_mem).mono fun z hz => by
      have h := hmem z hz
      rwa [Net.Disc.coord, W.chart.extend_target, ← (𝓡∂ 2).image_eq] at h
  refine ⟨convex_ball _ _, ?_, hsmooth, fun z hz z' hz' e => ?_, fun z hz v v' hv => ?_⟩
  · rw [isOpen_ball.interior_eq]
    exact nonempty_ball.2 hR
  · rw [← W.coord.right_inv (hmem z hz), e, W.coord.right_inv (hmem z' hz')]
  · have hsrc : W.coord.symm z ∈ W.chart.source :=
      W.coord_source ▸ W.coord.map_target (hmem z hz)
    have h1 := ((W.chart.contMDiffAt_extend W.chart_mem hsrc).mdifferentiableAt
      (show (∞ : ℕ∞ω) ≠ 0 by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt z
      ((hsmooth z hz).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have h2 : HasMFDerivWithinAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (W.coord ∘ W.coord.symm)
        (ball W.centre R) z (ContinuousLinearMap.id ℝ Plane) :=
      (hasMFDerivAt_id z).hasMFDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun y hy => W.coord.right_inv (hmem y hy))
        (W.coord.right_inv (hmem z hz))
    have he := ((uniqueDiffOn_convex (convex_ball _ _) (by
      rw [isOpen_ball.interior_eq]; exact nonempty_ball.2 hR)) z hz).uniqueMDiffWithinAt.eq h1 h2
    exact (DFunLike.congr_fun he v).symm.trans
      ((congrArg _ hv).trans (DFunLike.congr_fun he v'))

omit [RightRigidCategory C] in
/-- In coordinates the circle of a disc crossed cleanly is crossed by stars, inside any set of the
plane which holds the half plane. -/
theorem exists_star_coord {W : Net.Disc X.carrier} {T : Set X.carrier} {M : Set X.carrier} {R : ℝ}
    {S : Set Plane} (hS : Net.upper ⊆ S)
    (hR : W.radius < R) (ht : closedBall W.centre R ∩ S ⊆ W.coord.target)
    (hc : Net.CutsCleanly M T W) :
    ((closedBall W.centre R ∩ S ∩ W.coord.symm ⁻¹' T) ∩ sphere W.centre W.radius).Finite ∧
      ∀ p ∈ (closedBall W.centre R ∩ S ∩ W.coord.symm ⁻¹' T) ∩ sphere W.centre W.radius,
        ∃ (θ : Fin 2 → ℝ → ℝ) (Rd : ℝ), 0 < Rd ∧
          (∀ j, Continuous (θ j)) ∧ (∀ j, ContDiffOn ℝ ∞ (θ j) (Icc 0 Rd)) ∧
          (closedBall W.centre R ∩ S ∩ W.coord.symm ⁻¹' T) ∩ closedBall p Rd = Net.rays p θ Rd ∧
          0 < ⟪Net.dir (θ 0 0), p - W.centre⟫ ∧ ⟪Net.dir (θ 1 0), p - W.centre⟫ < 0 := by
  have hrim : ∀ p ∈ (closedBall W.centre R ∩ S ∩ W.coord.symm ⁻¹' T) ∩ sphere W.centre W.radius,
      W.coord.symm p ∈ T ∩ W.rim ∧ W.coord (W.coord.symm p) = p := fun p hp => by
    have e := W.coord.right_inv (ht hp.1.1)
    refine ⟨⟨hp.1.2, W.coord_source ▸ W.coord.map_target (ht hp.1.1), ?_⟩, e⟩
    rw [mem_preimage, e]
    exact hp.2
  refine ⟨(hc.finite.image W.coord).subset fun p hp => ⟨_, (hrim p hp).1, (hrim p hp).2⟩,
    fun p hp => ?_⟩
  obtain ⟨E, θ, hEc, hEp, hstar, hout, hin⟩ := hc.crossing _ (hrim p hp).1
  have hco : E.coord = W.coord := by rw [Net.Disc.coord, hEc, Net.Disc.coord]
  have hcen : E.centre = p := by
    rw [← E.coord_centrePt, hEp, hco, (hrim p hp).2]
  rw [(hrim p hp).2] at hout hin
  set Rd := min E.radius (R - W.radius) with hRd
  have hRd0 : 0 < Rd := lt_min E.radius_pos (sub_pos.2 hR)
  refine ⟨θ, Rd, hRd0, hstar.continuous,
    fun j => (hstar.smooth j).mono (Icc_subset_Icc_right (min_le_left _ _)), ?_, hout, hin⟩
  rw [← Net.rays_inter_closedBall p θ hRd0.le (min_le_left _ _), ← hcen, ← hstar.image_eq, hco,
    hcen]
  ext z
  constructor
  · rintro ⟨⟨hzR, hzT⟩, hz⟩
    refine ⟨⟨W.coord.symm z, ⟨hzT, ?_, ?_⟩, W.coord.right_inv (ht hzR)⟩, hz⟩
    · rw [hEc, ← W.coord_source]
      exact W.coord.map_target (ht hzR)
    · rw [mem_preimage, hco, W.coord.right_inv (ht hzR), hcen]
      exact closedBall_subset_closedBall (min_le_left _ _) hz
  · rintro ⟨⟨x, ⟨hxT, hxs, -⟩, rfl⟩, hz⟩
    refine ⟨⟨⟨?_, hS (W.coord_nonneg (hEc ▸ hxs))⟩, ?_⟩, hz⟩
    · have h1 := mem_closedBall.1 hz
      have h2 := mem_sphere.1 hp.2
      refine mem_closedBall.2 ((dist_triangle _ p _).trans ?_)
      linarith [min_le_right E.radius (R - W.radius)]
    · show W.coord.symm (W.coord x) ∈ T
      rwa [W.coord.left_inv (by rw [W.coord_source, ← hEc]; exact hxs)]

/-- **The column chart of a disc.** -/
theorem exists_columnChart {D : Double X} {W : Net.Disc X.carrier}
    (hW : W.carrier ⊆ (𝓡∂ 2).interior X.carrier) {N N' : Network X} (h : IsDiscPart N W)
    (h' : IsDiscPart N' W) (hagree : Network.AgreeOn D.height N N' W.openPartᶜ)
    (hiff : ∀ p ∈ N.trace ∩ W.rim, ∀ p' ∈ N.trace ∩ W.rim,
      Net.Linked N.trace W p p' ↔ Net.Linked N'.trace W p p') :
    ∃ (Γ : ColumnChart X) (n : ℕ) (a : Fin n → ℝ), IsColumnPart Γ N a ∧ IsColumnPart Γ N' a ∧
      Network.AgreeOn D.height N N' (Γ '' openSquare)ᶜ ∧
      ∀ i j, ((a j, (1 : ℝ)) ∈ connectedComponentIn (Γ ⁻¹' N.trace ∩ unitSquare) (a i, 1) ↔
        (a j, (1 : ℝ)) ∈ connectedComponentIn (Γ ⁻¹' N'.trace ∩ unitSquare) (a i, 1)) := by
  obtain ⟨R, U, U', hrR, hU, hU', ht, hB⟩ := exists_closedBall hW h h'
  set r := W.radius with hr
  set c := W.centre with hc
  set Φ := W.coord.symm with hΦdef
  have hR : 0 < R := W.radius_pos.trans hrR
  have hΦc : ContinuousOn Φ (closedBall c R) := W.chart.continuousOn_extend_symm.mono ht
  set G := closedBall c R ∩ Φ ⁻¹' N.trace with hG
  set G' := closedBall c R ∩ Φ ⁻¹' N'.trace with hG'
  have hGc : IsClosed G := hΦc.preimage_isClosed_of_isClosed isClosed_closedBall N.isClosed_trace
  have hG'c : IsClosed G' :=
    hΦc.preimage_isClosed_of_isClosed isClosed_closedBall N'.isClosed_trace
  -- where points of the ball lie
  have hcar : ∀ z ∈ closedBall c R, (Φ z ∈ W.openPart ↔ z ∈ ball c r) ∧
      (Φ z ∈ W.carrier ↔ z ∈ closedBall c r) ∧ (Φ z ∈ W.rim ↔ z ∈ sphere c r) := fun z hz => by
    have hs : Φ z ∈ W.chart.source := W.coord_source ▸ W.coord.map_target (ht hz)
    have e : W.coord (Φ z) = z := W.coord.right_inv (ht hz)
    simp only [Net.Disc.openPart, Net.Disc.carrier, Net.Disc.rim, mem_inter_iff, mem_preimage, e,
      hs, true_and, and_self, ← hc, ← hr]
  have hpos : ∀ z ∈ closedBall c R, 0 < D.height (Φ z) := fun z hz => by
    refine lt_of_le_of_ne (D.isBoundaryDefining.nonneg _) fun e => ?_
    have := (D.isBoundaryDefining.eq_zero_iff _).1 e.symm
    exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hB z hz).1.2 this
  have hGG' : G' \ ball c r = G \ ball c r := by
    ext z
    constructor
    · rintro ⟨⟨hz, hzT⟩, hzb⟩
      exact ⟨⟨hz, hagree.symm.mem_trace
        (fun r s hs e => hU'.slice r s hs (e ▸ (hB z hz).1.1.2)) hzT
        (fun hp => hzb ((hcar z hz).1.1 hp)) (hpos z hz)⟩, hzb⟩
    · rintro ⟨⟨hz, hzT⟩, hzb⟩
      exact ⟨⟨hz, hagree.mem_trace
        (fun r s hs e => hU.slice r s hs (e ▸ (hB z hz).1.1.1)) hzT
        (fun hp => hzb ((hcar z hz).1.1 hp)) (hpos z hz)⟩, hzb⟩
  obtain ⟨hfin, hstar⟩ := exists_star_coord (S := univ) (subset_univ _) hrR
    (by simpa using ht) h.cuts
  simp only [inter_univ] at hfin hstar
  obtain ⟨r₁, ⟨hr₁, hr₁R⟩, ρ, hfin₁, hcross, hρc, hρmem, hρrim, -⟩ :=
    exists_ring hGc hfin hstar hrR
  have hρ : IsRingRetraction G c r r₁ ρ := ⟨hr₁.le, hρc, hρmem, hρrim⟩
  have hout : ∀ z, r < dist z c → z ∉ ball c r := fun z hz hb => hz.not_gt (mem_ball.1 hb)
  have hsame : ∀ z, r < dist z c → (z ∈ G' ↔ z ∈ G) := fun z hz =>
    ⟨fun hz' => ((Set.ext_iff.1 hGG' z).1 ⟨hz', hout z hz⟩).1,
      fun hz' => ((Set.ext_iff.1 hGG' z).2 ⟨hz', hout z hz⟩).1⟩
  have hsph : (G ∪ G') ∩ sphere c r₁ = G ∩ sphere c r₁ := by
    ext z
    refine ⟨fun hz => ⟨hz.1.elim id fun hz' => (hsame z ?_).1 hz', hz.2⟩,
      fun hz => ⟨Or.inl hz.1, hz.2⟩⟩
    exact hr₁.trans_eq (mem_sphere.1 hz.2).symm
  have hdraw := isDrawingMap_coord_symm hR ht
  obtain ⟨σ, hσ, hsign⟩ := hdraw.exists_sign X.orientation
  obtain ⟨Q, n, a, hQs, hQinj, hQarea, hamono, ha, hQrect, hQsq, hQopen, hGsq, hGopen, hins, ε,
      hε, hstr⟩ := exists_circleMap (hGc.union hG'c) c (W.radius_pos.trans hr₁) hr₁ hr₁R
        (σ := σ) (by rcases hσ with rfl | rfl <;> norm_num) (hsph ▸ hfin₁) (fun p hp => by
      obtain ⟨γ, hγ0, hγs, hγd, η₀, hη₀, hloc⟩ := hcross p (hsph ▸ hp)
      refine ⟨γ, hγ0, hγs, hγd, η₀, hη₀, fun η hη => ?_⟩
      have hdc : ContinuousAt (fun z : Plane => dist z c) p := by fun_prop
      filter_upwards [hloc η hη, hdc.eventually (eventually_gt_nhds
        (hr₁.trans_eq (mem_sphere.1 hp.2).symm))] with z hz hzr
      rw [← hz, mem_union, hsame z hzr, or_self])
  -- the chart
  have hQd : ∀ q, Q q ∈ ball c R → mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Φ ∘ Q) q =
      (drawDeriv Φ (ball c R) (Q q)).comp (fderiv ℝ Q q) := fun q hq => by
    have h1 : HasMFDerivAt 𝓘(ℝ, Plane) (𝓡∂ 2) Φ (Q q) (drawDeriv Φ (ball c R) (Q q)) :=
      (hdraw.hasMFDerivWithinAt hq).hasMFDerivAt (isOpen_ball.mem_nhds hq)
    exact (h1.comp q ((hQs.differentiable (by simp) q).hasFDerivAt.hasMFDerivAt)).mfderiv
  let Γ : ColumnChart X :=
    { toFun := Φ ∘ Q
      dom := Q ⁻¹' ball c R
      isOpen_dom := isOpen_ball.preimage hQs.continuous
      rect_subset := fun q hq => hQrect hq
      contMDiffOn := hdraw.smooth.comp hQs.contMDiff.contMDiffOn fun q hq => hq
      injOn := fun q hq q' hq' e => hQinj (hdraw.injOn hq hq' e)
      mapsTo_interior := fun q hq => (hB _ (ball_subset_closedBall hq)).1.2
      positive := fun q hq => by
        rw [hQd q hq]
        exact (hsign _ hq _ _).2 (hQarea q) }
  have hQcb : ∀ q ∈ columnRect, Q q ∈ closedBall c R := fun q hq =>
    ball_subset_closedBall (hQrect hq)
  have hrad : closedBall c r ⊆ closedBall c r₁ := closedBall_subset_closedBall hr₁.le
  have htop : ∀ i, Q (a i, 1) ∈ G ∩ sphere c r₁ := fun i => by
    have hq : (a i, (1 : ℝ)) ∈ columnRect := ⟨Ioo_subset_Icc_self (ha i), by norm_num⟩
    obtain ⟨hrd, hiffG⟩ := hstr _ hq (by simpa using hε.le)
    have hG0 : Q (a i, 1) ∈ G := (hiffG.2 ⟨i, rfl⟩).elim id fun h1 => (hsame _ hrd).1 h1
    refine ⟨hG0, mem_sphere.2 (le_antisymm (mem_closedBall.1 (hQsq
      ⟨Ioo_subset_Icc_self (ha i), by norm_num⟩)) (le_of_not_gt fun hlt => ?_))⟩
    obtain ⟨q', hq', e⟩ := hGopen ⟨Or.inl hG0, mem_ball.2 hlt⟩
    rw [hQinj e] at hq'
    exact absurd hq'.2.2 (lt_irrefl 1)
  -- one of the networks
  have hone : ∀ (M : Network X), M = N ∨ M = N' → ∀ (H : Set Plane),
      H = closedBall c R ∩ Φ ⁻¹' M.trace → IsClosed H → H \ ball c r = G \ ball c r →
      (H ⊆ G ∪ G') → IsDiscPart M W →
      IsColumnPart Γ M a ∧
      (∀ z ∈ closedBall c R, Φ z ∈ M.trace → z ∈ ball c r → z ∈ Q '' openSquare) ∧
      ∀ i j, (a j, (1 : ℝ)) ∈ connectedComponentIn (Γ ⁻¹' M.trace ∩ unitSquare) (a i, 1) ↔
        Net.Linked M.trace W (Φ (ρ (Q (a i, 1)))) (Φ (ρ (Q (a j, 1)))) := by
    intro M hM H hH hHc hHG hHsub hd
    have hopen : ∀ z ∈ closedBall c R, Φ z ∈ M.trace → z ∈ ball c r → z ∈ Q '' openSquare :=
      fun z hz hzT hzb => hGopen ⟨hHsub (hH ▸ ⟨hz, hzT⟩), ball_subset_ball hr₁.le hzb⟩
    have hΓmem : ∀ q ∈ columnRect, (Γ q ∈ M.trace ↔ Q q ∈ H) := fun q hq => by
      rw [hH]
      exact ⟨fun h1 => ⟨hQcb q hq, h1⟩, fun h1 => h1.2⟩
    set K := Γ ⁻¹' M.trace ∩ unitSquare with hK
    have hKeq : K = Q ⁻¹' H ∩ unitSquare := by
      ext q
      exact ⟨fun hq => ⟨(hΓmem q (unitSquare_subset_columnRect hq.2)).1 hq.1, hq.2⟩,
        fun hq => ⟨(hΓmem q (unitSquare_subset_columnRect hq.2)).2 hq.1, hq.2⟩⟩
    have hKc : IsCompact K := hKeq ▸
      (isCompact_Icc.prod isCompact_Icc).inter_left (hHc.preimage hQs.continuous)
    have himage : Q '' K = H ∩ closedBall c r₁ := by
      refine Subset.antisymm ?_ fun z hz => ?_
      · rintro _ ⟨q, hq, rfl⟩
        exact ⟨(hKeq ▸ hq).1, hQsq hq.2⟩
      · obtain ⟨q, hq, rfl⟩ := hGsq ⟨hHsub hz.1, hz.2⟩
        exact ⟨q, hKeq ▸ ⟨hz.1, hq⟩, rfl⟩
    have hinv := continuousOn_invFunOn_image hKc hQs.continuous.continuousOn hQinj.injOn
    have hback : ∀ {q q' : ℝ × ℝ}, q ∈ K → q' ∈ K →
        Q q' ∈ connectedComponentIn (H ∩ closedBall c r₁) (Q q) →
        q' ∈ connectedComponentIn K q := fun {q q'} hq hq' hqq' => by
      rw [← himage] at hqq'
      have := mem_connectedComponentIn_image hinv
        (fun z hz => invFunOn_mem hz) hqq'
      rwa [hQinj.injOn.leftInvOn_invFunOn hq', hQinj.injOn.leftInvOn_invFunOn hq] at this
    have htopK : ∀ i, (a i, (1 : ℝ)) ∈ K ∧ Q (a i, 1) ∈ H := fun i => by
      obtain ⟨h1, h2⟩ := htop i
      have : Q (a i, 1) ∈ H := ((Set.ext_iff.1 hHG _).2
        ⟨h1, hout _ (hr₁.trans_eq (mem_sphere.1 h2).symm)⟩).1
      exact ⟨hKeq ▸ ⟨this, Ioo_subset_Icc_self (ha i), by norm_num⟩, this⟩
    have hlinkW : ∀ x ∈ H ∩ closedBall c r,
        ∃ p ∈ H ∩ sphere c r, p ∈ connectedComponentIn (H ∩ closedBall c r) x := by
      intro x hx
      rw [hH] at hx ⊢
      obtain ⟨p, hp, hxp⟩ := hd.linked (Φ x) ⟨hx.1.2, (hcar x hx.1.1).2.1.2 hx.2⟩
      have hmaps : MapsTo W.coord (M.trace ∩ W.carrier)
          (closedBall c R ∩ Φ ⁻¹' M.trace ∩ closedBall c r) := fun y hy =>
        ⟨⟨closedBall_subset_closedBall hrR.le hy.2.2, by
          show Φ (W.coord y) ∈ M.trace
          rw [hΦdef, W.coord.left_inv (by rw [W.coord_source]; exact hy.2.1)]
          exact hy.1⟩, hy.2.2⟩
      have := mem_connectedComponentIn_image (W.continuousOn_coord.mono inter_subset_right)
        hmaps hxp
      rw [hΦdef, W.coord.right_inv (ht hx.1.1)] at this
      exact ⟨W.coord p, ⟨(hmaps ⟨hp.1, W.rim_subset_carrier hp.2⟩).1, hp.2.2⟩, this⟩
    refine ⟨⟨hamono, ha, fun cc => ?_, ?_, ?_, fun q hq hqT => ?_, ⟨ε, hε, fun q hq hqε => ?_⟩,
      fun x hx => ?_⟩, hopen, fun i j => ?_⟩
    · by_cases hdis : Disjoint (M.plaque cc '' unitSquare) (Γ '' columnRect)
      · exact Or.inr hdis
      obtain ⟨_, hy, q, hq, rfl⟩ := not_disjoint_iff.1 hdis
      have hsub := ((hB _ (hQcb q hq)).2 M hM).1 cc hy
      refine Or.inl ⟨fun y hy' => ?_, ?_⟩
      · have hyc := hsub hy'
        have hz : W.coord y ∈ closedBall c R :=
          closedBall_subset_closedBall hrR.le (ball_subset_closedBall hyc.2)
        have e : Φ (W.coord y) = y := W.coord.left_inv (by rw [W.coord_source]; exact hyc.1)
        obtain ⟨q', hq', e'⟩ := hopen _ hz (by rw [e]; exact Or.inl (mem_iUnion.2 ⟨cc, hy'⟩))
          ((hcar _ hz).1.1 (e.symm ▸ hyc))
        exact ⟨q', hq', (congrArg Φ e').trans e⟩
      · obtain ⟨q₀, hq₀, hy₀⟩ := hy
        rcases hM with rfl | rfl
        · exact hU.coupon cc q₀ hq₀ (hy₀ ▸ (hB _ (hQcb q hq)).1.1.1)
        · exact hU'.coupon cc q₀ hq₀ (hy₀ ▸ (hB _ (hQcb q hq)).1.1.2)
    · rintro rr s hs ⟨q, hq, he⟩
      rcases hM with rfl | rfl
      · have hm : (M.strand rr s).1 ∈ U := he ▸ (hB _ (hQcb q hq)).1.1.1
        exact ⟨hU.slice rr s hs hm, hU.framing rr s hs hm, hU.colour rr s hs hm⟩
      · have hm : (M.strand rr s).1 ∈ U' := he ▸ (hB _ (hQcb q hq)).1.1.2
        exact ⟨hU'.slice rr s hs hm, hU'.framing rr s hs hm, hU'.colour rr s hs hm⟩
    · rintro b ⟨q, hq, he⟩
      exact hd.ends b (he ▸ ((hB _ (hQcb q hq)).2 M hM).2 b he)
    · exact hins q hq (hHsub ((hΓmem q hq).1 hqT))
    · obtain ⟨hrd, hiffQ⟩ := hstr q hq hqε
      rw [hΓmem q hq, ← hiffQ, mem_union, hsame _ hrd, or_self]
      exact ⟨fun h1 => ((Set.ext_iff.1 hHG _).1 ⟨h1, hout _ hrd⟩).1,
        fun h1 => ((Set.ext_iff.1 hHG _).2 ⟨h1, hout _ hrd⟩).1⟩
    · have hxH : Q x ∈ H ∩ closedBall c r₁ := himage ▸ mem_image_of_mem Q hx
      obtain ⟨e, he, hxe⟩ := hρ.exists_linked_outer hHG hlinkW hxH
      obtain ⟨q, hq, rfl⟩ := hGsq ⟨hHsub he.1, sphere_subset_closedBall he.2⟩
      have hq1 : q.2 = 1 := le_antisymm hq.2.2 (le_of_not_gt fun hlt => by
        have hq' := hins q (unitSquare_subset_columnRect hq) (hHsub he.1)
        exact (mem_sphere.1 he.2).not_lt
          (mem_ball.1 (hQopen ⟨hq'.1, hq'.2.1, hlt⟩)))
      have hqr := unitSquare_subset_columnRect hq
      obtain ⟨i, hi⟩ := (hstr q hqr (by rw [hq1]; linarith)).2.1 (hHsub he.1)
      have hqi : q = (a i, 1) := Prod.ext hi.symm hq1
      have hqK : q ∈ K := by rw [hKeq]; exact ⟨he.1, hq⟩
      have hcomp := hback hx hqK hxe
      rw [hqi] at hcomp
      refine ⟨i, ?_⟩
      rw [← connectedComponentIn_eq hcomp]
      exact mem_connectedComponentIn hx
    · have hsub : Q (a i, 1) ∈ G ∩ sphere c r₁ ∧ Q (a j, 1) ∈ G ∩ sphere c r₁ :=
        ⟨htop i, htop j⟩
      have hiff1 := hρ.linked_outer_iff hHc hGc hHG hsub.1 hsub.2
      have hring : ∀ i, Q (a i, 1) ∈ ring G c r r₁ := fun i =>
        ⟨(htop i).1, sphere_subset_closedBall (htop i).2,
          hout _ (hr₁.trans_eq (mem_sphere.1 (htop i).2).symm)⟩
      constructor
      · intro hij
        have h1 : Q (a j, 1) ∈ connectedComponentIn (H ∩ closedBall c r₁) (Q (a i, 1)) :=
          himage ▸ mem_connectedComponentIn_image hQs.continuous.continuousOn
            (mapsTo_image Q K) hij
        have h2 := hiff1.1 h1
        exact mem_connectedComponentIn_image
          (hΦc.mono (inter_subset_right.trans (closedBall_subset_closedBall hrR.le)))
          (show MapsTo Φ (H ∩ closedBall c r) (M.trace ∩ W.carrier) from fun z hz => ⟨(hH ▸ hz.1 : z ∈ closedBall c R ∩ Φ ⁻¹' M.trace).2,
            (hcar z (closedBall_subset_closedBall hrR.le hz.2)).2.1.2 hz.2⟩) h2
      · intro hij
        refine hback (htopK i).1 (htopK j).1 (hiff1.2 ?_)
        have hmaps : MapsTo W.coord (M.trace ∩ W.carrier) (H ∩ closedBall c r) := fun y hy => by
          rw [hH]
          refine ⟨⟨closedBall_subset_closedBall hrR.le hy.2.2, ?_⟩, hy.2.2⟩
          show Φ (W.coord y) ∈ M.trace
          rw [hΦdef, W.coord.left_inv (by rw [W.coord_source]; exact hy.2.1)]
          exact hy.1
        have := mem_connectedComponentIn_image (W.continuousOn_coord.mono inter_subset_right)
          hmaps hij
        rwa [hΦdef, W.coord.right_inv (ht (closedBall_subset_closedBall hrR.le
            (sphere_subset_closedBall (hρ.mem _ (hring j)).1.2))),
          W.coord.right_inv (ht (closedBall_subset_closedBall hrR.le
            (sphere_subset_closedBall (hρ.mem _ (hring i)).1.2)))] at this
  obtain ⟨hN, hNo, hNl⟩ := hone N (Or.inl rfl) G rfl hGc rfl subset_union_left h
  obtain ⟨hN', hN'o, hN'l⟩ :=
    hone N' (Or.inr rfl) G' rfl hG'c hGG' subset_union_right h'
  have hrimpt : ∀ i, Φ (ρ (Q (a i, 1))) ∈ N.trace ∩ W.rim := fun i => by
    obtain ⟨h1, h2⟩ := htop i
    obtain ⟨hG1, hS⟩ := (hρ.mem _ ⟨h1, sphere_subset_closedBall h2,
      hout _ (hr₁.trans_eq (mem_sphere.1 h2).symm)⟩).1
    exact ⟨hG1.2, (hcar _ hG1.1).2.2.2 hS⟩
  refine ⟨Γ, n, a, hN, hN', ?_, fun i j => ?_⟩
  · -- off the open square the figures agree
    have key : ∀ (M : Network X), (∀ z ∈ closedBall c R, Φ z ∈ M.trace → z ∈ ball c r →
        z ∈ Q '' openSquare) → ∀ x ∈ M.trace, x ∈ (Γ '' openSquare)ᶜ → x ∈ W.openPartᶜ := by
      intro M hMo x hx hxS hxo
      have hz : W.coord x ∈ closedBall c R :=
        closedBall_subset_closedBall hrR.le (ball_subset_closedBall hxo.2)
      have e : Φ (W.coord x) = x := W.coord.left_inv (by rw [W.coord_source]; exact hxo.1)
      obtain ⟨q, hq, hq'⟩ := hMo _ hz (e.symm ▸ hx) ((hcar _ hz).1.1 (e.symm ▸ hxo))
      exact hxS ⟨q, hq, (congrArg Φ hq').trans e⟩
    have hf : ∀ (M : Network X), ∀ z ∈ M.strandFigure D.height, z.1.1 ∈ M.trace := by
      rintro M z ⟨rr, s, hs, -, _, -, _, -, _, rfl⟩
      exact Or.inr (mem_iUnion.2 ⟨rr, s, hs, rfl⟩)
    have hf2 : ∀ (M : Network X), ∀ w ∈ M.couponFigure, ∀ q, (w.1 q).1 ∈ M.trace := by
      intro M w hw q
      obtain ⟨cc, hcc⟩ := Network.exists_plaque_of_mem_couponFigure hw
      obtain ⟨q', hq', e⟩ := hcc q
      exact Or.inl (mem_iUnion.2 ⟨cc, q', hq', (congrArg Prod.fst e).symm⟩)
    refine ⟨Set.ext fun z => ⟨?_, ?_⟩, Set.ext fun w => ⟨?_, ?_⟩⟩
    · rintro ⟨hz, hzS⟩
      exact ⟨((Set.ext_iff.1 hagree.1 z).1 ⟨hz, key N hNo _ (hf N z hz) hzS⟩).1, hzS⟩
    · rintro ⟨hz, hzS⟩
      exact ⟨((Set.ext_iff.1 hagree.1 z).2 ⟨hz, key N' hN'o _ (hf N' z hz) hzS⟩).1, hzS⟩
    · rintro ⟨hw, q, hq⟩
      exact ⟨((Set.ext_iff.1 hagree.2 w).1 ⟨hw, q, key N hNo _ (hf2 N w hw q) hq⟩).1, q, hq⟩
    · rintro ⟨hw, q, hq⟩
      exact ⟨((Set.ext_iff.1 hagree.2 w).2 ⟨hw, q, key N' hN'o _ (hf2 N' w hw q) hq⟩).1, q, hq⟩
  · rw [hNl, hN'l]
    exact hiff _ (hrimpt i) _ (hrimpt j)

end DefectTQFT.FRS

end
