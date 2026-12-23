/-
The star and the circle of a triangle seen from one of its corners.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Cells.Chart
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Cells.Halves
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.StarShrink
import Canon.Lemmas.HandleCalculus.LineField.Proofs.PairProduct
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SideMatching
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SideTube

/-!
# The star of a triangle

The star of a triangle less the triangle is connected, its circle meets the middle of the chart of
a corner in one point on each side of the sheet, and there a side coordinate is the normal one
times a function with a logarithm that is real in the middle.

## Main definitions

* `Canon.ShadowRow.signedSide`: a side coordinate times its sign.

## Main results

* `Canon.ShadowRow.IsSetting.isPreconnected_openStarDiff`: the star.
* `Canon.ShadowRow.IsSetting.exists_planePoints`: the two points in the middle.
* `Canon.ShadowRow.IsSetting.exists_log_sideRatio`: the side coordinate against the normal one.
-/

open Set Metric Filter Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
    Topology
open HandleCalculus HandleCalculus.LineField

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*}

/-- The side coordinate in a frame of a point, times its sign. -/
def signedSide (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) (G : (Fin 4 → ℝ) → E) (κ : Fin 3) (σ : ℝ)
    (x : E) : ℂ :=
  (σ : ℂ) * sideCoord κ σ (cornerCoord A G x)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E}
  {κ : Fin 3} {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {v : E} {p : Fin 3 → E} {r : Finset E} {x : E}

/-- The middle of the chart is where the last coordinate in a frame vanishes. -/
theorem IsSetting.mem_middle_iff (h : IsSetting oW X T K g) (hv : v ∈ X)
    (hA : IsSheetFrame X (g v) κ A) (hx : x ∈ g v '' Icc (-1) 1) :
    x ∈ chartHalf g v true ∩ chartHalf g v false ↔ cornerCoord A (g v) x 3 = 0 := by
  rw [chartHalf_inter (h.isPositiveCube v hv).1.1, cornerCoord, hA.last]
  constructor
  · rintro ⟨q, ⟨hq, h0⟩, rfl⟩
    rwa [LineField.cubeCoord, (h.isPositiveCube v hv).1.1.leftInvOn_invFunOn hq]
  · intro h0
    obtain ⟨h1, h2⟩ := IsSetting.cubeCoord_spec hx
    exact ⟨_, ⟨h1, h0⟩, h2⟩

/-- The points properly above a face at a vertex are in its chart. -/
theorem IsSetting.openStarDiff_subset_image (h : IsSetting oW X T K g) (hv : v ∈ X)
    (hvr : v ∈ r) (hx : x ∈ openStarDiff K r) : x ∈ g v '' Icc (-1) 1 := by
  obtain ⟨s, hs, hrs, hxs⟩ := hx
  exact h.convexHull_subset_image hv hs
    (subset_convexHull ℝ _ (Finset.mem_coe.2 (hrs.subset hvr))) (openFace_subset_convexHull s hxs)

/-- The side coordinates are continuous on the image of the chart. -/
theorem IsSetting.continuousOn_signedSide (h : IsSetting oW X T K g) (hv : v ∈ X)
    (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) (κ : Fin 3) (σ : ℝ) :
    ContinuousOn (signedSide A (g v) κ σ) (g v '' Icc (-1) 1) :=
  continuousOn_const.mul
    ((continuous_sideCoord κ σ).comp_continuousOn (h.continuousOn_cornerCoord hv A))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- In the middle the side coordinates are real. -/
theorem signedSide_im {σ : ℝ} (hx : cornerCoord A (g v) x 3 = 0) :
    (signedSide A (g v) κ σ x).im = 0 := by
  simp [signedSide, sideCoord, hx]

variable (h : IsSetting oW X T K g) (hA : IsCornerFrame X (g v) κ A p)
  (hp : (restrict K X).IsOrderedFace p) (hv : v ∈ range p)


/-- A vertex of a listed face is in the polyhedron. -/
theorem mem_of_mem_range (hp : (restrict K X).IsOrderedFace p) (hv : v ∈ range p) : v ∈ X := by
  obtain ⟨i, rfl⟩ := hv
  exact hp.2.2 (by simp)

include h hA hp hv

/-- Inside the triangle the plane point is in the core. -/
theorem IsSetting.planeCoord_mem_sheetCore (hx : x ∈ openFace (Finset.univ.image p)) :
    LineField.planeCoord (cornerCoord A (g v) x) ∈ sheetCore κ := by
  by_contra hn
  obtain ⟨w, hw, hw1, rfl⟩ := hx
  rw [Finset.sum_image hp.1.injOn, Fin.sum_univ_three] at hw1
  rw [Finset.sum_image hp.1.injOn, Fin.sum_univ_three] at hn
  have hw' : ∀ i, 0 < w (p i) := fun i => hw _ (by simp)
  rw [(h.planeCoord_listed hp hv A (hw' 0).le (hw' 1).le (hw' 2).le hw1).2] at hn
  obtain ⟨s, ⟨l, m, n, hl, hm, hn', h1, e⟩, hs⟩ := (((tendsto_sub_diagonal _).eventually
    (eventually_exists_weights hA.turn_pos.ne' (hw' 0) (hw' 1) (hw' 2) hw1)).and
      self_mem_nhdsWithin).exists
  obtain ⟨hmem, eP⟩ := h.planeCoord_listed hp hv A hl.le hm.le hn'.le h1
  have h0 := (hA.inSheet _ hmem).2.2
  rw [eP, ← e] at h0
  exact (sideFun_sub_diagonal_neg hn hs).ne h0

omit hA in
/-- **The circle is connected.** -/
theorem IsSetting.isPreconnected_levelFibre [FiniteDimensional ℝ E]
    (ht3 : (Finset.univ.image p).card = 3) :
    IsPreconnected (levelFibre K X (Finset.univ.image p)) := by
  have ht : (Finset.univ.image p) ∈ (restrict K X).faces := hp.2
  have hvt : v ∈ (Finset.univ.image p) := by simpa using hv
  have hH := h.isHalvedAt (ht.2 hvt)
  have hhalf : ∀ b, IsPreconnected (levelFibre K X (Finset.univ.image p) ∩ chartHalf g v b) ∧
      (levelFibre K X (Finset.univ.image p) ∩ chartHalf g v b ∩ chartHalf g v (!b)).Nonempty :=
          fun b => by
    obtain ⟨φ, hφc, hφ, hsph⟩ := exists_halfFibre_ball hH (b := b) ht hvt (n := 1) (by omega)
    refine ⟨hφ.image_eq ▸ (convex_closedBall _ _).isPreconnected.image φ hφc, φ (fun _ => 1), ?_⟩
    have : φ (fun _ => 1) ∈ φ '' sphere (0 : Fin 1 → ℝ) 1 :=
      mem_image_of_mem φ (mem_sphere_zero_iff_norm.2 (by simp))
    rw [hsph] at this
    refine ⟨this.1, this.2.resolve_right ?_⟩
    rintro ⟨t', ht', hne, hxt'⟩
    exact hne (Finset.eq_of_subset_of_card_le
      (subset_of_mem_levelFibre ht h.card_le ⟨this.1.1, hxt'⟩) (ht3.symm ▸ h.card_le t' ht')).symm
  have hun : levelFibre K X (Finset.univ.image p) =
      (levelFibre K X (Finset.univ.image p) ∩ chartHalf g v true) ∪
          (levelFibre K X (Finset.univ.image p) ∩ chartHalf g v false) := by
    rw [← inter_union_distrib_left, chartHalf_union, eq_comm, inter_eq_left]
    exact fun x hx => h.openStarDiff_subset_image (ht.2 hvt) hvt
      (levelPiece_subset_openStarDiff h.fullSet_eq ht hx.1)
  rw [hun]
  obtain ⟨z, ⟨hz, hzt⟩, hzf⟩ := (hhalf true).2
  exact (hhalf true).1.union z ⟨hz, hzt⟩ ⟨hz, hzf⟩ (hhalf false).1

omit hA in
/-- **The star less the triangle is connected.** -/
theorem IsSetting.isPreconnected_openStarDiff [FiniteDimensional ℝ E]
    (ht3 : (Finset.univ.image p).card = 3) :
    IsPreconnected (openStarDiff K (Finset.univ.image p)) := by
  have ht : (Finset.univ.image p) ∈ (restrict K X).faces := hp.2
  have hC : ∀ z ∈ levelFibre K X (Finset.univ.image p), z ∈ openStarDiff K (Finset.univ.image p)
      := fun z hz =>
    levelPiece_subset_openStarDiff h.fullSet_eq ht hz.1
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨r, hr, hpr, hxr⟩ := hx
  obtain ⟨s, hs, hps, hys⟩ := hy
  obtain ⟨a, ha, har, -⟩ := exists_mem_levelFibre h.card_le ht ht3 hr hpr hxr
  obtain ⟨b, hb, hbs, -⟩ := exists_mem_levelFibre h.card_le ht ht3 hs hps hys
  refine ⟨segment ℝ x a ∪ levelFibre K X (Finset.univ.image p) ∪ segment ℝ b y, ?_,
    .inl (.inl (left_mem_segment _ _ _)), .inr (right_mem_segment _ _ _),
    ((convex_segment _ _).isPreconnected.union a (right_mem_segment _ _ _) ha
      (h.isPreconnected_levelFibre hp hv ht3)).union b (.inr hb) (left_mem_segment _ _ _)
        (convex_segment _ _).isPreconnected⟩
  rintro z ((hz | hz) | hz)
  · exact ⟨r, hr, hpr, (convex_openFace r).segment_subset hxr har hz⟩
  · exact hC z hz
  · exact ⟨s, hs, hps, (convex_openFace s).segment_subset hbs hys hz⟩

/-- **The two points of the circle in the middle**, one on each side of the sheet. -/
theorem IsSetting.exists_planePoints [FiniteDimensional ℝ E]
    (ht3 : (Finset.univ.image p).card = 3) :
    ∃ a b : E, levelFibre K X (Finset.univ.image p) ∩ chartHalf g v true ∩ chartHalf g v false =
        {a, b} ∧ a ≠ b ∧
      0 < (cornerNormal A (g v) a).re ∧ (cornerNormal A (g v) b).re < 0 := by
  have ht : (Finset.univ.image p) ∈ (restrict K X).faces := hp.2
  have hvt : v ∈ (Finset.univ.image p) := by simpa using hv
  have hvX : v ∈ X := ht.2 hvt
  have himg : ∀ z ∈ levelFibre K X (Finset.univ.image p), z ∈ g v '' Icc (-1) 1 := fun z hz =>
    h.openStarDiff_subset_image hvX hvt (levelPiece_subset_openStarDiff h.fullSet_eq ht hz.1)
  obtain ⟨φ, -, hφ, hsph⟩ :=
    exists_halfFibre_ball (h.isHalvedAt hvX) (b := true) ht hvt (n := 1) (by omega)
  have hset : levelFibre K X (Finset.univ.image p) ∩ chartHalf g v true ∩ chartHalf g v false =
      φ '' sphere (0 : Fin 1 → ℝ) 1 := by
    rw [hsph]
    refine Subset.antisymm (fun z hz => ⟨hz.1, .inl hz.2⟩) fun z hz => ⟨hz.1, hz.2.resolve_right ?_⟩
    rintro ⟨t', ht', hne, hzt'⟩
    exact hne (Finset.eq_of_subset_of_card_le
      (subset_of_mem_levelFibre ht h.card_le ⟨hz.1.1, hzt'⟩) (ht3.symm ▸ h.card_le t' ht')).symm
  have hsphere : sphere (0 : Fin 1 → ℝ) 1 = {fun _ => 1, fun _ => -1} := by
    ext z
    have hz : ‖z‖ = |z 0| := le_antisymm
      ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => by fin_cases i; exact le_rfl)
      (norm_le_pi_norm z 0)
    rw [mem_sphere_zero_iff_norm, hz, abs_eq zero_le_one]
    simp [funext_iff, Fin.forall_fin_one]
  -- a point of either sign
  have hsign : ∀ b : Bool, ∃ z ∈ levelFibre K X (Finset.univ.image p) ∩ chartHalf g v true ∩
      chartHalf g v false,
      0 < Canon.CraneYetter.sideSign b * (cornerNormal A (g v) z).re := fun b => by
    obtain ⟨x₂, hx₂⟩ := openFace_nonempty (K.nonempty_of_mem_faces ht.1)
    have hx₂t := openFace_subset_convexHull _ hx₂
    obtain ⟨O, hO, hxO, hOsub⟩ := exists_star_nhds h.isManifold.1 ht.1 hx₂
    let e := LinearMap.equivOfDetNeZero A hA.frame.det_pos.ne'
    let q : ℝ → Fin 4 → ℝ := fun c =>
      sheetPoint (LineField.planeCoord (cornerCoord A (g v) x₂)) +
        ![0, 0, Canon.CraneYetter.sideSign b * c, 0]
    have hball := h.cubeCoord_mem_ball hvX ht.1 hvt hx₂
    have hsheet := hA.inSheet x₂ (by simpa using hx₂t)
    have hq0 : e.symm (q 0) = LineField.cubeCoord (g v) x₂ := by
      rw [show q 0 = e (LineField.cubeCoord (g v) x₂) from ?_, e.symm_apply_apply]
      show q 0 = cornerCoord A (g v) x₂
      conv_rhs => rw [hsheet.eq_sheetPoint]
      ext i
      fin_cases i <;> simp [q, sheetPoint]
    have hqc : Continuous fun c => e.symm (q c) := by
      refine e.symm.toLinearMap.continuous_of_finiteDimensional.comp (continuous_const.add ?_)
      exact continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
    have hgc : ContinuousAt (g v) (e.symm (q 0)) := hq0 ▸
      (h.isPositiveCube v hvX).1.continuousOn.continuousAt (closedBall_zero_one_eq ▸
        closedBall_mem_nhds_of_mem hball)
    have hgx : g v (e.symm (q 0)) = x₂ := hq0 ▸ (IsSetting.cubeCoord_spec
      (h.convexHull_subset_image hvX ht.1 (subset_convexHull ℝ _ (Finset.mem_coe.2 hvt)) hx₂t)).2
    obtain ⟨c, ⟨hc1, hc2⟩, hc⟩ := ((((hqc.tendsto 0).eventually_mem
        (hq0 ▸ isOpen_ball.mem_nhds hball)).and
      ((hgc.tendsto.comp (hqc.tendsto 0)).eventually_mem (hgx.symm ▸ hO.mem_nhds hxO))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) |>.and self_mem_nhdsWithin).exists
    replace hc : 0 < c := hc
    set y := g v (e.symm (q c))
    have hyc : e.symm (q c) ∈ Icc (-1 : Fin 4 → ℝ) 1 :=
      closedBall_zero_one_eq ▸ ball_subset_closedBall hc1
    have hyξ : cornerCoord A (g v) y = q c := by
      rw [cornerCoord, LineField.cubeCoord,
        (h.isPositiveCube v hvX).1.1.leftInvOn_invFunOn hyc]
      exact e.apply_symm_apply (q c)
    obtain ⟨r, hr, htr, hyr⟩ := hOsub y ⟨h.isSubdivision.space_eq.symm.subset
      (h.image_subset v hvX (mem_image_of_mem _ hyc)), hc2⟩
    have hne : (Finset.univ.image p) ≠ r := fun e' => by
      have := (hA.inSheet y (by simpa using (e'.symm ▸ openFace_subset_convexHull r hyr :
        y ∈ convexHull ℝ ((Finset.univ.image p : Finset E) : Set E)))).1
      rw [hyξ] at this
      rcases b <;> simp [q, sheetPoint, Canon.CraneYetter.sideSign, hc.ne'] at this
    obtain ⟨z, hz, hzr, d, hd, hval⟩ := exists_mem_levelFibre h.card_le ht ht3 hr
      (Finset.ssubset_iff_subset_ne.2 ⟨htr, hne⟩) hyr
    obtain ⟨a, ha, ha0⟩ := h.exists_affine_cornerNormal hA hp hv hr htr
    have he : cornerNormal A (g v) z = d • cornerNormal A (g v) y := by
      rw [ha (openFace_subset_convexHull r hzr), ha (openFace_subset_convexHull r hyr)]
      exact hval ℂ a ha0
    have hn : cornerNormal A (g v) y = (Canon.CraneYetter.sideSign b * c : ℝ) := by
      rw [cornerNormal, hyξ]
      apply Complex.ext <;> simp [q, normalCoord, sheetPoint]
    refine ⟨z, ?_, ?_⟩
    · rw [inter_assoc]
      refine ⟨hz, (h.mem_middle_iff hvX hA.frame (himg z hz)).2 ?_⟩
      have := congrArg Complex.im he
      simpa [cornerNormal, normalCoord, hyξ, q, sheetPoint] using this
    · rw [he, hn]
      rcases b <;> simp [Canon.CraneYetter.sideSign] <;> positivity
  obtain ⟨a, ha, ha'⟩ := hsign true
  obtain ⟨b, hb, hb'⟩ := hsign false
  simp only [Canon.CraneYetter.sideSign] at ha' hb'
  norm_num at ha' hb'
  have hab : a ≠ b := fun e => by rw [e] at ha'; linarith
  refine ⟨a, b, ?_, hab, ha', hb'⟩
  rw [hset, hsphere, image_pair] at ha hb ⊢
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [absurd rfl hab, rfl, pair_comm _ _, absurd rfl hab]

/-- **The side coordinate against the normal one.**  Their ratio has a logarithm round the
triangle that is real in the middle of the chart and vanishes over the core. -/
theorem IsSetting.exists_log_sideRatio [FiniteDimensional ℝ E] {σ : ℝ}
    (hne : ∀ x ∈ openStarDiff K (Finset.univ.image p), sideCoord κ σ (cornerCoord A (g v) x) ≠ 0) :
    ∃ L : E → ℂ, ContinuousOn L (openStarDiff K (Finset.univ.image p)) ∧
      (∀ x ∈ openStarDiff K (Finset.univ.image p), Complex.exp (L x) =
        sideCoord κ σ (cornerCoord A (g v) x) / cornerNormal A (g v) x) ∧
      (∀ x ∈ openStarDiff K (Finset.univ.image p), cornerCoord A (g v) x 3 = 0 → (L x).im = 0) ∧
      ∀ x ∈ openStarDiff K (Finset.univ.image p),
        LineField.planeCoord (cornerCoord A (g v) x) ∈ sheetCore κ → L x = 0 := by
  have ht : (Finset.univ.image p) ∈ (restrict K X).faces := hp.2
  have hvt : v ∈ (Finset.univ.image p) := by simpa using hv
  have hvX : v ∈ X := ht.2 hvt
  set ξ := cornerCoord A (g v)
  set Ω := openStarDiff K (Finset.univ.image p)
  obtain ⟨x₂, hx₂⟩ := openFace_nonempty (K.nonempty_of_mem_faces ht.1)
  have hx₂t := openFace_subset_convexHull _ hx₂
  have hx₂i := h.convexHull_subset_image hvX ht.1
    (subset_convexHull ℝ _ (Finset.mem_coe.2 hvt)) hx₂t
  obtain ⟨U, hU, hxU, hUsub⟩ := mem_nhdsWithin.1
    ((continuous_planeCoord.continuousAt.comp_continuousWithinAt
      (h.continuousOn_cornerCoord hvX A x₂ hx₂i)).preimage_mem_nhdsWithin
        ((isOpen_sheetCore κ).mem_nhds (h.planeCoord_mem_sheetCore hA hp hv hx₂)))
  have himg : ∀ x ∈ Ω, x ∈ g v '' Icc (-1) 1 := fun x hx =>
    h.openStarDiff_subset_image hvX hvt hx
  have hn : ∀ x ∈ Ω, cornerNormal A (g v) x ≠ 0 := fun x hx =>
    (h.openStarDiff_spec hA hp hv hx).2
  have hΩ : ∀ x ∈ Ω, ∀ c ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap x₂ x c ∈ Ω := fun x hx c hc =>
    lineMap_mem_openStarDiff hx₂t hx hc
  have hbd : Bornology.IsBounded Ω :=
    ((h.isManifold.1.isCompact_biUnion fun r _ =>
      r.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded).subset fun x hx => by
        obtain ⟨r, hr, -, hxr⟩ := hx
        exact mem_biUnion hr (openFace_subset_convexHull r hxr)
  let F : E → ℂ := fun x => sideCoord κ σ (ξ x) / cornerNormal A (g v) x
  have hF : ContinuousOn F Ω := by
    refine ContinuousOn.div ?_ ?_ hn
    · exact (continuous_sideCoord κ σ).comp_continuousOn
        ((h.continuousOn_cornerCoord hvX A).mono himg)
    · exact (continuous_normalCoord : Continuous normalCoord).comp_continuousOn
        ((h.continuousOn_cornerCoord hvX A).mono himg)
  obtain ⟨L, hLc, hL, η, hη, hLU⟩ := exists_log_toward (F := F) (l := fun _ => 0) hbd hΩ hF
    (fun x hx => div_ne_zero (hne x hx) (hn x hx)) (hU.mem_nhds hxU) continuousOn_const
    fun x hx => by
      rw [Complex.exp_zero]
      simp only [F]
      rw [sideCoord_eq_normalCoord (hUsub ⟨hx.2, himg x hx.1⟩)]
      exact (div_self (hn x hx.1)).symm
  refine ⟨L, hLc, hL, fun x hx hx3 => ?_, fun x hx hcore => ?_⟩
  swap
  · -- over the core the ratio is one on the way to the inner point
    have hc : Continuous fun c : ℝ => AffineMap.lineMap x₂ x c := AffineMap.lineMap_continuous
    obtain ⟨c, hc1, hc2⟩ := (((hc.tendsto' 0 x₂ (by simp)).eventually_mem
      (ball_mem_nhds x₂ hη)).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) |>.and
        (Ioc_mem_nhdsGT one_pos)).exists
    obtain ⟨r, hr, hpr, hxr⟩ := id hx
    have hone : ∀ d ∈ Ioc (0 : ℝ) 1, F (AffineMap.lineMap x₂ x d) = 1 := fun d hd => by
      have e := h.cornerCoord_lineMap hvX A hr (h.convexHull_subset_image hvX hr
          (subset_convexHull ℝ _ (Finset.mem_coe.2 (hpr.subset hvt))))
        (convexHull_mono (Finset.coe_subset.2 hpr.subset) hx₂t)
        (openFace_subset_convexHull r hxr) (Ioc_subset_Icc_self hd)
      have hP : LineField.planeCoord (ξ (AffineMap.lineMap x₂ x d)) ∈ sheetCore κ := by
        show LineField.planeCoord (cornerCoord A (g v) _) ∈ _
        rw [e, ← planeLinear_apply, map_add, map_smul, map_sub, planeLinear_apply, planeLinear_apply,
          add_comm, ← AffineMap.lineMap_apply_module']
        exact (convex_sheetCore κ).lineMap_mem (h.planeCoord_mem_sheetCore hA hp hv hx₂) hcore
          (Ioc_subset_Icc_self hd)
      simp only [F]
      rw [sideCoord_eq_normalCoord hP]
      exact div_self (hn _ (hΩ x hx d hd))
    have key := Complex.log_sub_log_eq_of_isPreconnected (isPreconnected_Ioc (a := (0 : ℝ)) (b := 1))
      (ℓ₁ := fun d => L (AffineMap.lineMap x₂ x d)) (ℓ₂ := fun _ => (0 : ℂ))
      (hLc.comp AffineMap.lineMap_continuous.continuousOn fun d hd => hΩ x hx d hd)
      continuousOn_const
      (fun d hd => by rw [Complex.exp_zero]; exact (hL _ (hΩ x hx d hd)).trans (hone d hd))
      hc2 (right_mem_Ioc.2 one_pos)
    simp [hLU _ ⟨hΩ x hx c hc2, hc1⟩] at key
    exact key
  have hreal : ∀ c ∈ Ioc (0 : ℝ) 1, (F (AffineMap.lineMap x₂ x c)).im = 0 := fun c hc => by
    obtain ⟨r, hr, hpr, hxr⟩ := hx
    have e := h.cornerCoord_lineMap hvX A hr (h.convexHull_subset_image hvX hr
        (subset_convexHull ℝ _ (Finset.mem_coe.2 (hpr.subset hvt))))
      (convexHull_mono (Finset.coe_subset.2 hpr.subset) hx₂t)
      (openFace_subset_convexHull r hxr) (Ioc_subset_Icc_self hc)
    have h3 : ξ (AffineMap.lineMap x₂ x c) 3 = 0 := by
      show cornerCoord A (g v) _ 3 = 0
      rw [e]
      simp [ξ, hx3, (hA.inSheet x₂ (by simpa using hx₂t)).2.1]
    simp [F, Complex.div_im, cornerNormal, normalCoord, sideCoord, ξ, h3]
  have hc : Continuous fun c : ℝ => AffineMap.lineMap x₂ x c := AffineMap.lineMap_continuous
  obtain ⟨c, hc1, hc2⟩ := (((hc.tendsto' 0 x₂ (by simp)).eventually_mem
    (ball_mem_nhds x₂ hη)).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) |>.and
      (Ioc_mem_nhdsGT one_pos)).exists
  rw [im_log_toward_eq hΩ hLc hL hx hreal hc2, hLU _ ⟨hΩ x hx c hc2, hc1⟩, Complex.zero_im]

end Canon.ShadowRow

end
