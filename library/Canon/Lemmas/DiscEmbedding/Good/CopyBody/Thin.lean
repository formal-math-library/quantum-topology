/-
The coordinates of a capped body send the pieces of the copies to surfaces.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.Coords
import Canon.Lemmas.DiscEmbedding.Good.StageNormal.Surfaces

/-!
# The coordinates of a capped body are thin

The coordinates of a capped body are made of finitely many smooth formulas on each piece, so
slices of them and products of lines of tori, rays of collars and curves in caps with squares go
to sets covered by surfaces.

## Main results

* `DiscEmbedding.CappedBody.Radii.isSurfaceCovered_rootMap_slice`, `_childMap_slice`,
  `_capMap_slice`: slices.
* `DiscEmbedding.CappedBody.Radii.isSurfaceCovered_rootMap_line`, `_childMap_line`,
  `_childMap_quarter`, `_childMap_ray`, `_childMap_keptCurve`, `_childMap_tubeCurve`,
  `_childMap_torusCurve`, `_capMap_curve`: products with squares.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

theorem hasSmoothPieces_collarLevel (b : ℝ) :
    HasSmoothPieces 𝓘(ℝ, ℝ) (collarLevel b) univ :=
  (hasSmoothPieces_norm (F := ℂ)).contDiff_comp
    (φ := fun t => Real.smoothTransition ((1 - t - b) / b))
    (Real.smoothTransition.contDiff.comp
      (((contDiff_const.sub contDiff_id).sub contDiff_const).div_const _))

theorem contDiffOn_bandFibre (turn : Bool) :
    ContDiffOn ℝ ∞ (fun u : ℝ × ℂ => bandFibre turn u.1 u.2) {u | |u.2.re| < 1 / 4} := by
  have hre : ContDiff ℝ ∞ fun u : ℝ × ℂ => u.2.re := reCLM.contDiff.comp contDiff_snd
  have hoff : ContDiffOn ℝ ∞ (fun u : ℝ × ℂ => offInv u.2.re) {u | |u.2.re| < 1 / 4} := by
    have hpos : ∀ u ∈ {u : ℝ × ℂ | |u.2.re| < 1 / 4}, 0 < 1 - (4 * u.2.re) ^ 2 := fun u hu => by
      have hu' : |u.2.re| < 1 / 4 := hu
      nlinarith [abs_nonneg u.2.re, sq_abs u.2.re]
    simp only [offInv_eq]
    exact (contDiff_const.mul hre).contDiffOn.div
      ((contDiff_const.sub ((contDiff_const.mul hre).pow 2)).contDiffOn.sqrt
        fun u hu => (hpos u hu).ne')
      fun u hu => (Real.sqrt_pos.2 (hpos u hu)).ne'
  have hexp : ContDiff ℝ ∞
      fun u : ℝ × ℂ => exp (((if turn then Real.pi * (1 - u.1) else 0 : ℝ) : ℂ) * I) := by
    refine Complex.contDiff_exp.comp ((ofRealCLM.contDiff.comp ?_).mul contDiff_const)
    cases turn
    exacts [contDiff_const, contDiff_const.mul (contDiff_const.sub contDiff_fst)]
  refine hexp.contDiffOn.mul (equivRealProdCLM.symm.contDiff.comp_contDiffOn
    (f := fun u : ℝ × ℂ => ((1 - u.1) * offInv u.2.re + u.1 * u.2.re, u.2.im)) ?_)
  exact ((((contDiff_const.sub contDiff_fst).contDiffOn).mul hoff).add
    (contDiff_fst.mul hre).contDiffOn).prodMk (imCLM.contDiff.comp contDiff_snd).contDiffOn

/-- The band at the level of the collar has smooth pieces. -/
theorem hasSmoothPieces_bandFibre (turn : Bool) (b : ℝ) {D : Set (ℂ × ℂ)}
    (hD : ∀ u ∈ D, |u.2.re| < 1 / 4) :
    HasSmoothPieces 𝓘(ℝ, ℂ) (fun u => bandFibre turn (collarLevel b u.1) u.2) D := by
  have hl : HasSmoothPieces 𝓘(ℝ, ℝ × ℂ) (fun u : ℂ × ℂ => (collarLevel b u.1, u.2)) D :=
    ((hasSmoothPieces_collarLevel b).comp (HasSmoothPieces.of_contDiff contDiff_fst D)
      (mapsTo_univ _ _)).prodMk (.of_contDiff contDiff_snd D)
  have hb : HasSmoothPieces 𝓘(ℝ, ℂ) (fun u : ℝ × ℂ => bandFibre turn u.1 u.2)
      {u | |u.2.re| < 1 / 4} :=
    .of_contDiffOn (isOpen_lt (continuous_abs.comp
      (Complex.continuous_re.comp continuous_snd)) continuous_const) (contDiffOn_bandFibre turn)
        subset_rfl
  exact HasSmoothPieces.comp (a := fun u : ℂ × ℂ => (collarLevel b u.1, u.2)) hb hl hD

namespace CappedBody

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {κ : Type} {B : CappedBody J M κ}

namespace Radii

variable {R : B.Radii} {δ : ℝ}

/-- **Slices of the root are covered.** -/
theorem isSurfaceCovered_rootMap_slice [Finite κ] (w : ℂ) :
    IsSurfaceCovered J (R.rootMap '' (univ ×ˢ {w})) := by
  refine (IsSurfaceCovered.iUnion fun i => B.root.isSurfaceCovered_stageNormal_slice R.root_mem
    (i := i) (η := fun u => -u.2) (W := {w}) (ηk := fun u => -u.2) (ηb := fun v => -v)
    (.of_contDiff contDiff_snd.neg _) (fun _ _ _ _ _ _ => rfl) (.of_contDiff contDiff_neg _)
    (fun _ _ _ _ _ _ _ => rfl) rfl).mono ?_
  rintro _ ⟨⟨⟨i, y⟩, v⟩, ⟨-, rfl⟩, rfl⟩
  exact mem_iUnion.2 ⟨i, y, rfl⟩

/-- The height of a child over its kept part. -/
theorem childHeight_kept (c : B.Pair × Bool) :
    ∀ (y : R.ChildSpace c), ∀ x ∈ (R.childDiscs c.2).kept c.1,
      (B.child c.2).toFun c.1 (x, 0) = (y : M) → ∀ w : ℂ,
        negRe (bandFibre (!c.2) ((R.childDiscs c.2).stageLevel c.1 y) w) =
          negRe (bandFibre (!c.2) (collarLevel ((R.childDiscs c.2).collarDepth / 2) x) w) :=
  fun y x hx he w => by rw [TubedDiscs.stageLevel_kept (T := R.childDiscs c.2) hx he]

/-- The height of a child over its bulges. -/
theorem childHeight_bulge (c : B.Pair × Bool) :
    ∀ (y : R.ChildSpace c), ∀ pq ∈ (B.child c.2).pairs, pq.1.1 = c.1 →
      (y : M) ∈ (R.childDiscs c.2).tube pq ∪ (R.childDiscs c.2).punctured pq → ∀ w : ℂ,
        negRe (bandFibre (!c.2) ((R.childDiscs c.2).stageLevel c.1 y) w) = negRe w :=
  fun y pq h _ hy w => by
    rw [TubedDiscs.stageLevel_bulge (T := R.childDiscs c.2) h hy, bandFibre_one]

theorem hasSmoothPieces_childHeight (hs : R.IsSmall δ) (c : B.Pair × Bool) (S : Set ℂ) :
    HasSmoothPieces 𝓘(ℝ, ℂ) (fun u : ℂ × ℂ =>
      negRe (bandFibre (!c.2) (collarLevel ((R.childDiscs c.2).collarDepth / 2) u.1) u.2))
      (S ×ˢ {w | squareNorm w < δ}) :=
  (hasSmoothPieces_bandFibre _ _ fun u hu =>
    ((le_max_left _ _).trans_lt (show squareNorm u.2 < δ from hu.2)).trans_le
      (by linarith [hs.le])).contDiff_comp (φ := negRe) conjCLE.contDiff.neg

/-- **Slices of a child are covered.** -/
theorem isSurfaceCovered_childMap_slice (hs : R.IsSmall δ) (c : B.Pair × Bool) {w : ℂ}
    (hw : squareNorm w < δ) : IsSurfaceCovered J (R.childMap c '' (univ ×ˢ {w})) := by
  refine ((B.child c.2).isSurfaceCovered_stageNormal_slice (R.child_mem c.2) (i := c.1)
    (η := fun u => negRe (bandFibre (!c.2) ((R.childDiscs c.2).stageLevel c.1 u.1) u.2))
    (W := {w | squareNorm w < δ}) (ηb := negRe) (hasSmoothPieces_childHeight hs c _)
    (fun y x hx he w _ => childHeight_kept c y x hx he w)
    (.of_contDiff conjCLE.contDiff.neg _)
    (fun y pq h hi hy w _ => childHeight_bulge c y pq h hi hy w) hw).mono ?_
  rintro _ ⟨⟨y, v⟩, ⟨-, rfl⟩, rfl⟩
  exact ⟨y, rfl⟩

/-- The coordinates of a cap have smooth pieces. -/
theorem hasSmoothPieces_capMap (hs : R.IsSmall δ) (k : Σ c, B.ChildPair c × Bool) :
    HasSmoothPieces J (R.capMap k) (closedBall (0 : ℂ) 1 ×ˢ {w | squareNorm w < δ}) :=
  (HasSmoothPieces.of_contMDiffOn (isOpen_ball.prod isOpen_ball)
    ((B.cap k.1.2 k.2.2).contMDiffOn (B.capIndex k)) subset_rfl).comp
    ((HasSmoothPieces.of_contDiff contDiff_fst _).prodMk (hasSmoothPieces_bandFibre k.2.2
      (B.capWidth k.1.2 k.2.2) fun u hu =>
        ((le_max_left _ _).trans_lt (show squareNorm u.2 < δ from hu.2)).trans_le
          (by linarith [hs.le])))
    fun u hu => ⟨closedBall_subset_ball one_lt_two hu.1, mem_ball_zero_iff.2
      ((hs.norm_bandFibre_le (collarLevel_mem _ _) hu.2).trans_lt
        (by linarith [hs.le_cap k.1.2 k.2.2, hs.pos]))⟩

/-- **Slices of a cap are covered.** -/
theorem isSurfaceCovered_capMap_slice (hs : R.IsSmall δ) (k : Σ c, B.ChildPair c × Bool) {w : ℂ}
    (hw : squareNorm w < δ) :
    IsSurfaceCovered J (R.capMap k '' (closedBall (0 : ℂ) 1 ×ˢ {w})) := by
  refine ((hasSmoothPieces_capMap hs k).isSurfaceCovered_image
    (γ := fun z => (z, w)) (contDiff_id.prodMk contDiff_const)).mono (image_mono ?_)
  rintro ⟨x, v⟩ ⟨hx, rfl⟩
  exact ⟨⟨x, rfl⟩, hx, hw⟩

/-- **A curve in a cap times a square is covered.** -/
theorem isSurfaceCovered_capMap_curve (hs : R.IsSmall δ) (k : Σ c, B.ChildPair c × Bool)
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) {r : ℝ} (hr : r < δ) :
    IsSurfaceCovered J
      (R.capMap k '' ((range γ ∩ closedBall 0 1) ×ˢ {w | squareNorm w = r})) :=
  ((hasSmoothPieces_capMap hs k).isSurfaceCovered_image_curve_square hγ r).mono
    (image_mono fun _ hu => ⟨⟨hu.1.1, hu.2⟩, hu.1.2, (Eq.le hu.2).trans_lt hr⟩)

theorem exists_torusPoint_eq {h : Bool} {a : ℝ} {z : ℂ} (hz : alongCoord h z = a) :
    ∃ u, torusPoint h a u = z := by
  cases h
  exacts [⟨z.im, Complex.ext hz.symm rfl⟩, ⟨z.re, Complex.ext rfl hz.symm⟩]

theorem mem_nearCurves_of_alongCoord {h : Bool} {a : ℝ} {z : ℂ} (hz : alongCoord h z = a)
    (ha : |a| < 1 / 4) : z ∈ nearCurves (1 / 4) := by
  cases h
  exacts [Or.inl (by rwa [show z.re = a from hz]), Or.inr (by rwa [show z.im = a from hz])]

theorem contDiff_torusPoint_right (h : Bool) (a : ℝ) :
    ContDiff ℝ ∞ fun u => torusPoint h a u + (1 + I) / 2 := by
  refine ContDiff.add ?_ contDiff_const
  cases h
  exacts [equivRealProdCLM.symm.contDiff.comp (contDiff_const.prodMk contDiff_id),
    equivRealProdCLM.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)]

/-- **A line of a torus of the root times a square is covered.** -/
theorem isSurfaceCovered_rootMap_line (hs : R.IsSmall δ) (pq : B.Pair) (h : Bool) {a r : ℝ}
    (ha : a ∈ Ioo 0 δ) (hr : r < δ) : IsSurfaceCovered J (R.rootMap ''
      ((R.rootTorus pq '' {z | z ∈ torusSquare ∧ alongCoord h z = a}) ×ˢ
        {w | squareNorm w = r})) := by
  refine ((HasSmoothPieces.of_contMDiffOn isOpen_univ
    ((B.root.isTube_torus pq.1 pq.2).contMDiff.comp
      (contDiff_fst.prodMk (conjCLE.contDiff.comp contDiff_snd) : ContDiff ℝ ∞
        fun u : ℂ × ℂ => (u.1, conjCLE u.2)).contMDiff).contMDiffOn
      (subset_univ univ)).isSurfaceCovered_image_curve_square (contDiff_torusPoint_right h a)
        r).mono ?_
  rintro _ ⟨⟨_, w⟩, ⟨⟨z, ⟨-, hz⟩, rfl⟩, hw⟩, rfl⟩
  obtain ⟨u, hu⟩ := exists_torusPoint_eq hz
  refine ⟨(z + (1 + I) / 2, w), ⟨⟨⟨u, by rw [← hu]⟩, hw⟩, trivial⟩, ?_⟩
  rw [rootMap_rootTorus hs pq (mem_nearCurves_of_alongCoord hz
    (by rw [abs_of_pos ha.1]; linarith [ha.2, hs.le])) ((Eq.le hw).trans hr.le)]
  show B.root.torus pq.1 (z + (1 + I) / 2, conjCLE w) = _
  congr 2
  exact Complex.ext (by simp [negRe_re]) (by simp [negRe_im])

/-- **A line of a torus of a child times a square is covered.** -/
theorem isSurfaceCovered_childMap_line (hs : R.IsSmall δ) {c : B.Pair × Bool} (j : B.ChildPair c)
    (h : Bool) {a r : ℝ} (ha : a ∈ Ioo 0 δ) (hr : r < δ) : IsSurfaceCovered J (R.childMap c ''
      ((R.childTorus c j '' {z | z ∈ torusSquare ∧ alongCoord h z = a}) ×ˢ
        {w | squareNorm w = r})) := by
  refine ((HasSmoothPieces.of_contMDiffOn isOpen_univ
    ((B.child c.2).isTube_torus j.1 j.2.1).contMDiff.contMDiffOn
      (subset_univ univ)).isSurfaceCovered_image_curve_square (contDiff_torusPoint_right h a)
        r).mono ?_
  rintro _ ⟨⟨_, w⟩, ⟨⟨z, ⟨-, hz⟩, rfl⟩, hw⟩, rfl⟩
  obtain ⟨u, hu⟩ := exists_torusPoint_eq hz
  refine ⟨(z + (1 + I) / 2, w), ⟨⟨⟨u, by rw [← hu]⟩, hw⟩, trivial⟩, ?_⟩
  rw [childMap_childTorus hs j (mem_nearCurves_of_alongCoord hz
    (by rw [abs_of_pos ha.1]; linarith [ha.2, hs.le])) ((Eq.le hw).trans hr.le)]

/-- The points of the line at `1 / 4` are a quarter off the puncture. -/
theorem quarter_le_norm_sub (h : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 4)) {l : ℂ}
    (hl : l ∈ gaussLattice) : 1 / 4 ≤ ‖torusPoint h t (1 / 4) + (1 + I) / 2 - l‖ := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
  have key : ∀ k : ℤ, 1 / 4 ≤ |t + 1 / 2 - k| := fun k => by
    rcases le_or_gt k 0 with hk | hk
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      rw [abs_of_nonneg] <;> linarith [ht.1, ht.2]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_of_nonpos] <;> linarith [ht.1, ht.2]
  cases h
  · refine (key m).trans ((abs_re_le_norm _).trans' (le_of_eq ?_))
    simp [torusPoint, hm]
  · refine (key n).trans ((abs_im_le_norm _).trans' (le_of_eq ?_))
    simp [torusPoint, hn]

/-- **The line at `1 / 4` times a square is covered.** -/
theorem isSurfaceCovered_childMap_quarter (hs : R.IsSmall δ) {c : B.Pair × Bool}
    (j : B.ChildPair c) (h : Bool) {r : ℝ} (hr : r < δ) : IsSurfaceCovered J (R.childMap c ''
      (((fun t => R.childTorus c j (torusPoint h t (1 / 4))) '' Icc 0 (1 / 4)) ×ˢ
        {w | squareNorm w = r})) := by
  have hγ : ContDiff ℝ ∞ fun t => torusPoint h t (1 / 4) + (1 + I) / 2 := by
    refine ContDiff.add ?_ contDiff_const
    cases h
    exacts [equivRealProdCLM.symm.contDiff.comp (contDiff_id.prodMk contDiff_const),
      equivRealProdCLM.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)]
  refine ((HasSmoothPieces.of_contMDiffOn isOpen_univ
    ((B.child c.2).isTube_torus j.1 j.2.1).contMDiff.contMDiffOn
      (subset_univ univ)).isSurfaceCovered_image_curve_square hγ r).mono ?_
  rintro _ ⟨⟨_, w⟩, ⟨⟨t, ht, rfl⟩, hw⟩, rfl⟩
  refine ⟨(torusPoint h t (1 / 4) + (1 + I) / 2, w), ⟨⟨⟨t, rfl⟩, hw⟩, trivial⟩, ?_⟩
  set z := torusPoint h t (1 / 4)
  have hfar : ∀ l ∈ gaussLattice, (B.child c.2).tubeRadius ≤ ‖z + (1 + I) / 2 - l‖ := fun l hl =>
    (B.child c.2).tubeRadius_pos.2.2.le.trans (quarter_le_norm_sub h ht hl)
  have hfar' : ∀ l ∈ gaussLattice, (R.childDiscs c.2).tubeRadius ≤ ‖z + (1 + I) / 2 - l‖ :=
    fun l hl => (R.child_mem c.2).2.le.trans (hfar l hl)
  have hp := (R.childDiscs c.2).torus_mem_stage j.2.1 j.2.2 hfar'
  have he : R.childTorus c j z = ⟨_, hp⟩ :=
    Subtype.ext (by simp only [childTorus, TubedDiscs.stageTorus, dif_pos hfar'])
  have hl : (R.childDiscs c.2).stageLevel c.1 (R.childTorus c j z) = 1 :=
    TubedDiscs.stageLevel_stageTorus (T := R.childDiscs c.2) j.2.1 j.2.2 z
  have hv : squareNorm (negRe w) ≤ (B.child c.2).normalBound (R.child c.2) := by
    rw [squareNorm_negRe]
    linarith [Eq.le hw, hs.le_child c.2, hs.pos]
  show _ = R.childMap c (R.childTorus c j z, w)
  rw [childMap, hl, bandFibre_one, he]
  refine Eq.trans ?_
    ((B.child c.2).stageNormal_torus (R.child_mem c.2) j.2.1 j.2.2 hfar hv hp).symm
  congr 2
  exact Complex.ext (by simp [negRe_re]) (by simp [negRe_im])

/-- **A curve in the kept part of a child times a square is covered.** -/
theorem isSurfaceCovered_childMap_keptCurve (hs : R.IsSmall δ) (c : B.Pair × Bool) {γ : ℝ → ℂ}
    (hγ : ContDiff ℝ ∞ γ) {r : ℝ} (hr : r < δ) : IsSurfaceCovered J (R.childMap c ''
      ({y : R.ChildSpace c | ∃ t, γ t ∈ (R.childDiscs c.2).kept c.1 ∧ (B.child c.2).toFun c.1 (γ t, 0) = (y : M)} ×ˢ
        {w | squareNorm w = r})) := by
  obtain ⟨F, hF, hFe⟩ := (B.child c.2).exists_pieces_kept (R.child_mem c.2) (i := c.1)
    (η := fun u => negRe (bandFibre (!c.2) ((R.childDiscs c.2).stageLevel c.1 u.1) u.2))
    (W := {w | squareNorm w < δ}) (hasSmoothPieces_childHeight hs c _)
    (fun y x hx he w _ => childHeight_kept c y x hx he w)
  refine (hF.isSurfaceCovered_image_curve_square hγ r).mono ?_
  rintro _ ⟨⟨y, w⟩, ⟨⟨t, ht, he⟩, hw⟩, rfl⟩
  exact ⟨(γ t, w), ⟨⟨⟨t, rfl⟩, hw⟩, ht, (Eq.le hw).trans_lt hr⟩,
    (hFe y _ ht he w ((Eq.le hw).trans_lt hr)).symm⟩

/-- **A curve on a tube of a child times a square is covered.** -/
theorem isSurfaceCovered_childMap_tubeCurve {c : B.Pair × Bool}
    (j : B.ChildPair c) {γ : ℝ → ℂ × ℝ} (hγ : ContDiff ℝ ∞ γ) (r : ℝ) :
    IsSurfaceCovered J (R.childMap c '' ({y : R.ChildSpace c | ∃ t, γ t ∈ (R.childDiscs c.2).tubeDomain ∧
      (R.childDiscs c.2).tubePoint j.1 (γ t) = (y : M)} ×ˢ {w | squareNorm w = r})) := by
  obtain ⟨F, hF, hFe⟩ := (B.child c.2).exists_pieces_tube (R.child_mem c.2) (i := c.1)
    (η := fun u => negRe (bandFibre (!c.2) ((R.childDiscs c.2).stageLevel c.1 u.1) u.2))
    (W := univ) (ηb := negRe) (.of_contDiff conjCLE.contDiff.neg _)
    (fun y pq h hi hy w _ => childHeight_bulge c y pq h hi hy w) j.2.1 j.2.2
  refine (hF.isSurfaceCovered_image_curve_square hγ r).mono ?_
  rintro _ ⟨⟨y, w⟩, ⟨⟨t, ht, he⟩, hw⟩, rfl⟩
  exact ⟨(γ t, w), ⟨⟨⟨t, rfl⟩, hw⟩, ht, trivial⟩,
    (hFe y _ ht he w trivial).symm⟩

/-- **A curve on a torus of a child times a square is covered.** -/
theorem isSurfaceCovered_childMap_torusCurve {c : B.Pair × Bool}
    (j : B.ChildPair c) {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (r : ℝ) :
    IsSurfaceCovered J (R.childMap c '' ({y : R.ChildSpace c | ∃ t, γ t ∈ (R.childDiscs c.2).squareAbout 0 ∧
      (B.child c.2).torus j.1 (γ t, 0) = (y : M)} ×ˢ {w | squareNorm w = r})) := by
  obtain ⟨F, hF, hFe⟩ := (B.child c.2).exists_pieces_torus (R.child_mem c.2) (i := c.1)
    (η := fun u => negRe (bandFibre (!c.2) ((R.childDiscs c.2).stageLevel c.1 u.1) u.2))
    (W := univ) (ηb := negRe) (.of_contDiff conjCLE.contDiff.neg _)
    (fun y pq h hi hy w _ => childHeight_bulge c y pq h hi hy w) j.2.1 j.2.2
  refine (hF.isSurfaceCovered_image_curve_square hγ r).mono ?_
  rintro _ ⟨⟨y, w⟩, ⟨⟨t, ht, he⟩, hw⟩, rfl⟩
  exact ⟨(γ t, w), ⟨⟨⟨t, rfl⟩, hw⟩, ht, trivial⟩,
    (hFe y _ ht he w trivial).symm⟩

/-- **A ray of the collar of a child times a square is covered.** -/
theorem isSurfaceCovered_childMap_ray (hs : R.IsSmall δ) (c : B.Pair × Bool) (s : ℝ) {r : ℝ}
    (hr : r < δ) : IsSurfaceCovered J (R.childMap c ''
      ((R.childRim c s '' Icc 0 δ) ×ˢ {w | squareNorm w = r})) := by
  refine (isSurfaceCovered_childMap_keptCurve hs c (γ := fun ρ => collarPoint s ρ)
    ((ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)).mul contDiff_const) hr).mono
      (image_mono (prod_mono ?_ le_rfl))
  rintro _ ⟨ρ, hρ, rfl⟩
  have hρ' : ρ ∈ Icc 0 (R.childDiscs c.2).collarDepth := ⟨hρ.1, by
    linarith [hρ.2, hs.le_depth c.2, R.collarDepth_le_childDiscs c.2,
      (B.child c.2).collarDepth_pos]⟩
  exact ⟨ρ, (R.childDiscs c.2).collarPoint_mem_kept hρ' s,
    (TubedDiscs.coe_stageRim (T := R.childDiscs c.2) hρ' s).symm⟩

end Radii

end CappedBody

end DiscEmbedding

end
