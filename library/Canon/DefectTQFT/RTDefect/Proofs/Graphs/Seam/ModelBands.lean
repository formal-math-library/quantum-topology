/-
The bands along the seams of a glued model, with the legs of the straight figures in them.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.PictureEnds
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamBands
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamCoords
import Canon.Lemmas.CGP.GluingExists.Seam

/-!
# The bands along the seams of a glued model

The coordinates along a seam are embedded, as the bicollar of the gluing is.  When the figures on
both sides are straight at the ends, a curve of one of them which starts over the point `1` of a
seam stays for a while on the line over `1` in these coordinates, and leaves the seam regularly.

## Main results

* `FieldTheoryResults.RTDefect.exists_coordLine`: a regular curve which stays on a line of coordinates.
* `FieldTheoryResults.RTDefect.exists_seamBands`: the bands along the seams.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.RTDefect DefectTQFT.FRS
open RibbonGraphB (level)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

section Line

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]

/-- A curve out of a point of a local diffeomorphism is the image of every neighbourhood. -/
theorem eventually_coord {b : ℝ × Circle → Y} {p : ℝ × Circle}
    (hloc : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ b p) {γ : ℝ → Y}
    (h0 : γ 0 = b p) (hγ : ContinuousWithinAt γ (Icc 0 1) 0) {s : Set (ℝ × Circle)}
    (hs : s ∈ 𝓝 p) : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∃ q ∈ s, b q = γ u :=
  nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one) (hγ.preimage_mem_nhdsWithin (t := b '' s)
    (h0 ▸ image_mem_nhds_of_isLocalDiffeomorphAt hloc hs))

/-- **A regular curve which stays on a line of coordinates** runs along it with a smooth regular
parameter. -/
theorem exists_coordLine {b : ℝ × Circle → Y} {δ σ : ℝ} (hδ : 0 < δ) (hσ : σ * σ = 1)
    (hloc : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ b (0, 1))
    (hinj : InjOn b (Ioo (-δ) δ ×ˢ univ)) {γ : ℝ → Y} (h0 : γ 0 = b (0, 1))
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1))
    (hreg : (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0)
    (hline : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∃ v ∈ Ioo 0 δ, γ u = b (σ * v, 1)) {w : ℝ} (hw : 0 < w) :
    ∃ (τ : ℝ → ℝ) (u₃ : ℝ), 0 < u₃ ∧ u₃ ≤ 1 ∧ ContDiffOn ℝ ∞ τ (Icc 0 u₃) ∧
      (∀ u ∈ Icc 0 u₃, 0 < derivWithin τ (Icc 0 u₃) u) ∧ τ 0 = 0 ∧ τ u₃ < w ∧
      ∀ u ∈ Icc 0 u₃, γ u = b (σ * τ u, 1) := by
  obtain ⟨Φ, hp, hΦ⟩ := id hloc
  have hp0 : Φ.invFun (γ 0) = (0, 1) := by rw [h0, hΦ hp]; exact Φ.left_inv hp
  have ht0 : γ 0 ∈ Φ.target := by rw [h0, hΦ hp]; exact Φ.map_source hp
  set τ : ℝ → ℝ := fun u => σ * (Φ.invFun (γ u)).1 with hτ
  have hz : τ 0 = 0 := by simp only [hτ]; rw [hp0]; exact mul_zero σ
  -- the curve is in the coordinates
  have hc0 : ContinuousWithinAt γ (Icc 0 1) 0 := hsm.continuousOn 0 ⟨le_rfl, zero_le_one⟩
  have hstrip : ∀ᶠ y in 𝓝 (γ 0), y ∈ Φ.target ∧ Φ.invFun y ∈ Ioo (-δ) δ ×ˢ univ :=
    (Φ.open_target.eventually_mem ht0).and
      ((Φ.contMDiffOn_invFun.continuousOn.continuousAt (Φ.open_target.mem_nhds ht0)).eventually
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds
          (show Φ.invFun (γ 0) ∈ Ioo (-δ) δ ×ˢ univ by
            rw [hp0]; exact ⟨⟨neg_lt_zero.2 hδ, hδ⟩, mem_univ _⟩)))
  obtain ⟨ε, hε, hεm⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hline
  obtain ⟨ε', hε', hεm'⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
    (nhdsWithin_Icc_eq_nhdsGE (zero_lt_one' ℝ) ▸ (show ∀ᶠ u in 𝓝[Icc 0 1] (0 : ℝ),
      γ u ∈ Φ.target ∧ Φ.invFun (γ u) ∈ Ioo (-δ) δ ×ˢ univ from hc0.eventually hstrip))
  set u₁ : ℝ := min (ε / 2) (min ε' 1)
  have hu₁ : 0 < u₁ := lt_min (half_pos hε) (lt_min hε' one_pos)
  have hI : Icc 0 u₁ ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc_right ((min_le_right _ _).trans (min_le_right _ _))
  have hmain : ∀ u ∈ Icc 0 u₁, γ u ∈ Φ.target ∧ γ u = b (σ * τ u, 1) ∧ 0 ≤ τ u := by
    intro u hu
    obtain ⟨ht, hs⟩ := hεm' ⟨hu.1, hu.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    rcases hu.1.eq_or_lt with rfl | hpos
    · exact ⟨ht, by rw [hz, mul_zero, h0], hz.ge⟩
    obtain ⟨v, hv, e⟩ := hεm ⟨hpos, (hu.2.trans (min_le_left _ _)).trans_lt (half_lt_self hε)⟩
    have hb : b (Φ.invFun (γ u)) = γ u := (hΦ (Φ.map_target ht)).trans (Φ.right_inv ht)
    have hσv : ((σ * v, 1) : ℝ × Circle) ∈ Ioo (-δ) δ ×ˢ univ := by
      refine ⟨?_, mem_univ _⟩
      rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> constructor <;> linarith [hv.1, hv.2]
    have hq : Φ.invFun (γ u) = (σ * v, 1) := hinj hs hσv (hb.trans e)
    have hτu : τ u = v := by simp only [hτ]; rw [hq, ← mul_assoc, hσ, one_mul]
    exact ⟨ht, by rw [hτu, e], hτu ▸ hv.1.le⟩
  have hd : ContDiffOn ℝ ∞ τ (Icc 0 u₁) := contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.1
    (contMDiff_fst.comp_contMDiffOn
      (Φ.contMDiffOn_invFun.comp (hsm.mono hI) fun u hu => (hmain u hu).1)))
  have h0m : (0 : ℝ) ∈ Icc 0 u₁ := left_mem_Icc.2 hu₁.le
  have hu : UniqueDiffOn ℝ (Icc 0 u₁) := uniqueDiffOn_Icc hu₁
  have hder := ((hd.differentiableOn (by simp)) 0 h0m).hasDerivWithinAt
  set d := derivWithin τ (Icc 0 u₁) 0
  -- at the start it leaves regularly
  have hdne : d ≠ 0 := fun e => by
    rw [e] at hder
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u => σ * τ u) (Icc 0 u₁) 0
        (0 : ℝ →L[ℝ] ℝ) := by
      refine hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 ?_
      have := (hder.const_mul σ).hasFDerivWithinAt
      rw [mul_zero, ContinuousLinearMap.toSpanSingleton_zero] at this
      exact this
    have hbd : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) b (σ * τ 0, (1 : Circle))
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) b (σ * τ 0, 1)) :=
      MDifferentiableAt.hasMFDerivAt (by rw [hz, mul_zero]; exact hloc.mdifferentiableAt (by simp))
    have h2 := hbd.comp_hasMFDerivWithinAt 0
      (f := fun u => (σ * τ u, (1 : Circle))) (h1.prodMk (hasMFDerivWithinAt_const ..))
    have h3 := (h2.congr_of_eventuallyEq (f₁ := γ) (eventually_nhdsWithin_of_forall fun u hu =>
      (hmain u hu).2.1) (hmain 0 h0m).2.1).mono_of_mem_nhdsWithin
      (show Icc 0 u₁ ∈ 𝓝[Icc 0 1] (0 : ℝ) by
        rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one]; exact Icc_mem_nhdsGE hu₁)
    rw [h3.mfderivWithin (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).uniqueMDiffWithinAt]
      at hreg
    exact hreg (ContinuousLinearMap.map_zero (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) b (σ * τ 0, 1)))
  have hdpos : 0 < d := by
    refine lt_of_le_of_ne ?_ hdne.symm
    rw [hasDerivWithinAt_iff_tendsto_slope] at hder
    have : (𝓝[Icc 0 u₁ \ {0}] (0 : ℝ)).NeBot := by
      rw [Icc_sdiff_left, nhdsWithin_Ioc_eq_nhdsGT hu₁]
      infer_instance
    refine ge_of_tendsto hder ?_
    filter_upwards [self_mem_nhdsWithin] with u hu'
    rw [slope_def_field, hz, sub_zero, sub_zero]
    exact div_nonneg (hmain u hu'.1).2.2 hu'.1.1
  have hpos : ∀ᶠ u in 𝓝[Icc 0 u₁] (0 : ℝ), 0 < derivWithin τ (Icc 0 u₁) u ∧ τ u < w :=
    (((hd.continuousOn_derivWithin hu (by simp)) 0 h0m).eventually_const_lt hdpos).and
      ((hd.continuousOn 0 h0m).eventually_lt_const (by rwa [hz]))
  rw [nhdsWithin_Icc_eq_nhdsGE hu₁] at hpos
  obtain ⟨e, he, hem⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hpos
  set u₃ := min e u₁
  have hu₃ : 0 < u₃ := lt_min he hu₁
  have hsub : Icc 0 u₃ ⊆ Icc 0 u₁ := Icc_subset_Icc_right (min_le_right _ _)
  refine ⟨τ, u₃, hu₃, (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)), hd.mono hsub, fun u hu' => ?_, hz,
    (hem ⟨hu₃.le, min_le_left _ _⟩).2, fun u hu' => (hmain u (hsub hu')).2.1⟩
  rw [derivWithin_subset hsub (uniqueDiffOn_Icc hu₃ u hu')
    ((hd.differentiableOn (by simp)) u (hsub hu'))]
  exact (hem ⟨hu'.1, hu'.2.trans (min_le_left _ _)⟩).1

end Line

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S₀ S₁ S₂ : BordismB.ExtendedSurface}
  {P : CircleModel θ S₀} {Q : CircleModel θ S₁} {R : CircleModel θ S₂}
  {V : BordismB S₀.surface S₁.surface} {V' : BordismB S₁.surface S₂.surface}
  {X : BordismB S₀.surface S₂.surface} {j₁ : V.carrier → X.carrier}
  {j₂ : V'.carrier → X.carrier} {M : WallModel k P Q V} {M' : WallModel k Q R V'}
  {N : WallModel k P R X} {G : BordismFigure C V.carrier} {G' : BordismFigure C V'.carrier}
  {c₁ c₂ δ : ℝ} {i : Fin N.count} {b : ℝ × Circle → (N.sheet i).carrier} {l : Fin Q.count}
  {γ : ℝ → (N.sheet i).carrier}

/-- A straight figure of the first model meets the band of a seam on the line over `1`. -/
theorem eventually_line_left (hgl : BordismB.IsGluing V V' X j₁ j₂) (hδ : 0 < δ)
    (hb : ∀ t z r, |t| < δ →
      N.band i (b (t, z), r) = bicollar V V' j₁ j₂ (t, Q.annulus l (z, r)))
    (hloc : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ b (0, 1))
    (hG : IsStraightAtEnds M G c₁) (h0 : γ 0 = b (0, 1))
    (hγ : ContinuousWithinAt γ (Icc 0 1) 0)
    (hon : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ z ∈ G.1, j₁ z.1 = N.band i (γ u, 0)) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∃ v ∈ Ioo 0 δ, γ u = b (-1 * v, 1) := by
  set w := min δ c₁
  have hw : 0 < w := lt_min hδ hG.pos
  filter_upwards [eventually_coord hloc h0 hγ ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    (show ((0 : ℝ), (1 : Circle)) ∈ Ioo (-w) w ×ˢ univ from ⟨⟨neg_lt_zero.2 hw, hw⟩, mem_univ _⟩)),
    Ioo_mem_nhdsGT zero_lt_one] with u hq hu
  obtain ⟨⟨t, z⟩, ⟨⟨ht1, ht2⟩, -⟩, e⟩ := hq
  obtain ⟨ζ, hζ, hz⟩ := hon u hu
  rw [← e, hb t z 0 (abs_lt.2
    ⟨by linarith [min_le_left δ c₁], by linarith [min_le_left δ c₁]⟩)] at hz
  have ht : t ≤ 0 := (hgl.bicollar_mem_range_left_iff _).1 ⟨_, hz⟩
  rw [BordismB.bicollar_of_nonpos ht] at hz
  have hzone : ζ.1 ∈ endZone V (Iio c₁) := Or.inr ⟨_, (show halfLineCoord (halfLineMk (-t)) < c₁ by
    rw [halfLineCoord_mk_of_nonneg (by linarith)]; linarith [min_le_right δ c₁]),
    (hgl.injective_left hz).symm⟩
  obtain ⟨b', hb'⟩ := mem_iUnion.1 (hG.figure_eq.subset ⟨hζ, hzone⟩)
  obtain ⟨v, hv, e'⟩ := fst_mem_of_mem_curveFigure hb'
  have e'' := e'.symm.trans (hgl.injective_left hz)
  rcases b' with j | j
  · exact absurd e'' (V.inCollar_ne_outCollar _ _)
  obtain ⟨h1, h2⟩ := Prod.mk.inj (V.injective_outCollar e'')
  obtain ⟨-, h3⟩ := Prod.mk.inj (Q.injective (a₁ := (j, ((1 : Circle), (0 : ℝ))))
    (a₂ := (l, (z, (0 : ℝ)))) h2)
  obtain ⟨rfl, -⟩ := Prod.mk.inj h3
  have h4 := congrArg halfLineCoord h1
  rw [halfLineCoord_mk_of_nonneg hv.1.le, halfLineCoord_mk_of_nonneg (by linarith)] at h4
  exact ⟨v, ⟨hv.1, by linarith [min_le_left δ c₁]⟩, by rw [← e, h4]; simp⟩

/-- A straight figure of the second model meets the band of a seam on the line over `1`. -/
theorem eventually_line_right (hgl : BordismB.IsGluing V V' X j₁ j₂) (hδ : 0 < δ)
    (hb : ∀ t z r, |t| < δ →
      N.band i (b (t, z), r) = bicollar V V' j₁ j₂ (t, Q.annulus l (z, r)))
    (hloc : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ b (0, 1))
    (hG : IsStraightAtEnds M' G' c₂) (h0 : γ 0 = b (0, 1))
    (hγ : ContinuousWithinAt γ (Icc 0 1) 0)
    (hon : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ z ∈ G'.1, j₂ z.1 = N.band i (γ u, 0)) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∃ v ∈ Ioo 0 δ, γ u = b (1 * v, 1) := by
  set w := min δ c₂
  have hw : 0 < w := lt_min hδ hG.pos
  filter_upwards [eventually_coord hloc h0 hγ ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    (show ((0 : ℝ), (1 : Circle)) ∈ Ioo (-w) w ×ˢ univ from ⟨⟨neg_lt_zero.2 hw, hw⟩, mem_univ _⟩)),
    Ioo_mem_nhdsGT zero_lt_one] with u hq hu
  obtain ⟨⟨t, z⟩, ⟨⟨ht1, ht2⟩, -⟩, e⟩ := hq
  obtain ⟨ζ, hζ, hz⟩ := hon u hu
  rw [← e, hb t z 0 (abs_lt.2
    ⟨by linarith [min_le_left δ c₂], by linarith [min_le_left δ c₂]⟩)] at hz
  have ht : 0 ≤ t := (hgl.bicollar_mem_range_right_iff _).1 ⟨_, hz⟩
  rw [hgl.bicollar_of_nonneg ht] at hz
  have hzone : ζ.1 ∈ endZone V' (Iio c₂) := Or.inl ⟨_, (show halfLineCoord (halfLineMk t) < c₂ by
    rw [halfLineCoord_mk_of_nonneg ht]; linarith [min_le_right δ c₂]),
    (hgl.injective_right hz).symm⟩
  obtain ⟨b', hb'⟩ := mem_iUnion.1 (hG.figure_eq.subset ⟨hζ, hzone⟩)
  obtain ⟨v, hv, e'⟩ := fst_mem_of_mem_curveFigure hb'
  have e'' := e'.symm.trans (hgl.injective_right hz)
  rcases b' with j | j
  swap
  · exact absurd e''.symm (V'.inCollar_ne_outCollar _ _)
  obtain ⟨h1, h2⟩ := Prod.mk.inj (V'.injective_inCollar e'')
  obtain ⟨-, h3⟩ := Prod.mk.inj (Q.injective (a₁ := (j, ((1 : Circle), (0 : ℝ))))
    (a₂ := (l, (z, (0 : ℝ)))) h2)
  obtain ⟨rfl, -⟩ := Prod.mk.inj h3
  have h4 := congrArg halfLineCoord h1
  rw [halfLineCoord_mk_of_nonneg hv.1.le, halfLineCoord_mk_of_nonneg ht] at h4
  exact ⟨v, ⟨hv.1, by linarith [min_le_left δ c₂]⟩, by rw [← e, h4, one_mul]⟩

/-- **The bands along the seams.**  Pieces whose seams are the circles of the common end and
whose figures are in two figures straight at the ends have bands along their seams. -/
theorem exists_seamBands (hgl : BordismB.IsGluing V V' X j₁ j₂)
    {f : (Σ i, (M.sheet i).carrier) → Σ i, (N.sheet i).carrier}
    {g : (Σ i, (M'.sheet i).carrier) → Σ i, (N.sheet i).carrier}
    (h : IsGluedModel M M' N f g j₁ j₂) (hG : IsStraightAtEnds M G c₁)
    (hG' : IsStraightAtEnds M' G' c₂) (U : SeamPieces (N.sheet i))
    (circle : U.Seam → Fin Q.count)
    (hcircle : ∀ l s z, N.band i (U.union.map _ (U.union.rim l s z), 0) =
      bicollar V V' j₁ j₂ (0, Q.annulus (circle l) (z, 0)))
    (hleft : ∀ l, (placedFigure (fun p => N.band i (U.union.map _ p.1, p.2))
      (U.double (U.union.own l false)).height (U.net _)).1 ⊆ (G.map j₁).1)
    (hright : ∀ l, (placedFigure (fun p => N.band i (U.union.map _ p.1, p.2))
      (U.double (U.union.own l true)).height (U.net _)).1 ⊆ (G'.map j₂).1) :
    ∃ B : SeamBands U, ∀ l t z r, |t| < B.width →
      N.band i (B.band l (t, z), r) = bicollar V V' j₁ j₂ (t, Q.annulus (circle l) (z, r)) := by
  obtain ⟨δ, hδ, hchart⟩ := exists_seamChart hgl h
  have h0 : |(0 : ℝ)| < δ := by rwa [abs_zero]
  -- the chart of a circle is in this sheet
  have hex : ∀ l, ∃ b, IsSeamChart M M' N f g j₁ j₂ δ (circle l) i b := fun l => by
    obtain ⟨i', b, hb⟩ := hchart (circle l)
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (N.injective_band
      (a₁ := ⟨i', b (0, 1), (0 : ℝ)⟩) (a₂ := ⟨i, U.union.map _ (U.union.rim l false 1), (0 : ℝ)⟩)
      ((hb.band_eq 0 1 0 h0).trans (hcircle l false 1).symm))
    exact ⟨b, hb⟩
  choose band hband using hex
  have hinjN : Injective (N.band i) := fun p q e => eq_of_heq (Sigma.mk.inj_iff.1
    (N.injective_band (a₁ := ⟨i, p⟩) (a₂ := ⟨i, q⟩) e)).2
  have hinj : ∀ l, InjOn (band l) (Ioo (-δ) δ ×ˢ univ) := by
    rintro l ⟨t, z⟩ ⟨ht, -⟩ ⟨t', z'⟩ ⟨ht', -⟩ e
    obtain ⟨rfl, h2⟩ := Prod.mk.inj (hgl.injective_bicollar
      (((hband l).band_eq t z 0 (abs_lt.2 ht)).symm.trans
        ((congrArg (fun y => N.band i (y, (0 : ℝ))) e).trans
          ((hband l).band_eq t' z' 0 (abs_lt.2 ht')))))
    obtain ⟨-, h3⟩ := Prod.mk.inj (Q.injective (a₁ := (circle l, (z, (0 : ℝ))))
      (a₂ := (circle l, (z', (0 : ℝ)))) h2)
    rw [(Prod.mk.inj h3).1]
  have hzero : ∀ l s z, band l (0, z) = U.union.map _ (U.union.rim l s z) := fun l s z =>
    congrArg Prod.fst (hinjN (((hband l).band_eq 0 z 0 h0).trans (hcircle l s z).symm))
  have hloc : ∀ l, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ (band l) (0, 1) :=
    fun l => (hband l).isLocalDiffeomorphAt 0 1 h0
  have hleg : ∀ l s, ∃ (τ : ℝ → ℝ) (u₃ : ℝ), 0 < u₃ ∧ u₃ ≤ 1 ∧ ContDiffOn ℝ ∞ τ (Icc 0 u₃) ∧
      (∀ u ∈ Icc 0 u₃, 0 < derivWithin τ (Icc 0 u₃) u) ∧ τ 0 = 0 ∧ τ u₃ < δ ∧
      ∀ u ∈ Icc 0 u₃, U.union.map _ ((U.net _).strand (U.leg l s) u).1 =
        band l ((bif s then 1 else -1) * τ u, 1) := by
    intro l s
    have hP := U.isPlacedPiece (U.union.own l s)
    have hN := isNearlyFRS_of_isFRS (U.isFRS (U.union.own l s)) (U.wall _).positive
    set γ : ℝ → (N.sheet i).carrier :=
      fun u => U.union.map _ ((U.net _).strand (U.leg l s) u).1 with hγ
    have hstart : γ 0 = band l (0, 1) := by
      rw [hγ]
      simp only [hN.leg_start _ _ (U.isBoundaryLeg_leg l s), U.bdryPt_port]
      exact (hzero l s 1).symm
    have hsm := hP.contMDiffOn_core (U.leg l s)
    have hon : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ {W : Type} [TopologicalSpace W]
        [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] (j : W → X.carrier)
        (F : BordismFigure C W),
        (placedFigure (fun p => N.band i (U.union.map _ p.1, p.2))
          (U.double (U.union.own l s)).height (U.net _)).1 ⊆ (F.map j).1 →
        ∃ z ∈ F.1, j z.1 = N.band i (γ u, 0) := by
      intro u hu W _ _ j F hsub
      have hu' : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
      have hreg := (hN.mem_region (U.double _) (U.leg l s) hu').2 fun e _ he => by
        cases e <;> simp [level] at he <;> linarith [hu.1, hu.2]
      obtain ⟨z, hz, e⟩ := hsub (mem_image_of_mem _
        ⟨U.leg l s, u, hu', hreg, 1, one_pos, 1, one_pos, 0, rfl⟩)
      refine ⟨z, hz, (congrArg Sigma.fst e).trans ?_⟩
      show N.band i (U.union.map _ _, ((U.net _).strand (U.leg l s) u).2) = _
      rw [hN.slice _ u hu']
    have hc : ContinuousWithinAt γ (Icc 0 1) 0 := hsm.continuousOn 0 ⟨le_rfl, zero_le_one⟩
    refine exists_coordLine hδ (by cases s <;> simp) (hloc l) (hinj l) hstart hsm
      (hP.core_regular _ ⟨le_rfl, zero_le_one⟩) ?_ hδ
    cases s
    · exact eventually_line_left hgl hδ (hband l).band_eq (hloc l) hG hstart hc
        fun u hu => hon u hu j₁ G (hleft l)
    · exact eventually_line_right hgl hδ (hband l).band_eq (hloc l) hG' hstart hc
        fun u hu => hon u hu j₂ G' (hright l)
  exact ⟨{
    band := band
    width := δ
    width_pos := hδ
    regular := fun l => (hband l).isLocalDiffeomorphAt
    positive := fun l => (hband l).preservesAt
    injOn := hinj
    band_zero := hzero
    leg_line := hleg }, fun l => (hband l).band_eq⟩

end FieldTheoryResults.RTDefect

end
