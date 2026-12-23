/-
The vertical ribbons in the halves of the surgered cylinder.
-/
import Canon.DGGPR.Proofs.Local.UnionInBordism
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.Pull
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.Reach
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.Seam

/-!
# The verticals in the halves

The vertical ribbons of the cylinder, carried and stopped at the middle level, are graphs of the
two halves ending at the moved marked points of the middle surface, off the thin tube.

## Main definitions

* `DGGPR.Spanning.BandSurgery.stretchTime`, `DGGPR.Spanning.BandSurgery.halfNhd`,
  `DGGPR.Spanning.BandSurgery.halfChart`: the tubes drawn over half of the time.

## Main results

* `DGGPR.Spanning.BandSurgery.LevelCut.exists_lowerVerticals`.
* `DGGPR.Spanning.BandSurgery.LevelCut.exists_upperVerticals`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter BordismB CategoryTheory MonoidalCategory RibbonGraphB
open CGP (tubeCentre)

noncomputable section

universe v u

namespace DGGPR.Spanning

theorem contDiffAt_swapTime {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ ∞ swapTime t :=
  (((contMDiff_subtypeVal_Icc.comp intervalReparam.symm.contMDiff).comp_contMDiffOn
    contMDiffOn_projIcc).contMDiffAt (Icc_mem_nhds ht.1 ht.2)).contDiffAt

namespace BandSurgery

variable {C : Type u} {S : DecoratedSurface C} (B : BandSurgery S) {n : ℕ} (D : MarkTubes S n)

/-- The time of a height of the cube in the half starting at the time `e / 2`. -/
def halfTime (e z : ℝ) : ℝ :=
  (z + e) / 2

/-- The height in the cylinder of the time of the half. -/
def stretchTime (e : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, swapTime (halfTime e p.2.2))

theorem halfTime_mem {e z : ℝ} (he : e ∈ Icc (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1) :
    halfTime e z ∈ Ioo (0 : ℝ) 1 := by
  unfold halfTime
  constructor <;> linarith [he.1, he.2, hz.1, hz.2]

theorem hasDerivAt_halfTime (e z : ℝ) : HasDerivAt (halfTime e) (1 / 2) z := by
  exact ((hasDerivAt_id z).add_const e).div_const 2

theorem contDiff_halfTime (e : ℝ) : ContDiff ℝ ∞ (halfTime e) := by
  unfold halfTime
  fun_prop

theorem contDiffAt_stretchTime {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ ∞ (stretchTime e) p :=
  contDiffAt_fst.prodMk (contDiff_snd.fst.contDiffAt.prodMk
    (ContDiffAt.comp (g := swapTime) (f := fun q : ℝ × ℝ × ℝ => halfTime e q.2.2) p
      (contDiffAt_swapTime (halfTime_mem he hp))
      ((contDiff_halfTime e).comp contDiff_snd.snd).contDiffAt))

theorem preservesAt_stretchTime {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ∈ Ioo (0 : ℝ) 1) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (stretchTime e) p := by
  refine preservesAt_space_of_det3_pos ?_
  obtain ⟨d, hd, h⟩ := hasDerivAt_swapTime (halfTime_mem he hp)
  have hz : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  have hy : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have hw : HasFDerivAt (fun q : ℝ × ℝ × ℝ => swapTime (halfTime e q.2.2))
      ((d * (1 / 2)) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    HasDerivAt.comp_hasFDerivAt (h₂ := swapTime ∘ halfTime e) p
      (h.comp p.2.2 (hasDerivAt_halfTime e p.2.2)) hz
  have hs : HasFDerivAt (stretchTime e) _ p := hasFDerivAt_fst.prodMk (hy.prodMk hw)
  rw [hs.fderiv]
  simp [det3, hd]

/-- The points of the tubes carried off the thin tube in the half starting at `e / 2`. -/
def halfNhd (e : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.2 ∈ Ioo (0 : ℝ) 1} ∩
    stretchTime e ⁻¹' {q ∈ D.nhd | ∀ h, D.chart h q ∈ B.safeSet}

theorem nonempty_of_halfNhd {e : ℝ} (h : (B.halfNhd D e).Nonempty) : D.nhd.Nonempty :=
  h.elim fun _ hp => ⟨_, hp.2.1⟩

/-- The tubes drawn over the half starting at the time `e / 2`. -/
def halfChart (e : ℝ) (h : (B.halfNhd D e).Nonempty) (p : ℝ × ℝ × ℝ) : B.manifold.carrier :=
  B.carry (D.chart (B.nonempty_of_halfNhd D h) (stretchTime e p))

theorem halfChart_of_mem {e : ℝ} (h : (B.halfNhd D e).Nonempty) {i : Fin n} {p : ℝ × ℝ × ℝ}
    (hp : (p.1, p.2.1) ∈ CGP.tube n i) :
    B.halfChart D e h p = B.carriedPoint (halfTime e p.2.2, D.coord i (p.1, p.2.1)) := by
  rw [halfChart, D.chart_of_mem (i := i) _ (p := stretchTime e p) hp, carriedPoint, swapPoint_eq]
  rfl

theorem mem_halfNhd {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) {i : Fin n} {p : ℝ × ℝ × ℝ}
    (hp : (p.1, p.2.1) ∈ CGP.tube n i) (hz : p.2.2 ∈ Ioo (0 : ℝ) 1)
    (hs : swapPoint S.surface (halfTime e p.2.2) (D.coord i (p.1, p.2.1)) ∈ B.safeSet) :
    p ∈ B.halfNhd D e := by
  refine ⟨hz, ⟨⟨i, hp⟩, mem_Ioo_swapTime (halfTime_mem he hz)⟩, fun h => ?_⟩
  rw [D.chart_of_mem (i := i) h (p := stretchTime e p) hp]
  rwa [swapPoint_eq] at hs

theorem swapPoint_mark_mem_safeSet {q : MarkedPoint C S.surface} (hq : q ∈ S.marks) (t : ℝ) :
    swapPoint S.surface t q.pt ∈ B.safeSet :=
  ⟨B.mark_mem_exterior hq _, B.carry_mark_notMem_thinTube hq _⟩

/-- Points at times up to a quarter or from three quarters on are safe. -/
theorem swapPoint_mem_safeSet_of_time {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t ∉ Ioo (1 / 4 : ℝ) (3 / 4)) (x : S.surface.carrier) :
    swapPoint S.surface t x ∈ B.safeSet :=
  B.swap_mem_safeSet_of_time (by rwa [projIcc_of_mem _ ht]) x

theorem centre_mem_halfNhd {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) (i : Fin n) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    (((tubeCentre n i).1, (tubeCentre n i).2, z) : ℝ × ℝ × ℝ) ∈ B.halfNhd D e := by
  refine B.mem_halfNhd D he (CGP.tubeCentre_mem_tube n i) hz ?_
  rw [Prod.mk.eta, D.coord_centre]
  exact B.swapPoint_mark_mem_safeSet (D.mark_mem i) _

theorem exists_of_mem_halfNhd {e : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ B.halfNhd D e) :
    ∃ i, (p.1, p.2.1) ∈ CGP.tube n i ∧
      swapPoint S.surface (halfTime e p.2.2) (D.coord i (p.1, p.2.1)) ∈ B.safeSet := by
  obtain ⟨i, hi⟩ := hp.2.1.1
  have h := hp.2.2 ⟨_, hp.2.1⟩
  refine ⟨i, hi, ?_⟩
  rw [swapPoint_eq]
  exact mem_of_eq_of_mem (D.chart_of_mem (i := i) _ (p := stretchTime e p) hi).symm h

theorem isOpen_halfNhd {e : ℝ} : IsOpen (B.halfNhd D e) := by
  have hs : Continuous (stretchTime e) :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk
      (continuous_swapTime.comp ((contDiff_halfTime e).continuous.comp continuous_snd.snd)))
  refine (isOpen_Ioo.preimage continuous_snd.snd).inter (IsOpen.preimage hs ?_)
  by_cases h : D.nhd.Nonempty
  · rw [show {q ∈ D.nhd | ∀ h, D.chart h q ∈ B.safeSet} = D.nhd ∩ D.chart h ⁻¹' B.safeSet from
      Set.ext fun q => ⟨fun hq => ⟨hq.1, hq.2 h⟩, fun hq => ⟨hq.1, fun _ => hq.2⟩⟩]
    refine ContinuousOn.isOpen_inter_preimage
      (fun q hq => (D.contMDiffAt_chart h hq).continuousAt.continuousWithinAt) ?_ B.isOpen_safeSet
    show IsOpen ({p : ℝ × ℝ × ℝ | ∃ i, (p.1, p.2.1) ∈ CGP.tube n i} ∩
      (fun p : ℝ × ℝ × ℝ => p.2.2) ⁻¹' Ioo (0 : ℝ) 1)
    refine IsOpen.inter ?_ (isOpen_Ioo.preimage continuous_snd.snd)
    simp only [ofPred_exists]
    exact isOpen_iUnion fun i => (CGP.isOpen_tube n i).preimage (by fun_prop)
  · rw [eq_empty_of_forall_notMem fun q (hq : q ∈ {q ∈ D.nhd | ∀ h, D.chart h q ∈ B.safeSet}) =>
      h ⟨q, hq.1⟩]
    exact isOpen_empty

theorem halfChart_notMem_thinTube {e : ℝ} (h : (B.halfNhd D e).Nonempty) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ B.halfNhd D e) : B.halfChart D e h p ∉ B.thinTube :=
  (hp.2.2 (B.nonempty_of_halfNhd D h)).2

theorem contMDiffAt_halfChart {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) (h : (B.halfNhd D e).Nonempty)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ B.halfNhd D e) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (B.halfChart D e h) p :=
  ((B.isLocalDiffeomorphAt_carry (hp.2.2 _).1).contMDiffAt.comp _
    (D.contMDiffAt_chart (B.nonempty_of_halfNhd D h) hp.2.1)).comp p
      (contDiffAt_stretchTime he hp.1).contMDiffAt

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

theorem injOn_halfChart {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) (h : (B.halfNhd D e).Nonempty) :
    InjOn (B.halfChart D e h) (B.halfNhd D e) := by
  intro p hp q hq hpq
  have hD := B.nonempty_of_halfNhd D h
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1
    (D.graph.injOn_chart hD hp.2.1 hq.2.1 (B.injOn_carry (hp.2.2 hD).1 (hq.2.2 hD).1 hpq))
  obtain ⟨e2, e3⟩ := Prod.ext_iff.1 e2
  have e4 := strictMonoOn_swapTime.injOn (Ioo_subset_Icc_self (halfTime_mem he hp.1))
    (Ioo_subset_Icc_self (halfTime_mem he hq.1)) e3
  unfold halfTime at e4
  exact Prod.ext e1 (Prod.ext e2 (by linarith))

theorem preservesAt_halfChart {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) (h : (B.halfNhd D e).Nonempty)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ B.halfNhd D e) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      B.manifold.orientation (B.halfChart D e h) p := by
  have hD := B.nonempty_of_halfNhd D h
  have hc := (B.isLocalDiffeomorphAt_carry (hp.2.2 hD).1).mdifferentiableAt (by simp)
  have hch := (D.contMDiffAt_chart hD hp.2.1).mdifferentiableAt (by simp)
  exact (B.preservesAt_carry (hp.2.2 hD).1).comp (f := D.chart hD ∘ stretchTime e) (g := B.carry)
    ((D.graph.preservesAt_chart hD _ hp.2.1).comp (preservesAt_stretchTime he hp.1) hch
      ((contDiffAt_stretchTime he hp.1).differentiableAt (by simp)).mdifferentiableAt)
    hc (hch.comp p
      ((contDiffAt_stretchTime he hp.1).differentiableAt (by simp)).mdifferentiableAt)

/-- The carried lines over the marked points at the times of the half. -/
theorem halfFigure_eq {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) :
    {z | ∃ h, ∃ w ∈ D.points.diagram.figure.1, w.1 ∈ openCube ∧
        pushPoint (B.halfChart D e h) w = z} =
      ribbonsOver B.carriedPoint S.marks (halfTime e '' Ioo 0 1) := by
  have key : ∀ (h : (B.halfNhd D e).Nonempty) (i : Fin n) {z : ℝ}, z ∈ Ioo (0 : ℝ) 1 →
      pushPoint (B.halfChart D e h) '' {w ∈ D.points.diagram.figure.1 |
          w.1 = ((tubeCentre n i).1, (tubeCentre n i).2, z)} =
        DGGPR.coreFigure B.carriedPoint (D.mark i) (halfTime e z) := by
    intro h i z hz
    refine image_at_core (γ := fun _ => tubeCentre n i) (γ' := 0) (A := fun x => (x.1, x.2.1))
      (l := halfTime e) (g := D.coord i) (ν := D.frame i) (a := tubeCentre n i) (v := D.frame i)
      D.points.diagram ?_
      ((B.contMDiffAt_halfChart D he h (B.centre_mem_halfNhd D he i hz)).mdifferentiableAt
        (by simp))
      ?_ (by fun_prop) ((D.contMDiff_coord i).mdifferentiableAt (by simp))
      (hasDerivAt_halfTime e z).differentiableAt
      (by rw [(hasDerivAt_halfTime e z).deriv]; norm_num) (hasDerivAt_const _ _)
      (Eventually.of_forall fun _ => rfl) ?_ (D.coord_centre i) (D.mfderiv_coord_frame i) ?_
    · exact MDifferentiableAt.comp (g := B.carry) (halfTime e z, (D.mark i).pt)
        ((B.isLocalDiffeomorphAt_carry (B.mark_mem_exterior (D.mark_mem i) _)).mdifferentiableAt
          (by simp)) (mdifferentiableAt_swapPoint S.surface (halfTime_mem he hz) _)
    · filter_upwards [((CGP.isOpen_tube n i).preimage (show Continuous fun x : ℝ × ℝ × ℝ =>
        (x.1, x.2.1) by fun_prop)).mem_nhds (CGP.tubeCentre_mem_tube n i)] with x hx
      exact B.halfChart_of_mem D h hx
    · have hπ : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) _
          ((tubeCentre n i).1, (tubeCentre n i).2, z) :=
        hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp _ (hasFDerivAt_snd (𝕜 := ℝ)))
      simp [hπ.fderiv]
    · rw [MovingPoints.figure_diagram]
      refine ⟨i, z, Ioo_subset_Icc_self hz, 1, one_pos, 1, one_pos, 0, ?_⟩
      simp [MarkTubes.points, MovingPoints.curve, MovingPoints.velocity, MovingPoints.normal]
  ext x
  rw [mem_ribbonsOver_iff]
  constructor
  · rintro ⟨h, w, hw, hc, rfl⟩
    obtain ⟨i, t, -, a, -, b, -, c, e₀⟩ :
        w ∈ D.points.figure.1 := (MovingPoints.figure_diagram D.points).le.1 hw
    have hw1 : w.1 = ((tubeCentre n i).1, (tubeCentre n i).2, t) := congrArg Prod.fst e₀
    rw [hw1] at hc
    exact ⟨D.mark i, D.mark_mem i, _, mem_image_of_mem _ hc.2,
      (key h i hc.2).le (mem_image_of_mem _ ⟨hw, hw1⟩)⟩
  · rintro ⟨p, hp, _, ⟨z, hz, rfl⟩, hx⟩
    obtain ⟨i, rfl⟩ := D.exists_mark p hp
    have h : (B.halfNhd D e).Nonempty := ⟨_, B.centre_mem_halfNhd D he i hz⟩
    obtain ⟨w, ⟨hw, hw1⟩, rfl⟩ := (key h i hz).ge hx
    exact ⟨h, w, hw, hw1 ▸ ⟨CGP.tubeCentre_mem_openSquare n i, hz⟩, rfl⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem verticals_fst : B.verticals.1 = ribbonsOver B.carriedPoint S.marks (Ioo 0 1) :=
  verticalFigure_fst S _

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem image_halfTime (e : ℝ) : halfTime e '' Ioo 0 1 = Ioo (e / 2) ((1 + e) / 2) := by
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    unfold halfTime
    constructor <;> linarith [hz.1, hz.2]
  · intro ht
    exact ⟨2 * t - e, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by unfold halfTime; ring⟩

theorem support_subset_halfNhd {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) :
    D.points.diagram.support ∩ openCube ⊆ B.halfNhd D e := by
  rintro p ⟨hp | hp, hcube⟩
  · obtain ⟨_, ⟨i, rfl⟩, s, -, rfl⟩ := hp
    exact B.centre_mem_halfNhd D he i hcube.2
  · obtain ⟨_, ⟨c, rfl⟩, -⟩ := hp
    exact c.elim0

namespace LevelCut

variable {B} {γ : Canon.SimpleClosedCurve (𝓡 2) S.surface.toOther.carrier} {c : γ.CutAndCap}
  (K : LevelCut B c)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Near the moved marked point the level is the product with time in a safe region. -/
theorem exists_level_nhd (hc : c.band = B.band) (i : Fin n) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ tubeCentre n i ∈ U ∧ U ⊆ CGP.tube n i ∧
      ∃ δ ∈ Ioc (0 : ℝ) K.width, ∀ q ∈ U, D.coord i q ∉ γ.range ∧
        c.toFun (D.coord i q) ∈ flatSet c ∧
        ∀ u : ℝ, |u| < δ → swapPoint S.surface (1 / 2 + u) (D.coord i q) ∈ B.safeSet := by
  have hc' : Continuous fun p : ℝ × S.surface.carrier =>
      swapPoint S.surface (1 / 2 + p.1) p.2 :=
    (cylinderSwap S.surface).continuous.comp (continuous_snd.prodMk
      (continuous_projIcc.comp (continuous_const.add continuous_fst)))
  have hopen : IsOpen {x : S.surface.carrier | x ∉ γ.range ∧ c.toFun x ∈ flatSet c} := by
    have ht : ContinuousOn c.toFun γ.rangeᶜ := c.contMDiffOn_toFun.continuousOn
    exact ht.isOpen_inter_preimage γ.isCompact_range.isClosed.isOpen_compl isOpen_flatSet
  have hopen' : IsOpen {p : ℝ × S.surface.carrier |
      swapPoint S.surface (1 / 2 + p.1) p.2 ∈ B.safeSet} := B.isOpen_safeSet.preimage hc'
  have h0 : ((0 : ℝ), (D.mark i).pt) ∈
      {p : ℝ × S.surface.carrier | swapPoint S.surface (1 / 2 + p.1) p.2 ∈ B.safeSet} :=
    B.swapPoint_mark_mem_safeSet (D.mark_mem i) (1 / 2 + 0)
  obtain ⟨A, hA, V, hV, hAV⟩ := mem_nhds_prod_iff.1 (hopen'.mem_nhds h0)
  obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.1 hA
  have hpt : (D.mark i).pt ∈ {x : S.surface.carrier | x ∉ γ.range ∧ c.toFun x ∈ flatSet c} :=
    ⟨B.mark_notMem_curve hc (D.mark_mem i), toFun_mark_mem_flatSet hc (D.mark_mem i)⟩
  obtain ⟨V', hV', hV'o, hmem⟩ := mem_nhds_iff.1 (inter_mem hV (hopen.mem_nhds hpt))
  have hcV : tubeCentre n i ∈ D.coord i ⁻¹' V' := by
    show D.coord i (tubeCentre n i) ∈ V'
    rw [D.coord_centre]
    exact hmem
  refine ⟨CGP.tube n i ∩ D.coord i ⁻¹' V', (CGP.isOpen_tube n i).inter
    (hV'o.preimage (D.contMDiff_coord i).continuous),
    ⟨CGP.tubeCentre_mem_tube n i, hcV⟩, inter_subset_left,
    min r K.width, ⟨lt_min hr K.width_pos, min_le_right _ _⟩, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hV' hq.2
  refine ⟨h2, h3, fun u hu => ?_⟩
  have hu' : u ∈ Metric.ball (0 : ℝ) r := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact hu.trans_le (min_le_left _ _)
  exact hAV (Set.mk_mem_prod (hrA hu') h1 : ((u, D.coord i q) : ℝ × S.surface.carrier) ∈ A ×ˢ V)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem mfderiv_toFun_coord (hc : c.band = B.band) (i : Fin n) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (c.toFun ∘ D.coord i) (tubeCentre n i) (D.frame i) =
      (pushMark c (D.mark i) (B.mark_notMem_curve hc (D.mark_mem i))).vec := by
  have hpt := B.mark_notMem_curve hc (D.mark_mem i)
  rw [← D.coord_centre i] at hpt
  have h := mfderiv_comp (tubeCentre n i)
    ((c.contMDiffOn_toFun.contMDiffAt
      (γ.isCompact_range.isClosed.isOpen_compl.mem_nhds hpt)).mdifferentiableAt (by simp))
    ((D.contMDiff_coord i).mdifferentiableAt (by simp) :
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (D.coord i) (tubeCentre n i))
  refine (congrArg (fun L => L (D.frame i)) h).trans ?_
  refine (congrArg (mfderiv (𝓡 2) (𝓡 2) c.toFun (D.coord i (tubeCentre n i)))
    (D.mfderiv_coord_frame i)).trans ?_
  exact congrArg (fun y => (mfderiv (𝓡 2) (𝓡 2) c.toFun y
    ((D.mark i).vec : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2))) (D.coord_centre i)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem pushedMarks_subset (hc : c.band = B.band) (G : C) :
    pushedMarks hc ⊆ (K.middle hc G).marks :=
  subset_union_left

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem carriedPoint_notMem_range_upperMap {t : ℝ} {x : S.surface.carrier}
    (h : swapPoint S.surface t x ∈ B.safeSet) (h0 : 0 ≤ t) (ht : t < 1 / 2) :
    B.carriedPoint (t, x) ∉ range K.upperMap := fun hm => by
  have h2 := (K.carry_mem_range_upperMap_iff _ h.1).1 hm
  simp only [projIcc_of_mem zero_le_one (show t ∈ Icc (0 : ℝ) 1 from ⟨h0, by linarith⟩)] at h2
  linarith

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem carriedPoint_notMem_range_lowerMap {t : ℝ} {x : S.surface.carrier}
    (h : swapPoint S.surface t x ∈ B.safeSet) (h1 : t ≤ 1) (ht : 1 / 2 < t) :
    B.carriedPoint (t, x) ∉ range K.lowerMap := fun hm => by
  have h2 := (K.carry_mem_range_lowerMap_iff _ h.1).1 hm
  simp only [projIcc_of_mem zero_le_one (show t ∈ Icc (0 : ℝ) 1 from ⟨by linarith, h1⟩)] at h2
  linarith

/-- **The verticals in the half below.** -/
theorem exists_lowerVerticals (hc : c.band = B.band) (G : C) :
    ∃ T : CobordismGraph (S := S)
        (S' := (K.middle hc G).withMarks (pushedMarks hc) (K.pushedMarks_subset hc G)) K.lower,
      T.figure.map K.lowerMap = K.below B.verticals ∧
        ∀ h, ∀ a ∈ T.nhd, K.lowerMap (T.chart h a) ∉ B.thinTube := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markTubes S
  have he : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hhalf : ∀ z, halfTime 0 z = z / 2 := fun z => by simp [halfTime]
  have hout : ∀ h, ∀ p ∈ B.halfNhd D 0, B.halfChart D 0 h p ∉ range K.upperMap := fun h p hp => by
    obtain ⟨i, hi, hs⟩ := B.exists_of_mem_halfNhd D hp
    rw [B.halfChart_of_mem D h hi]
    have hz := hp.1
    exact K.carriedPoint_notMem_range_upperMap hs (by rw [hhalf]; linarith [hz.1])
      (by rw [hhalf]; linarith [hz.2])
  have hne : ∀ i : Fin n, (B.halfNhd D 0).Nonempty := fun i =>
    ⟨_, B.centre_mem_halfNhd D he i (z := 1 / 2) (by norm_num)⟩
  obtain ⟨εi, hεi, hin⟩ := K.isGluing.exists_inCollar
  obtain ⟨εo, hεo, houtC⟩ := K.lowerMap_outCollar
  have hbot : ∀ i, IsProductEnd (K.lowerMap ∘ K.lower.inCollar) (B.halfNhd D 0)
      (B.halfChart D 0 (hne i)) false (D.endPoint i) (D.mark i) := by
    intro i
    refine ⟨rfl, rfl, D.coord i, fun u => 2 * u, CGP.tube n i, min εi (B.shrink / 8),
      CGP.isOpen_tube n i, CGP.tubeCentre_mem_tube n i, lt_min hεi (by linarith [B.shrink_pos]),
      by fun_prop, fun u hu => ?_, ?_, D.coord_centre i, D.mfderiv_coord_frame i,
      fun q hq u hu => ?_⟩
    · have := hu.2.trans_le (min_le_right _ _)
      constructor <;> linarith [hu.1, B.shrink_le, B.shrink_pos]
    · simpa [level] using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    have hu8 : u < B.shrink / 8 := hu.2.trans_le (min_le_right _ _)
    have hu4 : u < 1 / 4 := by linarith [B.shrink_le, B.shrink_pos]
    have hcoord : Manifold.halfLineCoord (Manifold.halfLineMk u) = u :=
      Manifold.halfLineCoord_mk_of_nonneg hu.1.le
    have ht : halfTime 0 (2 * u) = u := by rw [hhalf]; ring
    have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, by linarith⟩
    refine ⟨B.mem_halfNhd D he (p := (q.1, q.2, 2 * u)) hq
      ⟨by linarith [hu.1], by linarith⟩ ?_, ?_⟩
    · simp only [ht]
      exact B.swapPoint_mem_safeSet_of_time hu01 (fun h => by linarith [h.1]) _
    · rw [B.halfChart_of_mem D (hne i) (p := (q.1, q.2, 2 * u)) hq, Function.comp_apply,
        hin _ (hcoord.trans_lt (hu.2.trans_le (min_le_left _ _)))]
      obtain ⟨t, ht', e⟩ := B.exists_inCollar_eq_time (hcoord.le.trans hu8.le) (D.coord i q)
      rw [e, carriedPoint, swapPoint]
      simp only [ht, Prod.mk.eta]
      rw [projIcc_of_mem _ hu01, show (⟨u, hu01⟩ : Icc (0 : ℝ) 1) = t from
        Subtype.ext (hcoord.symm.trans ht'.symm)]
  have htop : ∀ i, IsProductEnd (K.lowerMap ∘ K.lower.outCollar) (B.halfNhd D 0)
      (B.halfChart D 0 (hne i)) true (D.endPoint i)
      (pushMark c (D.mark i) (B.mark_notMem_curve hc (D.mark_mem i))) := by
    intro i
    obtain ⟨U, hU, hcU, hUt, δ, hδ, hlev⟩ := K.exists_level_nhd D hc i
    refine ⟨rfl, rfl, c.toFun ∘ D.coord i, fun u => 1 - 2 * u, U, min εo δ, hU, hcU,
      lt_min hεo hδ.1, by fun_prop, fun u hu => ?_, ?_, congrArg c.toFun (D.coord_centre i),
      mfderiv_toFun_coord D hc i, fun q hq u hu => ?_⟩
    · have := hu.2.trans_le (min_le_right _ _)
      constructor <;> linarith [hu.1, hδ.2, K.width_le]
    · simpa [level] using ((show Continuous fun u : ℝ => 1 - 2 * u by fun_prop).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have huδ : u < δ := hu.2.trans_le (min_le_right _ _)
    have habs : |(-u)| < δ := by rwa [abs_neg, abs_of_pos hu.1]
    obtain ⟨hq1, hq2, hq3⟩ := hlev q hq
    have ht : halfTime 0 (1 - 2 * u) = 1 / 2 + -u := by rw [hhalf]; ring
    have hcoord : Manifold.halfLineCoord (Manifold.halfLineMk u) = u :=
      Manifold.halfLineCoord_mk_of_nonneg hu.1.le
    refine ⟨B.mem_halfNhd D he (p := (q.1, q.2, 1 - 2 * u)) (hUt hq)
      ⟨by linarith [hδ.2, K.width_le], by linarith [hu.1]⟩ (by simp only [ht]; exact hq3 _ habs),
      ?_⟩
    rw [B.halfChart_of_mem D (hne i) (p := (q.1, q.2, 1 - 2 * u)) (hUt hq), Function.comp_apply,
      houtC _ (hcoord.trans_lt (hu.2.trans_le (min_le_left _ _)))]
    simp only [ht, Prod.mk.eta, show (Manifold.halfLineMk u).1 0 = u from hcoord,
      Function.comp_apply]
    rw [K.bicollar_eq_carriedPoint hq2 (habs.trans_le hδ.2), c.leftInvOn hq1]
  obtain ⟨T, hT, hd⟩ := CobordismGraph.exists_pull (S := S)
    (S' := (K.middle hc G).withMarks (pushedMarks hc) (K.pushedMarks_subset hc G))
    (W := K.lower) B.manifold.orientation K.contMDiff_lowerMap K.lowerInv_lowerMap
    D.points.diagram (eq_empty_iff_forall_notMem.2 fun w ⟨k, _⟩ => k.elim0) (B.isOpen_halfNhd D)
    (B.support_subset_halfNhd D he) (B.halfChart D 0)
    (fun h p hp => (B.contMDiffAt_halfChart D he h hp).contMDiffWithinAt)
    (B.injOn_halfChart D he) (fun h p hp => B.preservesAt_halfChart D he h hp)
    (fun h p hp => K.contMDiffAt_lowerInv_and_preservesAt (hout h p hp))
    (fun h p hp => K.lowerMap_lowerInv (K.mem_range_of_notMem_upperMap (hout h p hp)))
    (by rintro _ ⟨i, rfl⟩; exact ⟨D.mark i, D.mark_mem i, hne i, hbot i⟩)
    (fun p hp => by
      obtain ⟨i, rfl⟩ := D.exists_mark p hp
      exact ⟨_, ⟨i, rfl⟩, hne i, hbot i⟩)
    (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨⟨D.mark i, D.mark_mem i⟩, rfl⟩, hne i, htop i⟩)
    (by
      rintro _ ⟨⟨p, hp⟩, rfl⟩
      obtain ⟨i, rfl⟩ := D.exists_mark p hp
      exact ⟨_, ⟨i, rfl⟩, hne i, htop i⟩)
  refine ⟨T, hT.trans (Prod.ext ?_ ?_), fun h a ha => ?_⟩
  · show _ = {z ∈ B.verticals.1 | z.1 ∉ range K.upperMap}
    rw [B.halfFigure_eq D he, image_halfTime, B.verticals_fst]
    refine Eq.trans ?_ (sep_ribbonsOver (A := (range K.upperMap)ᶜ) (J := Iio (1 / 2))
      fun p hp v hv => ⟨fun h => ?_, fun h => ?_⟩).symm
    · norm_num [Ioo_inter_Iio]
    · by_contra hv'
      rw [mem_Iio, not_lt] at hv'
      refine h ((K.carry_mem_range_upperMap_iff _ (B.mark_mem_exterior hp _)).2 ?_)
      simpa only [projIcc_of_mem _ (Ioo_subset_Icc_self hv)] using hv'
    · exact K.carriedPoint_notMem_range_upperMap (B.swapPoint_mark_mem_safeSet hp v) hv.1.le h
  · exact (eq_empty_of_forall_notMem fun w hw => hw.1.elim).symm
  · obtain ⟨h', b, hb, e⟩ := hd h a ha
    exact e ▸ B.halfChart_notMem_thinTube D h' hb

/-- **The verticals in the half above.** -/
theorem exists_upperVerticals (hc : c.band = B.band) (G : C) :
    ∃ T : CobordismGraph
        (S := (K.middle hc G).withMarks (pushedMarks hc) (K.pushedMarks_subset hc G)) (S' := S)
        K.upper,
      T.figure.map K.upperMap = K.above B.verticals ∧
        ∀ h, ∀ a ∈ T.nhd, K.upperMap (T.chart h a) ∉ B.thinTube := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markTubes S
  have he : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hout : ∀ h, ∀ p ∈ B.halfNhd D 1, B.halfChart D 1 h p ∉ range K.lowerMap := fun h p hp => by
    obtain ⟨i, hi, hs⟩ := B.exists_of_mem_halfNhd D hp
    rw [B.halfChart_of_mem D h hi]
    have hz := hp.1
    exact K.carriedPoint_notMem_range_lowerMap hs (by unfold halfTime; linarith [hz.2])
      (by unfold halfTime; linarith [hz.1])
  have hne : ∀ i : Fin n, (B.halfNhd D 1).Nonempty := fun i =>
    ⟨_, B.centre_mem_halfNhd D he i (z := 1 / 2) (by norm_num)⟩
  obtain ⟨εo, hεo, houtC⟩ := K.isGluing.exists_outCollar
  obtain ⟨εi, hεi, hin⟩ := K.upperMap_inCollar
  have hbot : ∀ i, IsProductEnd (K.upperMap ∘ K.upper.inCollar) (B.halfNhd D 1)
      (B.halfChart D 1 (hne i)) false (D.endPoint i)
      (pushMark c (D.mark i) (B.mark_notMem_curve hc (D.mark_mem i))) := by
    intro i
    obtain ⟨U, hU, hcU, hUt, δ, hδ, hlev⟩ := K.exists_level_nhd D hc i
    refine ⟨rfl, rfl, c.toFun ∘ D.coord i, fun u => 2 * u, U, min εi δ, hU, hcU,
      lt_min hεi hδ.1, by fun_prop, fun u hu => ?_, ?_, congrArg c.toFun (D.coord_centre i),
      mfderiv_toFun_coord D hc i, fun q hq u hu => ?_⟩
    · have := hu.2.trans_le (min_le_right _ _)
      constructor <;> linarith [hu.1, hδ.2, K.width_le]
    · simpa [level] using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    have huδ : u < δ := hu.2.trans_le (min_le_right _ _)
    have habs : |u| < δ := by rwa [abs_of_pos hu.1]
    obtain ⟨hq1, hq2, hq3⟩ := hlev q hq
    have ht : halfTime 1 (2 * u) = 1 / 2 + u := by unfold halfTime; ring
    have hcoord : Manifold.halfLineCoord (Manifold.halfLineMk u) = u :=
      Manifold.halfLineCoord_mk_of_nonneg hu.1.le
    refine ⟨B.mem_halfNhd D he (p := (q.1, q.2, 2 * u)) (hUt hq)
      ⟨by linarith [hu.1], by linarith [hδ.2, K.width_le]⟩ (by simp only [ht]; exact hq3 _ habs),
      ?_⟩
    rw [B.halfChart_of_mem D (hne i) (p := (q.1, q.2, 2 * u)) (hUt hq), Function.comp_apply,
      hin _ (hcoord.trans_lt (hu.2.trans_le (min_le_left _ _)))]
    simp only [ht, Prod.mk.eta, show (Manifold.halfLineMk u).1 0 = u from hcoord,
      Function.comp_apply]
    rw [K.bicollar_eq_carriedPoint hq2 (habs.trans_le hδ.2), c.leftInvOn hq1]
  have htop : ∀ i, IsProductEnd (K.upperMap ∘ K.upper.outCollar) (B.halfNhd D 1)
      (B.halfChart D 1 (hne i)) true (D.endPoint i) (D.mark i) := by
    intro i
    refine ⟨rfl, rfl, D.coord i, fun u => 1 - 2 * u, CGP.tube n i, min εo (B.shrink / 8),
      CGP.isOpen_tube n i, CGP.tubeCentre_mem_tube n i, lt_min hεo (by linarith [B.shrink_pos]),
      by fun_prop, fun u hu => ?_, ?_, D.coord_centre i, D.mfderiv_coord_frame i,
      fun q hq u hu => ?_⟩
    · have := hu.2.trans_le (min_le_right _ _)
      constructor <;> linarith [hu.1, B.shrink_le, B.shrink_pos]
    · simpa [level] using ((show Continuous fun u : ℝ => 1 - 2 * u by fun_prop).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hu8 : u < B.shrink / 8 := hu.2.trans_le (min_le_right _ _)
    have hu4 : u < 1 / 4 := by linarith [B.shrink_le, B.shrink_pos]
    have hcoord : Manifold.halfLineCoord (Manifold.halfLineMk u) = u :=
      Manifold.halfLineCoord_mk_of_nonneg hu.1.le
    have ht : halfTime 1 (1 - 2 * u) = 1 - u := by unfold halfTime; ring
    have hu01 : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hu.1]⟩
    refine ⟨B.mem_halfNhd D he (p := (q.1, q.2, 1 - 2 * u)) hq
      ⟨by linarith, by linarith [hu.1]⟩ ?_, ?_⟩
    · simp only [ht]
      exact B.swapPoint_mem_safeSet_of_time hu01 (fun h => by linarith [h.2]) _
    · rw [B.halfChart_of_mem D (hne i) (p := (q.1, q.2, 1 - 2 * u)) hq, Function.comp_apply,
        houtC _ (hcoord.trans_lt (hu.2.trans_le (min_le_left _ _)))]
      obtain ⟨t, ht', e⟩ := B.exists_outCollar_eq_time (hcoord.le.trans hu8.le) (D.coord i q)
      rw [e, carriedPoint, swapPoint]
      simp only [ht, Prod.mk.eta]
      rw [projIcc_of_mem _ hu01, show (⟨1 - u, hu01⟩ : Icc (0 : ℝ) 1) = t from
        Subtype.ext (by rw [ht', hcoord])]
  obtain ⟨T, hT, hd⟩ := CobordismGraph.exists_pull
    (S := (K.middle hc G).withMarks (pushedMarks hc) (K.pushedMarks_subset hc G)) (S' := S)
    (W := K.upper) B.manifold.orientation K.contMDiff_upperMap K.upperInv_upperMap
    D.points.diagram (eq_empty_iff_forall_notMem.2 fun w ⟨k, _⟩ => k.elim0) (B.isOpen_halfNhd D)
    (B.support_subset_halfNhd D he) (B.halfChart D 1)
    (fun h p hp => (B.contMDiffAt_halfChart D he h hp).contMDiffWithinAt)
    (B.injOn_halfChart D he) (fun h p hp => B.preservesAt_halfChart D he h hp)
    (fun h p hp => K.contMDiffAt_upperInv_and_preservesAt (hout h p hp))
    (fun h p hp => K.upperMap_upperInv (K.mem_range_of_notMem_lowerMap (hout h p hp)))
    (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨⟨D.mark i, D.mark_mem i⟩, rfl⟩, hne i, hbot i⟩)
    (by
      rintro _ ⟨⟨p, hp⟩, rfl⟩
      obtain ⟨i, rfl⟩ := D.exists_mark p hp
      exact ⟨_, ⟨i, rfl⟩, hne i, hbot i⟩)
    (by rintro _ ⟨i, rfl⟩; exact ⟨D.mark i, D.mark_mem i, hne i, htop i⟩)
    (fun p hp => by
      obtain ⟨i, rfl⟩ := D.exists_mark p hp
      exact ⟨_, ⟨i, rfl⟩, hne i, htop i⟩)
  refine ⟨T, hT.trans (Prod.ext ?_ ?_), fun h a ha => ?_⟩
  · show _ = {z ∈ B.verticals.1 | z.1 ∉ range K.lowerMap}
    rw [B.halfFigure_eq D he, image_halfTime, B.verticals_fst]
    refine Eq.trans ?_ (sep_ribbonsOver (A := (range K.lowerMap)ᶜ) (J := Ioi (1 / 2))
      fun p hp v hv => ⟨fun h => ?_, fun h => ?_⟩).symm
    · norm_num [Ioo_inter_Ioi]
    · by_contra hv'
      rw [mem_Ioi, not_lt] at hv'
      refine h ((K.carry_mem_range_lowerMap_iff _ (B.mark_mem_exterior hp _)).2 ?_)
      simpa only [projIcc_of_mem _ (Ioo_subset_Icc_self hv)] using hv'
    · exact K.carriedPoint_notMem_range_lowerMap (B.swapPoint_mark_mem_safeSet hp v) hv.2.le h
  · exact (eq_empty_of_forall_notMem fun w hw => hw.1.elim).symm
  · obtain ⟨h', b, hb, e⟩ := hd h a ha
    exact e ▸ B.halfChart_notMem_thinTube D h' hb

end LevelCut

end BandSurgery

end DGGPR.Spanning

end
