/-
The graph of two graphs joined along the middle surface of a glued bordism.
-/
import Canon.Lemmas.DGGPR.Operations.Gluing.Chart
import Canon.Lemmas.CGP.GluingExists.Fibre

/-!
# The joined graph

The joined drawing with its chart is a ribbon graph coloured by a category in the glued bordism,
whose points and, off the seam, whose figure are those of the two graphs.

## Main definitions

* `DGGPR.Gluing.Seams.graph`: the graph.

## Main results

* `DGGPR.Gluing.Seams.support_graph`: its points.
* `DGGPR.Gluing.Seams.figure_graph_fst`, `DGGPR.Gluing.Seams.figure_graph_snd`: its figure.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB RibbonGraphB.Diagram CategoryTheory MonoidalCategory Set Filter Manifold
open CGP (nearLevel)
open CGP.GluingExists (collarPart lowCoord highCoord lowCoord_quarter highCoord_squeeze retract
  retractPoint retract_retract quarter_eq_retract squeeze_eq_retract squeezeL_eq_retract
  lowCoord_eq_retract highCoord_eq_retract)

noncomputable section

universe v u

namespace DGGPR.Gluing

section Retract

variable {C : Type u} {F : ClosedOrientedManifold 2}

/-- **A product end, retracted.**  The number `ε` bounds the part of the collar that is carried to
the second collar. -/
theorem isProductEnd_retract {Y X : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → Y} {c' : EuclideanHalfSpace 1 × F.carrier → X}
    {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → Y} {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F}
    (h : IsProductEnd c N φ top a p) {j : Y → X} {ε : ℝ} (hε : 0 < ε)
    (hj : ∀ u ∈ Ioo (0 : ℝ) ε, ∀ y, j (c (halfLineMk u, y)) = c' (halfLineMk u, y))
    {k b : ℝ} (hk : k ≠ 0) (hlevel : k * level top + b = level top)
    (hmaps : ∀ z ∈ Ioo (0 : ℝ) 1, k * z + b ∈ Ioo (0 : ℝ) 1)
    {Ω : Set (ℝ × ℝ × ℝ)}
    (hΩ : ∀ x ∈ N, (∃ u ∈ Ioo (0 : ℝ) ε, ∃ y, φ x = c (halfLineMk u, y)) → retract k b x ∈ Ω)
    {Φ : ℝ × ℝ × ℝ → X} (hΦ : ∀ x ∈ Ω, Φ x = j (φ (retract k⁻¹ (-(b / k)) x))) :
    IsProductEnd c' Ω Φ top a p := by
  obtain ⟨hcol, hpos, g, l, U, δ, hU, ha, hδ, hl, hlI, hlt, hg, hgv, hprod⟩ := h
  have hin : ∀ u ∈ Ioo (0 : ℝ) (min δ ε), u ∈ Ioo (0 : ℝ) δ ∧ u ∈ Ioo (0 : ℝ) ε := fun u hu =>
    ⟨⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩, hu.1, hu.2.trans_le (min_le_right _ _)⟩
  refine ⟨hcol, hpos, g, fun u => k * l u + b, U, min δ ε, hU, ha, lt_min hδ hε,
    ((hl.mono fun u hu => (hin u hu).1).const_smul k).add continuousOn_const,
    fun u hu => hmaps _ (hlI u (hin u hu).1), ?_, hg, hgv, fun q hq u hu => ?_⟩
  · have ht : Tendsto (fun u => k * l u + b) (𝓝[>] 0) (𝓝 (k * level top + b)) :=
      (hlt.const_mul k).add_const b
    rwa [hlevel] at ht
  · obtain ⟨hN, e⟩ := hprod q hq u (hin u hu).1
    have hmem : retract k b (q.1, q.2, l u) ∈ Ω := hΩ _ hN ⟨u, (hin u hu).2, g q, e⟩
    refine ⟨hmem, ?_⟩
    show Φ (retract k b (q.1, q.2, l u)) = _
    rw [hΦ _ hmem, retract_retract hk, e, hj u (hin u hu).2]

/-- A product end over a point of the open square only sees the open cube. -/
theorem isProductEnd_mono {M : ClosedOrientedManifold 2} {Y : Type*}
    {c : EuclideanHalfSpace 1 × M.carrier → Y} {N N' : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → Y}
    {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C M}
    (h : IsProductEnd c N φ top a p) (ha : a.1 ∈ openSquare) (hN : N ∩ openCube ⊆ N') :
    IsProductEnd c N' φ top a p := by
  obtain ⟨hc, hp, g, k, U, δ, hU, haU, hδ, hk, hk01, hlim, hga, hgv, hpr⟩ := h
  exact ⟨hc, hp, g, k, U ∩ openSquare, δ, hU.inter (isOpen_Ioo.prod isOpen_Ioo), ⟨haU, ha⟩, hδ,
    hk, hk01, hlim, hga, hgv, fun q hq u hu =>
      ⟨hN ⟨(hpr q hq.1 u hu).1, hq.2, hk01 u hu⟩, (hpr q hq.1 u hu).2⟩⟩

end Retract

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S T : DecoratedSurface C}
  {W₁ : BordismB R.surface S.surface} {W₂ : BordismB S.surface T.surface}
  {X : BordismB R.surface T.surface} {j₁ : W₁.carrier → X.carrier}
  {j₂ : W₂.carrier → X.carrier} {P : CobordismGraph (S := R) (S' := S) W₁}
  {Q : CobordismGraph (S := S) (S' := T) W₂}

namespace Seams

variable (A : Seams j₁ j₂ P Q)

/-- Below the seam the joined drawing is the first drawing retracted to the lowest quarter. -/
theorem figure_at_low {y : ℝ × ℝ × ℝ} (hy : y.2.2 < 1) :
    {z ∈ A.drawing.figure.1 | z.1 = quarter y} =
      retractPoint (1 / 4) 0 '' {w ∈ P.diagram.figure.1 | w.1 = y} := by
  ext z
  constructor
  · rintro ⟨hz, e⟩
    rw [A.figure_fst] at hz
    rcases hz with (⟨w, hw, rfl⟩ | ⟨i, t, ht, a, -, b, -, c, rfl⟩) | ⟨w, hw, rfl⟩
    · refine ⟨w, ⟨hw, ?_⟩, by simp [retractPoint, quarter_eq_retract]⟩
      rw [← lowCoord_quarter w.1, show quarter w.1 = quarter y from e, lowCoord_quarter]
    · have h : t = y.2.2 / 4 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      linarith [ht.1]
    · have h : (1 + w.1.2.2) / 2 = y.2.2 / 4 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      rcases mem_openCube_or_face Q.diagram (Q.diagram.mem_support_of_mem_figure_fst hw) with
        hc | ⟨top, a, -, hv⟩
      · linarith [hc.2.1]
      · rw [hv] at h
        cases top <;> simp [level] at h <;> linarith
  · rintro ⟨w, ⟨hw, rfl⟩, rfl⟩
    refine ⟨?_, by simp [retractPoint, quarter_eq_retract]⟩
    rw [A.figure_fst]
    exact Or.inl (Or.inl ⟨w, hw, by simp [retractPoint, quarter_eq_retract]⟩)

/-- Above the seam the joined drawing is the second drawing retracted to the upper half. -/
theorem figure_at_high {y : ℝ × ℝ × ℝ} (hy : 0 < y.2.2) :
    {z ∈ A.drawing.figure.1 | z.1 = squeeze true y} =
      retractPoint (1 / 2) (1 / 2) '' {w ∈ Q.diagram.figure.1 | w.1 = y} := by
  ext z
  constructor
  · rintro ⟨hz, e⟩
    rw [A.figure_fst] at hz
    rcases hz with (⟨w, hw, rfl⟩ | ⟨i, t, ht, a, -, b, -, c, rfl⟩) | ⟨w, hw, rfl⟩
    · have h : w.1.2.2 / 4 = (1 + y.2.2) / 2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      rcases mem_openCube_or_face P.diagram (P.diagram.mem_support_of_mem_figure_fst hw) with
        hc | ⟨top, a, -, hv⟩
      · linarith [hc.2.2]
      · rw [hv] at h
        cases top <;> simp [level] at h <;> linarith
    · have h : t = (1 + y.2.2) / 2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      linarith [ht.2]
    · refine ⟨w, ⟨hw, squeeze_injective true e⟩, ?_⟩
      simp [retractPoint, squeeze_eq_retract, squeezeL_eq_retract]
  · rintro ⟨w, ⟨hw, rfl⟩, rfl⟩
    refine ⟨?_, by simp [retractPoint, squeeze_eq_retract]⟩
    rw [A.figure_fst]
    exact Or.inr ⟨w, hw, by simp [retractPoint, squeeze_eq_retract, squeezeL_eq_retract]⟩

/-- The first embedding followed into the glued bordism is differentiable. -/
theorem mdifferentiableAt_left (hg : BordismB.IsGluing W₁ W₂ X j₁ j₂) (h : P.nhd.Nonempty)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ P.nhd) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j₁ ∘ P.chart h) y := by
  refine ((hg.isLocalDiffeomorphAt_left _ ?_).mdifferentiableAt (by simp)).comp y
    (((P.contMDiffOn_chart h).contMDiffAt (P.isOpen_nhd.mem_nhds hy)).mdifferentiableAt (by simp))
  rw [BordismB.IsGluing.mem_outSeam_iff]
  rintro ⟨v, hv⟩
  exact P.chart_ne_outEnd h hy v hv

/-- The second embedding followed into the glued bordism is differentiable. -/
theorem mdifferentiableAt_right (hg : BordismB.IsGluing W₁ W₂ X j₁ j₂) (h : Q.nhd.Nonempty)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ Q.nhd) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j₂ ∘ Q.chart h) y := by
  refine ((hg.isLocalDiffeomorphAt_right _ ?_).mdifferentiableAt (by simp)).comp y
    (((Q.contMDiffOn_chart h).contMDiffAt (Q.isOpen_nhd.mem_nhds hy)).mdifferentiableAt (by simp))
  rw [BordismB.IsGluing.mem_inSeam_iff]
  rintro ⟨v, hv⟩
  exact Q.chart_ne_inEnd h hy v hv

variable (hg : BordismB.IsGluing W₁ W₂ X j₁ j₂)
include hg

/-- **Away from the seam below.** -/
theorem image_low (h : A.nhd.Nonempty) (h' : P.nhd.Nonempty) {y : ℝ × ℝ × ℝ}
    (hy : quarter y ∈ A.lowDom) :
    pushPoint (A.chart h) '' {z ∈ A.drawing.figure.1 | z.1 = quarter y} =
      pushPoint (j₁ ∘ P.chart h') '' {w ∈ P.diagram.figure.1 | w.1 = y} := by
  have h1 := hy.1
  rw [lowCoord_quarter] at h1
  rw [A.figure_at_low h1.2.2.2, image_image]
  refine Set.image_congr ?_
  rintro w ⟨-, rfl⟩
  refine pushPoint_retract (by norm_num) w (mdifferentiableAt_left hg h' h1.1) ?_
  rw [← quarter_eq_retract]
  refine eventually_of_mem (A.isOpen_lowDom.mem_nhds hy) fun x hx => ?_
  rw [A.chart_low h h' hx, Function.comp_apply, Function.comp_apply, lowCoord_eq_retract]

/-- **Away from the seam above.** -/
theorem image_high (h : A.nhd.Nonempty) (h' : Q.nhd.Nonempty) {y : ℝ × ℝ × ℝ}
    (hy : squeeze true y ∈ A.highDom) :
    pushPoint (A.chart h) '' {z ∈ A.drawing.figure.1 | z.1 = squeeze true y} =
      pushPoint (j₂ ∘ Q.chart h') '' {w ∈ Q.diagram.figure.1 | w.1 = y} := by
  have h1 := hy.1
  rw [highCoord_squeeze] at h1
  rw [A.figure_at_high h1.2.2.1, image_image]
  refine Set.image_congr ?_
  rintro w ⟨-, rfl⟩
  refine pushPoint_retract (by norm_num) w (mdifferentiableAt_right hg h' h1.1) ?_
  rw [← squeeze_eq_retract]
  refine eventually_of_mem (A.isOpen_highDom.mem_nhds hy) fun x hx => ?_
  rw [A.chart_high h h' hx, Function.comp_apply, Function.comp_apply, highCoord_eq_retract]

/-- **The first drawing near the seam.** -/
theorem image_lowGerm (h : P.nhd.Nonempty) (i : ↥S.marks) {z : ℝ}
    (hz : z ∈ nearLevel true (A.lowGerm i).width) :
    pushPoint (j₁ ∘ P.chart h) ''
        {w ∈ P.diagram.figure.1 | w.1 = ((A.lowEnd i).1.1, (A.lowEnd i).1.2, z)} =
      coreFigure (bicollar W₁ W₂ j₁ j₂) i.1 (-(A.lowGerm i).height z) := by
  have hjc : ∀ u : ℝ, 0 ≤ u → ∀ y, j₁ (W₁.outCollar (halfLineMk u, y)) =
      bicollar W₁ W₂ j₁ j₂ (-outward true * u, y) := fun u hu y => by
    rw [show -outward true * u = -u by simp [outward], bicollar_of_nonpos (by linarith), neg_neg]
  have e := (A.lowGerm i).image_eq_coreFigure hjc (A.good_lowGerm i).2.1 (A.good_lowGerm i).2.2.1
    (show A.lowEnd i ∈ P.top.pts from A.range_lowEnd ▸ mem_range_self i)
    (A.lowEnd_spec i).1 (A.lowEnd_spec i).2 hz ((hg.isLocalDiffeomorph_bicollar _).mdifferentiableAt
        (by simp))
    (mdifferentiableAt_left hg h ((A.lowGerm i).product _ (A.lowGerm i).mem_dom z hz).1)
  rwa [show -outward true * (A.lowGerm i).height z = -(A.lowGerm i).height z by
    simp [outward]] at e

/-- **The second drawing near the seam.** -/
theorem image_highGerm (h : Q.nhd.Nonempty) (i : ↥S.marks) {z : ℝ}
    (hz : z ∈ nearLevel false (A.highGerm i).width) :
    pushPoint (j₂ ∘ Q.chart h) ''
        {w ∈ Q.diagram.figure.1 | w.1 = ((A.highEnd i).1.1, (A.highEnd i).1.2, z)} =
      coreFigure (bicollar W₁ W₂ j₁ j₂) i.1 ((A.highGerm i).height z) := by
  have hjc : ∀ u : ℝ, 0 ≤ u → ∀ y, j₂ (W₂.inCollar (halfLineMk u, y)) =
      bicollar W₁ W₂ j₁ j₂ (-outward false * u, y) := fun u hu y => by
    rw [show -outward false * u = u by simp [outward], hg.bicollar_of_nonneg hu]
  have e := (A.highGerm i).image_eq_coreFigure hjc (A.good_highGerm i).2.1
    (A.good_highGerm i).2.2.1
    (show A.highEnd i ∈ Q.bottom.pts from A.range_highEnd ▸ mem_range_self i)
    (A.highEnd_spec i).1 (A.highEnd_spec i).2 hz ((hg.isLocalDiffeomorph_bicollar
        _).mdifferentiableAt (by simp))
    (mdifferentiableAt_right hg h ((A.highGerm i).product _ (A.highGerm i).mem_dom z hz).1)
  rwa [show -outward false * (A.highGerm i).height z = (A.highGerm i).height z by
    simp [outward]] at e

omit hg in
/-- The velocity and framing of a segment are in the joined figure. -/
theorem core_mem_figure (i : ↥S.marks) {z : ℝ}
    (hz : z ∈ Icc (A.joint i).lo (A.joint i).hi) :
    ((A.core i z, outward i.1.positive • ((deriv (A.path i) z).1, (deriv (A.path i) z).2, (1 : ℝ)),
      ((A.frame i z).1, (A.frame i z).2, (0 : ℝ)), i.1.colour) :
      (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈ A.drawing.figure.1 := by
  rw [A.figure_fst]
  rcases lt_or_ge z (1 / 4) with h | h
  · obtain ⟨h4, -⟩ := (A.joint i).low _ ((A.joint i).core_mem z hz) h
    have hd : deriv (A.path i) z = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds h) fun t ht =>
        (A.path_low i t (le_of_lt ht)).1)]
      exact deriv_const _ _
    refine Or.inl (Or.inl ⟨_, (A.lowGerm i).vertical_mem (A.good_lowGerm i).2.1
      (A.good_lowGerm i).2.2.1 (show A.lowEnd i ∈ P.top.pts from A.range_lowEnd ▸ mem_range_self i)
      (A.lowEnd_spec i).1 (A.lowEnd_spec i).2 h4 (t := 4) (by norm_num), ?_⟩)
    simp only [core, hd, (A.path_low i z h.le).1, (A.path_low i z h.le).2, quarter, Prod.smul_mk,
      smul_eq_mul, Prod.fst_zero, Prod.snd_zero, mul_zero, mul_one, zero_div, Prod.mk.injEq,
      true_and, and_true]
    constructor <;> ring
  rcases le_or_gt z (1 / 2) with h' | h'
  · refine Or.inl (Or.inr ⟨i, z, ⟨h, h'⟩, 1, one_pos, 1, one_pos, 0, ?_⟩)
    simp [core, (A.lowEnd_spec i).1, (A.lowEnd_spec i).2]
  · obtain ⟨h4, -⟩ := (A.joint i).high _ ((A.joint i).core_mem z hz) h'
    have hd : deriv (A.path i) z = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds h') fun t ht =>
        (A.path_high i t (le_of_lt ht)).1)]
      exact deriv_const _ _
    refine Or.inr ⟨_, (A.highGerm i).vertical_mem (A.good_highGerm i).2.1
      (A.good_highGerm i).2.2.1
      (show A.highEnd i ∈ Q.bottom.pts from A.range_highEnd ▸ mem_range_self i)
      (A.highEnd_spec i).1 (A.highEnd_spec i).2 h4 (t := 2) two_pos, ?_⟩
    simp only [core, hd, (A.path_high i z h'.le).1, (A.path_high i z h'.le).2, squeeze,
      squeezeL_apply, level, if_true, Prod.smul_mk, smul_eq_mul, Prod.fst_zero, Prod.snd_zero,
      mul_zero, mul_one, zero_div, Prod.mk.injEq, true_and, and_true]
    constructor <;> ring

/-- **On a segment.** -/
theorem image_core (h : A.nhd.Nonempty) (i : ↥S.marks) {z : ℝ}
    (hz : z ∈ Icc (A.joint i).lo (A.joint i).hi) :
    pushPoint (A.chart h) '' {w ∈ A.drawing.figure.1 | w.1 = A.core i z} =
      coreFigure (bicollar W₁ W₂ j₁ j₂) i.1 ((A.joint i).level z) := by
  have hm := (A.joint i).core_mem z hz
  have hs := (A.joint i).smooth _ hm
  have hev : A.chart h =ᶠ[𝓝 (A.core i z)] (A.joint i).map :=
    eventually_of_mem ((A.joint i).isOpen_dom.mem_nhds hm) fun y hy => A.chart_joint h hy
  exact image_at_core (γ' := deriv (A.path i) z) (a := (A.lowEnd i).1) (v := (A.lowEnd i).2.1)
    (ν := A.frame i z) (A := (A.joint i).coord) (g := (A.lowGerm i).map) A.drawing
    ((hg.isLocalDiffeomorph_bicollar _).mdifferentiableAt (by simp))
    ((A.smooth_chart hg h (Or.inr (mem_iUnion.2 ⟨i, hm⟩))).1.mdifferentiableAt (by simp)) hev
    (((A.joint i).contDiffOn_coord.contDiffAt ((A.joint i).isOpen_dom.mem_nhds hm)).differentiableAt
      (by simp))
    (((A.lowGerm i).contMDiffOn_map.contMDiffAt ((A.lowGerm i).isOpen_dom.mem_nhds
      (A.lowGerm i).mem_dom)).mdifferentiableAt (by simp))
    ((A.joint i).contDiff_level.differentiable (by simp) z) ((A.joint i).level_deriv z)
    ((A.path_smooth i).1.differentiable (by simp) z).hasDerivAt
    (Eventually.of_forall fun t => ((A.joint i).coord_core t).1) ((A.joint i).coord_core z).2
    (A.lowGerm i).map_eq (A.lowGerm i).mfderiv_map (A.core_mem_figure i hz)

end Seams

namespace Seams

variable (A : Seams j₁ j₂ P Q) (hg : BordismB.IsGluing W₁ W₂ X j₁ j₂)

/-- A point of the first piece in the incoming collar is, in the lowest quarter, a point of the
first neighbourhood. -/
theorem quarter_mem_lowDom (h : P.nhd.Nonempty) {y : ℝ × ℝ × ℝ} (hy : y ∈ P.nhd ∩ openCube)
    (hc : P.chart h y ∈ range W₁.inCollar) : quarter y ∈ A.lowDom := by
  refine ⟨by rwa [lowCoord_quarter], fun _ => ?_⟩
  rw [lowCoord_quarter]
  rintro ⟨q, -, e⟩
  exact Set.disjoint_left.1 W₁.disjoint_range hc ⟨q, e⟩

/-- A point of the second piece in the outgoing collar is, in the upper half, a point of the
second neighbourhood. -/
theorem squeeze_mem_highDom (h : Q.nhd.Nonempty) {y : ℝ × ℝ × ℝ} (hy : y ∈ Q.nhd ∩ openCube)
    (hc : Q.chart h y ∈ range W₂.outCollar) : squeeze true y ∈ A.highDom := by
  refine ⟨by rwa [highCoord_squeeze], fun _ => ?_⟩
  rw [highCoord_squeeze]
  rintro ⟨q, -, e⟩
  exact Set.disjoint_left.1 W₂.disjoint_range ⟨q, e⟩ hc

include hg

/-- The incoming ends of the joined graph. -/
theorem inEnd_isProductEnd (h : P.nhd.Nonempty)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C R.surface}
    (ha : a ∈ P.bottom.pts) (hend : IsProductEnd W₁.inCollar P.nhd (P.chart h) false a p) :
    ∃ h', IsProductEnd X.inCollar A.nhd (A.chart h') false a p := by
  obtain ⟨hc, hp, g, k, U, δ, hU, haU, hδ, hk, hk01, hlim, hga, hgv, hpr⟩ := id hend
  obtain ⟨ε, hε, hj⟩ := hg.exists_inCollar
  have h' : A.nhd.Nonempty := by
    have hu : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨half_pos hδ, half_lt_self hδ⟩
    obtain ⟨h1, h2⟩ := hpr a.1 haU _ hu
    exact ⟨_, Or.inl (Or.inl (A.quarter_mem_lowDom h
      ⟨h1, P.bottom.mem_openSquare a ha, hk01 _ hu⟩ ⟨_, h2.symm⟩))⟩
  refine ⟨h', isProductEnd_mono (N := A.lowDom) ?_ (P.bottom.mem_openSquare a ha)
    fun x hx => Or.inl (Or.inl hx.1)⟩
  refine isProductEnd_retract (N := P.nhd ∩ openCube) (k := 1 / 4) (b := 0)
    (isProductEnd_mono hend (P.bottom.mem_openSquare a ha) subset_rfl) hε
    (fun u hu y => hj _ ?_) (by norm_num) (by simp [level]) (fun z hz => ?_)
    (fun x hx hc => ?_) fun x hx => ?_
  · show halfLineCoord (halfLineMk u) < ε
    rw [halfLineCoord_mk_of_nonneg hu.1.le]
    exact hu.2
  · exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · obtain ⟨u, -, y, e⟩ := hc
    rw [← quarter_eq_retract]
    exact A.quarter_mem_lowDom h hx ⟨_, e.symm⟩
  · rw [← lowCoord_eq_retract]
    exact A.chart_low h' h hx

/-- The outgoing ends of the joined graph. -/
theorem outEnd_isProductEnd (h : Q.nhd.Nonempty)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C T.surface}
    (ha : a ∈ Q.top.pts) (hend : IsProductEnd W₂.outCollar Q.nhd (Q.chart h) true a p) :
    ∃ h', IsProductEnd X.outCollar A.nhd (A.chart h') true a p := by
  obtain ⟨hc, hp, g, k, U, δ, hU, haU, hδ, hk, hk01, hlim, hga, hgv, hpr⟩ := id hend
  obtain ⟨ε, hε, hj⟩ := hg.exists_outCollar
  have h' : A.nhd.Nonempty := by
    have hu : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨half_pos hδ, half_lt_self hδ⟩
    obtain ⟨h1, h2⟩ := hpr a.1 haU _ hu
    exact ⟨_, Or.inl (Or.inr (A.squeeze_mem_highDom h
      ⟨h1, Q.top.mem_openSquare a ha, hk01 _ hu⟩ ⟨_, h2.symm⟩))⟩
  refine ⟨h', isProductEnd_mono (N := A.highDom) ?_ (Q.top.mem_openSquare a ha)
    fun x hx => Or.inl (Or.inr hx.1)⟩
  refine isProductEnd_retract (N := Q.nhd ∩ openCube) (k := 1 / 2) (b := 1 / 2)
    (isProductEnd_mono hend (Q.top.mem_openSquare a ha) subset_rfl) hε
    (fun u hu y => hj _ ?_) (by norm_num) (by norm_num [level]) (fun z hz => ?_)
    (fun x hx hc => ?_) fun x hx => ?_
  · show halfLineCoord (halfLineMk u) < ε
    rw [halfLineCoord_mk_of_nonneg hu.1.le]
    exact hu.2
  · exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · obtain ⟨u, -, y, e⟩ := hc
    rw [← squeeze_eq_retract]
    exact A.squeeze_mem_highDom h hx ⟨_, e.symm⟩
  · rw [← highCoord_eq_retract]
    exact A.chart_high h' h hx

/-- **The joined graph.** -/
def graph : CobordismGraph (S := R) (S' := T) X where
  bottom := P.bottom
  top := Q.top
  diagram := A.drawing
  nhd := A.nhd
  chart := A.chart
  isOpen_nhd := A.isOpen_nhd
  support_subset_nhd := A.support_subset_nhd
  contMDiffOn_chart h := fun _ hx => (A.smooth_chart hg h hx).1.contMDiffWithinAt
  injOn_chart := A.injOn_chart hg
  preservesAt_chart h _ hp := (A.smooth_chart hg h hp).2
  bottom_end a ha := by
    obtain ⟨p, hp, h, e⟩ := P.bottom_end a ha
    exact ⟨p, hp, A.inEnd_isProductEnd hg h ha e⟩
  marks_bottom p hp := by
    obtain ⟨a, ha, h, e⟩ := P.marks_bottom p hp
    exact ⟨a, ha, A.inEnd_isProductEnd hg h ha e⟩
  top_end a ha := by
    obtain ⟨p, hp, h, e⟩ := Q.top_end a ha
    exact ⟨p, hp, A.outEnd_isProductEnd hg h ha e⟩
  marks_top p hp := by
    obtain ⟨a, ha, h, e⟩ := Q.marks_top p hp
    exact ⟨a, ha, A.outEnd_isProductEnd hg h ha e⟩

omit hg in
/-- The segments are in the drawing. -/
theorem core_mem_support (i : ↥S.marks) {z : ℝ} (hz : z ∈ Icc (A.joint i).lo (A.joint i).hi) :
    A.core i z ∈ A.drawing.support ∩ openCube :=
  ⟨A.drawing.mem_support_of_mem_figure_fst (A.core_mem_figure i hz),
    ((A.joint i).dom_subset ((A.joint i).core_mem z hz)).2⟩

omit hg in
/-- The map on a segment. -/
theorem chart_core (h : A.nhd.Nonempty) (i : ↥S.marks) {z : ℝ}
    (hz : z ∈ Icc (A.joint i).lo (A.joint i).hi) :
    A.chart h (A.core i z) = bicollar W₁ W₂ j₁ j₂ ((A.joint i).level z, i.1.pt) := by
  refine (A.chart_joint h ((A.joint i).core_mem z hz)).trans ?_
  show bicollar W₁ W₂ j₁ j₂ ((A.joint i).level z,
    (A.lowGerm i).map ((A.joint i).coord ((A.path i z).1, (A.path i z).2, z))) = _
  rw [((A.joint i).coord_core z).1, (A.lowGerm i).map_eq]

omit hg in
/-- A negative parameter of a segment is taken by the germ below. -/
theorem exists_lowGerm_height (i : ↥S.marks) {z : ℝ}
    (hz : z ∈ Icc (A.joint i).lo (A.joint i).hi) (h : (A.joint i).level z < 0) :
    ∃ z' ∈ nearLevel true (A.lowGerm i).width,
      -(A.lowGerm i).height z' = (A.joint i).level z ∧
      ((A.lowEnd i).1.1, (A.lowEnd i).1.2, z') ∈ P.diagram.support ∩ openCube := by
  obtain ⟨h4, hl⟩ := A.lo_spec i
  have := (A.joint i).strictMono_level.monotone hz.1
  obtain ⟨z', hz', e⟩ := (A.lowGerm i).exists_height_eq h4 (neg_pos.2 h) (by linarith)
  obtain ⟨ρ, s, hs, he⟩ := (A.good_lowGerm i).2.2.1 z' hz'
  exact ⟨z', hz', by linarith, ⟨Or.inl (mem_iUnion.2 ⟨ρ, s, hs, he⟩),
    (A.lowGerm i).dom_subset (A.lowGerm i).mem_dom, hz'.1⟩⟩

omit hg in
/-- A positive parameter of a segment is taken by the germ above. -/
theorem exists_highGerm_height (i : ↥S.marks) {z : ℝ}
    (hz : z ∈ Icc (A.joint i).lo (A.joint i).hi) (h : 0 < (A.joint i).level z) :
    ∃ z' ∈ nearLevel false (A.highGerm i).width,
      (A.highGerm i).height z' = (A.joint i).level z ∧
      ((A.highEnd i).1.1, (A.highEnd i).1.2, z') ∈ Q.diagram.support ∩ openCube := by
  obtain ⟨h4, hl⟩ := A.hi_spec i
  have := (A.joint i).strictMono_level.monotone hz.2
  obtain ⟨z', hz', e⟩ := (A.highGerm i).exists_height_eq h4 h (by linarith)
  obtain ⟨ρ, s, hs, he⟩ := (A.good_highGerm i).2.2.1 z' hz'
  exact ⟨z', hz', e, ⟨Or.inl (mem_iUnion.2 ⟨ρ, s, hs, he⟩),
    (A.highGerm i).dom_subset (A.highGerm i).mem_dom, hz'.1⟩⟩

omit hg in
/-- The parameters of a segment reach over the redrawn part on both sides. -/
theorem mem_levels {i : ↥S.marks} {s : ℝ} (hs : |s| ≤ A.width) :
    s ∈ Icc ((A.joint i).level (A.joint i).lo) ((A.joint i).level (A.joint i).hi) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  constructor <;> linarith [(A.joint i).level_lo, (A.joint i).level_hi]

omit hg [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The seam as points of the bicollar. -/
theorem mem_seam_iff {x : X.carrier} : x ∈ range (j₁ ∘ W₁.outEnd) ↔
    ∃ y, bicollar W₁ W₂ j₁ j₂ (0, y) = x := by
  refine exists_congr fun y => ?_
  rw [bicollar_of_nonpos le_rfl, neg_zero]
  rfl

/-- **The points of the joined graph.** -/
theorem support_graph : (A.graph hg).support = j₁ '' P.support ∪ j₂ '' Q.support := by
  obtain ⟨ε₁, hε₁, hj₁⟩ := hg.exists_inCollar
  obtain ⟨ε₂, hε₂, hj₂⟩ := hg.exists_outCollar
  have hin : ∀ y, j₁ (W₁.inEnd y) = X.inEnd y := fun y => hj₁ _ (by
    show halfLineCoord (halfLineMk 0) < ε₁
    rwa [halfLineCoord_mk_of_nonneg le_rfl])
  have hout : ∀ y, j₂ (W₂.outEnd y) = X.outEnd y := fun y => hj₂ _ (by
    show halfLineCoord (halfLineMk 0) < ε₂
    rwa [halfLineCoord_mk_of_nonneg le_rfl])
  have hcore : ∀ i z, z ∈ Icc (A.joint i).lo (A.joint i).hi →
      bicollar W₁ W₂ j₁ j₂ ((A.joint i).level z, i.1.pt) ∈
        j₁ '' P.support ∪ j₂ '' Q.support := by
    intro i z hz
    rcases lt_trichotomy ((A.joint i).level z) 0 with hl | hl | hl
    · obtain ⟨z', hz', e, hm⟩ := A.exists_lowGerm_height i hz hl
      refine Or.inl ⟨P.chart (A.lowNonempty i) _,
        Or.inl (Or.inl (mem_iUnion.2 ⟨A.lowNonempty i, _, hm, rfl⟩)), ?_⟩
      rw [((A.lowGerm i).product _ (A.lowGerm i).mem_dom z' hz').2, (A.lowGerm i).map_eq,
        bicollar_of_nonpos hl.le, ← e, neg_neg]
    · rw [hl, bicollar_of_nonpos le_rfl, neg_zero]
      exact Or.inl ⟨_, Or.inr ⟨_, mem_image_of_mem _ i.2, rfl⟩, rfl⟩
    · obtain ⟨z', hz', e, hm⟩ := A.exists_highGerm_height i hz hl
      refine Or.inr ⟨Q.chart (A.highNonempty i) _,
        Or.inl (Or.inl (mem_iUnion.2 ⟨A.highNonempty i, _, hm, rfl⟩)), ?_⟩
      rw [((A.highGerm i).product _ (A.highGerm i).mem_dom z' hz').2, (A.highGerm i).map_eq,
        BordismB.bicollar_of_pos hl, ← e]
  have hback : ∀ (i : ↥S.marks) (s : ℝ), |s| ≤ A.width → bicollar W₁ W₂ j₁ j₂ (s, i.1.pt) ∈
      ⋃ h, A.chart h '' (A.drawing.support ∩ openCube) := by
    intro i s hs
    obtain ⟨z, hz, rfl⟩ := A.exists_level_eq i (A.mem_levels hs)
    have hm := A.core_mem_support i hz
    exact mem_iUnion.2 ⟨⟨_, A.support_subset_nhd hm⟩, _, hm, A.chart_core _ i hz⟩
  ext x
  constructor
  · rintro ((hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
    · obtain ⟨h, w, hw, rfl⟩ := mem_iUnion.1 hx
      rcases A.support_cases hw with ⟨y, hy, rfl, hm⟩ | ⟨y, hy, rfl, hm⟩ | ⟨i, z, hz, rfl⟩
      · have h' : P.nhd.Nonempty := ⟨_, P.support_subset_nhd hy⟩
        refine Or.inl ⟨P.chart h' y, Or.inl (Or.inl (mem_iUnion.2 ⟨h', y, hy, rfl⟩)), ?_⟩
        exact ((A.chart_low h h' hm).trans (by rw [lowCoord_quarter])).symm
      · have h' : Q.nhd.Nonempty := ⟨_, Q.support_subset_nhd hy⟩
        refine Or.inr ⟨Q.chart h' y, Or.inl (Or.inl (mem_iUnion.2 ⟨h', y, hy, rfl⟩)), ?_⟩
        exact ((A.chart_high h h' hm).trans (by rw [highCoord_squeeze])).symm
      · show A.chart h (A.core i z) ∈ _
        rw [A.chart_core h i hz]
        exact hcore i z hz
    · exact Or.inl ⟨_, Or.inl (Or.inr ⟨y, hy, rfl⟩), hin y⟩
    · exact Or.inr ⟨_, Or.inr ⟨y, hy, rfl⟩, hout y⟩
  · rintro (⟨_, ((hw | ⟨y, hy, rfl⟩) | ⟨_, ⟨p, hp, rfl⟩, rfl⟩), rfl⟩ |
      ⟨_, ((hw | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨y, hy, rfl⟩), rfl⟩)
    · obtain ⟨h', y, hy, rfl⟩ := mem_iUnion.1 hw
      rcases A.low_cases hy with hm | ⟨i, z, hz, hle, rfl, -⟩
      · have hne : A.nhd.Nonempty := ⟨_, Or.inl (Or.inl hm)⟩
        refine Or.inl (Or.inl (mem_iUnion.2 ⟨hne, quarter y,
          ⟨A.mem_support_iff.2 (Or.inl ⟨y, hy.1, rfl⟩), ?_⟩, ?_⟩))
        · have := hy.2.2
          exact ⟨hy.2.1, by simp only [quarter]; linarith [this.1], by
            simp only [quarter]; linarith [this.2]⟩
        · exact (A.chart_low hne h' hm).trans (by rw [lowCoord_quarter])
      · have hk := (A.lowGerm i).height_pos z hz
        refine Or.inl (Or.inl ?_)
        rw [((A.lowGerm i).product _ (A.lowGerm i).mem_dom z hz).2, (A.lowGerm i).map_eq]
        have := hback i (-(A.lowGerm i).height z) (by rw [abs_neg, abs_of_pos hk]; exact hle)
        rwa [bicollar_of_nonpos (by linarith), neg_neg] at this
    · exact Or.inl (Or.inr ⟨y, hy, (hin y).symm⟩)
    · refine Or.inl (Or.inl ?_)
      have := hback ⟨p, hp⟩ 0 (by simpa using A.width_pos.le)
      rwa [bicollar_of_nonpos le_rfl, neg_zero] at this
    · obtain ⟨h', y, hy, rfl⟩ := mem_iUnion.1 hw
      rcases A.high_cases hy with hm | ⟨i, z, hz, hle, rfl, -⟩
      · have hne : A.nhd.Nonempty := ⟨_, Or.inl (Or.inr hm)⟩
        refine Or.inl (Or.inl (mem_iUnion.2 ⟨hne, squeeze true y,
          ⟨A.mem_support_iff.2 (Or.inr (Or.inr ⟨y, hy.1, rfl⟩)), ?_⟩, ?_⟩))
        · exact squeeze_mem_openCube true hy.2
        · exact (A.chart_high hne h' hm).trans (by rw [highCoord_squeeze])
      · have hk := (A.highGerm i).height_pos z hz
        refine Or.inl (Or.inl ?_)
        rw [((A.highGerm i).product _ (A.highGerm i).mem_dom z hz).2, (A.highGerm i).map_eq]
        have := hback i ((A.highGerm i).height z) (by rw [abs_of_pos hk]; exact hle)
        rwa [BordismB.bicollar_of_pos hk] at this
    · refine Or.inl (Or.inl ?_)
      have := hback ⟨p, hp⟩ 0 (by simpa using A.width_pos.le)
      rw [hg.bicollar_of_nonneg le_rfl] at this
      exact this
    · exact Or.inr ⟨y, hy, (hout y).symm⟩

/-- **The figure of the joined graph off the seam.** -/
theorem figure_graph_fst : {z ∈ (A.graph hg).figure.1 | z.1 ∉ range (j₁ ∘ W₁.outEnd)} =
    (P.figure.map j₁).1 ∪ (Q.figure.map j₂).1 := by
  have hP : ∀ h, ∀ w ∈ P.diagram.figure.1, w.1 ∈ openCube →
      pushPoint (j₁ ∘ P.chart h) w ∈ (P.figure.map j₁).1 := by
    intro h w hw hwc
    have hn := P.support_subset_nhd ⟨P.diagram.mem_support_of_mem_figure_fst hw, hwc⟩
    refine ⟨pushPoint (P.chart h) w, (CobordismGraph.mem_figure_fst_iff P _).2
      ⟨h, w, hw, hwc, rfl⟩, ?_⟩
    refine map_pushPoint w ((hg.isLocalDiffeomorphAt_left _ ?_).mdifferentiableAt (by simp))
      (((P.contMDiffOn_chart h).contMDiffAt (P.isOpen_nhd.mem_nhds hn)).mdifferentiableAt (by simp))
    rw [BordismB.IsGluing.mem_outSeam_iff]
    rintro ⟨v, hv⟩
    exact P.chart_ne_outEnd h hn v hv
  have hQ : ∀ h, ∀ w ∈ Q.diagram.figure.1, w.1 ∈ openCube →
      pushPoint (j₂ ∘ Q.chart h) w ∈ (Q.figure.map j₂).1 := by
    intro h w hw hwc
    have hn := Q.support_subset_nhd ⟨Q.diagram.mem_support_of_mem_figure_fst hw, hwc⟩
    refine ⟨pushPoint (Q.chart h) w, (CobordismGraph.mem_figure_fst_iff Q _).2
      ⟨h, w, hw, hwc, rfl⟩, ?_⟩
    refine map_pushPoint w ((hg.isLocalDiffeomorphAt_right _ ?_).mdifferentiableAt (by simp))
      (((Q.contMDiffOn_chart h).contMDiffAt (Q.isOpen_nhd.mem_nhds hn)).mdifferentiableAt (by simp))
    rw [BordismB.IsGluing.mem_inSeam_iff]
    rintro ⟨v, hv⟩
    exact Q.chart_ne_inEnd h hn v hv
  have hseam : ∀ {s : ℝ} {y : S.surface.carrier}, s ≠ 0 →
      bicollar W₁ W₂ j₁ j₂ (s, y) ∉ range (j₁ ∘ W₁.outEnd) := fun hs hm => by
    obtain ⟨v, hv⟩ := (mem_seam_iff (j₂ := j₂)).1 hm
    exact hs (congrArg Prod.fst (hg.injective_bicollar hv)).symm
  ext z
  constructor
  · rintro ⟨hz, hns⟩
    obtain ⟨h, w, hw, hwc, rfl⟩ := (CobordismGraph.mem_figure_fst_iff (A.graph hg) z).1 hz
    have hm : pushPoint (A.chart h) w ∈
        pushPoint (A.chart h) '' {v ∈ A.drawing.figure.1 | v.1 = w.1} :=
      mem_image_of_mem _ ⟨hw, rfl⟩
    rcases A.support_cases ⟨A.drawing.mem_support_of_mem_figure_fst hw, hwc⟩ with
      ⟨y, hy, e, hy'⟩ | ⟨y, hy, e, hy'⟩ | ⟨i, t, ht, e⟩
    · have h' : P.nhd.Nonempty := ⟨_, P.support_subset_nhd hy⟩
      rw [← e, A.image_low hg h h' (e ▸ hy')] at hm
      obtain ⟨v, ⟨hv, rfl⟩, hv'⟩ := hm
      exact Or.inl ((hv'.symm ▸ hP h' v hv hy.2 :))
    · have h' : Q.nhd.Nonempty := ⟨_, Q.support_subset_nhd hy⟩
      rw [← e, A.image_high hg h h' (e ▸ hy')] at hm
      obtain ⟨v, ⟨hv, rfl⟩, hv'⟩ := hm
      exact Or.inr ((hv'.symm ▸ hQ h' v hv hy.2 :))
    · rw [← e, A.image_core hg h i ht] at hm
      rcases lt_trichotomy ((A.joint i).level t) 0 with hl | hl | hl
      · obtain ⟨z', hz', el, hy⟩ := A.exists_lowGerm_height i ht hl
        rw [← el, ← A.image_lowGerm hg (A.lowNonempty i) i hz'] at hm
        obtain ⟨v, ⟨hv, hv1⟩, hv'⟩ := hm
        exact Or.inl ((hv'.symm ▸ hP _ v hv (hv1.symm ▸ hy.2) :))
      · refine absurd ?_ hns
        rw [mem_seam_iff (j₂ := j₂)]
        refine ⟨i.1.pt, ?_⟩
        show _ = A.chart h w.1
        rw [← e, A.chart_core h i ht, hl]
      · obtain ⟨z', hz', el, hy⟩ := A.exists_highGerm_height i ht hl
        rw [← el, ← A.image_highGerm hg (A.highNonempty i) i hz'] at hm
        obtain ⟨v, ⟨hv, hv1⟩, hv'⟩ := hm
        exact Or.inr ((hv'.symm ▸ hQ _ v hv (hv1.symm ▸ hy.2) :))
  · have hfig : ∀ h, ∀ v ∈ A.drawing.figure.1, v.1 ∈ openCube →
        pushPoint (A.chart h) v ∈ (A.graph hg).figure.1 := fun h v hv hvc =>
      (CobordismGraph.mem_figure_fst_iff (A.graph hg) _).2 ⟨h, v, hv, hvc, rfl⟩
    rintro (⟨z₀, hz₀, rfl⟩ | ⟨z₀, hz₀, rfl⟩)
    · obtain ⟨h', w, hw, hwc, rfl⟩ := (CobordismGraph.mem_figure_fst_iff P _).1 hz₀
      have hn := P.support_subset_nhd ⟨P.diagram.mem_support_of_mem_figure_fst hw, hwc⟩
      have e := map_pushPoint (j := j₁) (φ := P.chart h') w
        ((hg.isLocalDiffeomorphAt_left _ (fun hs => by
          rw [BordismB.IsGluing.mem_outSeam_iff] at hs
          obtain ⟨v, hv⟩ := hs
          exact P.chart_ne_outEnd h' hn v hv)).mdifferentiableAt (by simp))
        (((P.contMDiffOn_chart h').contMDiffAt (P.isOpen_nhd.mem_nhds hn)).mdifferentiableAt
          (by simp))
      rcases A.low_cases ⟨P.diagram.mem_support_of_mem_figure_fst hw, hwc⟩ with
        hy | ⟨i, t, ht, hle, hwt, -⟩
      · have h : A.nhd.Nonempty := ⟨_, Or.inl (Or.inl hy)⟩
        have hm : pushPoint (j₁ ∘ P.chart h') w ∈
            pushPoint (A.chart h) '' {v ∈ A.drawing.figure.1 | v.1 = quarter w.1} := by
          rw [A.image_low hg h h' hy]
          exact mem_image_of_mem _ ⟨hw, rfl⟩
        obtain ⟨v, ⟨hv, hv1⟩, hv'⟩ := hm
        refine ⟨Set.mem_of_eq_of_mem (e.trans hv'.symm) (hfig h v hv ?_), fun hs => ?_⟩
        · rw [hv1]
          refine ⟨hwc.1, ?_, ?_⟩
          · show 0 < w.1.2.2 / 4
            linarith [hwc.2.1]
          · show w.1.2.2 / 4 < 1
            linarith [hwc.2.2]
        · obtain ⟨v', hs'⟩ := (mem_seam_iff (j₂ := j₂)).1 hs
          have := hy.2 h'
          rw [lowCoord_quarter] at this
          exact A.ne_bicollar_left hg this (s := 0) (by simpa using A.width_pos.le) v' hs'.symm
      · have hk := (A.lowGerm i).height_pos t ht
        obtain ⟨z, hz, ez⟩ := A.exists_level_eq i (s := -(A.lowGerm i).height t)
          (A.mem_levels (by rw [abs_neg, abs_of_pos hk]; exact hle))
        have hc := A.core_mem_support i hz
        have hm : pushPoint (j₁ ∘ P.chart h') w ∈
            pushPoint (A.chart ⟨_, A.support_subset_nhd hc⟩) ''
              {v ∈ A.drawing.figure.1 | v.1 = A.core i z} := by
          refine (A.image_core hg _ i hz).ge ?_
          rw [ez, ← A.image_lowGerm hg h' i ht]
          exact mem_image_of_mem _ ⟨hw, hwt⟩
        obtain ⟨v, ⟨hv, hv1⟩, hv'⟩ := hm
        refine ⟨Set.mem_of_eq_of_mem (e.trans hv'.symm) (hfig _ v hv (hv1.symm ▸ hc.2)),
          fun hs => ?_⟩
        have hp := congrArg Sigma.fst (hv'.trans e.symm)
        refine hseam (by linarith) (Set.mem_of_eq_of_mem ((A.chart_core
          ⟨_, A.support_subset_nhd hc⟩ i hz).symm.trans ((congrArg _ hv1.symm).trans hp)) hs)
    · obtain ⟨h', w, hw, hwc, rfl⟩ := (CobordismGraph.mem_figure_fst_iff Q _).1 hz₀
      have hn := Q.support_subset_nhd ⟨Q.diagram.mem_support_of_mem_figure_fst hw, hwc⟩
      have e := map_pushPoint (j := j₂) (φ := Q.chart h') w
        ((hg.isLocalDiffeomorphAt_right _ (fun hs => by
          rw [BordismB.IsGluing.mem_inSeam_iff] at hs
          obtain ⟨v, hv⟩ := hs
          exact Q.chart_ne_inEnd h' hn v hv)).mdifferentiableAt (by simp))
        (((Q.contMDiffOn_chart h').contMDiffAt (Q.isOpen_nhd.mem_nhds hn)).mdifferentiableAt
          (by simp))
      rcases A.high_cases ⟨Q.diagram.mem_support_of_mem_figure_fst hw, hwc⟩ with
        hy | ⟨i, t, ht, hle, hwt, -⟩
      · have h : A.nhd.Nonempty := ⟨_, Or.inl (Or.inr hy)⟩
        have hm : pushPoint (j₂ ∘ Q.chart h') w ∈
            pushPoint (A.chart h) '' {v ∈ A.drawing.figure.1 | v.1 = squeeze true w.1} := by
          rw [A.image_high hg h h' hy]
          exact mem_image_of_mem _ ⟨hw, rfl⟩
        obtain ⟨v, ⟨hv, hv1⟩, hv'⟩ := hm
        refine ⟨Set.mem_of_eq_of_mem (e.trans hv'.symm)
          (hfig h v hv (hv1.symm ▸ squeeze_mem_openCube true hwc)), fun hs => ?_⟩
        obtain ⟨v', hs'⟩ := (mem_seam_iff (j₂ := j₂)).1 hs
        have := hy.2 h'
        rw [highCoord_squeeze] at this
        exact A.ne_bicollar_right hg this (s := 0) (by simpa using A.width_pos.le) v' hs'.symm
      · have hk := (A.highGerm i).height_pos t ht
        obtain ⟨z, hz, ez⟩ := A.exists_level_eq i (s := (A.highGerm i).height t)
          (A.mem_levels (by rw [abs_of_pos hk]; exact hle))
        have hc := A.core_mem_support i hz
        have hm : pushPoint (j₂ ∘ Q.chart h') w ∈
            pushPoint (A.chart ⟨_, A.support_subset_nhd hc⟩) ''
              {v ∈ A.drawing.figure.1 | v.1 = A.core i z} := by
          refine (A.image_core hg _ i hz).ge ?_
          rw [ez, ← A.image_highGerm hg h' i ht]
          exact mem_image_of_mem _ ⟨hw, hwt⟩
        obtain ⟨v, ⟨hv, hv1⟩, hv'⟩ := hm
        refine ⟨Set.mem_of_eq_of_mem (e.trans hv'.symm) (hfig _ v hv (hv1.symm ▸ hc.2)),
          fun hs => ?_⟩
        have hp := congrArg Sigma.fst (hv'.trans e.symm)
        refine hseam (by linarith) (Set.mem_of_eq_of_mem ((A.chart_core
          ⟨_, A.support_subset_nhd hc⟩ i hz).symm.trans ((congrArg _ hv1.symm).trans hp)) hs)

/-- **The coupons of the joined graph.** -/
theorem figure_graph_snd :
    (A.graph hg).figure.2 = (P.figure.map j₁).2 ∪ (Q.figure.map j₂).2 := by
  have hlow : ∀ w ∈ P.diagram.figure.2, ∀ q, quarter (w.1 q) ∈ A.lowDom := by
    rintro _ ⟨c, rfl⟩ q
    rcases A.low_cases ⟨Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ q.2⟩),
      P.diagram.plaque_mem_openCube c q.1 q.2⟩ with h | ⟨i, z, hz, -, e, -⟩
    · exact h
    · exact absurd e ((A.good_lowGerm i).2.2.2 c q.1 q.2 z hz)
  have hhigh : ∀ w ∈ Q.diagram.figure.2, ∀ q, squeeze true (w.1 q) ∈ A.highDom := by
    rintro _ ⟨c, rfl⟩ q
    rcases A.high_cases ⟨Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ q.2⟩),
      Q.diagram.plaque_mem_openCube c q.1 q.2⟩ with h | ⟨i, z, hz, -, e, -⟩
    · exact h
    · exact absurd e ((A.good_highGerm i).2.2.2 c q.1 q.2 z hz)
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare :=
    ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
  have e₁ : ∀ h h', ∀ w ∈ P.diagram.figure.2,
      A.chart h ∘ quarter ∘ w.1 = j₁ ∘ P.chart h' ∘ w.1 := fun h h' w hw => funext fun q =>
    (A.chart_low h h' (hlow w hw q)).trans (by rw [lowCoord_quarter]; rfl)
  have e₂ : ∀ h h', ∀ w ∈ Q.diagram.figure.2,
      A.chart h ∘ squeeze true ∘ w.1 = j₂ ∘ Q.chart h' ∘ w.1 := fun h h' w hw => funext fun q =>
    (A.chart_high h h' (hhigh w hw q)).trans (by rw [highCoord_squeeze]; rfl)
  ext z
  rw [mem_union, P.mem_figure_map_snd_iff, Q.mem_figure_map_snd_iff,
    (A.graph hg).mem_figure_snd_iff]
  change (∃ h, ∃ v ∈ A.drawing.figure.2, z.2 = v.2 ∧ IsSameCoupon (A.chart h ∘ v.1) z.1) ↔ _
  rw [A.figure_snd]
  constructor
  · rintro ⟨h, _, ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, hz, hs⟩
    · exact Or.inl ⟨⟨_, (hlow w hw ⟨_, h0⟩).1.1⟩, w, hw, hz, e₁ h _ w hw ▸ hs⟩
    · exact Or.inr ⟨⟨_, (hhigh w hw ⟨_, h0⟩).1.1⟩, w, hw, hz, e₂ h _ w hw ▸ hs⟩
  · rintro (⟨h', w, hw, hz, hs⟩ | ⟨h', w, hw, hz, hs⟩)
    · exact ⟨⟨_, Or.inl (Or.inl (hlow w hw ⟨_, h0⟩))⟩, _, Or.inl ⟨w, hw, rfl⟩, hz,
        (e₁ _ h' w hw).symm ▸ hs⟩
    · exact ⟨⟨_, Or.inl (Or.inr (hhigh w hw ⟨_, h0⟩))⟩, _, Or.inr ⟨w, hw, rfl⟩, hz,
        (e₂ _ h' w hw).symm ▸ hs⟩

end Seams

end DGGPR.Gluing

end
