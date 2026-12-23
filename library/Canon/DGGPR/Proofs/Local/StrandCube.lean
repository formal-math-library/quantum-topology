/-
A cube in which a decorated cobordism shows one strand.
-/
import Canon.Lemmas.DGGPR.CubeFamily
import Canon.Lemmas.RibbonGraph.OpenCube
import Canon.Lemmas.RibbonGraph.StrandTube

/-!
# A strand shown in a cube

About every inner point of a ribbon a decorated cobordism shows, in the column of a chart, one
vertical strand of the colour of the ribbon, directed upwards.

## Main results

* `DGGPR.Spanning.exists_isCubeFamilyIn_strand`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB Set Metric

noncomputable section

universe v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The straight continuation of one strand in the slab is the segment of the axis. -/
theorem columnFigure_id_of (c : C) :
    (columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.of (c, true)))).1 =
      {z | ∃ t, ((1 / 2 : ℝ), (1 / 2 : ℝ), t) ∈ columnSlab ∧ ∃ x > (0 : ℝ), ∃ y > (0 : ℝ),
        ∃ w : ℝ, z = ((1 / 2, 1 / 2, t), (0, 0, x), (y, 0, w), c)} := by
  have hd : ∀ (a : ℝ) (p : ℝ × ℝ × ℝ),
      fderiv ℝ (shift a) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := fun a p => by
    have e : shift a = fun q => q + (0, 0, a) := funext fun q => by simp [shift, Prod.ext_iff]
    rw [e, fderiv_add_const, fderiv_fun_id]
  have hcyl : ∀ z, z ∈ (RibbonDiagramB.boundary (FreeMonoidalCategory.of (c, true))).cylinder.1 ↔
      ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
        z = (((1 / 2 : ℝ), (1 / 2 : ℝ), t), (0, 0, x), (y, 0, w), c) := fun z => by
    simp [Boundary.cylinder, RibbonDiagramB.boundary, RibbonDiagramB.point, outward]
  ext z
  simp only [columnFigure, RibbonDiagramB.figure, mem_ofPred_eq, mem_union, Figure.map, mem_image,
    hcyl, hd, ContinuousLinearMap.id_apply]
  constructor
  · rintro ⟨(⟨_, ⟨t, -, x, hx, y, hy, w, rfl⟩, rfl⟩ | ⟨t, -, x, hx, y, hy, w, rfl⟩) |
      ⟨_, ⟨t, -, x, hx, y, hy, w, rfl⟩, rfl⟩, hz⟩ <;>
      exact ⟨_, hz, x, hx, y, hy, w, rfl⟩
  · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
    refine ⟨?_, ht⟩
    obtain ⟨-, ht₁, ht₂⟩ := ht
    rcases le_or_gt t 0 with h | h
    · exact .inl (.inl ⟨_, ⟨t + 1, ⟨by linarith, by linarith⟩, x, hx, y, hy, w, rfl⟩,
        by simp [shift]⟩)
    · rcases le_or_gt t 1 with h' | h'
      · exact .inl (.inr ⟨t, ⟨h.le, h'⟩, x, hx, y, hy, w, rfl⟩)
      · exact .inr ⟨_, ⟨t - 1, ⟨by linarith, by linarith⟩, x, hx, y, hy, w, rfl⟩,
          by simp [shift]⟩

variable {S T : DecoratedSurface C}

/-- **A strand in a cube.** About an inner point of a ribbon the cobordism shows one vertical
strand of the colour of the ribbon in the column of a chart round this point. -/
theorem exists_isCubeFamilyIn_strand (W : DecoratedCobordism S T) (h : W.graph.nhd.Nonempty)
    (ρ : Fin W.graph.diagram.graph.ribbons) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ (χ : ℝ × ℝ × ℝ → W.toBordismB.carrier) (U : Set (ℝ × ℝ × ℝ))
      (rest : BordismFigure C W.toBordismB.carrier),
      IsCubeFamilyIn (fun _ : Unit => W)
          (fun _ => RibbonDiagramB.id
            (FreeMonoidalCategory.of (W.graph.diagram.colouring.ribbon ρ, true)))
          W.toBordismB χ U rest W.weight ∧
        W.graph.chart h (W.graph.diagram.strand ρ s) ∈ χ '' column := by
  have hcube : W.graph.diagram.strand ρ s ∈ openCube := by
    refine W.graph.diagram.strand_mem_openCube ρ s (Ioo_subset_Icc_self hs) fun e _ he => ?_
    cases e <;> simp [level] at he <;> linarith [hs.1, hs.2]
  have hsupp : ∀ r u, u ∈ Icc (0 : ℝ) 1 →
      W.graph.diagram.strand r u ∈ W.graph.diagram.support := fun r u hu =>
    Or.inl (mem_iUnion.2 ⟨r, u, hu, rfl⟩)
  obtain ⟨Ψ, U, hUo, hU, hΨ, hinj, hN, hq, hpos, hplaque, hfig⟩ :=
    W.graph.diagram.exists_strandTube ρ hs
    (W.graph.isOpen_nhd.inter isOpen_openCube)
    ⟨W.graph.support_subset_nhd ⟨hsupp ρ s (Ioo_subset_Icc_self hs), hcube⟩, hcube⟩
    (r := 2) two_pos
  have hcol : column ⊆ U := fun p hp => hU (by
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hp
    rw [mem_closedBall, dist_eq_norm]
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
  set χ := W.graph.chart h ∘ Ψ with hχ
  have hΨd : ∀ p, HasFDerivAt Ψ (fderiv ℝ Ψ p) p :=
    fun p => (hΨ.differentiable (by simp) p).hasFDerivAt
  have hpush : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z.1 ∈ U →
      pushPoint (W.graph.chart h)
          (Ψ z.1, fderiv ℝ Ψ z.1 z.2.1, fderiv ℝ Ψ z.1 z.2.2.1, z.2.2.2) =
        pushPoint χ z := fun z hz => by
    unfold pushPoint
    rw [hχ, mfderiv_comp z.1 (W.graph.mdifferentiableAt_chart h (hN hz).1)
      (hΨd z.1).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  have hslab : columnSlab ⊆ U := columnSlab_subset_column.trans hcol
  -- the ribbons of the cobordism in the slab
  have hin : ∀ z, (z ∈ W.graph.figure.1 ∧ z.1 ∈ χ '' columnSlab) ↔
      z ∈ (Figure.image (𝓡∂ (2 + 1)) χ
        (columnFigure (RibbonDiagramB.id
          (FreeMonoidalCategory.of (W.graph.diagram.colouring.ribbon ρ, true))))).1 := by
    intro z
    rw [Figure.image, columnFigure_id_of]
    constructor
    · rintro ⟨hz, p, hp, hpz⟩
      obtain ⟨h', w, hw, hwc, rfl⟩ := (W.graph.mem_figure_fst_iff z).1 hz
      have hwn : w.1 ∈ W.graph.nhd := by
        obtain ⟨r, u, hu, a, ha, b, hb, c, rfl⟩ := id hw
        exact W.graph.support_subset_nhd ⟨hsupp r u hu, hwc⟩
      have e : Ψ p = w.1 := W.graph.injOn_chart h (hN (hslab hp)).1 hwn hpz
      obtain ⟨v, hv, rfl⟩ := (hfig columnSlab hslab).subset ⟨hw, p, hp, e⟩
      obtain ⟨t, ht, -⟩ := id hv
      refine ⟨v, hv, (hpush v ?_).symm⟩
      obtain ⟨t, ht, x, -, y, -, w', rfl⟩ := hv
      exact hslab ht
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hw, p, hp, hpw⟩ := (hfig columnSlab hslab).superset (mem_image_of_mem _ hv)
      have hv1 : v.1 ∈ columnSlab := by
        obtain ⟨t, ht, x, -, y, -, w', rfl⟩ := hv
        exact ht
      exact ⟨(W.graph.mem_figure_fst_iff _).2 ⟨h, _, hw, (hN (hslab hv1)).2,
        hpush v (hslab hv1)⟩, mem_image_of_mem χ hv1⟩
  refine ⟨χ, U, ({z ∈ W.graph.figure.1 | z.1 ∉ χ '' columnSlab}, W.graph.figure.2), ?_, ?_⟩
  swap
  · exact ⟨(1 / 2, 1 / 2, 1 / 2), by norm_num [column, unitSquare],
      congrArg (W.graph.chart h) hq⟩
  refine ⟨hUo, hcol, (W.graph.contMDiffOn_chart h).comp hΨ.contMDiff.contMDiffOn fun p hp =>
    (hN hp).1, fun p hp q hq' e => hinj hp hq' (W.graph.injOn_chart h (hN hp).1 (hN hq').1 e),
    fun p hp => ?_, fun z hz => hz.2, fun w hw q hwq => ?_, fun _ => ?_⟩
  · exact (W.graph.preservesAt_chart h _ (hN hp).1).comp (hpos p hp)
      (W.graph.mdifferentiableAt_chart h (hN hp).1)
      (hΨd p).differentiableAt.mdifferentiableAt
  · obtain ⟨h', _, ⟨c, rfl⟩, -, e, he, -⟩ := (W.graph.mem_figure_snd_iff w).1 hw
    obtain ⟨p, hp, hpq⟩ := hwq
    rw [he] at hpq
    refine hplaque c _ (e q).2 ⟨p, hcol hp, ?_⟩
    exact W.graph.injOn_chart h (hN (hcol hp)).1 (W.graph.support_subset_nhd
      ⟨Or.inr (mem_iUnion.2 ⟨c, _, (e q).2, rfl⟩),
        W.graph.diagram.plaque_mem_openCube c _ (e q).2⟩) hpq
  · obtain ⟨ψ, hψ, hf, -⟩ := DecoratedCobordism.isDiffeomorphic_refl W
    refine ⟨ψ, hψ, rfl, hf.trans ?_⟩
    refine Prod.ext (Set.ext fun z => ?_) ?_
    · show _ ↔ z ∈ {z ∈ W.graph.figure.1 | z.1 ∉ χ '' columnSlab} ∪ _
      refine ⟨fun hz => ?_, fun hz => hz.elim (·.1) fun hz => ((hin z).2 hz).1⟩
      by_cases hs' : z.1 ∈ χ '' columnSlab
      · exact Or.inr ((hin z).1 ⟨hz, hs'⟩)
      · exact Or.inl ⟨hz, hs'⟩
    · show _ = W.graph.figure.2 ∪ _
      refine (union_eq_left.2 ?_).symm
      rintro w ⟨w₀, hw₀, -⟩
      exact hw₀.elim

end DGGPR.Spanning

end
