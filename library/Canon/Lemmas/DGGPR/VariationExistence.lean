/-
Members of a cube family from one of them: one strand.
-/
import Canon.Lemmas.DGGPR.ColumnMaps
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.GermStraighten
import Canon.Lemmas.RibbonGraph.InsertInArc
import Canon.Lemmas.RibbonGraph.LineSqueeze

/-!
# Members of a cube family

A cobordism that shows one strand in the column of a chart is a member of a family in this chart
with every expression with the ends of the strand in place of it.

## Main results

* `DGGPR.Spanning.exists_isCubeFamilyIn_of_id`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Filter

noncomputable section

universe w v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coloured points of the axis of the column over the set `T` of heights. -/
def axisPoints (a : C × Bool) (T : Set ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ t ∈ T, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
    z = ((1 / 2, 1 / 2, t), (0, 0, x * outward a.2), (y, 0, w), a.1)}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem axisPoints_union (a : C × Bool) (T T' : Set ℝ) :
    axisPoints a (T ∪ T') = axisPoints a T ∪ axisPoints a T' := by
  ext z
  simp only [axisPoints, mem_union, mem_ofPred_eq, or_and_right, exists_or]

theorem axis_mem_columnSlab {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :
    ((1 / 2 : ℝ), (1 / 2 : ℝ), t) ∈ columnSlab :=
  ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, ht⟩

/-- The slab contains the closed cube. -/
theorem closedCube_subset_columnSlab : closedCube ⊆ columnSlab := fun _ h =>
  ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The cylinder over one point is the axis. -/
theorem cylinder_point (a : C × Bool) :
    (RibbonDiagramB.boundary (FreeMonoidalCategory.of a)).cylinder.1 =
      axisPoints a (Icc 0 1) := by
  ext z
  simp [Boundary.cylinder, RibbonDiagramB.boundary, RibbonDiagramB.point, axisPoints]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A translation of the axis. -/
theorem shift_cylinder_point (a : C × Bool) (e : ℝ) :
    ((RibbonDiagramB.boundary (FreeMonoidalCategory.of a)).cylinder.map (shift e)).1 =
      axisPoints a (Icc e (1 + e)) := by
  have hd : ∀ p : ℝ × ℝ × ℝ, fderiv ℝ (shift e) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
    intro p
    rw [show shift e = fun q => q + (0, 0, e) from funext fun q => by simp [shift, Prod.ext_iff],
      fderiv_add_const, fderiv_fun_id]
  show _ '' _ = _
  rw [cylinder_point]
  ext z
  simp only [axisPoints, mem_image, mem_ofPred_eq, hd, ContinuousLinearMap.id_apply]
  constructor
  · rintro ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    exact ⟨t + e, ⟨by linarith [ht.1], by linarith [ht.2]⟩, x, hx, y, hy, w, rfl⟩
  · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
    exact ⟨_, ⟨t - e, ⟨by linarith [ht.1], by linarith [ht.2]⟩, x, hx, y, hy, w, rfl⟩,
      by simp [shift]⟩

/-- The column figure of one strand. -/
theorem columnFigure_id_point (a : C × Bool) :
    columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.of a)) =
      (axisPoints a (Ioo (-1) 2), ∅) := by
  refine Prod.ext ?_ rfl
  simp only [columnFigure, RibbonDiagramB.figure]
  rw [shift_cylinder_point, shift_cylinder_point, cylinder_point, ← axisPoints_union,
    ← axisPoints_union]
  ext z
  constructor
  · rintro ⟨⟨t, -, x, hx, y, hy, w, rfl⟩, hz⟩
    exact ⟨t, hz.2, x, hx, y, hy, w, rfl⟩
  · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
    refine ⟨⟨t, ?_, x, hx, y, hy, w, rfl⟩, axis_mem_columnSlab ht⟩
    obtain ⟨h1, h2⟩ := ht
    by_cases h : t ≤ 0
    · exact Or.inl (Or.inl ⟨h1.le, by linarith⟩)
    · by_cases h' : t ≤ 1
      · exact Or.inl (Or.inr ⟨by linarith, h'⟩)
      · exact Or.inr ⟨by linarith, by linarith⟩

/-- The points of a drawn figure between two rows of one point lie in the closed cube. -/
theorem mem_closedCube_of_mem_figure {a : C × Bool}
    (F : Diagram (RibbonDiagramB.point a) (RibbonDiagramB.point a)) {y : ℝ × ℝ × ℝ}
    (hy : y ∈ F.support) :
    y ∈ closedCube ∧ (y.1, y.2.1) ∈ openSquare := by
  rcases mem_openCube_or_face F hy with h | ⟨top, b, hb, rfl⟩
  · exact ⟨⟨⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2⟩, Ioo_subset_Icc_self h.2⟩, h.1⟩
  · obtain rfl : b = ((1 / 2, 1 / 2), (1, 0), a.1, a.2) := by
      cases top <;> simpa [RibbonDiagramB.point] using hb
    exact ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, level_mem_Icc top⟩,
      ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- The column figure of a drawn expression between two rows of one point. -/
theorem columnFigure_point {a : C × Bool}
    (E : RibbonDiagramB C (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a))
    (F : Diagram (RibbonDiagramB.point a) (RibbonDiagramB.point a)) (hF : F.figure = E.figure) :
    columnFigure E =
      (axisPoints a (Ioc (-1) 0 ∪ Ico 1 2) ∪ F.figure.1, F.figure.2) := by
  refine Prod.ext ?_ (by rw [hF]; rfl)
  simp only [columnFigure]
  rw [shift_cylinder_point, shift_cylinder_point, ← hF, axisPoints_union]
  ext z
  constructor
  · rintro ⟨(⟨t, ht, x, hx, y, hy, w, rfl⟩ | h) | ⟨t, ht, x, hx, y, hy, w, rfl⟩, hz⟩
    · exact Or.inl (Or.inl ⟨t, ⟨hz.2.1, by linarith [ht.2]⟩, x, hx, y, hy, w, rfl⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨t, ⟨ht.1, hz.2.2⟩, x, hx, y, hy, w, rfl⟩)
  · rintro ((⟨t, ht, x, hx, y, hy, w, rfl⟩ | ⟨t, ht, x, hx, y, hy, w, rfl⟩) | h)
    · exact ⟨Or.inl (Or.inl ⟨t, ⟨ht.1.le, by linarith [ht.2]⟩, x, hx, y, hy, w, rfl⟩),
        axis_mem_columnSlab ⟨ht.1, by linarith [ht.2]⟩⟩
    · exact ⟨Or.inr ⟨t, ⟨ht.1, by linarith [ht.2]⟩, x, hx, y, hy, w, rfl⟩,
        axis_mem_columnSlab ⟨by linarith [ht.1], ht.2⟩⟩
    · obtain ⟨r, s, hs, x, hx, y, hy, w, rfl⟩ := id h
      exact ⟨Or.inl (Or.inr h), closedCube_subset_columnSlab
        (mem_closedCube_of_mem_figure F (F.strand_mem_support r hs)).1⟩

variable {S T : DecoratedSurface C} {B : BordismB S.surface T.surface}

/-- **An upright drawing.** The graph that shows one strand in a column has a drawing that is,
near a point of the strand, the column moved by a translation. -/
theorem exists_upright_drawing (G₀ : CobordismGraph (S := S) (S' := T) B)
    {χ : ℝ × ℝ × ℝ → B.carrier} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hcol : column ⊆ U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U) (hinj : InjOn χ U)
    (hpos : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      B.orientation χ p)
    {rest : BordismFigure C B.carrier} (hrest : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab)
    {a : C × Bool} (hfig : G₀.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ
      (columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.of a)))) :
    ∃ (G : CobordismGraph (S := S) (S' := T) B) (h : G.nhd.Nonempty)
      (r : Fin G.diagram.graph.ribbons) (s₀ : ℝ) (up : Bool) (t₀ ρ : ℝ),
      G.nhd = G₀.nhd ∧ G.figure = G₀.figure ∧ s₀ ∈ Ioo (0 : ℝ) 1 ∧ t₀ ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
        0 < ρ ∧ G.diagram.IsUprightAt r s₀ up ∧
        (G.diagram.colouring.ribbon r, G.diagram.graph.dir r == up) = a ∧
        Metric.ball (G.diagram.strand r s₀) ρ ⊆ G.nhd ∩ openCube ∧
        ∀ y ∈ Metric.ball (G.diagram.strand r s₀) ρ,
          (1 / 2, 1 / 2, t₀) + (y - G.diagram.strand r s₀) ∈ U ∧
            G.chart h y = χ ((1 / 2, 1 / 2, t₀) + (y - G.diagram.strand r s₀)) := by
  set D := G₀.diagram
  set L : ℝ → ℝ × ℝ × ℝ := fun t => (1 / 2, 1 / 2, t) with hL
  have hLU : ∀ t ∈ Ioo (-1 : ℝ) 2, L t ∈ U := fun t ht =>
    hcol (columnSlab_subset_column (axis_mem_columnSlab ht))
  have hjet : ∀ t ∈ Ioo (-1 : ℝ) 2,
      pushPoint χ (L t, (0, 0, 1 * outward a.2), (1, 0, 0), a.1) ∈ G₀.figure.1 := fun t ht => by
    rw [hfig, columnFigure_id_point]
    exact Or.inr ⟨_, ⟨t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
  obtain ⟨h, -⟩ := (G₀.mem_figure_fst_iff _).1 (hjet (1 / 2) ⟨by norm_num, by norm_num⟩)
  set φ := G₀.chart h with hφdef
  set N := G₀.nhd
  -- a height whose point is no end of a ribbon
  obtain ⟨t₀, ht₀, hends⟩ : ∃ t₀ ∈ Ioo (1 / 4 : ℝ) (3 / 4),
      ∀ b : Fin D.graph.ribbons × Bool, χ (L t₀) ≠ φ (D.strand b.1 (level b.2)) := by
    set P := range fun b : Fin D.graph.ribbons × Bool => φ (D.strand b.1 (level b.2))
    have hfin : (Ioo (1 / 4 : ℝ) (3 / 4) ∩ (fun t => χ (L t)) ⁻¹' P).Finite := by
      refine Set.Finite.of_finite_image (f := fun t => χ (L t))
        ((show P.Finite from finite_range _).subset ?_) ?_
      · exact image_subset_iff.2 inter_subset_right
      · intro t ht t' ht' e
        simpa [hL] using hinj (hLU t ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩)
          (hLU t' ⟨by linarith [ht'.1.1], by linarith [ht'.1.2]⟩) e
    obtain ⟨t, ht, hne⟩ :=
      ((Ioo_infinite (show (1 / 4 : ℝ) < 3 / 4 by norm_num)).sdiff hfin).nonempty
    exact ⟨t, ht, fun b e => hne ⟨ht, b, e.symm⟩⟩
  set p := L t₀ with hp
  have ht₀' : t₀ ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hpU : p ∈ U := hLU t₀ ht₀'
  obtain ⟨h', w₀, ⟨r, s₀, hs₀', a₀, ha₀, b₀, hb₀, c₀, rfl⟩, hqc, hw₀⟩ :=
    (G₀.mem_figure_fst_iff _).1 (hjet t₀ ht₀')
  change D.strand r s₀ ∈ openCube at hqc
  have hφp : φ (D.strand r s₀) = χ p := congrArg Sigma.fst hw₀
  have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 := by
    have h0 := hends (r, false)
    have h1 := hends (r, true)
    refine ⟨lt_of_le_of_ne hs₀'.1 fun e => h0 ?_, lt_of_le_of_ne hs₀'.2 fun e => h1 ?_⟩
    · rw [show level false = s₀ from e, hφp]
    · rw [show level true = s₀ from e.symm, hφp]
  set q := D.strand r s₀ with hq
  have hqN : q ∈ N := G₀.support_subset_nhd ⟨D.strand_mem_support r hs₀', hqc⟩
  -- the change of charts
  have hφloc : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ z := fun z hz =>
    (G₀.preservesAt_chart h z hz).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (G₀.isOpen_nhd.mem_nhds hz) fun y hy =>
        (G₀.contMDiffOn_chart h).contMDiffAt (G₀.isOpen_nhd.mem_nhds hy))
  set V := U ∩ χ ⁻¹' (φ '' N) with hV
  have hVo : IsOpen V := hχ.continuousOn.isOpen_inter_preimage hU
    (Manifold.isOpen_image_of_isLocalDiffeomorphAt G₀.isOpen_nhd hφloc)
  have hpV : p ∈ V := ⟨hpU, q, hqN, hφp⟩
  set f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := Function.invFunOn φ N ∘ χ with hf
  have hfN : ∀ x ∈ V, f x ∈ N ∧ φ (f x) = χ x := fun x hx =>
    ⟨Function.invFunOn_mem hx.2, Function.invFunOn_eq hx.2⟩
  have hfp : f p = q := G₀.injOn_chart h (hfN p hpV).1 hqN ((hfN p hpV).2.trans hφp.symm)
  have hfs : ∀ x ∈ V, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f x := fun x hx => by
    have h1 : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (Function.invFunOn φ N)
        (φ (f x)) :=
      Manifold.isLocalDiffeomorphAt_invFunOn G₀.isOpen_nhd (G₀.injOn_chart h) (hfN x hx).1
        (hφloc _ (hfN x hx).1)
    rw [(hfN x hx).2] at h1
    exact h1.contMDiffAt.comp x (hχ.contMDiffAt (hU.mem_nhds hx.1))
  have hfc : ContDiffOn ℝ ∞ f V := fun x hx => (hfs x hx).contDiffAt.contDiffWithinAt
  have hfd : ∀ x ∈ V, DifferentiableAt ℝ f x := fun x hx =>
    (hfs x hx).contDiffAt.differentiableAt (by simp)
  have hφf : ∀ x ∈ V, χ =ᶠ[𝓝 x] φ ∘ f := fun x hx =>
    eventually_of_mem (hVo.mem_nhds hx) fun y hy => (hfN y hy).2.symm
  have hdet : 0 < LinearMap.det (fderiv ℝ f p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) :=
    det_fderiv_pos_of_preservesAt ((G₀.preservesAt_chart h _ (hfN p hpV).1).of_comp_left
      ((hpos p hpU).congr_of_eventuallyEq (hφf p hpV))
      (G₀.mdifferentiableAt_chart h (hfN p hpV).1) (hfd p hpV).mdifferentiableAt)
  -- the ball of the straightening
  obtain ⟨ρ₁, hρ₁, hρ₁z, hρ₁s⟩ : ∃ ρ₁ > (0 : ℝ), (2 * ρ₁ ≤ q.2.2 ∧ 2 * ρ₁ ≤ 1 - q.2.2) ∧
      Metric.ball q ρ₁ ⊆ N ∩ openCube ∩ (⋃ c, D.plaque c '' unitSquare)ᶜ := by
    have hK : IsCompact (⋃ c, D.plaque c '' unitSquare) := isCompact_iUnion fun c =>
      (isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous
    have hnot : q ∉ ⋃ c, D.plaque c '' unitSquare := fun hm => by
      obtain ⟨c, x, hx, e⟩ := mem_iUnion.1 hm
      obtain ⟨b, top, -, hb, -⟩ := D.strand_plaque r c s₀ x hs₀' hx e.symm
      cases b <;> simp [level] at hb <;> linarith [hs₀.1, hs₀.2]
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1
      ((G₀.isOpen_nhd.inter (((isOpen_Ioo.prod isOpen_Ioo).preimage
        (continuous_fst.prodMk continuous_snd.fst)).inter
          (isOpen_Ioo.preimage continuous_snd.snd))).inter hK.isClosed.isOpen_compl)
      q ⟨⟨hqN, hqc⟩, hnot⟩
    refine ⟨min ρ (min (q.2.2 / 2) ((1 - q.2.2) / 2)),
      lt_min hρ (lt_min (by linarith [hqc.2.1]) (by linarith [hqc.2.2])), ⟨?_, ?_⟩,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hsub⟩
    · linarith [(min_le_right ρ (min (q.2.2 / 2) ((1 - q.2.2) / 2))).trans (min_le_left _ _)]
    · linarith [(min_le_right ρ (min (q.2.2 / 2) ((1 - q.2.2) / 2))).trans (min_le_right _ _)]
  obtain ⟨Θ, hΘ, hgerm⟩ := exists_straighten_germ hVo hpV hfc hdet Metric.isOpen_ball
    (show f p ∈ Metric.ball q ρ₁ by rw [hfp]; exact Metric.mem_ball_self hρ₁)
  rw [hfp] at hgerm
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨-, -, -, Cpt, hCpt, hCO, hCid⟩ := id hΘ
  set K := Θ 1 with hK
  set K' := Θ' 1 with hK'
  have hKd : Differentiable ℝ K := (hΘ.contDiff 1).differentiable (by simp)
  have hKid : ∀ y ∉ Metric.ball q ρ₁, K =ᶠ[𝓝 y] fun x => x := fun y hy =>
    eventually_of_mem (hCpt.isClosed.isOpen_compl.mem_nhds fun hm => hy (hCO hm))
      fun x hx => hCid 1 x hx
  have hface : ∀ top, ∀ x : ℝ × ℝ × ℝ, |x.2.2 - level top| < ρ₁ → x ∉ Metric.ball q ρ₁ := by
    intro top x hx hm
    have h2 : |x.2.2 - q.2.2| < ρ₁ := by
      refine lt_of_le_of_lt ?_ (Metric.mem_ball.1 hm)
      rw [Prod.dist_eq, Prod.dist_eq, ← Real.dist_eq]
      exact (le_max_right _ _).trans (le_max_right _ _)
    rw [abs_lt] at h2 hx
    cases top <;> simp [level] at hx <;> linarith [hρ₁z.1, hρ₁z.2, h2.1, h2.2, hx.1, hx.2]
  have hKdi : ∀ y, Function.Injective (fderiv ℝ K y) := fun y =>
    (hΘ.bijective_fderiv 1 y).injective
  have hplaque : ∀ c, ∀ x ∈ unitSquare, K =ᶠ[𝓝 (D.plaque c x)] fun z => z := fun c x hx =>
    hKid _ fun hm => (hρ₁s hm).2 (mem_iUnion.2 ⟨c, x, hx, rfl⟩)
  have hcube : ∀ y ∈ openCube, K y ∈ openCube := fun y hy => by
    by_cases hm : y ∈ Metric.ball q ρ₁
    · exact (hρ₁s (hΘ.mapsTo 1 hm)).1.2
    · rw [(hKid y hm).self_of_nhds]; exact hy
  have hNmap : ∀ y, K y ∈ N ↔ y ∈ N := fun y => by
    by_cases hm : y ∈ Metric.ball q ρ₁
    · exact ⟨fun _ => (hρ₁s hm).1.1, fun _ => (hρ₁s (hΘ.mapsTo 1 hm)).1.1⟩
    · rw [(hKid y hm).self_of_nhds]
  have hcube' : ∀ y, K y ∈ openCube → y ∈ openCube := fun y hy => by
    by_cases hm : y ∈ Metric.ball q ρ₁
    · exact (hρ₁s hm).1.2
    · rwa [(hKid y hm).self_of_nhds] at hy
  have hK'N : MapsTo K' N N := fun y hy => (hNmap _).1 (by rw [hK, hK', (hinv 1 y).2]; exact hy)
  set D' := D.mapSpace (hΘ.contDiff 1) (hΘ.bijective 1).1.injOn (fun y _ => hcube y)
    (fun top b hb => hKid _ (hface top _ (by simpa using hρ₁)))
    (fun r' s hs => by
      have hli := (D.framing_independent r' s hs).map' (fderiv ℝ K (D.strand r' s)).toLinearMap
        (LinearMap.ker_eq_bot.2 (hKdi _))
      rw [show ⇑(fderiv ℝ K (D.strand r' s)).toLinearMap ∘
            ![deriv (D.strand r') s, D.framing r' s] =
          ![fderiv ℝ K (D.strand r' s) (deriv (D.strand r') s),
            fderiv ℝ K (D.strand r' s) (D.framing r' s)] from
        funext fun i => by fin_cases i <;> rfl] at hli
      exact hli)
    (fun c x hx => by
      rw [(hplaque c x hx).fderiv_eq, fderiv_fun_id]
      simp [det3])
    (fun c x hx => by
      rw [(hplaque c x hx).fderiv_eq, fderiv_fun_id]
      simpa using D.plaque_upward c x hx) with hD'
  have hD'fig : D'.figure = D.figure.map K := Diagram.figure_mapSpace ..
  have hsupp : D'.support ∩ openCube ⊆ N := by
    rintro y ⟨hy | hy, hyc⟩
    · obtain ⟨r', s, hs, rfl⟩ := mem_iUnion.1 hy
      exact (hNmap _).2 (G₀.support_subset_nhd ⟨D.strand_mem_support r' hs, hcube' _ hyc⟩)
    · obtain ⟨c, x, hx, rfl⟩ := mem_iUnion.1 hy
      exact (hNmap _).2 (G₀.support_subset_nhd ⟨D.plaque_mem_support c hx, hcube' _ hyc⟩)
  have hK'c : ContDiff ℝ ∞ K' := hΘ'.contDiff 1
  have hend : ∀ {top : Bool} (y : ℝ × ℝ × ℝ), |y.2.2 - level top| < ρ₁ → ∀ k : N.Nonempty,
      (G₀.chart k ∘ K') y = G₀.chart k y := fun y hy k => by
    have e : K y = y := (hKid y (hface _ y hy)).self_of_nhds
    show G₀.chart k (K' y) = G₀.chart k y
    conv_lhs => rw [← e]
    rw [hK, hK', (hinv 1 y).1]
  let G : CobordismGraph (S := S) (S' := T) B :=
    { bottom := G₀.bottom
      top := G₀.top
      diagram := D'
      nhd := N
      chart := fun k => G₀.chart k ∘ K'
      isOpen_nhd := G₀.isOpen_nhd
      support_subset_nhd := hsupp
      contMDiffOn_chart := fun k =>
        (G₀.contMDiffOn_chart k).comp hK'c.contMDiff.contMDiffOn hK'N
      injOn_chart := fun k =>
        (G₀.injOn_chart k).comp (hΘ'.bijective 1).1.injOn hK'N
      preservesAt_chart := fun k y hy => by
        have hdp : 0 < det3 (fderiv ℝ K' y (1, 0, 0)) (fderiv ℝ K' y (0, 1, 0))
            (fderiv ℝ K' y (0, 0, 1)) := by
          have h' := det_spaceBasis fun i => fderiv ℝ K' y ((Module.Basis.ofEquivFun spaceCoord) i)
          rw [spaceBasis_apply.1, spaceBasis_apply.2.1, spaceBasis_apply.2.2] at h'
          rw [← h']
          have e := (Module.Basis.ofEquivFun spaceCoord).det_comp
            (fderiv ℝ K' y : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) (Module.Basis.ofEquivFun spaceCoord)
          rw [Module.Basis.det_self, mul_one] at e
          exact lt_of_lt_of_eq (hΘ'.det_fderiv_pos 1 y) e.symm
        exact (G₀.preservesAt_chart k _ (hK'N hy)).comp (preservesAt_space_of_det3_pos hdp)
          (G₀.mdifferentiableAt_chart k (hK'N hy))
          (hK'c.differentiable (by simp) y).mdifferentiableAt
      bottom_end := fun b hb => by
        obtain ⟨m, hm, k, hk⟩ := G₀.bottom_end b hb
        exact ⟨m, hm, k, hk.congr_height hρ₁ fun y hy => hend y hy k⟩
      marks_bottom := fun m hm => by
        obtain ⟨b, hb, k, hk⟩ := G₀.marks_bottom m hm
        exact ⟨b, hb, k, hk.congr_height hρ₁ fun y hy => hend y hy k⟩
      top_end := fun b hb => by
        obtain ⟨m, hm, k, hk⟩ := G₀.top_end b hb
        exact ⟨m, hm, k, hk.congr_height hρ₁ fun y hy => hend y hy k⟩
      marks_top := fun m hm => by
        obtain ⟨b, hb, k, hk⟩ := G₀.marks_top m hm
        exact ⟨b, hb, k, hk.congr_height hρ₁ fun y hy => hend y hy k⟩ }
  have hKK : ∀ k : N.Nonempty, (G₀.chart k ∘ K') ∘ K = G₀.chart k := fun k => funext fun y =>
    congrArg (G₀.chart k) (by rw [hK, hK', (hinv 1 y).1])
  have hGfig : G.figure = G₀.figure := by
    refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun z => ?_)
    · rw [G.mem_figure_fst_iff, G₀.mem_figure_fst_iff]
      refine exists_congr fun k => ?_
      show (∃ w ∈ D'.figure.1, _) ↔ _
      rw [hD'fig]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, hc, rfl⟩
        obtain ⟨r', s, hs, x, -, y, -, c, rfl⟩ := id hw
        refine ⟨_, hw, hcube' _ hc, ?_⟩
        refine (congrArg (pushPoint · _) (hKK k).symm).trans (pushPoint_comp _ ?_ (hKd _))
        exact G.mdifferentiableAt_chart k
          ((hNmap _).2 (G₀.support_subset_nhd ⟨D.strand_mem_support r' hs, hcube' _ hc⟩))
      · rintro ⟨w, hw, hc, rfl⟩
        obtain ⟨r', s, hs, x, -, y, -, c, rfl⟩ := id hw
        refine ⟨_, ⟨_, hw, rfl⟩, hcube _ hc, ?_⟩
        refine ((congrArg (pushPoint · _) (hKK k).symm).trans (pushPoint_comp _ ?_ (hKd _))).symm
        exact G.mdifferentiableAt_chart k
          ((hNmap _).2 (G₀.support_subset_nhd ⟨D.strand_mem_support r' hs, hc⟩))
    · rw [G.mem_figure_snd_iff, G₀.mem_figure_snd_iff]
      refine exists_congr fun k => ?_
      show (∃ w ∈ D'.figure.2, _) ↔ _
      rw [hD'fig]
      simp only [Figure.map, exists_mem_image]
      refine exists_congr fun w => and_congr_right fun _ => ?_
      rw [show G.chart k ∘ K ∘ w.1 = G₀.chart k ∘ w.1 by
        rw [← Function.comp_assoc]; exact congrArg (· ∘ w.1) (hKK k)]
  -- the germ
  have hslab' : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2 ⊆ interior columnSlab :=
    interior_maximal
      (fun x hx => ⟨⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2.1⟩, hx.2.2⟩)
      (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
  obtain ⟨Vg, hVgsub, hVgo, hpVg⟩ := mem_nhds_iff.1
    (inter_mem (hVo.mem_nhds hpV) (inter_mem hgerm
      (show interior columnSlab ∈ 𝓝 p from isOpen_interior.mem_nhds
        (hslab' ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ht₀'⟩))))
  have hKp : K q = q := by
    have := (hVgsub hpVg).2.1
    simpa [hfp, hK] using this
  obtain ⟨σ, hσ, hσsub⟩ := Metric.isOpen_iff.1 hVgo p hpVg
  refine ⟨G, h, r, s₀, D.graph.dir r == a.2, t₀, min ρ₁ σ, rfl, hGfig, hs₀,
    Ioo_subset_Icc_self ht₀, lt_min hρ₁ hσ, ?_, ?_, ?_, ?_⟩
  rotate_left
  · refine Prod.ext ?_ ?_
    · exact (congrArg (fun z => z.2.2.2) hw₀ : D.colouring.ribbon r = a.1)
    · show (D.graph.dir r == (D.graph.dir r == a.2)) = a.2
      cases D.graph.dir r <;> cases a.2 <;> rfl
  · show Metric.ball (K q) _ ⊆ _
    rw [hKp]
    exact fun y hy => (hρ₁s (Metric.ball_subset_ball (min_le_left _ _) hy)).1
  · intro y hy
    change y ∈ Metric.ball (K q) _ at hy
    show (_ + (y - K q)) ∈ U ∧ φ (K' y) = χ (_ + (y - K q))
    rw [hKp] at hy ⊢
    have hx : p + (y - q) ∈ Vg := hσsub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm]
      exact Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_right _ _) hy))
    obtain ⟨hxV, hxg, -⟩ := hVgsub hx
    refine ⟨hxV.1, ?_⟩
    have e : K (f (p + (y - q))) = y := by
      rw [hK]; exact hxg.trans (by abel)
    conv_lhs => rw [← e, hK, hK', (hinv 1 _).1]
    exact (hfN _ hxV).2
  -- vertical
  have hχloc : ∀ z ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ z := fun z hz =>
    (hpos z hz).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hU.mem_nhds hz) fun y hy => hχ.contMDiffAt (hU.mem_nhds hy))
  have hVgU : Vg ⊆ U := fun x hx => (hVgsub hx).1.1
  have himg : χ '' Vg ∈ 𝓝 (φ q) := by
    rw [hφp]
    exact (Manifold.isOpen_image_of_isLocalDiffeomorphAt hVgo
      fun z hz => hχloc z (hVgU hz)).mem_nhds ⟨p, hpVg, rfl⟩
  have hsc : ContinuousAt (D.strand r) s₀ := (D.strand_contDiff r).continuous.continuousAt
  have hev : ∀ᶠ s in 𝓝 s₀, s ∈ Ioo (0 : ℝ) 1 ∧ D.strand r s ∈ openCube ∧
      φ (D.strand r s) ∈ χ '' Vg := by
    refine Filter.Eventually.and (isOpen_Ioo.mem_nhds hs₀) (Filter.Eventually.and ?_ ?_)
    · exact eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) fun s hs =>
        D.strand_mem_openCube r s (Ioo_subset_Icc_self hs) fun e _ he => by
          cases e <;> simp [level] at he <;> linarith [hs.1, hs.2]
    · exact (((G₀.mdifferentiableAt_chart h hqN).continuousAt.comp hsc).preimage_mem_nhds himg)
  have hvert : ∀ᶠ s in 𝓝 s₀, ∃ t, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ c : ℝ,
      (K (D.strand r s), outward (D.graph.dir r) • fderiv ℝ K (D.strand r s) (deriv (D.strand r) s),
        fderiv ℝ K (D.strand r s) (D.framing r s)) =
      (q + (L t - p), ((0, 0, x * outward a.2) : ℝ × ℝ × ℝ), ((y, 0, c) : ℝ × ℝ × ℝ)) := by
    filter_upwards [hev] with s hs
    obtain ⟨hs01, hsc', xv, hxv, hxe⟩ := hs
    set w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C := (D.strand r s,
      (1 * outward (D.graph.dir r)) • deriv (D.strand r) s,
      (1 : ℝ) • D.framing r s + (0 : ℝ) • deriv (D.strand r) s, D.colouring.ribbon r) with hw
    have hz : pushPoint φ w ∈ G₀.figure.1 := (G₀.mem_figure_fst_iff _).2
      ⟨h, w, ⟨r, s, Ioo_subset_Icc_self hs01, 1, one_pos, 1, one_pos, 0, rfl⟩, hsc', rfl⟩
    rw [hfig, columnFigure_id_point] at hz
    rcases hz with hz | ⟨_, ⟨t, ht, x, hx, y, hy, c, rfl⟩, he⟩
    · exact absurd ⟨xv, interior_subset (hVgsub hxv).2.2, hxe⟩ (hrest _ hz)
    have hxt : xv = L t := hinj (hVgU hxv) (hLU t ht)
      (hxe.trans (congrArg Sigma.fst he).symm)
    obtain ⟨hxV, hxg, -⟩ := hVgsub hxv
    have hfx : f xv = D.strand r s := G₀.injOn_chart h (hfN _ hxV).1
      (G₀.support_subset_nhd ⟨D.strand_mem_support r (Ioo_subset_Icc_self hs01), hsc'⟩)
      ((hfN _ hxV).2.trans hxe)
    subst hxt
    have he' := (pushPoint_congr _ (hφf _ hxV)).symm.trans he
    rw [pushPoint_comp _ (G₀.mdifferentiableAt_chart h (hfN _ hxV).1) (hfd _ hxV)] at he'
    have hw' := eq_of_pushPoint_eq he' hfx
      (G₀.bijective_mfderiv_chart h (hfN _ hxV).1).injective
    simp only [hw, Prod.mk.injEq, one_mul, one_smul, zero_smul, add_zero] at hw'
    obtain ⟨-, hv, hn, -⟩ := hw'
    have hgev : K ∘ f =ᶠ[𝓝 (L t)] fun z => q + (z - p) := by
      filter_upwards [hVgo.mem_nhds hxv] with z hz
      exact (hVgsub hz).2.1
    have hd : (fderiv ℝ K (D.strand r s)).comp (fderiv ℝ f (L t)) =
        ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
      rw [← hfx, ← fderiv_comp _ (hKd _) (hfd _ hxV), hgev.fderiv_eq, fderiv_const_add,
        fderiv_sub_const, fderiv_fun_id]
    refine ⟨t, x, hx, y, hy, c, ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show K (D.strand r s) = _
      rw [← hfx]; exact hgev.self_of_nhds
    · show outward (D.graph.dir r) • fderiv ℝ K (D.strand r s) (deriv (D.strand r) s) = _
      rw [← map_smul, ← hv]
      exact congrFun (congrArg DFunLike.coe hd) _
    · show fderiv ℝ K (D.strand r s) (D.framing r s) = _
      rw [← hn]
      exact congrFun (congrArg DFunLike.coe hd) _
  filter_upwards [hvert] with s hs
  obtain ⟨t, x, hx, y, hy, c, e⟩ := hs
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have hderiv : deriv (D'.strand r) s = fderiv ℝ K (D.strand r s) (deriv (D.strand r) s) :=
    deriv_comp_space (hKd _) (((D.strand_contDiff r).differentiable (by simp)) s)
  have hvz : deriv (D'.strand r) s = (0, 0, outward (D.graph.dir r) * (x * outward a.2)) := by
    have := congrArg (outward (D.graph.dir r) • ·) e2
    simp only [smul_smul, RibbonGraphB.outward_mul_self, one_smul] at this
    rw [hderiv, this]
    simp
  refine ⟨?_, ?_, ?_, y, hy, c / (outward (D.graph.dir r) * (x * outward a.2)), ?_⟩
  · show (K (D.strand r s)).1 = (K q).1
    rw [e1, hKp]; simp [hp, hL]
  · show (K (D.strand r s)).2.1 = (K q).2.1
    rw [e1, hKp]; simp [hp, hL]
  · show 0 < outward _ * (deriv (D'.strand r) s).2.2
    rw [hvz]
    cases D.graph.dir r <;> cases a.2 <;> simp [outward, hx]
  · show fderiv ℝ K (D.strand r s) (D.framing r s) = _ • _ + _ • deriv (D'.strand r) s
    rw [e3, hvz]
    have hne : outward (D.graph.dir r) * (x * outward a.2) ≠ 0 :=
      mul_ne_zero (outward_ne_zero _) (mul_ne_zero hx.ne' (outward_ne_zero _))
    simp [div_mul_cancel₀ _ hne]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The axis under a map of space that carries it to itself increasingly. -/
theorem image_axisPoints {Sq : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {l : ℝ → ℝ} (a : C × Bool) (T : Set ℝ)
    (hline : ∀ t, Sq (1 / 2, 1 / 2, t) = (1 / 2, 1 / 2, l t))
    (hd : ∀ t, ∃ k > (0 : ℝ), ∃ d > (0 : ℝ), ∀ y w : ℝ,
      fderiv ℝ Sq (1 / 2, 1 / 2, t) (y, 0, w) = (k * y, 0, d * w)) :
    (fun z => (Sq z.1, fderiv ℝ Sq z.1 z.2.1, fderiv ℝ Sq z.1 z.2.2.1, z.2.2.2)) ''
      axisPoints a T = axisPoints a (l '' T) := by
  ext z
  constructor
  · rintro ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    obtain ⟨k, hk, d, hd', hkd⟩ := hd t
    refine ⟨l t, mem_image_of_mem l ht, d * x, mul_pos hd' hx, k * y, mul_pos hk hy, d * w, ?_⟩
    simp only [hline, hkd, mul_zero, mul_assoc]
  · rintro ⟨_, ⟨t, ht, rfl⟩, x, hx, y, hy, w, rfl⟩
    obtain ⟨k, hk, d, hd', hkd⟩ := hd t
    refine ⟨_, ⟨t, ht, x / d, div_pos hx hd', y / k, div_pos hy hk, w / d, rfl⟩, ?_⟩
    simp only [hline, hkd, mul_zero]
    field_simp

/-- **An expression in place of the strand**, drawn in the same part of space. -/
theorem exists_graph_of_id (G₀ : CobordismGraph (S := S) (S' := T) B)
    {χ : ℝ × ℝ × ℝ → B.carrier} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hcol : column ⊆ U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U) (hinj : InjOn χ U)
    (hpos : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      B.orientation χ p)
    {rest : BordismFigure C B.carrier} (hrest : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab)
    (hrest' : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    {a : C × Bool} (hfig : G₀.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ
      (columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.of a))))
    (E : RibbonDiagramB C (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a)) :
    ∃ G : CobordismGraph (S := S) (S' := T) B, G.nhd = G₀.nhd ∧
      G.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure E) := by
  obtain ⟨G₁, h, r, s₀, up, t₀, ρ, hnhd, hG₁, hs₀, ht₀, hρ, hv, ha, hball, hchart⟩ :=
    exists_upright_drawing G₀ hU hcol hχ hinj hpos hrest hfig
  obtain ⟨F, hF⟩ := RibbonDiagramB.isDrawn E
  change Diagram (RibbonDiagramB.point a) (RibbonDiagramB.point a) at F
  rw [hfig, columnFigure_id_point] at hG₁
  -- a margin round the figure of the expression
  obtain ⟨δ, hδ, hδ', hmargin⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ y ∈ F.support,
      y.1 ∈ Icc δ (1 - δ) ∧ y.2.1 ∈ Icc δ (1 - δ) := by
    set g : ℝ × ℝ × ℝ → ℝ := fun y => min (min y.1 (1 - y.1)) (min y.2.1 (1 - y.2.1))
    have hg : Continuous g := by fun_prop
    obtain ⟨δ, hδ, hδg⟩ := (Diagram.isCompact_support F).exists_forall_le' hg.continuousOn
      (a := (0 : ℝ)) fun y hy => by
        obtain ⟨-, h1, h2⟩ := mem_closedCube_of_mem_figure F hy
        exact lt_min (lt_min h1.1 (by linarith [h1.2])) (lt_min h2.1 (by linarith [h2.2]))
    refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), min_le_right _ _, fun y hy => ?_⟩
    have := (min_le_left δ (1 / 2)).trans (hδg y hy)
    simp only [g, le_min_iff] at this
    exact ⟨⟨this.1.1, by linarith [this.1.2]⟩, ⟨this.2.1, by linarith [this.2.2]⟩⟩
  obtain ⟨ε₀, hε₀, hins⟩ := G₁.diagram.exists_insert hs₀ hv
  set ε := min (ε₀ / 2) (min (1 / 2) ρ) with hεdef
  have hε : 0 < ε := lt_min (half_pos hε₀) (lt_min (by norm_num) hρ)
  have hεlt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hε2 : ε ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hε, (min_le_right _ _).trans (min_le_left _ _)⟩
  have hερ : ε ≤ ρ := (min_le_right _ _).trans (min_le_right _ _)
  rw [ha] at hins
  obtain ⟨D₂, hD₂1, hD₂2⟩ := hins ε ⟨hε, hεlt⟩ F
  set q := G₁.diagram.strand r s₀ with hq
  set bm := boxMap (boxCorner q ε) ε with hbm
  obtain ⟨Sq, l, Cpt, hSqc, hSqb, hSqdet, hCc, hCsub, hSqid, hSqhom, hlm, hls, hl1, hl2, hl0, hl01,
    hline, hSqd⟩ := exists_lineSqueeze hδ hδ' hε2 ht₀
  set hom : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun y => (1 / 2, 1 / 2, t₀) + ε • (y - (1 / 2, 1 / 2, 1 / 2)) with hhom
  have hbd : Differentiable ℝ bm := contDiff_boxMap.differentiable (by simp)
  have hbmball : ∀ y ∈ closedCube, bm y ∈ Metric.ball q ρ := fun y hy =>
    (dist_boxMap_le hε.le hy).trans_lt (by linarith)
  have hrel : ∀ y, bm y ∈ Metric.ball q ρ → hom y ∈ U ∧ G₁.chart h (bm y) = χ (hom y) := by
    intro y hy
    obtain ⟨h1, h2⟩ := hchart _ hy
    rw [show bm y - G₁.diagram.strand r s₀ = ε • (y - (1 / 2, 1 / 2, 1 / 2)) by
      rw [hbm, boxMap_boxCorner, hq, add_sub_cancel_left]] at h1 h2
    exact ⟨h1, h2⟩
  have hnear : ∀ y ∈ F.support, Sq =ᶠ[𝓝 y] hom ∧ G₁.chart h ∘ bm =ᶠ[𝓝 y] χ ∘ Sq := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := hmargin y hy
    have hc := (mem_closedCube_of_mem_figure F hy).1
    have hS := hSqhom y hy1 hy2 hc.2
    refine ⟨hS, ?_⟩
    filter_upwards [hS, hbd.continuous.continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (hbmball y hc))] with x hx hx'
    show G₁.chart h (bm x) = χ (Sq x)
    rw [(hrel x hx').2, hx]
  have hFs : ∀ z ∈ F.figure.1, z.1 ∈ F.support := by
    rintro z ⟨r', s, hs, x, -, y, -, c, rfl⟩
    exact F.strand_mem_support r' hs
  have hFc : ∀ w ∈ F.figure.2, ∀ x, w.1 x ∈ F.support := by
    rintro w ⟨c, rfl⟩ x
    exact F.plaque_mem_support c x.2
  -- the new graph
  have hsupp : D₂.support ∩ openCube ⊆ G₁.nhd := by
    rintro y ⟨hy | hy, hyc⟩
    · obtain ⟨r', s, hs, rfl⟩ := mem_iUnion.1 hy
      have hz : (D₂.strand r' s, (1 * outward (D₂.graph.dir r')) • deriv (D₂.strand r') s,
          (1 : ℝ) • D₂.framing r' s + (0 : ℝ) • deriv (D₂.strand r') s, D₂.colouring.ribbon r') ∈
          D₂.figure.1 := ⟨r', s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
      rw [hD₂1] at hz
      rcases hz with ⟨⟨r₁, s₁, hs₁, x, -, y, -, c, e⟩, -⟩ | ⟨w, hw, e⟩
      · have e' : D₂.strand r' s = G₁.diagram.strand r₁ s₁ := congrArg Prod.fst e
        rw [e'] at hyc ⊢
        exact G₁.support_subset_nhd ⟨G₁.diagram.strand_mem_support r₁ hs₁, hyc⟩
      · have e' : bm w.1 = D₂.strand r' s := congrArg Prod.fst e
        rw [← e']
        exact (hball (hbmball _ (mem_closedCube_of_mem_figure F (hFs w hw)).1)).1
    · obtain ⟨c, x, hx, rfl⟩ := mem_iUnion.1 hy
      have hz : (unitSquare.domRestrict (D₂.plaque c), Arrow.mk (D₂.colouring.coupon c)) ∈
          D₂.figure.2 := ⟨c, rfl⟩
      rw [hD₂2] at hz
      rcases hz with ⟨c', e⟩ | ⟨w, hw, e⟩
      · have e' : G₁.diagram.plaque c' x = D₂.plaque c x :=
          congrFun (congrArg Prod.fst e) ⟨x, hx⟩
        exact G₁.support_subset_nhd ⟨e' ▸ G₁.diagram.plaque_mem_support c' hx, hyc⟩
      · have e' : bm (w.1 ⟨x, hx⟩) = D₂.plaque c x := congrFun (congrArg Prod.fst e) ⟨x, hx⟩
        exact e' ▸ (hball (hbmball _ (mem_closedCube_of_mem_figure F (hFc w hw _)).1)).1
  let G' : CobordismGraph (S := S) (S' := T) B :=
    { G₁ with diagram := D₂, support_subset_nhd := hsupp }
  have hhomcube : ∀ y ∈ closedCube, hom y ∈ columnSlab := by
    intro y hy
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hy
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [hhom, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul] <;>
      nlinarith [hε2.1, hε2.2, ht₀.1, ht₀.2, h1, h2, h3, h4, h5, h6]
  set D₁ := G₁.diagram
  have hboxiff : ∀ y ∈ G₁.nhd, y ∈ bm '' openCube ↔ G₁.chart h y ∈ χ '' (hom '' openCube) := by
    intro y hy
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hom x, mem_image_of_mem _ hx,
        ((hrel x (hbmball x (Replace.openCube_subset_closedCube hx))).2).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
      have hb := hbmball x (Replace.openCube_subset_closedCube hx)
      exact ⟨x, hx, G₁.injOn_chart h (hball hb).1 hy ((hrel x hb).2.trans e)⟩
  have hslab : columnSlab ⊆ U := columnSlab_subset_column.trans hcol
  have hχd : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ z := fun z hz =>
    (hχ.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
  have hcut : l '' (Ioc (-1 : ℝ) 0 ∪ Ico 1 2) =
      Ioc (-1 : ℝ) (t₀ - ε / 2) ∪ Ico (t₀ + ε / 2) 2 := by
    rw [image_union, ← hl0, ← hl01]
    conv_rhs => rw [← hl1, ← hl2]
    have e : l = hlm.orderIsoOfSurjective l hls := rfl
    rw [e, OrderIso.image_Ioc, OrderIso.image_Ico]
  have hhomaxis : ∀ t, ((1 / 2 : ℝ), (1 / 2 : ℝ), t) ∈ hom '' openCube ↔
      t ∈ Ioo (t₀ - ε / 2) (t₀ + ε / 2) := by
    intro t
    constructor
    · rintro ⟨y, hy, e⟩
      have := congrArg (fun v => v.2.2) e
      simp [hhom] at this
      constructor <;> nlinarith [hy.2.1, hy.2.2]
    · rintro ⟨h1, h2⟩
      refine ⟨(1 / 2, 1 / 2, 1 / 2 + (t - t₀) / ε), ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩, ?_⟩
      · have : -(1 / 2) < (t - t₀) / ε := by rw [lt_div_iff₀ hε]; linarith
        simp only; linarith
      · have : (t - t₀) / ε < 1 / 2 := by rw [div_lt_iff₀ hε]; linarith
        simp only; linarith
      · simp [hhom, mul_div_cancel₀ _ hε.ne']
  have hcolE : columnFigure E = (axisPoints a (Ioc (-1) 0 ∪ Ico 1 2) ∪ F.figure.1, F.figure.2) :=
    columnFigure_point E F hF
  have hSd : Differentiable ℝ Sq := hSqc.differentiable (by simp)
  have hSF : ∀ y ∈ F.support, Sq y ∈ U := fun y hy => by
    rw [(hnear y hy).1.self_of_nhds]
    exact hslab (hhomcube y (mem_closedCube_of_mem_figure F hy).1)
  have hS1 : ((columnFigure E).map Sq).1 = axisPoints a (Ioc (-1 : ℝ) (t₀ - ε / 2) ∪
      Ico (t₀ + ε / 2) 2) ∪ (F.figure.map Sq).1 := by
    rw [hcolE, ← hcut, ← image_axisPoints a _ hline hSqd]
    exact image_union _ _ _
  have hFpush : ∀ w ∈ F.figure.1,
      pushPoint (G₁.chart h) (bm w.1, fderiv ℝ bm w.1 w.2.1, fderiv ℝ bm w.1 w.2.2.1, w.2.2.2) =
      pushPoint χ (Sq w.1, fderiv ℝ Sq w.1 w.2.1, fderiv ℝ Sq w.1 w.2.2.1, w.2.2.2) := by
    intro w hw
    rw [← pushPoint_comp w (G₁.mdifferentiableAt_chart h
        (hball (hbmball _ (mem_closedCube_of_mem_figure F (hFs w hw)).1)).1) (hbd _),
      ← pushPoint_comp w (hχd _ (hSF _ (hFs w hw))) (hSd _)]
    exact pushPoint_congr w (hnear _ (hFs w hw)).2
  have hG' : G'.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ ((columnFigure E).map Sq) := by
    refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun z => ?_)
    · show _ ↔ z ∈ rest.1 ∪ pushPoint χ '' _
      rw [G'.mem_figure_fst_iff, hS1]
      have hkeep : ∀ z, (z ∈ G₁.figure.1 ∧ z.1 ∉ χ '' (hom '' openCube)) ↔
          z ∈ rest.1 ∪ pushPoint χ '' axisPoints a (Ioc (-1 : ℝ) (t₀ - ε / 2) ∪
            Ico (t₀ + ε / 2) 2) := by
        intro z
        rw [hG₁]
        show (z ∈ rest.1 ∪ pushPoint χ '' axisPoints a (Ioo (-1) 2) ∧ _) ↔ _
        constructor
        · rintro ⟨hz | ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩, hn⟩
          · exact Or.inl hz
          · refine Or.inr ⟨_, ⟨t, ?_, x, hx, y, hy, w, rfl⟩, rfl⟩
            by_cases h1 : t ≤ t₀ - ε / 2
            · exact Or.inl ⟨ht.1, h1⟩
            · refine Or.inr ⟨not_lt.1 fun h2 => hn ?_, ht.2⟩
              exact mem_image_of_mem χ ((hhomaxis t).2 ⟨not_le.1 h1, h2⟩)
        · rintro (hz | ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩)
          · refine ⟨Or.inl hz, fun ⟨_, ⟨y, hy, rfl⟩, e⟩ => hrest z hz ?_⟩
            exact ⟨hom y, hhomcube y (Replace.openCube_subset_closedCube hy), e⟩
          · have ht' : t ∈ Ioo (-1 : ℝ) 2 := by
              rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                constructor <;> linarith [hε2.2, ht₀.1, ht₀.2]
            refine ⟨Or.inr ⟨_, ⟨t, ht', x, hx, y, hy, w, rfl⟩, rfl⟩, fun ⟨v, hv, e⟩ => ?_⟩
            obtain ⟨u, hu, rfl⟩ := id hv
            have := hinj (hslab (hhomcube u (Replace.openCube_subset_closedCube hu)))
              (hslab (axis_mem_columnSlab ht')) e
            rw [this, hhomaxis] at hv
            rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [hv.1, hv.2]
      constructor
      · rintro ⟨k, w, hw, hwc, rfl⟩
        change w ∈ D₂.figure.1 at hw
        rw [hD₂1] at hw
        rcases hw with ⟨hw, hn⟩ | ⟨w', hw', rfl⟩
        · have hwN : w.1 ∈ G₁.nhd := by
            obtain ⟨r', s, hs, x, -, y, -, c, rfl⟩ := id hw
            exact G₁.support_subset_nhd ⟨D₁.strand_mem_support r' hs, hwc⟩
          have h2 := (hkeep _).1 ⟨(G₁.mem_figure_fst_iff _).2 ⟨h, w, hw, hwc, rfl⟩,
            fun e => hn ((hboxiff _ hwN).2 e)⟩
          rw [image_union]
          rcases h2 with h2 | h2
          · exact Or.inl h2
          · exact Or.inr (Or.inl h2)
        · rw [image_union]
          exact Or.inr (Or.inr ⟨_, ⟨w', hw', rfl⟩, (hFpush w' hw').symm⟩)
      · rw [image_union, ← union_assoc]
        rintro (hz | ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
        · obtain ⟨hz1, hz2⟩ := (hkeep z).2 hz
          obtain ⟨k, w, hw, hwc, rfl⟩ := (G₁.mem_figure_fst_iff z).1 hz1
          have hwN : w.1 ∈ G₁.nhd := by
            obtain ⟨r', s, hs, x, -, y, -, c, rfl⟩ := id hw
            exact G₁.support_subset_nhd ⟨D₁.strand_mem_support r' hs, hwc⟩
          exact ⟨k, w, hD₂1 ▸ Or.inl ⟨hw, fun e => hz2 ((hboxiff _ hwN).1 e)⟩, hwc, rfl⟩
        · exact ⟨h, _, hD₂1 ▸ Or.inr ⟨w, hw, rfl⟩,
            (hball (hbmball _ (mem_closedCube_of_mem_figure F (hFs w hw)).1)).2, hFpush w hw⟩
    · show _ ↔ z ∈ rest.2 ∪ _
      rw [G'.mem_figure_snd_iff]
      have hold : z ∈ rest.2 ↔ z ∈ G₁.figure.2 := by
        rw [hG₁]
        exact ⟨Or.inl, fun h => h.resolve_right fun ⟨_, hw, _⟩ => hw.elim⟩
      have hcomp : ∀ w ∈ F.figure.2, G₁.chart h ∘ bm ∘ w.1 = χ ∘ Sq ∘ w.1 := fun w hw =>
        funext fun x => (hnear _ (hFc w hw x)).2.self_of_nhds
      constructor
      · rintro ⟨k, w, hw, hc, hs⟩
        change w ∈ D₂.figure.2 at hw
        rw [hD₂2] at hw
        rcases hw with hw | ⟨w', hw', rfl⟩
        · exact Or.inl (hold.2 ((G₁.mem_figure_snd_iff z).2 ⟨k, w, hw, hc, hs⟩))
        · refine Or.inr ⟨_, ⟨w', ?_, rfl⟩, hc, ?_⟩
          · rw [hcolE]; exact hw'
          · show IsSameCoupon (χ ∘ Sq ∘ w'.1) z.1
            rw [← hcomp w' hw']; exact hs
      · rintro (hz | ⟨_, ⟨w, hw, rfl⟩, hc, hs⟩)
        · obtain ⟨k, w, hw, hc, hs⟩ := (G₁.mem_figure_snd_iff z).1 (hold.1 hz)
          exact ⟨k, w, hD₂2 ▸ Or.inl hw, hc, hs⟩
        · rw [hcolE] at hw
          refine ⟨h, (bm ∘ w.1, w.2), hD₂2 ▸ Or.inr ⟨w, hw, rfl⟩, hc, ?_⟩
          show IsSameCoupon (G₁.chart h ∘ bm ∘ w.1) z.1
          rw [hcomp w hw]; exact hs
  -- back along the squeeze
  have hCslab : Cpt ⊆ columnSlab := fun x hx =>
    ⟨⟨Ioo_subset_Icc_self (hCsub hx).1, Ioo_subset_Icc_self (hCsub hx).2.1⟩, (hCsub hx).2.2⟩
  obtain ⟨H, hH, hHχ, hHid⟩ :=
    exists_implant_bordismEquiv B hU hχ hinj hpos hSqc hSqb hSqdet hCc (hCslab.trans hslab) hSqid
  refine ⟨G'.map H.symm hH.symm, hnhd, ?_⟩
  have hcolU : ∀ z ∈ (columnFigure E).1, z.1 ∈ U ∧ Sq z.1 ∈ U := fun z hz => by
    refine ⟨hslab hz.2, ?_⟩
    by_contra hne
    have e : Sq z.1 = z.1 := hSqb.1 (hSqid _ fun hm => hne (hslab (hCslab hm)))
    exact hne (e.symm ▸ hslab hz.2)
  have hclosed : IsClosed (χ '' Cpt) :=
    (hCc.image_of_continuousOn (hχ.continuousOn.mono (hCslab.trans hslab))).isClosed
  have hsymm : ∀ x ∉ χ '' Cpt, H.symm x = x := fun x hx => by
    conv_lhs => rw [← hHid x hx, H.symm_apply_apply]
  rw [CobordismGraph.figure_map, hG', map_sup_image (j := ⇑H.symm)]
  rotate_left
  · rintro _ ⟨z, hz, rfl⟩
    exact hχd _ (hcolU z hz).2
  · exact fun z _ => H.symm.mdifferentiable (by simp) _
  congr 1
  · refine Prod.ext ?_ ?_
    · show _ '' rest.1 = rest.1
      refine (image_congr fun z hz => ?_).trans (image_id' _)
      refine BordismFigure.map_point_eq_self z ?_
      filter_upwards [hclosed.isOpen_compl.mem_nhds fun hm =>
        hrest z hz (image_mono hCslab hm)] with x hx
      exact hsymm x hx
    · show _ '' rest.2 = rest.2
      refine (image_congr fun w hw => ?_).trans (image_id' _)
      exact Prod.ext (funext fun x => hsymm _ fun hm =>
        hrest' w hw x (image_mono (hCslab.trans columnSlab_subset_column) hm)) rfl
  · rw [figureImage_map (fun z hz => (H.symm.mdifferentiable (by simp) _).comp _
      (hχd _ (hcolU z hz).2)) hSd]
    refine figureImage_congr (fun z hz => ?_) fun w hw x => ?_
    · filter_upwards [hU.mem_nhds (hcolU z hz).1] with y hy
      show H.symm (χ (Sq y)) = χ y
      rw [← hHχ y hy, H.symm_apply_apply]
    · show H.symm (χ (Sq (w.1 x))) = χ (w.1 x)
      have hw' : w ∈ F.figure.2 := by rw [hcolE] at hw; exact hw
      rw [← hHχ _ (hslab (closedCube_subset_columnSlab
        (mem_closedCube_of_mem_figure F (hFc w hw' x)).1)), H.symm_apply_apply]

/-- **Members of a cube family from one of them.** A cobordism that shows one strand in the column
of a chart is a member of a family in this chart with every expression with the ends of the
strand; the new members are admissible with it. -/
theorem exists_isCubeFamilyIn_of_id {W₀ : DecoratedCobordism S T} {a : C × Bool}
    {χ : ℝ × ℝ × ℝ → B.carrier} {U : Set (ℝ × ℝ × ℝ)} {rest : BordismFigure C B.carrier} {n : ℤ}
    (h : IsCubeFamilyIn (fun _ : Unit => W₀)
      (fun _ => RibbonDiagramB.id (FreeMonoidalCategory.of a)) B χ U rest n)
    {ι : Type w}
    (E : ι → RibbonDiagramB C (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a)) :
    ∃ W : ι → DecoratedCobordism S T,
      IsCubeFamilyIn (fun o : Option ι => o.elim W₀ W)
        (fun o => o.elim (RibbonDiagramB.id (FreeMonoidalCategory.of a)) E) B χ U rest n ∧
      ∀ i, W₀.IsAdmissible → (W i).IsAdmissible := by
  obtain ⟨ψ, hψ, hn, hm⟩ := h.member ()
  set χ₀ : ℝ × ℝ × ℝ → W₀.toBordismB.carrier := ψ.symm ∘ χ with hχ₀
  set rest₀ : BordismFigure C W₀.toBordismB.carrier := rest.map ψ.symm with hrest₀
  have hχd : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ z := fun z hz =>
    (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
  have hcs : ∀ {X : RibbonDiagramB C (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a)},
      ∀ z ∈ (columnFigure X).1, z.1 ∈ U := fun z hz =>
    h.column_subset (columnSlab_subset_column hz.2)
  have hid : ∀ (F : BordismFigure C B.carrier), (F.map ψ.symm).map ψ = F := fun F => by
    rw [BordismFigure.map_map_of_mem _ _ _ (fun z _ => ψ.symm.mdifferentiable (by simp) _)
      (fun z _ => ψ.mdifferentiable (by simp) _),
      show ψ ∘ ψ.symm = id from funext ψ.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · exact (image_congr fun z _ => BordismFigure.map_point_eq_self z EventuallyEq.rfl).trans
        (image_id' _)
    · exact (image_congr fun w _ => rfl).trans (image_id' _)
  have hfig : W₀.graph.figure = rest₀ ⊔ Figure.image (𝓡∂ (2 + 1)) χ₀
      (columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.of a))) := by
    rw [hrest₀, hχ₀, ← map_sup_image (fun z hz => hχd _ (hcs z hz))
      (fun z _ => ψ.symm.mdifferentiable (by simp) _), ← hm,
      BordismFigure.map_map_of_mem _ _ _ (fun z _ => ψ.mdifferentiable (by simp) _)
      (fun z _ => ψ.symm.mdifferentiable (by simp) _),
      show ψ.symm ∘ ψ = id from funext ψ.symm_apply_apply]
    refine Prod.ext ?_ ?_
    · exact ((image_congr fun z _ => BordismFigure.map_point_eq_self z EventuallyEq.rfl).trans
        (image_id' _)).symm
    · exact ((image_congr fun w _ => rfl).trans (image_id' _)).symm
  have hr1 : ∀ z ∈ rest₀.1, z.1 ∉ χ₀ '' columnSlab := by
    rintro _ ⟨z, hz, rfl⟩ ⟨x, hx, e⟩
    exact h.rest_ribbons z hz ⟨x, hx, ψ.symm.injective e⟩
  have hr2 : ∀ w ∈ rest₀.2, ∀ q, w.1 q ∉ χ₀ '' column := by
    rintro _ ⟨w, hw, rfl⟩ q ⟨x, hx, e⟩
    exact h.rest_coupons w hw q ⟨x, hx, ψ.symm.injective e⟩
  choose G _ hG using fun i => exists_graph_of_id W₀.graph h.isOpen h.column_subset
    (ψ.symm.contMDiff.comp_contMDiffOn h.contMDiffOn) (ψ.symm.injective.comp_injOn h.injOn)
    (fun p hp => (hψ.symm.1 _).comp (h.preservesAt p hp) (ψ.symm.mdifferentiable (by simp) _)
      (hχd p hp)) hr1 hr2 hfig (E i)
  refine ⟨fun i => ⟨W₀.toBordismB, G i, W₀.weight⟩,
    ⟨h.isOpen, h.column_subset, h.contMDiffOn, h.injOn, h.preservesAt, h.rest_ribbons,
      h.rest_coupons, ?_⟩, fun i hA => ?_⟩
  · rintro (_ | i)
    · exact h.member ()
    · refine ⟨ψ, hψ, hn, ?_⟩
      show (G i).figure.map ψ = _
      rw [hG i, map_sup_image (fun z hz => (ψ.symm.mdifferentiable (by simp) _).comp _
        (hχd _ (hcs z hz))) (fun z _ => ψ.mdifferentiable (by simp) _), hrest₀, hid,
        ← Function.comp_assoc, show ψ ∘ ψ.symm = id from funext ψ.apply_symm_apply,
        Function.id_comp]
      rfl
  · rw [DecoratedCobordism.isAdmissible_iff] at hA ⊢
    intro x hx
    obtain ⟨z, hz, hc, hP⟩ := hA x hx
    rw [hfig, columnFigure_id_point] at hz
    show ∃ z' ∈ (G i).figure.1, _
    rw [hG i]
    rcases hz with hz | ⟨_, ⟨t, ht, a₁, -, b₁, -, w, rfl⟩, rfl⟩
    · exact ⟨z, Or.inl hz, hc, hP⟩
    obtain ⟨F, hF⟩ := RibbonDiagramB.isDrawn (E i)
    refine ⟨pushPoint χ₀ ((1 / 2, 1 / 2, -1 / 2), (0, 0, 1 * outward a.2), (1, 0, 0), a.1),
      Or.inr ⟨_, ?_, rfl⟩, ?_, hP⟩
    · rw [columnFigure_point (E i) F hF]
      exact Or.inl ⟨-1 / 2, Or.inl ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
    · have hpre : IsPreconnected ((fun u => χ₀ (1 / 2, 1 / 2, u)) '' Ioo (-1 : ℝ) 2) := by
        refine isPreconnected_Ioo.image _ ?_
        refine (ψ.symm.contMDiff.continuous.comp_continuousOn h.contMDiffOn.continuousOn).comp
          (by fun_prop) fun u hu => ?_
        exact h.column_subset (columnSlab_subset_column (axis_mem_columnSlab hu))
      rw [connectedComponent_eq hc]
      exact hpre.subset_connectedComponent (mem_image_of_mem _ ht)
        ⟨-1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩

end DGGPR.Spanning

end
