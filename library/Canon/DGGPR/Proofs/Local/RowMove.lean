/-
A drawing in which the segment between two strands of a column is drawn.
-/
import Canon.DGGPR.Proofs.Local.BallStraighten
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.DGGPR.Proofs.Local.ColumnPair
import Canon.DGGPR.Proofs.Spanning.Finger.Move
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.SmallImages
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.RibbonGraph.GermStraighten
import Canon.Lemmas.RibbonGraph.SupportComplement
import Canon.Lemmas.RibbonGraph.Surface.SquareTube

/-!
# Two strands of a column brought together in the drawing

A graph shows in the column of a chart two vertical strands.  A move of its drawing brings the
middle of the first strand next to the middle of the second one, so that the drawing and the chart
differ near both by translations.  A generic small shift then carries the segment between the two
strands to an arc of the drawing space that avoids the drawing.

## Main results

* `DGGPR.Spanning.exists_rowMove`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Metric

noncomputable section

universe v u

namespace DGGPR.Spanning

/-- A map of space that keeps the orientation at a point has a positive frame there. -/
theorem det3_pos_of_preservesAt {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {x : ℝ × ℝ × ℝ}
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) f x) :
    0 < det3 (fderiv ℝ f x (1, 0, 0)) (fderiv ℝ f x (0, 1, 0)) (fderiv ℝ f x (0, 0, 1)) := by
  have h' := det_spaceBasis fun i => fderiv ℝ f x ((Module.Basis.ofEquivFun spaceCoord) i)
  rw [spaceBasis_apply.1, spaceBasis_apply.2.1, spaceBasis_apply.2.2] at h'
  rw [← h']
  have e := (Module.Basis.ofEquivFun spaceCoord).det_comp
    (fderiv ℝ f x : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) (Module.Basis.ofEquivFun spaceCoord)
  rw [Module.Basis.det_self, mul_one] at e
  exact lt_of_lt_of_eq (det_fderiv_pos_of_preservesAt h) e.symm

/-- A small ball carried onto a ball with another centre inside an open connected set. -/
theorem exists_transport {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W) (hWc : _root_.IsPreconnected W)
    {Φ Φ' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {c c' : ℝ × ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hΦ : ContDiff ℝ ∞ Φ) (hinj : InjOn Φ (ball c r))
    (hdet : ∀ x ∈ ball c r, 0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0))
      (fderiv ℝ Φ x (0, 0, 1))) (hmaps : MapsTo Φ (ball c r) W)
    (hΦ' : ContDiff ℝ ∞ Φ') (hinj' : InjOn Φ' (ball c' r))
    (hdet' : ∀ x ∈ ball c' r, 0 < det3 (fderiv ℝ Φ' x (1, 0, 0)) (fderiv ℝ Φ' x (0, 1, 0))
      (fderiv ℝ Φ' x (0, 0, 1))) (hmaps' : MapsTo Φ' (ball c' r) W) :
    ∃ (g : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
      (K : Set (ℝ × ℝ × ℝ)),
      IsCompact K ∧ K ⊆ W ∧ (∀ x ∉ K, g x = x) ∧
      (∀ o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ), o.Preserves o g) ∧
      ∀ p : ℝ × ℝ × ℝ, ‖p - c‖ < r / 4 → g (Φ p) = Φ' (c' + (p - c)) := by
  obtain ⟨hl, hi, ho, hm⟩ := isLocalDiffeomorph_ball hr hΦ hinj hdet
  obtain ⟨hl', hi', ho', hm'⟩ := isLocalDiffeomorph_ball hr hΦ' hinj' hdet'
  obtain ⟨g, hgo, ⟨K, hK, hKW, hfix⟩, heq⟩ :=
    Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) hW hWc
      (fun x _ => BoundarylessManifold.isInteriorPoint)
      hl hi ho (fun v => hmaps (hm v)) hl' hi' ho' (fun v => hmaps' (hm' v))
  refine ⟨g, K, hK, hKW, hfix, hgo, fun p hp => ?_⟩
  obtain ⟨v, hv, hvp⟩ := exists_univBall_eq hr hp
  have h := heq v hv
  simp only [hvp, add_sub_cancel] at h
  exact h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {B : BordismB S.surface S'.surface}
  {χ : ℝ × ℝ × ℝ → B.carrier} {U : Set (ℝ × ℝ × ℝ)}

/-- The change between two charts near a point, as a map of space. -/
theorem exists_germ (T : CobordismGraph (S := S) (S' := S') B) (h : T.nhd.Nonempty)
    (hU : IsOpen U) (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U) (hinj : InjOn χ U)
    (hpos : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      B.orientation χ p)
    {p q : ℝ × ℝ × ℝ} (hp : p ∈ U) (hq : q ∈ T.nhd ∩ openCube) (hqp : T.chart h q = χ p) :
    ∃ (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (R : ℝ), 0 < R ∧ ContDiff ℝ ∞ Φ ∧ Φ p = q ∧
      InjOn Φ (ball p R) ∧ ∀ x ∈ ball p R, x ∈ U ∧ Φ x ∈ T.nhd ∩ openCube ∧
        T.chart h (Φ x) = χ x ∧
        0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0)) (fderiv ℝ Φ x (0, 0, 1)) := by
  set φ := T.chart h
  set N := T.nhd ∩ openCube
  have hN : IsOpen N := T.isOpen_nhd.inter isOpen_openCube
  have hφloc : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ z := fun z hz =>
    (isLocalDiffeomorphAt_chart T.isOpen_nhd (T.contMDiffOn_chart h) (T.preservesAt_chart h)
      hz.1).1
  have hφi : InjOn φ N := (T.injOn_chart h).mono inter_subset_left
  set Ω := U ∩ χ ⁻¹' (φ '' N)
  have hΩ : IsOpen Ω := hχ.continuousOn.isOpen_inter_preimage hU
    (Manifold.isOpen_image_of_isLocalDiffeomorphAt hN hφloc)
  have hpΩ : p ∈ Ω := ⟨hp, q, hq, hqp⟩
  set f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := Function.invFunOn φ N ∘ χ
  have hfN : ∀ x ∈ Ω, f x ∈ N ∧ φ (f x) = χ x := fun x hx =>
    ⟨Function.invFunOn_mem hx.2, Function.invFunOn_eq hx.2⟩
  have hfs : ∀ x ∈ Ω, ContDiffAt ℝ ∞ f x := fun x hx => by
    have h1 : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (Function.invFunOn φ N)
        (φ (f x)) :=
      Manifold.isLocalDiffeomorphAt_invFunOn hN hφi (hfN x hx).1 (hφloc _ (hfN x hx).1)
    rw [(hfN x hx).2] at h1
    exact (h1.contMDiffAt.comp x (hχ.contMDiffAt (hU.mem_nhds hx.1))).contDiffAt
  obtain ⟨ψ, hψ, -, hψ1, Cp, hCp, hCΩ, hψ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_singleton (x := p)) hΩ (singleton_subset_iff.2 hpΩ)
  set Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => ψ x • f x with hΦdef
  have hΦs : ContDiff ℝ ∞ Φ := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ Ω
    · exact hψ.contDiffAt.smul (hfs x hx)
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hCp.isClosed.isOpen_compl.mem_nhds fun hm => hx (hCΩ hm)] with y hy
      simp [hΦdef, hψ0 y hy]
  rw [nhdsSet_singleton] at hψ1
  obtain ⟨R, hR, hsub⟩ := Metric.eventually_nhds_iff_ball.1
    (hψ1.and (hΩ.mem_nhds hpΩ))
  have hΦf : ∀ x ∈ ball p R, Φ x = f x := fun x hx => by simp [hΦdef, (hsub x hx).1]
  refine ⟨Φ, R, hR, hΦs, ?_, fun x hx y hy e => ?_, fun x hx => ?_⟩
  · rw [hΦf p (mem_ball_self hR)]
    exact hφi (hfN p hpΩ).1 hq ((hfN p hpΩ).2.trans hqp.symm)
  · rw [hΦf x hx, hΦf y hy] at e
    exact hinj (hsub x hx).2.1 (hsub y hy).2.1
      ((hfN x (hsub x hx).2).2.symm.trans ((congrArg φ e).trans (hfN y (hsub y hy).2).2))
  · obtain ⟨hxN, hxe⟩ := hfN x (hsub x hx).2
    rw [← hΦf x hx] at hxN hxe
    refine ⟨(hsub x hx).2.1, hxN, hxe, det3_pos_of_preservesAt
      ((T.preservesAt_chart h _ hxN.1).of_comp_left
        ((hpos x (hsub x hx).2.1).congr_of_eventuallyEq ?_)
        (T.mdifferentiableAt_chart h hxN.1) (hΦs.differentiable (by simp) x).mdifferentiableAt)⟩
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    show χ y = φ (Φ y)
    rw [hΦf y hy, (hfN y (hsub y hy).2).2]

/-- In the column of two strands the graph shows points of the two lines only. -/
theorem mem_line_of_chart_eq {rest : BordismFigure C B.carrier}
    (hU : columnSlab ⊆ U) (hinj : InjOn χ U)
    (hrest : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab)
    (hrest' : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column) {a b : C × Bool}
    (T : CobordismGraph (S := S) (S' := S') B)
    (hfig : T.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure
      (RibbonDiagramB.id ((FreeMonoidalCategory.of a).tensor (FreeMonoidalCategory.of b)))))
    (h : T.nhd.Nonempty) {p : ℝ × ℝ × ℝ} (hp : p ∈ columnSlab) :
    (∀ x ∈ T.diagram.support, x ∈ openCube → T.chart h x = χ p →
      p.2.1 = 1 / 4 ∨ p.2.1 = 3 / 4) ∧
    ∀ k, ∀ q ∈ unitSquare, T.chart h (T.diagram.plaque k q) ≠ χ p := by
  have hpl : ∀ k, ∀ q ∈ unitSquare, T.chart h (T.diagram.plaque k q) ≠ χ p := fun k q hq e => by
    have hmem : (T.chart h ∘ unitSquare.domRestrict (T.diagram.plaque k),
        Arrow.mk (T.diagram.colouring.coupon k)) ∈ T.figure.2 :=
      (T.mem_figure_snd_iff _).2 ⟨h, _, ⟨k, rfl⟩, rfl, IsSameCoupon.refl _⟩
    rw [hfig] at hmem
    rcases hmem with hr | ⟨w, hw, -⟩
    · exact hrest' _ hr ⟨q, hq⟩ ⟨p, columnSlab_subset_column hp, e.symm⟩
    · exact notMem_empty w ((congrArg Prod.snd (columnFigure_id_pair a b)).le hw)
  refine ⟨fun x hx hc e => ?_, hpl⟩
  rcases hx with hx | hx
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hx
    have hZ := (T.mem_figure_fst_iff _).2 ⟨h, (T.diagram.strand r s,
      (1 * outward (T.diagram.graph.dir r)) • deriv (T.diagram.strand r) s,
      (1 : ℝ) • T.diagram.framing r s + (0 : ℝ) • deriv (T.diagram.strand r) s,
      T.diagram.colouring.ribbon r), ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hc, rfl⟩
    rw [hfig] at hZ
    rcases hZ with hZ | ⟨w, hw, hwe⟩
    · exact absurd ⟨p, hp, e.symm⟩ (hrest _ hZ)
    · have hwU : w.1 ∈ U := hU hw.2
      rw [columnFigure_id_pair] at hw
      have := hinj hwU (hU hp) ((congrArg Sigma.fst hwe).trans e)
      rw [← this]
      rcases hw with ⟨t, -, y, -, y', -, k, rfl⟩ | ⟨t, -, y, -, y', -, k, rfl⟩
      exacts [Or.inl rfl, Or.inr rfl]
  · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hx
    exact absurd e (hpl k q hq)

/-- The middle of each of the two strands is drawn. -/
theorem exists_drawn_middle {rest : BordismFigure C B.carrier} {a b : C × Bool}
    (T : CobordismGraph (S := S) (S' := S') B)
    (hfig : T.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure
      (RibbonDiagramB.id ((FreeMonoidalCategory.of a).tensor (FreeMonoidalCategory.of b))))) :
    ∀ y : ℝ, y = 1 / 4 ∨ y = 3 / 4 →
      ∃ h, ∃ x ∈ T.nhd ∩ openCube, T.chart h x = χ (1 / 2, y, 1 / 2) := by
  intro y hy
  have hjet : ∃ z ∈ T.figure.1, z.1 = χ (1 / 2, y, 1 / 2) := by
    rw [hfig, columnFigure_id_pair]
    have ht : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    rcases hy with rfl | rfl
    exacts [⟨_, Or.inr ⟨_, Or.inl ⟨_, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩, rfl⟩,
      ⟨_, Or.inr ⟨_, Or.inr ⟨_, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩, rfl⟩]
  obtain ⟨z, hz, hzy⟩ := hjet
  obtain ⟨h, w, hw, hc, rfl⟩ := (T.mem_figure_fst_iff z).1 hz
  exact ⟨h, w.1, ⟨T.support_subset_nhd ⟨T.diagram.fst_mem_support_of_mem_figure hw, hc⟩, hc⟩, hzy⟩

/-- A small shift for which the shifted segment misses finitely many curves. -/
theorem exists_freeShift {ι : Type*} [Finite ι] {Q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (hQ : ContDiffOn ℝ ∞ Q O) {Γ : ι → ℝ → ℝ × ℝ × ℝ}
    (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i)) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {m : ℝ} (hm : 0 < m) :
    ∃ u v : ℝ, |u| < m ∧ |v| < m ∧ ∀ i s, Γ i s ∈ O → ∀ y, β y ≠ 0 →
      Q (Γ i s) ≠ (1 / 2 + β y * u, y, 1 / 2 + β y * v) := by
  have hD : ∀ i, IsOpen {s | Γ i s ∈ O ∧ β (Q (Γ i s)).2.1 ≠ 0} := fun i =>
    ((hβ.continuous.comp_continuousOn ((continuous_fst.comp continuous_snd).comp_continuousOn
      (hQ.continuousOn.comp (hΓ i).continuous.continuousOn fun _ hs => hs)))).isOpen_inter_preimage
        (hO.preimage (hΓ i).continuous) isOpen_compl_singleton
  have hd : Dense (⋃ i, (fun s => ((β (Q (Γ i s)).2.1)⁻¹ * ((Q (Γ i s)).1 - 1 / 2),
      (β (Q (Γ i s)).2.1)⁻¹ * ((Q (Γ i s)).2.2 - 1 / 2))) ''
        {s | Γ i s ∈ O ∧ β (Q (Γ i s)).2.1 ≠ 0})ᶜ := by
    refine Skein.dense_compl_iUnion_image_of_contDiffOn hD (fun i => ?_) (by simp)
    have h1 : ContDiffOn ℝ ∞ (fun s => Q (Γ i s)) {s | Γ i s ∈ O ∧ β (Q (Γ i s)).2.1 ≠ 0} :=
      hQ.comp (hΓ i).contDiffOn fun _ hs => hs.1
    have h2 := (hβ.comp_contDiffOn h1.snd.fst).inv fun s hs => hs.2
    exact ((h2.mul (h1.fst.sub contDiffOn_const)).prodMk
      (h2.mul (h1.snd.snd.sub contDiffOn_const))).of_le (by simp)
  obtain ⟨⟨u, v⟩, huv, hgen⟩ := hd.inter_open_nonempty (ball (0 : ℝ × ℝ) m) isOpen_ball
    ⟨0, mem_ball_self hm⟩
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at huv
  refine ⟨u, v, huv.1, huv.2, fun i s hs y hy e => hgen (mem_iUnion.2 ⟨i, s, ⟨hs, ?_⟩, ?_⟩)⟩
  · rwa [e]
  · show ((β (Q (Γ i s)).2.1)⁻¹ * ((Q (Γ i s)).1 - 1 / 2),
      (β (Q (Γ i s)).2.1)⁻¹ * ((Q (Γ i s)).2.2 - 1 / 2)) = (u, v)
    rw [e]
    simp [hy]

/-- The open box about the segment between two strands. -/
def segmentBox (η m : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioo (1 / 2 - η) (1 / 2 + η) ×ˢ Ioo (1 / 4 - 2 * m) (3 / 4 + 2 * m) ×ˢ
    Ioo (1 / 2 - η) (1 / 2 + η)

/-- The closed middle part of the box about the segment between two strands. -/
def segmentMiddle (η m : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc (1 / 2 - η) (1 / 2 + η) ×ˢ Icc (1 / 4 + m) (3 / 4 - m) ×ˢ Icc (1 / 2 - η) (1 / 2 + η)

/-- A map of space that moves each level of the second coordinate by a translation. -/
theorem det3_shear {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : Differentiable ℝ Φ) {h β : ℝ → ℝ}
    (hh : Differentiable ℝ h) (hβ : Differentiable ℝ β) (u v : ℝ) (x : ℝ × ℝ × ℝ) :
    det3 (fderiv ℝ (fun p => Φ (p.1 + β (h p.2.1) * u, h p.2.1, p.2.2 + β (h p.2.1) * v)) x
        (1, 0, 0))
      (fderiv ℝ (fun p => Φ (p.1 + β (h p.2.1) * u, h p.2.1, p.2.2 + β (h p.2.1) * v)) x
        (0, 1, 0))
      (fderiv ℝ (fun p => Φ (p.1 + β (h p.2.1) * u, h p.2.1, p.2.2 + β (h p.2.1) * v)) x
        (0, 0, 1)) =
      deriv h x.2.1 * det3
        (fderiv ℝ Φ (x.1 + β (h x.2.1) * u, h x.2.1, x.2.2 + β (h x.2.1) * v) (1, 0, 0))
        (fderiv ℝ Φ (x.1 + β (h x.2.1) * u, h x.2.1, x.2.2 + β (h x.2.1) * v) (0, 1, 0))
        (fderiv ℝ Φ (x.1 + β (h x.2.1) * u, h x.2.1, x.2.2 + β (h x.2.1) * v) (0, 0, 1)) := by
  have hy : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    ((hasFDerivAt_fst).comp x hasFDerivAt_snd)
  have hz : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    ((hasFDerivAt_snd).comp x hasFDerivAt_snd)
  have h1 := (hh x.2.1).hasDerivAt.comp_hasFDerivAt x hy
  have h2 := (hβ (h x.2.1)).hasDerivAt.comp_hasFDerivAt x h1
  have hΛ : HasFDerivAt
      (fun p : ℝ × ℝ × ℝ => (p.1 + β (h p.2.1) * u, h p.2.1, p.2.2 + β (h p.2.1) * v)) _ x :=
    ((hasFDerivAt_fst).add (h2.mul_const u)).prodMk (h1.prodMk (hz.add (h2.mul_const v)))
  have h3 : HasFDerivAt
      (fun p => Φ (p.1 + β (h p.2.1) * u, h p.2.1, p.2.2 + β (h p.2.1) * v)) _ x :=
    (hΦ _).hasFDerivAt.comp x hΛ
  rw [h3.fderiv]
  set L := fderiv ℝ Φ (x.1 + β (h x.2.1) * u, h x.2.1, x.2.2 + β (h x.2.1) * v)
  set k := deriv β (h x.2.1) * deriv h x.2.1
  have e : ((k * u, deriv h x.2.1, k * v) : ℝ × ℝ × ℝ) = (k * u) • ((1, 0, 0) : ℝ × ℝ × ℝ) +
      deriv h x.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) + (k * v) • ((0, 0, 1) : ℝ × ℝ × ℝ) := by simp
  have e' : L (k * u, deriv h x.2.1, k * v) = (k * u) • L (1, 0, 0) +
      deriv h x.2.1 • L (0, 1, 0) + (k * v) • L (0, 0, 1) := by
    rw [e, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  simp only [mul_zero, add_zero, mul_one, zero_add]
  rw [show ((u * k, deriv h x.2.1, v * k) : ℝ × ℝ × ℝ) = (k * u, deriv h x.2.1, k * v) by
    simp [mul_comm], e']
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The drawing moved: one germ shows the middles of both strands. -/
theorem exists_linkedMiddles (T₀ : CobordismGraph (S := S) (S' := S') B)
    (hU : IsOpen U) (hcol : column ⊆ U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U) (hinj : InjOn χ U)
    (hpos : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      B.orientation χ p)
    {rest : BordismFigure C B.carrier} (hrest : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab)
    (hrest' : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column) {a b : C × Bool}
    (hfig : T₀.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure
      (RibbonDiagramB.id ((FreeMonoidalCategory.of a).tensor (FreeMonoidalCategory.of b))))) :
    ∃ (T : CobordismGraph (S := S) (S' := S') B) (hne : T.nhd.Nonempty)
      (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (ρ m : ℝ), T.figure = T₀.figure ∧ ContDiff ℝ ∞ Φ ∧
      (0 < ρ ∧ ρ ≤ 1 / 8) ∧ (0 < m ∧ 32 * m ≤ ρ) ∧ InjOn Φ (ball (1 / 2, 3 / 4, 1 / 2) ρ) ∧
      (∀ p ∈ ball ((1 / 2 : ℝ), (3 / 4 : ℝ), (1 / 2 : ℝ)) ρ, Φ p ∈ openCube ∧
        0 < det3 (fderiv ℝ Φ p (1, 0, 0)) (fderiv ℝ Φ p (0, 1, 0)) (fderiv ℝ Φ p (0, 0, 1)) ∧
        ∀ k, ∀ q ∈ unitSquare, T.diagram.plaque k q ≠ Φ p) ∧
      (∀ x ∈ ball ((1 / 2 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)) (4 * m), x ∈ columnSlab ∧
        Φ (x + (0, 1 / 2 - ρ / 2, 0)) ∈ T.nhd ∧
        T.chart hne (Φ (x + (0, 1 / 2 - ρ / 2, 0))) = χ x) ∧
      ∀ x ∈ ball ((1 / 2 : ℝ), (3 / 4 : ℝ), (1 / 2 : ℝ)) (4 * m), x ∈ columnSlab ∧
        Φ x ∈ T.nhd ∧ T.chart hne (Φ x) = χ x := by
  have hslab : columnSlab ⊆ U := columnSlab_subset_column.trans hcol
  set D := T₀.diagram
  set c₁ : ℝ × ℝ × ℝ := (1 / 2, 1 / 4, 1 / 2) with hc₁
  set c₂ : ℝ × ℝ × ℝ := (1 / 2, 3 / 4, 1 / 2) with hc₂
  have hnear : ∀ p : ℝ × ℝ × ℝ, |p.1 - 1 / 2| ≤ 1 / 8 → 1 / 8 ≤ p.2.1 → p.2.1 ≤ 7 / 8 →
      |p.2.2 - 1 / 2| ≤ 1 / 8 → p ∈ columnSlab := fun p h1 h2 h3 h4 => by
    rw [abs_le] at h1 h4
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨h, q₁, hq₁, e₁⟩ := exists_drawn_middle T₀ hfig (1 / 4) (Or.inl rfl)
  obtain ⟨h₂, q₂, hq₂, e₂⟩ := exists_drawn_middle T₀ hfig (3 / 4) (Or.inr rfl)
  have hcU : c₁ ∈ U ∧ c₂ ∈ U := ⟨hslab (hnear _ (by simp [hc₁]) (by simp [hc₁]; norm_num)
    (by simp [hc₁]; norm_num) (by simp [hc₁])), hslab (hnear _ (by simp [hc₂])
    (by simp [hc₂]; norm_num) (by simp [hc₂]; norm_num) (by simp [hc₂]))⟩
  obtain ⟨Φ₁, R₁, hR₁, hΦ₁, -, hΦ₁i, hG₁⟩ :=
    exists_germ T₀ h hU hχ hinj hpos hcU.1 hq₁ e₁
  obtain ⟨Φ₂, R₂, hR₂, hΦ₂, hΦ₂c, hΦ₂i, hG₂⟩ :=
    exists_germ T₀ h hU hχ hinj hpos hcU.2 hq₂ e₂
  have hkey : ∀ p ∈ columnSlab, (∀ x ∈ D.support, x ∈ openCube → T₀.chart h x = χ p →
      p.2.1 = 1 / 4 ∨ p.2.1 = 3 / 4) ∧
      ∀ k, ∀ q ∈ unitSquare, T₀.chart h (D.plaque k q) ≠ χ p := fun p hp =>
    mem_line_of_chart_eq hslab hinj hrest hrest' T₀ hfig h hp
  -- the radii
  set r₂ := min R₂ (1 / 8) with hr₂def
  have hr₂ : 0 < r₂ := lt_min hR₂ (by norm_num)
  have hr₂8 : r₂ ≤ 1 / 8 := min_le_right _ _
  set e := r₂ / 2 with he
  set r := min (min R₁ (1 / 8)) (r₂ / 4) with hrdef
  have hr : 0 < r := lt_min (lt_min hR₁ (by norm_num)) (by linarith)
  have hre : r ≤ r₂ / 4 := min_le_right _ _
  have hb₁ : ball c₁ r ⊆ ball c₁ R₁ :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hb₂ : ball c₂ r₂ ⊆ ball c₂ R₂ := ball_subset_ball (min_le_left _ _)
  have hball : ∀ (c p : ℝ × ℝ × ℝ) (t : ℝ), p ∈ ball c t ↔
      |p.1 - c.1| < t ∧ |p.2.1 - c.2.1| < t ∧ |p.2.2 - c.2.2| < t := fun c p t => by
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    rfl
  have hs₁ : ∀ p ∈ ball c₁ r, p ∈ columnSlab := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := (hball _ _ _).1 hp
    simp only [hc₁, abs_lt] at h1 h2 h3
    exact hnear p (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) (by linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩)
  have hs₂ : ∀ p ∈ ball c₂ r₂, p ∈ columnSlab := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := (hball _ _ _).1 hp
    simp only [hc₂, abs_lt] at h1 h2 h3
    exact hnear p (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) (by linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩)
  -- where the drawing is moved
  set K₀ := (⋃ k, D.plaque k '' unitSquare) with hK₀
  have hK₀c : IsClosed K₀ := isClosed_iUnion_of_finite fun k =>
    ((isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff k).continuous).isClosed
  set W := (openCube \ K₀) \ {q₂} with hWdef
  have hWo : IsOpen W := (isOpen_openCube.sdiff hK₀c).sdiff isClosed_singleton
  have hWc : _root_.IsPreconnected W := by
    refine isPreconnected_diff_of_local (isOpen_openCube.sdiff hK₀c)
      D.isPreconnected_openCube_diff_plaques isClosed_singleton (dense_compl_singleton q₂) ?_
    rintro x ⟨hx, -⟩
    obtain ⟨t, ht, hsub⟩ := Metric.isOpen_iff.1 (isOpen_openCube.sdiff hK₀c) x hx
    refine ⟨ball x t, isOpen_ball, mem_ball_self ht, hsub, ?_⟩
    have := isPreconnected_convex_diff_curves (γ := fun (_ : Unit) (_ : ℝ) => q₂)
      (fun _ => contDiff_const) (fun _ => univ) isOpen_ball (convex_ball x t)
    simpa [iUnion_const, image_univ, range_const] using this
  have hW₁ : MapsTo Φ₁ (ball c₁ r) W := fun p hp => by
    obtain ⟨hpU, hN, hch, -⟩ := hG₁ p (hb₁ hp)
    refine ⟨⟨hN.2, fun hm => ?_⟩, fun hm => ?_⟩
    · obtain ⟨k, q, hq, eq⟩ := mem_iUnion.1 hm
      exact (hkey p (hs₁ p hp)).2 k q hq (eq ▸ hch)
    · have := hinj hpU hcU.2 (hch.symm.trans ((congrArg (T₀.chart h) hm).trans e₂))
      obtain ⟨-, h2, -⟩ := (hball _ _ _).1 hp
      rw [this, abs_lt] at h2
      simp only [hc₁, hc₂] at h2
      linarith [h2.2]
  set c' : ℝ × ℝ × ℝ := (1 / 2, 3 / 4 - e, 1 / 2) with hc'
  have hb' : ball c' r ⊆ ball c₂ r₂ := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := (hball _ _ _).1 hp
    simp only [hc', abs_lt] at h1 h2 h3
    rw [hball]
    simp only [hc₂, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hW₂ : MapsTo Φ₂ (ball c' r) W := fun p hp => by
    obtain ⟨hpU, hN, hch, -⟩ := hG₂ p (hb₂ (hb' hp))
    refine ⟨⟨hN.2, fun hm => ?_⟩, fun hm => ?_⟩
    · obtain ⟨k, q, hq, eq⟩ := mem_iUnion.1 hm
      exact (hkey p (hs₂ p (hb' hp))).2 k q hq (eq ▸ hch)
    · have := hinj hpU hcU.2 (hch.symm.trans ((congrArg (T₀.chart h) hm).trans e₂))
      obtain ⟨-, h2, -⟩ := (hball _ _ _).1 hp
      rw [this, abs_lt] at h2
      simp only [hc', hc₂] at h2
      linarith [h2.2]
  obtain ⟨g, K, hK, hKW, hfix, hgo, hgeq⟩ := exists_transport hWo hWc hr hΦ₁
    (hΦ₁i.mono hb₁) (fun x hx => (hG₁ x (hb₁ hx)).2.2.2) hW₁ hΦ₂
    (hΦ₂i.mono (hb'.trans hb₂)) (fun x hx => (hG₂ x (hb₂ (hb' hx))).2.2.2) hW₂
  have hmove : T₀.IsDrawingMove g K :=
    ⟨hK, fun x hx => (hKW hx).1.1, fun k q hq hm => (hKW hm).1.2 (mem_iUnion.2 ⟨k, q, hq, rfl⟩),
      hfix, hgo⟩
  -- near the second strand nothing moves
  obtain ⟨R, hR, hstill⟩ : ∃ R > (0 : ℝ), ∀ p ∈ ball c₂ R, Φ₂ p ∉ K := by
    refine Metric.isOpen_iff.1 (hK.isClosed.isOpen_compl.preimage hΦ₂.continuous) c₂ fun hm => ?_
    exact (hKW hm).2 (by rw [mem_singleton_iff, hΦ₂c])
  set m := min (r / 32) (min (R / 8) (r₂ / 32)) with hmdef
  have hm0 : 0 < m := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hmr : 32 * m ≤ r := by linarith [min_le_left (r / 32) (min (R / 8) (r₂ / 32))]
  have hmR : 8 * m ≤ R := by
    linarith [(min_le_right (r / 32) (min (R / 8) (r₂ / 32))).trans (min_le_left _ _)]
  have hmr₂ : 32 * m ≤ r₂ := by linarith
  set T := T₀.move hmove with hT
  have hne : T.nhd.Nonempty := ⟨g h.some, by
    show g.symm (g h.some) ∈ T₀.nhd
    rw [g.symm_apply_apply]
    exact h.some_mem⟩
  refine ⟨T, hne, Φ₂, r₂, m, CobordismGraph.figure_move hmove, hΦ₂, ⟨hr₂, hr₂8⟩, ⟨hm0, hmr₂⟩,
    hΦ₂i.mono hb₂, fun p hp => ⟨(hG₂ p (hb₂ hp)).2.1.2, (hG₂ p (hb₂ hp)).2.2.2,
      fun k q hq eq => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · change g (D.plaque k q) = Φ₂ p at eq
    rw [hfix _ (hmove.plaque_notMem k q hq)] at eq
    exact (hkey p (hs₂ p hp)).2 k q hq ((congrArg (T₀.chart h) eq).trans (hG₂ p (hb₂ hp)).2.2.1)
  · have hxr : x ∈ ball c₁ r := ball_subset_ball (by linarith) hx
    have hxb : x ∈ ball c₁ (r / 4) := ball_subset_ball (by linarith) hx
    have hg := hgeq x (mem_ball_iff_norm.1 hxb)
    rw [show c' + (x - c₁) = x + (0, 1 / 2 - r₂ / 2, 0) by
      simp only [hc', hc₁, he, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub]
      refine ⟨?_, ?_, ?_⟩ <;> ring] at hg
    obtain ⟨-, hN, hch, -⟩ := hG₁ x (hb₁ hxr)
    rw [← hg]
    refine ⟨hs₁ x hxr, ?_, ?_⟩
    · show g.symm (g (Φ₁ x)) ∈ T₀.nhd
      rw [g.symm_apply_apply]
      exact hN.1
    · show T₀.chart _ (g.symm (g (Φ₁ x))) = χ x
      rw [g.symm_apply_apply]
      exact hch
  · have hxr : x ∈ ball c₂ r₂ := ball_subset_ball (by linarith) hx
    have hs := CobordismGraph.symm_eq_off hfix _ (hstill x (ball_subset_ball (by linarith) hx))
    obtain ⟨-, hN, hch, -⟩ := hG₂ x (hb₂ hxr)
    refine ⟨hs₂ x hxr, ?_, ?_⟩
    · show g.symm (Φ₂ x) ∈ T₀.nhd
      rw [hs]
      exact hN.1
    · show T₀.chart _ (g.symm (Φ₂ x)) = χ x
      rw [hs]
      exact hch

/-- **Two strands brought together.** -/
theorem exists_rowMove (T₀ : CobordismGraph (S := S) (S' := S') B)
    (hU : IsOpen U) (hcol : column ⊆ U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U) (hinj : InjOn χ U)
    (hpos : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      B.orientation χ p)
    {rest : BordismFigure C B.carrier} (hrest : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab)
    (hrest' : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column) {a b : C × Bool}
    (hfig : T₀.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure
      (RibbonDiagramB.id ((FreeMonoidalCategory.of a).tensor (FreeMonoidalCategory.of b))))) :
    ∃ (T : CobordismGraph (S := S) (S' := S') B) (hne : T.nhd.Nonempty)
      (P : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (η s : ℝ),
      T.figure = T₀.figure ∧ 0 < η ∧ η < 1 / 4 ∧ 0 < s ∧ s < 1 / 16 ∧ ContDiff ℝ ∞ P ∧
      InjOn P (segmentBox η s) ∧
      (∀ x ∈ segmentBox η s, 0 < det3 (fderiv ℝ P x (1, 0, 0)) (fderiv ℝ P x (0, 1, 0))
        (fderiv ℝ P x (0, 0, 1))) ∧
      P '' closure (segmentBox η s) ⊆ openCube ∧
      (∀ x ∈ segmentBox η s \ segmentMiddle η s, P x ∈ T.nhd ∧ T.chart hne (P x) = χ x) ∧
      ∀ x ∈ T.diagram.support, x ∉ P '' segmentMiddle η s := by
  classical
  obtain ⟨T, hne, Φ, ρ, m, hTfig, hΦ, ⟨hρ, hρ8⟩, ⟨hm0, hmρ⟩, hΦi, hG, hZ₁, hZ₂⟩ :=
    exists_linkedMiddles T₀ hU hcol hχ hinj hpos hrest hrest' hfig
  have hslab : columnSlab ⊆ U := columnSlab_subset_column.trans hcol
  set e := ρ / 2 with he
  set c₁ : ℝ × ℝ × ℝ := (1 / 2, 1 / 4, 1 / 2) with hc₁
  set c₂ : ℝ × ℝ × ℝ := (1 / 2, 3 / 4, 1 / 2) with hc₂
  have hball : ∀ (c p : ℝ × ℝ × ℝ) (t : ℝ), p ∈ ball c t ↔
      |p.1 - c.1| < t ∧ |p.2.1 - c.2.1| < t ∧ |p.2.2 - c.2.2| < t := fun c p t => by
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    rfl
  have hkey : ∀ p ∈ columnSlab, ∀ x ∈ T.diagram.support, x ∈ openCube → T.chart hne x = χ p →
      p.2.1 = 1 / 4 ∨ p.2.1 = 3 / 4 := fun p hp =>
    (mem_line_of_chart_eq hslab hinj hrest hrest' T (hTfig.trans hfig) hne hp).1
  obtain ⟨σ, hσ, hσ', hσl, hσr⟩ := Real.exists_increasing_join
    (f := fun y => y + (1 / 2 - e)) (g := fun y => y) (p := -1) (q := 1) (p' := 0) (q' := 2)
    (a₀ := 0) (a := 1 / 4 + 3 * m) (b := 3 / 4 - 3 * m) (b₀ := 1)
    (contDiff_id.add contDiff_const).contDiffOn (fun t _ => by simp) contDiffOn_id
    (fun t _ => by simp) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by norm_num) (by linarith)
  have hmono : StrictMono σ := strictMono_of_deriv_pos hσ'
  set lo := 3 / 4 - e + 2 * m with hlo
  set hi := 3 / 4 - 2 * m with hhi
  set β : ℝ → ℝ := fun y => expNegInvGlue (y - lo) * expNegInvGlue (hi - y) with hβdef
  have hβ : ContDiff ℝ ∞ β := (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  have hβ0 : ∀ y, β y = 0 ↔ y ≤ lo ∨ hi ≤ y := fun y => by
    simp [hβdef, expNegInvGlue.zero_iff_nonpos]
  have hβb : ∀ y, 0 ≤ β y ∧ β y ≤ 1 := fun y => by
    have h1 : ∀ t, expNegInvGlue t ≤ 1 := fun t => by
      rcases le_or_gt t 0 with ht | ht
      · rw [expNegInvGlue.zero_of_nonpos ht]; exact zero_le_one
      · rw [expNegInvGlue, if_neg ht.not_ge, Real.exp_le_one_iff]
        exact neg_nonpos.2 (inv_nonneg.2 ht.le)
    exact ⟨mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _),
      mul_le_one₀ (h1 _) (expNegInvGlue.nonneg _) (h1 _)⟩
  -- the inverse of the germ at the second strand
  set O := Φ '' ball c₂ ρ
  have hsp : ∀ p ∈ ball c₂ ρ,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) Φ p := fun p hp =>
    preservesAt_space_of_det3_pos (hG p hp).2.1
  have hloc : ∀ p ∈ ball c₂ ρ,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Φ p := fun p hp =>
    (hsp p hp).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun _ => hΦ.contMDiff.contMDiffAt)
  have hO : IsOpen O := Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball hloc
  set Q := Function.invFunOn Φ (ball c₂ ρ)
  have hQ : ContDiffOn ℝ ∞ Q O := by
    rintro _ ⟨p, hp, rfl⟩
    exact (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_ball hΦi hp
      (hloc p hp)).contMDiffAt.contDiffAt.contDiffWithinAt
  obtain ⟨u, v, hu, hv, hfree⟩ := exists_freeShift hO hQ
    (fun i => T.diagram.strand_contDiff i) hβ hm0
  -- the map of space
  set P : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    Φ (p.1 + β (σ p.2.1) * u, σ p.2.1, p.2.2 + β (σ p.2.1) * v) with hP
  have hPs : ContDiff ℝ ∞ P := hΦ.comp
    ((contDiff_fst.add ((hβ.comp (hσ.comp contDiff_snd.fst)).mul contDiff_const)).prodMk
      ((hσ.comp contDiff_snd.fst).prodMk
        (contDiff_snd.snd.add ((hβ.comp (hσ.comp contDiff_snd.fst)).mul contDiff_const))))
  have hσlo : ∀ y, 0 ≤ y → y ≤ 1 / 4 + 3 * m → σ y = y + (1 / 2 - e) := fun y h1 h2 =>
    hσl y ⟨h1, h2⟩
  have hσhi : ∀ y, 3 / 4 - 3 * m ≤ y → y ≤ 1 → σ y = y := fun y h1 h2 => hσr y ⟨h1, h2⟩
  have hσI : ∀ y ∈ Icc (1 / 4 - 3 * m) (3 / 4 + 3 * m),
      σ y ∈ Icc (3 / 4 - e - 3 * m) (3 / 4 + 3 * m) := fun y hy => by
    have h1 := hmono.monotone hy.1
    have h2 := hmono.monotone hy.2
    rw [hσlo (1 / 4 - 3 * m) (by linarith) (by linarith)] at h1
    rw [hσhi (3 / 4 + 3 * m) (by linarith) (by linarith)] at h2
    exact ⟨by linarith, h2⟩
  have hsmall : ∀ y w, |w| < m → |β y * w| < m := fun y w hw => by
    rw [abs_mul, abs_of_nonneg (hβb y).1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg w) (hβb y).2) hw
  set Box := Icc (1 / 2 - m) (1 / 2 + m) ×ˢ Icc (1 / 4 - 3 * m) (3 / 4 + 3 * m) ×ˢ
    Icc (1 / 2 - m) (1 / 2 + m) with hBox
  have hin : ∀ p ∈ Box,
      (p.1 + β (σ p.2.1) * u, σ p.2.1, p.2.2 + β (σ p.2.1) * v) ∈ ball c₂ ρ := by
    rintro p ⟨hp1, hp2, hp3⟩
    have h2 := hσI _ hp2
    have hu' := abs_lt.1 (hsmall (σ p.2.1) u hu)
    have hv' := abs_lt.1 (hsmall (σ p.2.1) v hv)
    rw [hball]
    simp only [hc₂, abs_lt]
    exact ⟨⟨by linarith [hp1.1], by linarith [hp1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩,
      by linarith [hp3.1], by linarith [hp3.2]⟩
  -- the drawing does not meet the middle of the segment
  have hmid : ∀ y ∈ Icc (1 / 4 + m) (3 / 4 - m), P (1 / 2, y, 1 / 2) ∉ T.diagram.support := by
    rintro y ⟨hy1, hy2⟩ hx
    have hp := hin (1 / 2, y, 1 / 2)
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    by_cases hβy : β (σ y) = 0
    · simp only [hP, hβy, zero_mul, add_zero] at hx hp
      have hxc := (hG _ hp).1
      rcases (hβ0 _).1 hβy with hle | hle
      · have h1 := hmono.monotone hy1
        rw [hσlo (1 / 4 + m) (by linarith) (by linarith)] at h1
        set p : ℝ × ℝ × ℝ := (1 / 2, σ y - (1 / 2 - e), 1 / 2) with hpdef
        have hpb : p ∈ ball c₁ (4 * m) := by
          rw [hball]
          simp only [hc₁, hpdef, abs_lt]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith,
            by linarith⟩
        obtain ⟨hps, -, hch⟩ := hZ₁ p hpb
        rw [show p + (0, 1 / 2 - ρ / 2, 0) = (1 / 2, σ y, 1 / 2) by simp [hpdef, he]] at hch
        rcases hkey p hps _ hx hxc hch with h' | h' <;> simp only [hpdef] at h' <;> linarith
      · have h2 := hmono.monotone hy2
        rw [hσhi (3 / 4 - m) (by linarith) (by linarith)] at h2
        have hpb : ((1 / 2 : ℝ), σ y, (1 / 2 : ℝ)) ∈ ball c₂ (4 * m) := by
          rw [hball]
          simp only [hc₂, abs_lt]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        obtain ⟨hps, -, hch⟩ := hZ₂ _ hpb
        rcases hkey _ hps _ hx hxc hch with h' | h' <;> simp only at h' <;> linarith
    · rcases hx with hx | hx
      · obtain ⟨i, t, -, hxe⟩ := mem_iUnion.1 hx
        refine hfree i t (hxe ▸ mem_image_of_mem Φ hp) (σ y) hβy ?_
        rw [hxe]
        exact hΦi.leftInvOn_invFunOn hp
      · obtain ⟨k, q, hq, hxe⟩ := mem_iUnion.1 hx
        exact (hG _ hp).2.2 k q hq hxe
  have hopen : IsOpen (P ⁻¹' T.diagram.supportᶜ) :=
    (T.diagram.isCompact_support.isClosed.isOpen_compl).preimage hPs.continuous
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_Icc.image (f := fun y : ℝ => ((1 / 2 : ℝ), y, (1 / 2 : ℝ)))
    (by fun_prop)).exists_thickening_subset_open hopen (image_subset_iff.2 fun y hy => hmid y hy)
  set η := min (δ / 2) m with hηdef
  have hη : 0 < η := lt_min (by linarith) hm0
  have hηm : η ≤ m := min_le_right _ _
  have hηδ : η < δ := by linarith [min_le_left (δ / 2) m]
  have hboxB : segmentBox η m ⊆ Box := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩,
      by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
  refine ⟨T, hne, P, η, m, hTfig, hη, by linarith, hm0, by linarith, hPs, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy exy
    have h3 := hΦi (hin x (hboxB hx)) (hin y (hboxB hy)) exy
    simp only [Prod.mk.injEq] at h3
    obtain ⟨h4, h5, h6⟩ := h3
    have h7 := hmono.injective h5
    rw [h5] at h4 h6
    exact Prod.ext (add_right_cancel h4) (Prod.ext h7 (add_right_cancel h6))
  · intro x hx
    rw [hP, det3_shear (hΦ.differentiable (by simp)) (hσ.differentiable (by simp))
      (hβ.differentiable (by simp))]
    exact mul_pos (hσ' _) (hG _ (hin x (hboxB hx))).2.1
  · rintro _ ⟨x, hx, rfl⟩
    exact (hG _ (hin x (closure_minimal hboxB
      (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)) hx))).1
  · rintro x ⟨hx, hxL⟩
    obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, h3, h3'⟩ := id hx
    have hy : x.2.1 < 1 / 4 + m ∨ 3 / 4 - m < x.2.1 := by
      by_contra! hy
      exact hxL ⟨⟨h1.le, h1'.le⟩, ⟨hy.1, hy.2⟩, h3.le, h3'.le⟩
    rcases hy with hy | hy
    · have hσy := hσlo x.2.1 (by linarith) (by linarith)
      have hβy : β (σ x.2.1) = 0 := (hβ0 _).2 (Or.inl (by linarith))
      have hxb : x ∈ ball c₁ (4 * m) := by
        rw [hball]
        simp only [hc₁, abs_lt]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      have hxP : P x = Φ (x + (0, 1 / 2 - ρ / 2, 0)) := by
        refine congrArg Φ ?_
        rw [hσy] at hβy ⊢
        rw [hβy]
        simp [Prod.ext_iff, he]
      rw [hxP]
      exact (hZ₁ x hxb).2
    · have hσy := hσhi x.2.1 (by linarith) (by linarith)
      have hβy : β (σ x.2.1) = 0 := (hβ0 _).2 (Or.inr (by linarith))
      have hxb : x ∈ ball c₂ (4 * m) := by
        rw [hball]
        simp only [hc₂, abs_lt]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      have hxP : P x = Φ x := by
        rw [hσy] at hβy
        simp only [hP, hσy, hβy, zero_mul, add_zero]
      rw [hxP]
      exact (hZ₂ x hxb).2
  · rintro x hx ⟨p, hp, rfl⟩
    refine hδsub (mem_thickening_iff.2 ⟨_, ⟨p.2.1, hp.2.1, rfl⟩, ?_⟩) hx
    rw [dist_eq_norm]
    obtain ⟨⟨h1, h1'⟩, -, h3, h3'⟩ := hp
    refine lt_of_le_of_lt ?_ hηδ
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff,
      sub_self, abs_zero]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, hη.le, abs_le.2 ⟨by linarith, by linarith⟩⟩

end DGGPR.Spanning

end
