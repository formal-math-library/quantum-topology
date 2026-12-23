/-
Two ribbons of a component shown as parallel strands.
-/
import Canon.DGGPR.Proofs.LawsHold.SupportClosed
import Canon.DGGPR.Proofs.Local.PathColumn
import Canon.DGGPR.Proofs.Local.RowMove
import Canon.Lemmas.DGGPR.ColumnMaps
import Canon.Lemmas.DGGPR.CouponLegs
import Canon.Lemmas.RibbonGraph.StrandTube

/-!
# Two ribbons shown as parallel strands

Two ribbons in one component of a decorated cobordism are shown as two parallel strands in the
column of a chart, up to diffeomorphism. A piece of the first ribbon is moved near the second one,
and the column runs from one to the other along a generic path.

## Main results

* `DGGPR.Spanning.isCubeFamily_pair`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Metric

noncomputable section

universe v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {B : BordismB S.surface S'.surface}

omit [Category C] [MonoidalCategory C] [RightRigidCategory C] in
/-- **A small ball carried to another place of a bordism**, inside a connected open set of inner
points. -/
theorem exists_bordism_transport {W : Set B.carrier} (hW : IsOpen W) (hWc : IsPreconnected W)
    (hWi : W ⊆ (𝓡∂ (2 + 1)).interior B.carrier) {φ φ' : ℝ × ℝ × ℝ → B.carrier} {c c' : ℝ × ℝ × ℝ}
    {r : ℝ} (hr : 0 < r) (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ (ball c r))
    (hinj : InjOn φ (ball c r))
    (hpos : ∀ p ∈ ball c r, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      spaceOrientation).PreservesAt B.orientation φ p) (hmaps : MapsTo φ (ball c r) W)
    (hφ' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ' (ball c' r))
    (hinj' : InjOn φ' (ball c' r))
    (hpos' : ∀ p ∈ ball c' r, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      spaceOrientation).PreservesAt B.orientation φ' p) (hmaps' : MapsTo φ' (ball c' r) W) :
    ∃ (g : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier) (K : Set B.carrier),
      CGP.IsBordismEquiv B B g ∧ IsCompact K ∧ K ⊆ W ∧ (∀ x ∉ K, g x = x) ∧
      ∀ p : ℝ × ℝ × ℝ, ‖p - c‖ < r / 4 → g (φ p) = φ' (c' + (p - c)) := by
  have key : ∀ {φ : ℝ × ℝ × ℝ → B.carrier} {c : ℝ × ℝ × ℝ},
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ (ball c r) → InjOn φ (ball c r) →
      (∀ p ∈ ball c r, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
        spaceOrientation).PreservesAt B.orientation φ p) → MapsTo φ (ball c r) W →
      let i := fun v : EuclideanSpace ℝ (Fin 3) => φ (c + Knot.coords3
        (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r v))
      IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ i ∧ Function.Injective i ∧
        (Manifold.Orientation.euclidean 3).Preserves B.orientation i ∧ ∀ v, i v ∈ W := by
    intro φ c hφ hinj hpos hmaps
    obtain ⟨hl, hi, ho, hm⟩ := isLocalDiffeomorph_ball (c₀ := c) hr contDiff_id (injOn_id _)
      fun x _ => by simp [det3]
    have hφl := fun v => (isLocalDiffeomorphAt_chart isOpen_ball hφ hpos (hm v)).1
    refine ⟨fun v => (hl v).comp (hg := hφl v), fun v w e => hi (hinj (hm v) (hm w) e),
      Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v => ?_, fun v => hmaps (hm v)⟩
    exact Manifold.Orientation.PreservesAt.comp (f := fun v => id (c + Knot.coords3
      (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r v))) (hpos _ (hm v))
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 ho v)
      ((hφl v).mdifferentiableAt (by simp)) ((hl v).mdifferentiableAt (by simp))
  obtain ⟨hl, hi, ho, hm⟩ := key hφ hinj hpos hmaps
  obtain ⟨hl', hi', ho', hm'⟩ := key hφ' hinj' hpos' hmaps'
  obtain ⟨g, hgo, ⟨K, hK, hKW, hfix⟩, heq⟩ :=
    Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected B.orientation hW hWc
      (fun x hx => hWi hx) hl hi ho hm hl' hi' ho' hm'
  refine ⟨g, K, isBordismEquiv_of_eq_off g (hgo _) hK (hKW.trans hWi) hfix, hK, hKW, hfix,
    fun p hp => ?_⟩
  obtain ⟨v, hv, hvp⟩ := exists_univBall_eq hr hp
  have h := heq v hv
  simp only [hvp, add_sub_cancel] at h
  exact h

/-- **The part of a ribbon that a chart shows as a vertical strand.** -/
theorem sep_figure_eq_image_strandPoints {T : CobordismGraph (S := S) (S' := S') B}
    (h : T.nhd.Nonempty) {c : C} {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hΨ : ContDiff ℝ ∞ Ψ) (hN : MapsTo Ψ U (T.nhd ∩ openCube))
    (hfig : ∀ R ⊆ U, {z ∈ T.diagram.figure.1 | z.1 ∈ Ψ '' R} =
      (fun z => (Ψ z.1, fderiv ℝ Ψ z.1 z.2.1, fderiv ℝ Ψ z.1 z.2.2.1, z.2.2.2)) ''
        {z | ∃ t, ((1 / 2 : ℝ), (1 / 2 : ℝ), t) ∈ R ∧ ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
          z = ((1 / 2, 1 / 2, t), (0, 0, x), (y, 0, w), c)})
    {χ : ℝ × ℝ × ℝ → B.carrier} {R : Set (ℝ × ℝ × ℝ)} {η μ y₀ : ℝ} (hη : 0 < η) (hμ : 0 < μ)
    (hR : R ⊆ columnSlab) (haxis : ∀ t ∈ Ioo (-1 : ℝ) 2, ((1 / 2, y₀, t) : ℝ × ℝ × ℝ) ∈ R)
    (hχ : ∀ p ∈ R, lineScale η μ y₀ p ∈ U ∧ χ =ᶠ[𝓝 p] T.chart h ∘ Ψ ∘ lineScale η μ y₀) :
    {z ∈ T.figure.1 | z.1 ∈ χ '' R} = pushPoint χ '' strandPoints y₀ true c := by
  set A := lineScale η μ y₀ with hA
  have hAR : A '' R ⊆ U := image_subset_iff.2 fun p hp => (hχ p hp).1
  have key : ∀ t x y w : ℝ, ((1 / 2, y₀, t) : ℝ × ℝ × ℝ) ∈ R →
      pushPoint χ (((1 / 2, y₀, t), (0, 0, x), (y, 0, w), c) :
        (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) =
      pushPoint (T.chart h) (Ψ (1 / 2, 1 / 2, 1 / 2 + η * (t - 1 / 2)),
        fderiv ℝ Ψ (1 / 2, 1 / 2, 1 / 2 + η * (t - 1 / 2)) (0, 0, η * x),
        fderiv ℝ Ψ (1 / 2, 1 / 2, 1 / 2 + η * (t - 1 / 2)) (η * y, 0, η * w), c) := by
    intro t x y w ht
    obtain ⟨hU, hev⟩ := hχ _ ht
    obtain ⟨L, hL, hLv⟩ := hasFDerivAt_lineScale η μ y₀ ((1 / 2, y₀, t) : ℝ × ℝ × ℝ)
    have e : A (1 / 2, y₀, t) = (1 / 2, 1 / 2, 1 / 2 + η * (t - 1 / 2)) := by
      simp [hA, lineScale]
    have hd : HasFDerivAt (Ψ ∘ A) ((fderiv ℝ Ψ (A (1 / 2, y₀, t))).comp L) (1 / 2, y₀, t) :=
      (hΨ.differentiable (by simp) _).hasFDerivAt.comp _ hL
    rw [pushPoint_congr _ hev, pushPoint_comp _ (T.mdifferentiableAt_chart h (hN hU).1)
      hd.differentiableAt]
    simp only [hd.fderiv, Function.comp_apply, ContinuousLinearMap.comp_apply, hLv, e, mul_zero]
  ext z
  constructor
  · rintro ⟨hz, p, hp, hpz⟩
    obtain ⟨h', w, hw, hwc, rfl⟩ := (T.mem_figure_fst_iff z).1 hz
    have e : Ψ (A p) = w.1 := T.injOn_chart h (hN (hχ p hp).1).1 (T.mem_nhd_of_mem_figure hw hwc)
      ((hχ p hp).2.self_of_nhds.symm.trans hpz)
    obtain ⟨v, ⟨t, ⟨q, hq, hqt⟩, x, hx, y, hy, s, rfl⟩, rfl⟩ :=
      (hfig _ hAR).subset ⟨hw, A p, mem_image_of_mem A hp, e⟩
    obtain ⟨q1, q2, q3⟩ := q
    simp only [hA, lineScale, Prod.mk.injEq, add_eq_left, mul_eq_zero, hη.ne', hμ.ne', false_or,
      sub_eq_zero] at hqt
    obtain ⟨rfl, rfl, rfl⟩ := hqt
    refine ⟨_, ⟨q3, (hR hq).2, x / η, div_pos hx hη, y / η, div_pos hy hη, s / η, ?_⟩,
      (key q3 (x / η) (y / η) (s / η) hq).trans ?_⟩
    · simp [outward]
    · simp only [mul_div_cancel₀ _ hη.ne']
  · rintro ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    have hp := haxis t ht
    refine ⟨?_, _, hp, rfl⟩
    have hk := key t (x * outward true) y w hp
    rw [hk]
    have hm := (hfig _ hAR).superset (mem_image_of_mem _ (show
      ((((1 / 2 : ℝ), (1 / 2 : ℝ), 1 / 2 + η * (t - 1 / 2)), (0, 0, η * (x * outward true)),
        (η * y, 0, η * w), c) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈ _ from
      ⟨_, ⟨_, hp, by simp [hA, lineScale]⟩, _, by simp [outward]; positivity, _,
        mul_pos hη hy, _, rfl⟩))
    refine (T.mem_figure_fst_iff _).2 ⟨h, _, hm.1, ?_, rfl⟩
    have hU := (hχ _ hp).1
    have e : A (1 / 2, y₀, t) = (1 / 2, 1 / 2, 1 / 2 + η * (t - 1 / 2)) := by
      simp [hA, lineScale]
    exact (hN (e ▸ hU)).2

/-- The inner points of a graph are drawn. -/
theorem exists_drawn_of_mem_support {T : CobordismGraph (S := S) (S' := S') B} (h : T.nhd.Nonempty)
    {x : B.carrier} (hx : x ∈ T.support) (hi : x ∈ (𝓡∂ (2 + 1)).interior B.carrier) :
    ∃ q ∈ T.diagram.support ∩ openCube, T.chart h q = x := by
  have hb : ∀ y, B.boundaryMap y ≠ x := fun y e =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hi
      (B.range_boundaryMap.subset ⟨y, e⟩)
  rcases hx with (hx | ⟨y, -, e⟩) | ⟨y, -, e⟩
  exacts [(mem_iUnion.1 hx).2, absurd e (hb (.inl y)), absurd e (hb (.inr y))]

/-- In the tube of a ribbon the graph has points of the axis only. -/
theorem eq_half_of_mem_support {T : CobordismGraph (S := S) (S' := S') B} (h : T.nhd.Nonempty)
    {c : C} {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hinj : InjOn Ψ U) (hN : MapsTo Ψ U (T.nhd ∩ openCube))
    (hplq : ∀ c, ∀ q ∈ unitSquare, T.diagram.plaque c q ∉ Ψ '' U)
    (hfig : ∀ R ⊆ U, {z ∈ T.diagram.figure.1 | z.1 ∈ Ψ '' R} =
      (fun z => (Ψ z.1, fderiv ℝ Ψ z.1 z.2.1, fderiv ℝ Ψ z.1 z.2.2.1, z.2.2.2)) ''
        {z | ∃ t, ((1 / 2 : ℝ), (1 / 2 : ℝ), t) ∈ R ∧ ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
          z = ((1 / 2, 1 / 2, t), (0, 0, x), (y, 0, w), c)})
    {p : ℝ × ℝ × ℝ} (hp : p ∈ U) (hs : T.chart h (Ψ p) ∈ T.support) : p.2.1 = 1 / 2 := by
  obtain ⟨q, ⟨hq, hqc⟩, e⟩ := exists_drawn_of_mem_support h hs (isLocalDiffeomorphAt_chart
    T.isOpen_nhd (T.contMDiffOn_chart h) (T.preservesAt_chart h) (hN hp).1).2
  obtain rfl : q = Ψ p := T.injOn_chart h (T.support_subset_nhd ⟨hq, hqc⟩) (hN hp).1 e
  rcases hq with hq | hq
  · obtain ⟨r, s, hs, e'⟩ := mem_iUnion.1 hq
    obtain ⟨_, ⟨t, ht, x, -, y, -, w, rfl⟩, e''⟩ := (hfig U subset_rfl).subset
      ⟨⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, p, hp, e'.symm⟩
    rw [← hinj ht hp ((congrArg Prod.fst e'').trans e')]
  · obtain ⟨k, q, hq, e'⟩ := mem_iUnion.1 hq
    exact absurd ⟨p, hp, e'.symm⟩ (hplq k q hq)

variable {S T : DecoratedSurface C}

/-- **Two ribbons shown as parallel strands.** Two ribbons in one component of a cobordism are shown
as two vertical strands in the column of a chart. -/
theorem isCubeFamily_pair (W : DecoratedCobordism S T) (h : W.graph.nhd.Nonempty)
    {ρ ρ' : Fin W.graph.diagram.graph.ribbons} (hρ : ρ ≠ ρ') {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Ioo (0 : ℝ) 1) (hc : W.graph.chart h (W.graph.diagram.strand ρ s) ∈
      connectedComponent (W.graph.chart h (W.graph.diagram.strand ρ' s'))) :
    IsCubeFamily (fun _ : Unit => W) fun _ => RibbonDiagramB.id
      ((FreeMonoidalCategory.of (W.graph.diagram.colouring.ribbon ρ, true)).tensor
        (FreeMonoidalCategory.of (W.graph.diagram.colouring.ribbon ρ', true))) := by
  obtain ⟨B, G, n⟩ := W
  dsimp only at h ρ ρ' hc ⊢
  set φ := G.chart h with hφ
  set N := G.nhd ∩ openCube with hNdef
  set c₀ : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 1 / 2) with hc₀
  set c₁ : ℝ × ℝ × ℝ := (1 / 2, -1 / 2, 1 / 2) with hc₁
  have hN : IsOpen N := G.isOpen_nhd.inter isOpen_openCube
  have hmem : ∀ r, ∀ u ∈ Ioo (0 : ℝ) 1, G.diagram.strand r u ∈ N := fun r u hu => by
    have hcube : G.diagram.strand r u ∈ openCube :=
      G.diagram.strand_mem_openCube r u (Ioo_subset_Icc_self hu) fun e _ he => by
        cases e <;> simp [level] at he <;> linarith [hu.1, hu.2]
    exact ⟨G.support_subset_nhd ⟨G.diagram.strand_mem_support r (Ioo_subset_Icc_self hu), hcube⟩,
      hcube⟩
  have hint : ∀ x ∈ G.nhd, φ x ∈ (𝓡∂ (2 + 1)).interior B.carrier := fun x hx =>
    (isLocalDiffeomorphAt_chart G.isOpen_nhd (G.contMDiffOn_chart h) (G.preservesAt_chart h) hx).2
  have hplqN : ∀ k, ∀ q ∈ unitSquare, G.diagram.plaque k q ∈ G.nhd := fun k q hq =>
    G.support_subset_nhd ⟨G.diagram.plaque_mem_support k hq, G.diagram.plaque_mem_openCube k q hq⟩
  -- the tubes
  obtain ⟨Ψ₂, U₂, hU₂o, hU₂, hΨ₂, hΨ₂i, hN₂, hΨ₂c, hpos₂, hplq₂, hfig₂⟩ :=
    G.diagram.exists_strandTube ρ' hs' hN (hmem ρ' s' hs') (r := 2) two_pos
  obtain ⟨Ψ₁, U₁, hU₁o, hU₁, hΨ₁, hΨ₁i, hN₁, hΨ₁c, hpos₁, hplq₁, hfig₁⟩ :=
    G.diagram.exists_strandTube ρ hs (hN.sdiff (isClosed_singleton (x := G.diagram.strand ρ' s')))
      ⟨hmem ρ s hs, fun e => hρ (G.diagram.strand_injective ρ ρ' s s' (Ioo_subset_Icc_self hs)
        (Ioo_subset_Icc_self hs') e).1⟩ (r := 2) two_pos
  have hN₁' : MapsTo Ψ₁ U₁ N := fun p hp => (hN₁ hp).1
  set x₂ := φ (G.diagram.strand ρ' s') with hx₂
  set χ₂ := φ ∘ Ψ₂ with hχ₂
  have hφΨ : ∀ {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)}, ContDiff ℝ ∞ Ψ → MapsTo Ψ U N →
      InjOn Ψ U → (∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
        spaceOrientation).PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
          spaceOrientation) Ψ p) →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (φ ∘ Ψ) U ∧ InjOn (φ ∘ Ψ) U ∧
        ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          B.orientation (φ ∘ Ψ) p := fun {Ψ U} hΨ hm hi ho =>
    ⟨(G.contMDiffOn_chart h).comp hΨ.contMDiff.contMDiffOn fun p hp => (hm hp).1,
      fun p hp q hq e => hi hp hq (G.injOn_chart h (hm hp).1 (hm hq).1 e), fun p hp =>
        (G.preservesAt_chart h _ (hm hp).1).comp (ho p hp) (G.mdifferentiableAt_chart h (hm hp).1)
          (hΨ.differentiable (by simp) p).mdifferentiableAt⟩
  obtain ⟨hs₁, hi₁, ho₁⟩ := hφΨ hΨ₁ hN₁' hΨ₁i hpos₁
  obtain ⟨hs₂, hi₂, ho₂⟩ := hφΨ hΨ₂ hN₂ hΨ₂i hpos₂
  -- the part of the component that is free for motions
  obtain ⟨V, hVo, hVc, hVi, hVplq, hVmem⟩ := G.exists_interior_domain h
    (hint _ (hmem ρ' s' hs').1)
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) := by
    rw [← Module.finrank_eq_rank]
    simp
  have hV₂c : IsPreconnected (V \ {x₂}) := Manifold.isPreconnected_diff_finite (I := 𝓡∂ (2 + 1))
    hrank hVo hVc (fun x hx => hVi hx) (finite_singleton x₂)
  have hV : ∀ {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)}, MapsTo Ψ U N →
      closedBall c₀ 2 ⊆ U → ContinuousOn (φ ∘ Ψ) U → φ (Ψ c₀) ∈ connectedComponent x₂ →
      (∀ k, ∀ q ∈ unitSquare, G.diagram.plaque k q ∉ Ψ '' U) → ∀ p ∈ closedBall c₀ 2, φ (Ψ p) ∈ V :=
    fun {Ψ U} hm hb hcont hc₀ hplq p hp => hVmem _ (hint _ (hm (hb hp)).1)
      (connectedComponent_eq hc₀ ▸ ((convex_closedBall c₀ 2).isPreconnected.image _
        (hcont.mono hb)).subset_connectedComponent
          (mem_image_of_mem _ (mem_closedBall_self two_pos.le))
          (mem_image_of_mem _ hp)) fun k q hq e =>
        hplq k q hq ⟨p, hb hp, (G.injOn_chart h (hplqN k q hq) (hm (hb hp)).1 e).symm⟩
  have hV₁ := hV hN₁' hU₁ hs₁.continuousOn (by rw [hΨ₁c]; exact hc) hplq₁
  have hV₂ := hV hN₂ hU₂ hs₂.continuousOn (by rw [hΨ₂c]; exact mem_connectedComponent) hplq₂
  -- a piece of the first ribbon is moved near the second one
  have hb₀ : ball c₀ 1 ⊆ closedBall c₀ 2 := ball_subset_closedBall.trans
    (closedBall_subset_closedBall one_le_two)
  have hdist : dist c₁ c₀ = 1 := by
    simp [hc₀, hc₁, Prod.dist_eq, Real.dist_eq]
    norm_num
  have hb₁ : ball c₁ 1 ⊆ closedBall c₀ 2 := fun p hp => by
    rw [mem_ball] at hp
    rw [mem_closedBall]
    linarith [dist_triangle p c₁ c₀]
  obtain ⟨ψ, K, hψ, hK, hKV, hfix, hψeq⟩ := exists_bordism_transport
    (hVo.sdiff isClosed_singleton) hV₂c (fun x hx => hVi hx.1) (φ := φ ∘ Ψ₁) (φ' := χ₂)
    (c := c₀) (c' := c₁) one_pos (hs₁.mono (hb₀.trans hU₁)) (hi₁.mono (hb₀.trans hU₁))
    (fun p hp => ho₁ p (hU₁ (hb₀ hp))) (fun p hp => ⟨hV₁ p (hb₀ hp), fun e => by
      exact (hN₁ (hU₁ (hb₀ hp))).2 (G.injOn_chart h (hN₁' (hU₁ (hb₀ hp))).1 (hmem ρ' s' hs').1 e)⟩)
    (hs₂.mono (hb₁.trans hU₂)) (hi₂.mono (hb₁.trans hU₂)) (fun p hp => ho₂ p (hU₂ (hb₁ hp)))
    fun p hp => ⟨hV₂ p (hb₁ hp), fun e => by
      have e' : p = c₀ := hi₂ (hU₂ (hb₁ hp)) (hU₂ (mem_closedBall_self two_pos.le))
        (e.trans (congrArg φ hΨ₂c.symm))
      rw [e', mem_ball, dist_comm, hdist] at hp
      exact lt_irrefl _ hp⟩
  set T' := G.map ψ hψ with hT'
  obtain ⟨R₀, hR₀, hstill⟩ : ∃ R > (0 : ℝ), ∀ p ∈ ball c₀ R, p ∈ U₂ ∧ χ₂ p ∉ K := by
    refine Metric.isOpen_iff.1 (hs₂.continuousOn.isOpen_inter_preimage hU₂o
      hK.isClosed.isOpen_compl) c₀ ⟨hU₂ (mem_closedBall_self two_pos.le), fun hm => (hKV hm).2 ?_⟩
    exact congrArg φ hΨ₂c
  have hkeep : ∀ k, ∀ q ∈ unitSquare, ψ (φ (G.diagram.plaque k q)) = φ (G.diagram.plaque k q) :=
    fun k q hq => hfix _ fun hm => hVplq k q hq (hKV hm).1
  -- a column from one to the other
  set A := {p ∈ U₂ | χ₂ p ∈ T'.support} with hAdef
  have hA : IsOpen (U₂ \ A) := by
    rw [show U₂ \ A = U₂ ∩ χ₂ ⁻¹' T'.supportᶜ by ext p; simp +contextual [hAdef]]
    exact hs₂.continuousOn.isOpen_inter_preimage hU₂o T'.isClosed_support.isOpen_compl
  have hsupp : ∀ x, ψ x ∈ T'.support → x ∈ G.support := fun x hx => by
    rw [hT', G.support_map] at hx
    exact ψ.injective.mem_set_image.1 hx
  have hgen : ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β → ∀ m > 0, ∃ u v : ℝ, |u| < m ∧ |v| < m ∧
      ∀ y, β y ≠ 0 → ((1 / 2 + β y * u, y, 1 / 2 + β y * v) : ℝ × ℝ × ℝ) ∉ A := by
    intro β hβ m hm
    have hloc : ∀ p ∈ U₂, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ₂ p :=
      fun p hp => (isLocalDiffeomorphAt_chart hU₂o hs₂ ho₂ hp).1
    have hO : IsOpen (G.nhd ∩ (ψ ∘ φ) ⁻¹' (χ₂ '' U₂)) :=
      ((ψ.continuous.comp_continuousOn (G.contMDiffOn_chart h).continuousOn)).isOpen_inter_preimage
        G.isOpen_nhd (Manifold.isOpen_image_of_isLocalDiffeomorphAt hU₂o hloc)
    obtain ⟨u, v, hu, hv, huv⟩ := exists_freeShift (Q := Function.invFunOn χ₂ U₂ ∘ ψ ∘ φ) hO
      (fun x hx => by
        obtain ⟨p, hp, e⟩ := hx.2
        have h1 : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (Function.invFunOn χ₂ U₂)
            ((ψ ∘ φ) x) := e ▸ Manifold.isLocalDiffeomorphAt_invFunOn hU₂o hi₂ hp (hloc p hp)
        exact (h1.contMDiffAt.comp x (ψ.contMDiff.contMDiffAt.comp x ((G.contMDiffOn_chart
          h).contMDiffAt (G.isOpen_nhd.mem_nhds hx.1)))).contDiffAt.contDiffWithinAt)
      (fun i => G.diagram.strand_contDiff i) hβ hm
    refine ⟨u, v, hu, hv, fun y hy hm => ?_⟩
    obtain ⟨x, ⟨hx, hxc⟩, e⟩ := exists_drawn_of_mem_support (T := T') h hm.2
      (isLocalDiffeomorphAt_chart hU₂o hs₂ ho₂ hm.1).2
    have hxN : x ∈ G.nhd := G.support_subset_nhd ⟨hx, hxc⟩
    rcases hx with hx | hx
    · obtain ⟨r, s, -, rfl⟩ := mem_iUnion.1 hx
      refine huv r s ⟨hxN, _, hm.1, e.symm⟩ y hy ?_
      exact (congrArg (Function.invFunOn χ₂ U₂) e).trans (hi₂.leftInvOn_invFunOn hm.1)
    · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact hplq₂ k q hq ⟨_, hm.1, (G.injOn_chart h (hplqN k q hq) (hN₂ hm.1).1
        ((hkeep k q hq).symm.trans e)).symm⟩
  set ε := min (R₀ / 2) (1 / 8) with hε
  have hε0 : 0 < ε := by positivity
  have hεR : ε ≤ R₀ / 2 := min_le_left _ _
  have hε1 : ε ≤ 1 / 8 := min_le_right _ _
  have hnorm : ∀ r : ℝ, ‖((1 / 2, 1 / 2 + r, 1 / 2) : ℝ × ℝ × ℝ) - c₀‖ = |r| := fun r => by
    simp [hc₀, Prod.norm_def]
  have hnear₁ : ∀ p, ‖p - c₀‖ < 1 / 4 → p ∈ U₁ ∧ χ₂ (c₁ + (p - c₀)) = ψ (φ (Ψ₁ p)) := fun p hp =>
    ⟨hU₁ (mem_closedBall_iff_norm.2 (by linarith)), (hψeq p hp).symm⟩
  have hnear₂ : ∀ p, ‖p - c₀‖ < R₀ → p ∈ U₂ ∧ χ₂ p = ψ (φ (Ψ₂ p)) := fun p hp =>
    have h := hstill p (mem_ball_iff_norm.2 hp)
    ⟨h.1, (hfix _ h.2).symm⟩
  obtain ⟨Θ, η, μ, hη, hηε, hμ, hμε, hΘ, hΘi, hΘo, hΘc, hΘ₁, hΘ₂, hΘA⟩ := exists_bentColumn hA hU₂
    hε0 (fun r hr hrε => by
      constructor <;> intro hm
      · obtain ⟨hp, e⟩ := hnear₁ (1 / 2, 1 / 2 + r, 1 / 2) (by rw [hnorm]; linarith)
        rw [show c₁ + (((1 / 2, 1 / 2 + r, 1 / 2) : ℝ × ℝ × ℝ) - c₀) = (1 / 2, -1 / 2 + r, 1 / 2) by
          simp [hc₀, hc₁]] at e
        exact hr (add_eq_left.1 (eq_half_of_mem_support h hΨ₁i hN₁' hplq₁ hfig₁ hp
          (hsupp _ (e ▸ hm.2))))
      · obtain ⟨hp, e⟩ := hnear₂ (1 / 2, 1 / 2 + r, 1 / 2) (by rw [hnorm]; linarith)
        exact hr (add_eq_left.1 (eq_half_of_mem_support h hΨ₂i hN₂ hplq₂ hfig₂ hp
          (hsupp _ (e ▸ hm.2))))) hgen
  set χ := χ₂ ∘ Θ with hχ
  have hscale : ∀ y₀ ∈ Icc (0 : ℝ) 1, ∀ p ∈ columnSlab, ‖lineScale η μ y₀ p - c₀‖ < 2 * ε := by
    rintro y₀ ⟨k1, k2⟩ p ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
    simp only [lineScale, hc₀, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs,
      add_sub_cancel_left, max_lt_iff, abs_lt]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  have hcont : ∀ y₀, Continuous fun q => ‖lineScale η μ y₀ q - c₀‖ := fun y₀ =>
    ((contDiff_lineScale η μ y₀).continuous.sub continuous_const).norm
  have haxis : ∀ y₀ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 2,
      ((1 / 2, y₀, t) : ℝ × ℝ × ℝ) ∈ columnSlab := fun y₀ hy t ht =>
    ⟨⟨⟨by norm_num, by norm_num⟩, hy⟩, ht⟩
  have hstrand₁ := sep_figure_eq_image_strandPoints (T := T') h hΨ₁ hN₁' hfig₁ (χ := χ)
    (R := {p ∈ columnSlab | p.2.1 ≤ 5 / 16}) (y₀ := 1 / 4) hη hμ (fun p hp => hp.1)
    (fun t ht => ⟨haxis _ ⟨by norm_num, by norm_num⟩ t ht, by norm_num⟩) fun p hp => by
      have hb := hscale (1 / 4) ⟨by norm_num, by norm_num⟩ p hp.1
      refine ⟨(hnear₁ _ (by linarith)).1, ?_⟩
      filter_upwards [(isOpen_Ioo.preimage continuous_snd.fst).mem_nhds
        (show p.2.1 ∈ Ioo (-1 : ℝ) (3 / 8) from ⟨by linarith [hp.1.1.2.1], by linarith [hp.2]⟩),
        (isOpen_Iio.preimage (hcont (1 / 4))).mem_nhds
          (show ‖lineScale η μ (1 / 4) p - c₀‖ < 1 / 4 by linarith)] with q hq hq'
      exact (congrArg χ₂ (hΘ₁ q hq)).trans (hnear₁ _ hq').2
  have hstrand₂ := sep_figure_eq_image_strandPoints (T := T') h hΨ₂ hN₂ hfig₂ (χ := χ)
    (R := {p ∈ columnSlab | 11 / 16 ≤ p.2.1}) (y₀ := 3 / 4) hη hμ (fun p hp => hp.1)
    (fun t ht => ⟨haxis _ ⟨by norm_num, by norm_num⟩ t ht, by norm_num⟩) fun p hp => by
      have hb := hscale (3 / 4) ⟨by norm_num, by norm_num⟩ p hp.1
      refine ⟨(hnear₂ _ (by linarith)).1, ?_⟩
      filter_upwards [(isOpen_Ioo.preimage continuous_snd.fst).mem_nhds
        (show p.2.1 ∈ Ioo (5 / 8 : ℝ) 2 from ⟨by linarith [hp.2], by linarith [hp.1.1.2.2]⟩),
        (isOpen_Iio.preimage (hcont (3 / 4))).mem_nhds
          (show ‖lineScale η μ (3 / 4) p - c₀‖ < R₀ by linarith)] with q hq hq'
      exact (congrArg χ₂ (hΘ₂ q hq)).trans (hnear₂ _ hq').2
  refine ⟨B, χ, Θ ⁻¹' U₂, ({z ∈ T'.figure.1 | z.1 ∉ χ '' columnSlab}, T'.figure.2), n,
    hU₂o.preimage hΘ.continuous, fun p hp => hU₂ (hΘc hp),
    hs₂.comp hΘ.contMDiff.contMDiffOn fun p hp => hp,
    fun p hp q hq e => hΘi (hi₂ hp hq e), fun p hp => ?_, fun z hz => hz.2, fun w hw q hwq => ?_,
    fun _ => ⟨ψ, hψ, rfl, (G.figure_map ψ hψ).symm.trans ?_⟩⟩
  · exact (ho₂ _ hp).comp (preservesAt_space_of_det3_pos (hΘo p))
      ((hs₂.contMDiffAt (hU₂o.mem_nhds hp)).mdifferentiableAt (by simp))
      (hΘ.differentiable (by simp) p).mdifferentiableAt
  · obtain ⟨h', _, ⟨k, rfl⟩, -, e, he, -⟩ := (T'.mem_figure_snd_iff w).1 hw
    obtain ⟨p, hp, hpq⟩ := hwq
    rw [he] at hpq
    exact hplq₂ k _ (e q).2 ⟨Θ p, hU₂ (hΘc hp), G.injOn_chart h (hN₂ (hU₂ (hΘc hp))).1
      (hplqN k _ (e q).2) (hpq.trans (hkeep k _ (e q).2))⟩
  · rw [columnFigure_id_pair]
    refine Prod.ext (Set.ext fun z => ⟨fun hz => ?_, ?_⟩) (union_eq_left.2 ?_).symm
    · by_cases hzc : z.1 ∈ χ '' columnSlab
      · obtain ⟨p, hp, e⟩ := hzc
        refine Or.inr ?_
        rcases le_or_gt p.2.1 (5 / 16) with h1 | h1
        · exact image_mono subset_union_left (hstrand₁.subset ⟨hz, p, ⟨hp, h1⟩, e⟩)
        rcases le_or_gt (11 / 16) p.2.1 with h2 | h2
        · exact image_mono subset_union_right (hstrand₂.subset ⟨hz, p, ⟨hp, h2⟩, e⟩)
        have hpc := columnSlab_subset_column hp
        exact absurd ⟨hU₂ (hΘc hpc), Set.mem_of_eq_of_mem e (T'.fst_mem_of_mem_figure hz).1⟩
          (hΘA p hpc ⟨h1.le, h2.le⟩)
      · exact Or.inl ⟨hz, hzc⟩
    · rintro (hz | ⟨w, hw | hw, rfl⟩)
      exacts [hz.1, (hstrand₁.superset (mem_image_of_mem _ hw)).1,
        (hstrand₂.superset (mem_image_of_mem _ hw)).1]
    · rintro w ⟨w₀, hw₀, -⟩
      exact hw₀.elim

end DGGPR.Spanning

end
