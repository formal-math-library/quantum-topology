/-
Strands in the components of decorated cobordisms, under diffeomorphisms and cylinders.
-/
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.Lemmas.DGGPR.LawsHold.GraphCollar
import Canon.DGGPR.Proofs.Spanning.Finger.Cap
import Canon.DGGPR.Proofs.Spanning.Finger.Cut
import Canon.DGGPR.Proofs.Spanning.Reduction
import Canon.DGGPR.Proofs.Spanning.StrandAt
import Canon.Lemmas.CGP.CylinderPoint

/-!
# Strands in the components of decorated cobordisms

A component has a strand of a colour when it has a point of the figure of that colour.  So it has
one of the colour of each of its marked points, and, when a gluing with a cylinder has a strand of
a colour that the cylinder has only over marked points, the first piece has one.

## Main results

* `DGGPR.DecoratedCobordism.hasStrandAt_colour`: marked points give strands.
* `DGGPR.DecoratedCobordism.exists_hasStrandAt_of_pointed`: a cobordism from a surface with
  projective points has a projective strand at every point of the outgoing end.
* `DGGPR.DecoratedCobordism.IsGluing.hasStrandAt_left`: strands of a gluing with a cylinder.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Manifold

noncomputable section

universe v u

namespace DGGPR.DecoratedCobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S T : DecoratedSurface C} {W : DecoratedCobordism S T} {G : C} {y : T.surface.carrier}

/-- A point of the figure in the component gives a strand. -/
theorem hasStrandAt_of_mem_figure
    {z : Σ x : W.toBordismB.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ W.graph.figure.1) (hc : z.1 ∈ connectedComponent (W.toBordismB.outEnd y)) :
    W.HasStrandAt z.2.2.2 y := by
  obtain ⟨h, ρ, s, hs, hmem, hcol⟩ := W.graph.exists_strand_of_mem_figure hz
  exact ⟨h, ρ, s, hs, connectedComponent_eq hc ▸ hmem, hcol⟩

/-- A strand gives points of the figure of its colour outside every finite set. -/
theorem HasStrandAt.exists_mem_figure (hW : W.HasStrandAt G y)
    {F : Set W.toBordismB.carrier} (hF : F.Finite) :
    ∃ z ∈ W.graph.figure.1, z.1 ∉ F ∧ z.1 ∈ connectedComponent (W.toBordismB.outEnd y) ∧
      z.2.2.2 = G := by
  obtain ⟨h, ρ, s, hs, hmem, rfl⟩ := hW
  have hcube : ∀ u ∈ Ioo (0 : ℝ) 1, W.graph.diagram.strand ρ u ∈ openCube := fun u hu =>
    W.graph.diagram.strand_mem_openCube ρ u (Ioo_subset_Icc_self hu) fun e _ he => by
      cases e <;> simp [level] at he <;> linarith [hu.1, hu.2]
  have hnhd : ∀ u ∈ Ioo (0 : ℝ) 1, W.graph.diagram.strand ρ u ∈ W.graph.nhd := fun u hu =>
    W.graph.support_subset_nhd
      ⟨Or.inl (mem_iUnion.2 ⟨ρ, u, Ioo_subset_Icc_self hu, rfl⟩), hcube u hu⟩
  have hinj : InjOn (fun u => W.graph.chart h (W.graph.diagram.strand ρ u)) (Ioo (0 : ℝ) 1) := by
    intro a ha b hb hab
    obtain ⟨-, e | ⟨-, e⟩⟩ := W.graph.diagram.strand_injective ρ ρ a b (Ioo_subset_Icc_self ha)
      (Ioo_subset_Icc_self hb) (W.graph.injOn_chart h (hnhd a ha) (hnhd b hb) hab)
    · exact e
    · rcases abs_eq (zero_le_one' ℝ) |>.1 e with e | e <;> linarith [ha.1, ha.2, hb.1, hb.2]
  obtain ⟨_, ⟨u, hu, rfl⟩, hu'⟩ := ((Ioo_infinite zero_lt_one).image hinj).exists_notMem_finite hF
  refine ⟨pushPoint (W.graph.chart h) (W.graph.diagram.strand ρ u,
      (1 * outward (W.graph.diagram.graph.dir ρ)) • deriv (W.graph.diagram.strand ρ) u,
      (1 : ℝ) • W.graph.diagram.framing ρ u + (0 : ℝ) • deriv (W.graph.diagram.strand ρ) u,
      W.graph.diagram.colouring.ribbon ρ), (W.graph.mem_figure_fst_iff _).2
    ⟨h, _, ⟨ρ, u, Ioo_subset_Icc_self hu, 1, one_pos, 1, one_pos, 0, rfl⟩, hcube u hu, rfl⟩,
    hu', ?_, rfl⟩
  rw [connectedComponent_eq hmem]
  exact (isPreconnected_Ioo.image _ ((W.graph.contMDiffOn_chart h).continuousOn.comp
    (W.graph.diagram.strand_contDiff ρ).continuous.continuousOn hnhd)).subset_connectedComponent
      (mem_image_of_mem _ hs) (mem_image_of_mem _ hu)

/-- Diffeomorphic cobordisms have the same strands. -/
theorem IsDiffeomorphic.hasStrandAt {W' : DecoratedCobordism S T} (h : W.IsDiffeomorphic W')
    (hW : W.HasStrandAt G y) : W'.HasStrandAt G y := by
  obtain ⟨ψ, hψ, hfig, -⟩ := h
  obtain ⟨z, hz, -, hc, rfl⟩ := hW.exists_mem_figure finite_empty
  have hmem := hfig.le.1 (mem_image_of_mem
    (fun z => (⟨ψ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ z.1 z.2.2.1, z.2.2.2⟩ : Σ x : W'.toBordismB.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) hz)
  refine hasStrandAt_of_mem_figure hmem ?_
  rw [← hψ.apply_outEnd]
  exact ψ.continuous.image_connectedComponent_subset _ (mem_image_of_mem _ hc)

/-- A marked point of the outgoing end gives a strand of its colour. -/
theorem hasStrandAt_colour (W : DecoratedCobordism S T) {p : MarkedPoint C T.surface}
    (hp : p ∈ T.marks) (hy : p.pt ∈ connectedComponent y) : W.HasStrandAt p.colour y := by
  obtain ⟨ε, hε, hS⟩ := W.graph.exists_isStraightBelow_outCollar
  have hv : -outward true * (-(ε / 2)) ∈ Ioo 0 ε := by
    simp [outward, hε]
  obtain ⟨z, hz⟩ := coreFigure_nonempty (collarLine W.toBordismB.outCollar true) p (-(ε / 2))
  have hcol : z.2.2.2 = p.colour := by
    obtain ⟨_, -, _, -, _, rfl⟩ := hz
    rfl
  refine hcol ▸ hasStrandAt_of_mem_figure
    (hS.2.1.ge (mem_ribbonsOver_iff.2 ⟨p, hp, _, hv, hz⟩)).1 ?_
  have h1 : z.1 = W.toBordismB.outCollar (halfLineMk (ε / 2), p.pt) := by
    rw [fst_of_mem_coreFigure hz]
    simp [collarLine, outward]
  rw [h1]
  exact (isPreconnected_connectedComponent.image _ W.toBordismB.outEnd.continuous.continuousOn
    |>.subset_connectedComponent (mem_image_of_mem _ mem_connectedComponent)
      (mem_image_of_mem _ hy)) |> fun h2 => connectedComponent_eq h2 ▸
        ((isPreconnected_Icc.image (fun t => W.toBordismB.outCollar (halfLineMk t, p.pt))
          (W.toBordismB.continuous_outCollar.comp
            (continuous_halfLineMk.prodMk continuous_const)).continuousOn).subset_connectedComponent
          (mem_image_of_mem _ (left_mem_Icc.2 (half_pos hε).le))
          (mem_image_of_mem _ (right_mem_Icc.2 (half_pos hε).le)))

/-- A cobordism from a surface with projective points has a strand of a projective colour in the
component of every point of the outgoing end. -/
theorem exists_hasStrandAt_of_pointed (hS : Spanning.HasProjectivePoints S)
    (hW : W.IsAdmissible) (y : T.surface.carrier) :
    ∃ P : C, Projective P ∧ W.HasStrandAt P y := by
  by_cases hd : Disjoint (connectedComponent (W.toBordismB.outEnd y)) (range W.toBordismB.inEnd)
  · obtain ⟨z, hz, hc, hP⟩ := W.isAdmissible_iff.1 hW _ hd
    exact ⟨_, hP, hasStrandAt_of_mem_figure hz hc⟩
  obtain ⟨_, hx, r, rfl⟩ := not_disjoint_iff.1 hd
  obtain ⟨p, hp, hpr, hP⟩ := hS r
  obtain ⟨ε, hε, hS'⟩ := W.graph.exists_isStraightBelow_inCollar
  have hv : -outward false * (ε / 2) ∈ Ioo 0 ε := by
    simp [outward, hε]
  obtain ⟨z, hz⟩ := coreFigure_nonempty (collarLine W.toBordismB.inCollar false) p (ε / 2)
  have hcol : z.2.2.2 = p.colour := by
    obtain ⟨_, -, _, -, _, rfl⟩ := hz
    rfl
  refine ⟨_, hcol.symm ▸ hP, hasStrandAt_of_mem_figure
    (hS'.2.1.ge (mem_ribbonsOver_iff.2 ⟨p, hp, _, hv, hz⟩)).1 ?_⟩
  have h1 : z.1 = W.toBordismB.inCollar (halfLineMk (ε / 2), p.pt) := by
    rw [fst_of_mem_coreFigure hz]
    simp [collarLine, outward]
  have h2 : W.toBordismB.inEnd p.pt ∈ connectedComponent (W.toBordismB.inEnd r) :=
    (isPreconnected_connectedComponent.image _ W.toBordismB.inEnd.continuous.continuousOn)
      |>.subset_connectedComponent (mem_image_of_mem _ mem_connectedComponent)
        (mem_image_of_mem _ hpr)
  rw [h1, connectedComponent_eq hx, connectedComponent_eq h2]
  exact (isPreconnected_Icc.image (fun t => W.toBordismB.inCollar (halfLineMk t, p.pt))
    (W.toBordismB.continuous_inCollar.comp
      (continuous_halfLineMk.prodMk continuous_const)).continuousOn).subset_connectedComponent
    (mem_image_of_mem _ (left_mem_Icc.2 (half_pos hε).le))
    (mem_image_of_mem _ (right_mem_Icc.2 (half_pos hε).le))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A gluing with a cylinder retracts to the first piece. -/
theorem exists_retraction {F : ClosedOrientedManifold 2} {A : BordismB S.surface F}
    {X : BordismB S.surface F} {j₁ : A.carrier → X.carrier}
    {j₂ : (BordismB.cylinder F).carrier → X.carrier}
    (hg : BordismB.IsGluing A (BordismB.cylinder F) X j₁ j₂) :
    ∃ r : X.carrier → A.carrier, Continuous r ∧ (∀ w, r (j₁ w) = w) ∧
      ∀ w, r (j₂ w) = A.outEnd (CGP.cylinderProj F w) := by
  have hr : ∀ x, ∃ a, (∀ w, j₁ w = x → a = w) ∧
      ∀ w, j₂ w = x → a = A.outEnd (CGP.cylinderProj F w) := fun x => by
    rcases (hg.range_union ▸ mem_univ x : x ∈ range j₁ ∪ range j₂) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · refine ⟨w, fun w' e => (hg.injective_left e).symm, fun w' e => ?_⟩
      obtain ⟨y, rfl, hy⟩ := (hg.eq_iff _ _).1 e.symm
      rw [hy]
      show _ = A.outEnd (CGP.cylinderProj F ((BordismB.cylinder F).inEnd y))
      rw [CGP.cylinder_inEnd_eq, CGP.cylinderProj_cylinderPoint]
      rfl
    · refine ⟨A.outEnd (CGP.cylinderProj F w), fun w' e => ?_, fun w' e => ?_⟩
      · obtain ⟨y, rfl, hy⟩ := (hg.eq_iff _ _).1 e
        rw [hy]
        show A.outEnd (CGP.cylinderProj F ((BordismB.cylinder F).inEnd y)) = _
        rw [CGP.cylinder_inEnd_eq, CGP.cylinderProj_cylinderPoint]
        rfl
      · rw [hg.injective_right e]
  choose r hr₁ hr₂ using hr
  refine ⟨r, ?_, fun w => hr₁ _ w rfl, fun w => hr₂ _ w rfl⟩
  have h₁ := hg.continuous_left.isClosedEmbedding hg.injective_left
  have h₂ := hg.continuous_right.isClosedEmbedding hg.injective_right
  rw [← continuousOn_univ, ← hg.range_union]
  refine ContinuousOn.union_of_isClosed ?_ ?_ h₁.isClosed_range h₂.isClosed_range
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    rw [← h₁.isEmbedding.toHomeomorph.comp_continuous_iff']
    exact continuous_id.congr fun w => (hr₁ _ w rfl).symm
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    rw [← h₂.isEmbedding.toHomeomorph.comp_continuous_iff']
    exact (A.outEnd.continuous.comp (CGP.continuous_cylinderProj F)).congr fun w =>
      (hr₂ _ w rfl).symm

/-- **Strands of a gluing with a cylinder.** A strand in a gluing with a cylinder on the same
surface comes from the first piece, when the coloured points of the cylinder have colours that
the first piece has in their component. -/
theorem IsGluing.hasStrandAt_left {E : ExtendedSurface} {m m' : Set (MarkedPoint C E.surface)}
    {hm : m.Finite} {hi : InjOn MarkedPoint.pt m} {hm' : m'.Finite} {hi' : InjOn MarkedPoint.pt m'}
    {A : DecoratedCobordism S ⟨E, m, hm, hi⟩}
    {N : DecoratedCobordism (⟨E, m, hm, hi⟩ : DecoratedSurface C)
      ⟨E, m', hm', hi'⟩}
    {X : DecoratedCobordism S ⟨E, m', hm', hi'⟩} (hg : A.IsGluing N X)
    (hN : N.toBordismB = BordismB.cylinder E.surface) {y : E.surface.carrier}
    (hcol : ∀ z ∈ N.graph.figure.1, z.2.2.2 = G →
      ∃ p ∈ m, p.colour = G ∧ connectedComponent p.pt =
        connectedComponent (CGP.cylinderProj E.surface (hN ▸ z.1)))
    (hX : X.HasStrandAt G y) : A.HasStrandAt G y := by
  obtain ⟨Nb, Ng, Nw⟩ := N
  dsimp only at hN
  subst hN
  obtain ⟨j₁, j₂, hj, hsupp, hfig, -⟩ := hg
  obtain ⟨r, hr, hr₁, hr₂⟩ := exists_retraction hj
  obtain ⟨z, hz, hzs, hzc, hzG⟩ := hX.exists_mem_figure
    ((hm.image MarkedPoint.pt).image (j₁ ∘ A.toBordismB.outEnd))
  have hseam : z.1 ∉ range (j₁ ∘ A.toBordismB.outEnd) := fun h =>
    hzs (fst_mem_of_mem_range_seam hj X.graph hsupp hz h)
  have hout : r (X.toBordismB.outEnd y) = A.toBordismB.outEnd y := by
    obtain ⟨ε, hε, he⟩ := hj.exists_outCollar
    have h := he (halfLineMk 0, y) (by simpa [halfLineMk] using hε)
    show r (X.toBordismB.outCollar (halfLineMk 0, y)) = _
    rw [← h, hr₂]
    show A.toBordismB.outEnd (CGP.cylinderProj E.surface
      ((BordismB.cylinder E.surface).outEnd y)) = _
    rw [CGP.cylinder_outEnd_eq, CGP.cylinderProj_cylinderPoint]
  have hrz : r z.1 ∈ connectedComponent (A.toBordismB.outEnd y) :=
    hout ▸ hr.image_connectedComponent_subset _ (mem_image_of_mem r hzc)
  rcases hfig.subset ⟨hz, hseam⟩ with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · rw [hr₁] at hrz
    exact hzG ▸ hasStrandAt_of_mem_figure hw hrz
  · rw [hr₂] at hrz
    obtain ⟨p, hp, hpG, hpw⟩ := hcol w hw hzG
    obtain ⟨h, ρ, s, hs, hmem, hρ⟩ := hasStrandAt_colour (T := ⟨E, m, hm, hi⟩) A (y := CGP.cylinderProj E.surface w.1)
      hp (by rw [← hpw]; exact mem_connectedComponent)
    exact ⟨h, ρ, s, hs, connectedComponent_eq hrz ▸ hmem, hρ.trans hpG⟩

/-- **Strands before a cap.** The strands of a gluing with a cap are strands of the first
piece. -/
theorem IsGluing.hasStrandAt_of_cap {σ : Finger.Site T} {A : DecoratedCobordism S σ.surface}
    {X : DecoratedCobordism S T} (hg : A.IsGluing σ.cap X) (hX : X.HasStrandAt G y) :
    A.HasStrandAt G y := by
  refine IsGluing.hasStrandAt_left (m := σ.surface.marks) (m' := T.marks)
    (hm := σ.surface.finite_marks) (hi := σ.surface.injOn_pt) (hm' := T.finite_marks)
    (hi' := T.injOn_pt) hg rfl (fun z hz hzG => ?_) hX
  rcases σ.figure_capGraph.subset hz with h | h
  · obtain ⟨p, hp, v, hv, hzv⟩ := mem_ribbonsOver_iff.1 h
    refine ⟨p, σ.mem_marks_surface.2 (Or.inr hp), ?_, ?_⟩
    · obtain ⟨_, -, _, -, _, rfl⟩ := hzv
      exact hzG
    · show _ = connectedComponent (CGP.cylinderProj T.surface z.1)
      rw [fst_of_mem_coreFigure hzv]
      exact congrArg connectedComponent (CGP.cylinderProj_cylinderPoint T.surface v p.pt).symm
  · obtain ⟨b, -, hzb, hzc⟩ := Finger.fst_of_mem_archBand h
    refine ⟨σ.mark true, σ.mem_marks_surface.2 (Or.inl ⟨true, rfl⟩), hzc.symm.trans hzG, ?_⟩
    show _ = connectedComponent (CGP.cylinderProj T.surface z.1)
    rw [hzb, Finger.Site.capWindow, CGP.cylinderProj_cylinderPoint]
    exact (connectedComponent_eq (σ.plane_mem_component _)).symm.trans
      (connectedComponent_eq (σ.plane_mem_component _))

end DGGPR.DecoratedCobordism

end
