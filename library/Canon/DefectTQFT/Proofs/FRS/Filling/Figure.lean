/-
The figure of a carried network near the double.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Fitted
import Canon.Lemmas.CGP.GluingExists.EndGerm
import Canon.Lemmas.RibbonGraph.NearFace

/-!
# Figures carried by fillings

A network carried by a filling has, in the open region, the figure of a drawing in the cube read
by a local diffeomorphism.  So near the double it consists of the lines of the collar over the
marks, framed by their pushed vectors and running towards the positive ones, and it comes as close
as wished to every mark.

## Main results

* `DefectTQFT.FRS.exists_endZone`, `DefectTQFT.FRS.exists_near_mark`.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR Manifold Bundle
open RibbonGraphB (level outward unitSquare openCube spaceOrientation)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {M : DecoratedCobordism DecoratedSurface.empty D.surface}
  {e : M.toBordismB.carrier → X.carrier × ℝ} {N : Network X}

/-- The velocity of the collar line of `W` over `y` at the depth `σ`, read in `X × ℝ`. -/
def collarVelocity (W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface)
    (e : W.carrier → X.carrier × ℝ) (y : D.surface.surface.carrier) (σ : ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (e ∘ W.outCollar) (halfLineMk σ, y)
    (halfLineUnit (I := 𝓡 2) (halfLineMk σ, y))

/-- The figure of the graph of `M`, read through `e`, is the figure of `N` in the open region. -/
def HasFigureOf (M : DecoratedCobordism DecoratedSurface.empty D.surface)
    (e : M.toBordismB.carrier → X.carrier × ℝ) (N : Network X) : Prop :=
  (fun z => (⟨e z.1, mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C)) '' M.graph.figure.1 =
    N.strandFigure D.height

/-- The embedding of the drawing, read in `X × ℝ`. -/
def readMap (M : DecoratedCobordism DecoratedSurface.empty D.surface)
    (e : M.toBordismB.carrier → X.carrier × ℝ) (h : M.graph.nhd.Nonempty) (x : ℝ × ℝ × ℝ) :
    X.carrier × ℝ :=
  e (M.graph.chart h x)

/-- The embedding of the drawing is a local diffeomorphism. -/
theorem chart_isLocalDiffeomorphAt (h : M.graph.nhd.Nonempty)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ M.graph.nhd) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (M.graph.chart h) x := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    ((M.graph.isOpen_nhd.eventually_mem hx).mono fun y hy =>
      (M.graph.contMDiffOn_chart h).contMDiffAt (M.graph.isOpen_nhd.mem_nhds hy)) ?_
  obtain ⟨A, hA, -⟩ := M.graph.preservesAt_chart h x hx
  exact (funext hA : ⇑A = _) ▸ A.bijective

/-- The drawing is read into the interior of the manifold. -/
theorem isInteriorPoint_chart (h : M.graph.nhd.Nonempty) {x : ℝ × ℝ × ℝ} (hx : x ∈ M.graph.nhd) :
    (𝓡∂ (2 + 1)).IsInteriorPoint (M.graph.chart h x) :=
  ((chart_isLocalDiffeomorphAt h hx).isInteriorPoint_iff (by simp)).1
    BoundarylessManifold.isInteriorPoint

/-- The reading of the drawing is smooth. -/
theorem contMDiffAt_readMap (he : D.IsConnectingManifold M.toBordismB e)
    (h : M.graph.nhd.Nonempty) {x : ℝ × ℝ × ℝ} (hx : x ∈ M.graph.nhd) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (readMap M e h) x :=
  he.contMDiff.contMDiffAt.comp x
    ((M.graph.contMDiffOn_chart h).contMDiffAt (M.graph.isOpen_nhd.mem_nhds hx))

/-- The differential of the reading. -/
theorem mfderiv_readMap (he : D.IsConnectingManifold M.toBordismB e)
    (h : M.graph.nhd.Nonempty) {x : ℝ × ℝ × ℝ} (hx : x ∈ M.graph.nhd) (v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readMap M e h) x v :
      EuclideanSpace ℝ (Fin 2) × ℝ) =
      mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e (M.graph.chart h x)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (M.graph.chart h) x v) :=
  congrArg (fun L => L v) (mfderiv_comp x (he.contMDiff.mdifferentiableAt (by simp))
    (((M.graph.contMDiffOn_chart h).contMDiffAt
      (M.graph.isOpen_nhd.mem_nhds hx)).mdifferentiableAt (by simp)))

/-- **The points of the figure** are those of the drawing in the open cube, read in `X × ℝ`. -/
theorem mem_strandFigure_iff (he : D.IsConnectingManifold M.toBordismB e)
    (hf : HasFigureOf M e N) {z : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C} :
    z ∈ N.strandFigure D.height ↔ ∃ (h : M.graph.nhd.Nonempty)
      (ρ : Fin M.graph.diagram.graph.ribbons), ∃ s ∈ Icc (0 : ℝ) 1,
      M.graph.diagram.strand ρ s ∈ openCube ∧ ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = ⟨readMap M e h (M.graph.diagram.strand ρ s),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readMap M e h)
          (M.graph.diagram.strand ρ s)
          ((a * outward (M.graph.diagram.graph.dir ρ)) • deriv (M.graph.diagram.strand ρ) s),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readMap M e h)
          (M.graph.diagram.strand ρ s)
          (b • M.graph.diagram.framing ρ s + c • deriv (M.graph.diagram.strand ρ) s),
        M.graph.diagram.colouring.ribbon ρ⟩ := by
  have hsub : ∀ ρ s, s ∈ Icc (0 : ℝ) 1 → M.graph.diagram.strand ρ s ∈ openCube →
      M.graph.diagram.strand ρ s ∈ M.graph.nhd := fun ρ s hs hc =>
    M.graph.support_subset_nhd ⟨Or.inl (mem_iUnion.2 ⟨ρ, mem_image_of_mem _ hs⟩), hc⟩
  rw [← hf]
  by_cases hne : M.graph.nhd.Nonempty
  · rw [show M.graph.figure = _ from iSup_pos hne]
    constructor
    · rintro ⟨_, ⟨⟨_, τ, ν, col⟩, ⟨⟨ρ, s, hs, a, ha, b, hb, c, heq⟩, hc⟩, rfl⟩, rfl⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      exact ⟨hne, ρ, s, hs, hc, a, ha, b, hb, c,
        Network.figurePoint_ext rfl (mfderiv_readMap he hne (hsub ρ s hs hc) _).symm
          (mfderiv_readMap he hne (hsub ρ s hs hc) _).symm⟩
    · rintro ⟨_, ρ, s, hs, hc, a, ha, b, hb, c, rfl⟩
      exact ⟨_, ⟨_, ⟨⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, hc⟩, rfl⟩,
        Network.figurePoint_ext rfl (mfderiv_readMap he hne (hsub ρ s hs hc) _).symm
          (mfderiv_readMap he hne (hsub ρ s hs hc) _).symm⟩
  · rw [show M.graph.figure = _ from iSup_neg hne]
    constructor
    · rintro ⟨_, hz, -⟩
      exact hz.elim
    · rintro ⟨h, -⟩
      exact (hne h).elim

/-- The graph has no point on the bottom face. -/
theorem bottom_pts_eq_empty : M.graph.bottom.pts = ∅ :=
  eq_empty_of_forall_notMem fun a ha => (M.graph.bottom_end a ha).elim fun _ hp => hp.1.elim

/-- A ribbon leaves the open cube only at the top face. -/
theorem strand_top_of_notMem_openCube {ρ : Fin M.graph.diagram.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hc : M.graph.diagram.strand ρ s ∉ openCube) :
    (M.graph.diagram.strand ρ s).2.2 = 1 := by
  obtain ⟨b, hb, rfl⟩ : ∃ b, M.graph.diagram.graph.IsFree (ρ, b) ∧ s = level b := by
    by_contra hne
    exact hc (M.graph.diagram.strand_mem_openCube ρ s hs fun b hb hsb => hne ⟨b, hb, hsb⟩)
  obtain ⟨top, a, ha, -, -, hend, -, -⟩ := M.graph.diagram.free_end (ρ, b) hb
  cases top
  · rw [if_neg (by simp), bottom_pts_eq_empty] at ha
    exact ha.elim
  · rw [show M.graph.diagram.strand ρ (level b) = _ from hend]
    simp [level]

/-- **The collar read from the graph**: near a point of the top face the reading of the drawing
runs along the collar line of a mark, its vectors those of the collar. -/
theorem exists_verticalRead (he : D.IsConnectingManifold M.toBordismB e)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {m : MarkedPoint C D.surface.surface}
    {h : M.graph.nhd.Nonempty}
    (hP : IsProductEnd M.toBordismB.outCollar M.graph.nhd (M.graph.chart h) true a m) {η₀ : ℝ}
    (hη₀ : 0 < η₀) :
    ∃ (η : ℝ) (κ : ℝ → ℝ), η ∈ Ioc (0 : ℝ) 1 ∧ η ≤ η₀ ∧
      (∀ ε > 0, ∃ z ∈ Ioo (1 - η) 1, κ z < ε) ∧
      ∀ z ∈ Ioo (1 - η) 1, ((a.1.1, a.1.2, z) : ℝ × ℝ × ℝ) ∈ M.graph.nhd ∧ 0 < κ z ∧
        deriv κ z < 0 ∧
        readMap M e h (a.1.1, a.1.2, z) =
          e (M.toBordismB.outCollar (halfLineMk (κ z), m.pt)) ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readMap M e h) (a.1.1, a.1.2, z)
          ((0 : ℝ), (0 : ℝ), (1 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) =
          deriv κ z • collarVelocity M.toBordismB e m.pt (κ z) ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readMap M e h) (a.1.1, a.1.2, z)
          (a.2.1.1, a.2.1.2, (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) =
          pushedVec M.toBordismB e m (κ z) := by
  obtain ⟨-, -, g, k, U, δ, hU, haU, hδ, hk, hk01, hlim, hg, hdg, hq⟩ := hP
  have hbij : ∀ x ∈ M.graph.nhd, Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (M.graph.chart h) x) := fun x hx => by
    obtain ⟨A, hA, -⟩ := M.graph.preservesAt_chart h x hx
    exact (funext hA : ⇑A = _) ▸ A.injective
  obtain ⟨η, κ, hη, hη', hgs, -, -, hκ, hκpos, hκd, hκsmall, hprod⟩ :=
    CGP.exists_height_of_product hU haU hδ hk hk01 hlim hq
      M.toBordismB.isLocalDiffeomorph_outCollar M.toBordismB.injective_outCollar
      M.graph.isOpen_nhd (M.graph.contMDiffOn_chart h) hbij (M.graph.injOn_chart h) hη₀
  have hnear : ∀ z, z ∈ CGP.nearLevel true η ↔ z ∈ Ioo (1 - η) 1 := fun z => by
    rw [CGP.mem_nearLevel_iff, if_pos rfl]
    exact ⟨fun hz => ⟨hz.2.2, hz.2.1⟩,
      fun hz => ⟨by linarith [hz.1, hη.2], hz.2, hz.1⟩⟩
  refine ⟨η, κ, hη, hη', fun ε hε => ?_, fun z hz => ?_⟩
  · obtain ⟨z, hz, hlt⟩ := hκsmall ε hε
    exact ⟨z, (hnear z).1 hz, hlt⟩
  have hz' := (hnear z).2 hz
  obtain ⟨hmem, hval⟩ := hprod a.1 haU z hz'
  rw [hg] at hval
  have hd : deriv κ z < 0 := by simpa [outward] using hκd z hz'
  refine ⟨hmem, hκpos z hz', hd, congrArg e hval, ?_, ?_⟩
  · -- along the vertical line
    set L : EuclideanHalfSpace 1 × D.surface.surface.carrier → X.carrier × ℝ :=
      e ∘ M.toBordismB.outCollar
    have hL : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ L :=
      he.contMDiff.comp M.toBordismB.isLocalDiffeomorph_outCollar.contMDiff
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 2))
        (fun t => (halfLineMk (κ t), m.pt)) z
        (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).prod 0).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv κ z))) :=
      ((hasMFDerivWithinAt_halfLineMk_prod (I := 𝓡 2) (hκpos z hz').le m.pt).hasMFDerivAt
        (Ici_mem_nhds (hκpos z hz'))).comp z
        (hasMFDerivAt_iff_hasFDerivAt.2 (((hκ.contDiffAt ((CGP.isOpen_nearLevel true η).mem_nhds
          hz')).differentiableAt (by simp)).hasDerivAt.hasFDerivAt))
    have h2 := (hL.mdifferentiableAt (by simp) (x := (halfLineMk (κ z), m.pt))).hasMFDerivAt.comp
      z h1
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun t => (a.1.1, a.1.2, t)) z
        ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_const a.1.1 z).prodMk
        ((hasFDerivAt_const a.1.2 z).prodMk (hasFDerivAt_id z)))
    have h4 := ((contMDiffAt_readMap he h hmem).mdifferentiableAt (by simp)).hasMFDerivAt.comp z h3
    have hev : (readMap M e h ∘ fun t => ((a.1.1, a.1.2, t) : ℝ × ℝ × ℝ)) =ᶠ[𝓝 z]
        L ∘ fun t => (halfLineMk (κ t), m.pt) := by
      filter_upwards [(CGP.isOpen_nearLevel true η).mem_nhds hz'] with t ht
      exact congrArg e ((hprod a.1 haU t ht).2.trans (by rw [hg]))
    refine (congrArg (fun T => T (1 : ℝ))
      (hasMFDerivAt_unique h4 (h2.congr_of_eventuallyEq hev))).trans ?_
    let dL : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) L (halfLineMk (κ z), m.pt)
    refine (congrArg dL ?_).trans (dL.map_smul (deriv κ z)
      ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), 0))
    show ((((1 : ℝ) • deriv κ z)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
      (0 : EuclideanSpace ℝ (Fin 2))) = _
    simp [Prod.smul_mk]
  · -- across it
    set σ := halfLineMk (κ z)
    set c : D.surface.surface.carrier → M.toBordismB.carrier :=
      fun y => M.toBordismB.outCollar (σ, y)
    have hc : ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ c :=
      M.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.comp
        (contMDiff_const.prodMk contMDiff_id)
    have hgd := (hgs.contMDiffAt (hU.mem_nhds haU)).mdifferentiableAt (by simp)
    have h1 := (hc.mdifferentiableAt (by simp) (x := g a.1)).hasMFDerivAt.comp a.1
      hgd.hasMFDerivAt
    have h2 := (he.contMDiff.mdifferentiableAt (by simp) (x := c (g a.1))).hasMFDerivAt.comp a.1 h1
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun q => (q.1, q.2, z)) a.1
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ))) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_fst).prodMk
        ((hasFDerivAt_snd).prodMk (hasFDerivAt_const z a.1)))
    have h4 := ((contMDiffAt_readMap he h hmem).mdifferentiableAt (by simp)).hasMFDerivAt.comp a.1
      h3
    have hev : (readMap M e h ∘ fun q : ℝ × ℝ => ((q.1, q.2, z) : ℝ × ℝ × ℝ)) =ᶠ[𝓝 a.1]
        e ∘ c ∘ g := by
      filter_upwards [hU.mem_nhds haU] with q hqU
      exact congrArg e (hprod q hqU z hz').2
    refine (congrArg (fun T => T a.2.1) 
      (hasMFDerivAt_unique h4 (h2.congr_of_eventuallyEq hev))).trans ?_
    show mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e (c (g a.1))
      (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) c (g a.1) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 a.2.1)) = _
    rw [hdg, hg]
    rfl

/-- A vertical point of the drawing near the top face, read in `X × ℝ`. -/
theorem exists_vertical_germs :
    ∃ η > (0 : ℝ), η ≤ 1 / 2 ∧
      (∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, M.graph.diagram.strand ρ s ∈ openCube →
        η ≤ (M.graph.diagram.strand ρ s).2.2) ∧
      (∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, M.graph.diagram.strand ρ s ∈ openCube →
        1 - η < (M.graph.diagram.strand ρ s).2.2 → M.graph.diagram.IsVerticalAt true ρ s) ∧
      (∀ a ∈ M.graph.top.pts, ∀ z ∈ Ioo (1 - η) 1, ∃ ρ, ∃ s ∈ Ioo (0 : ℝ) 1,
        M.graph.diagram.strand ρ s = (a.1.1, a.1.2, z)) := by
  obtain ⟨η₁, hη₁, hvert, -, hcov⟩ := M.graph.diagram.exists_nearFace true
  obtain ⟨η₂, hη₂, hvert', -, -⟩ := M.graph.diagram.exists_nearFace false
  set η := min (min η₁ η₂) (1 / 2)
  have hη : 0 < η := lt_min (lt_min hη₁.1 hη₂.1) (by norm_num)
  have hle₁ : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₂ : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨η, hη, min_le_right _ _, fun ρ s hs hc => ?_, fun ρ s hs hc hlt => ?_,
    fun a ha z hz => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨a, ha, -⟩ := hvert' ρ s hs hc (by
      simp only [RibbonGraphB.Diagram.depth, outward, level, Bool.false_eq_true, if_false]
      linarith)
    rw [if_neg (by simp), bottom_pts_eq_empty] at ha
    exact ha.elim
  · exact hvert ρ s hs hc (by
      simp only [RibbonGraphB.Diagram.depth, outward, level, if_true]
      linarith)
  · obtain ⟨ρ, s, hs, hρ⟩ := hcov a (by rwa [if_pos rfl]) (1 - z)
      ⟨by linarith [hz.2], by linarith [hz.1]⟩
    exact ⟨ρ, s, hs, hρ.trans (by simp [outward, level])⟩

/-- **Near the double the figure consists of collar lines** of the marks, running towards the
positive ones and framed on the side of the pushed vectors. -/
theorem exists_endZone (he : D.IsConnectingManifold M.toBordismB e) (hf : HasFigureOf M e N) :
    ∃ Ω : Set (X.carrier × ℝ), IsOpen Ω ∧ range D.incl ⊆ Ω ∧
      ∀ z ∈ N.strandFigure D.height, z.1 ∈ Ω → ∃ m ∈ D.surface.marks, ∃ σ > (0 : ℝ),
        z.2.2.2 = m.colour ∧ z.1 = e (M.toBordismB.outCollar (halfLineMk σ, m.pt)) ∧
        ∃ κ β γ : ℝ, 0 < (if m.positive then -κ else κ) ∧ 0 < β ∧
          (z.2.1 : EuclideanSpace ℝ (Fin 2) × ℝ) = κ • collarVelocity M.toBordismB e m.pt σ ∧
          (z.2.2.1 : EuclideanSpace ℝ (Fin 2) × ℝ) = β • pushedVec M.toBordismB e m σ +
            γ • collarVelocity M.toBordismB e m.pt σ := by
  classical
  by_cases hne : M.graph.nhd.Nonempty
  swap
  · exact ⟨univ, isOpen_univ, subset_univ _, fun z hz =>
      (hne ((mem_strandFigure_iff he hf).1 hz).1).elim⟩
  obtain ⟨η₀, hη₀, hη₀2, hlow, hvert, -⟩ := exists_vertical_germs (M := M)
  have hgerm : ∀ a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool, a ∈ M.graph.top.pts →
      ∃ m ∈ D.surface.marks, a.2.2.1 = m.colour ∧ a.2.2.2 = m.positive ∧
      ∃ (η : ℝ) (κ : ℝ → ℝ), 0 < η ∧ η ≤ η₀ ∧ ∀ z ∈ Ioo (1 - η) 1,
        ((a.1.1, a.1.2, z) : ℝ × ℝ × ℝ) ∈ M.graph.nhd ∧ 0 < κ z ∧ deriv κ z < 0 ∧
        readMap M e hne (a.1.1, a.1.2, z) =
          e (M.toBordismB.outCollar (halfLineMk (κ z), m.pt)) ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readMap M e hne) (a.1.1, a.1.2, z)
          ((0 : ℝ), (0 : ℝ), (1 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) =
          deriv κ z • collarVelocity M.toBordismB e m.pt (κ z) ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readMap M e hne) (a.1.1, a.1.2, z)
          (a.2.1.1, a.2.1.2, (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) =
          pushedVec M.toBordismB e m (κ z) := fun a ha => by
    obtain ⟨m, hm, h, hP⟩ := M.graph.top_end a ha
    obtain ⟨η, κ, hη, hle, -, hall⟩ := exists_verticalRead he hP hη₀
    exact ⟨m, hm, hP.1, hP.2.1, η, κ, hη.1, hle, hall⟩
  choose mk hmk hcol hpos η κ hη hle hall using hgerm
  obtain ⟨ε, hεall, hε, hεη⟩ := ((eventually_all_finite M.graph.top.finite).2
    (fun a ha => show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ h : a ∈ M.graph.top.pts, ε < η a h from
      nhdsWithin_le_nhds ((eventually_lt_nhds (hη a ha)).mono fun ε hε _ => hε))
    |>.and ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (nhdsWithin_le_nhds (eventually_lt_nhds hη₀)))).exists
  set S : Fin M.graph.diagram.graph.ribbons → Set ℝ := fun ρ =>
    {s ∈ Icc (0 : ℝ) 1 | (M.graph.diagram.strand ρ s).2.2 ≤ 1 - ε}
  have hS : ∀ ρ, ∀ s ∈ S ρ, M.graph.diagram.strand ρ s ∈ openCube := fun ρ s hs => by
    by_contra hc
    have := strand_top_of_notMem_openCube hs.1 hc
    have h2 := hs.2
    rw [this] at h2
    linarith [show (0 : ℝ) < ε from hε]
  set K : Set (X.carrier × ℝ) := ⋃ ρ, (fun s => readMap M e hne (M.graph.diagram.strand ρ s)) '' S ρ
  have hnhd : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, M.graph.diagram.strand ρ s ∈ openCube →
      M.graph.diagram.strand ρ s ∈ M.graph.nhd := fun ρ s hs hc =>
    M.graph.support_subset_nhd ⟨Or.inl (mem_iUnion.2 ⟨ρ, mem_image_of_mem _ hs⟩), hc⟩
  have hK : IsCompact K := isCompact_iUnion fun ρ => by
    have hSc : IsCompact (S ρ) := isCompact_Icc.inter_right (isClosed_le
      (continuous_snd.snd.comp (M.graph.diagram.strand_contDiff ρ).continuous) continuous_const)
    exact hSc.image_of_continuousOn fun s hs =>
      ((contMDiffAt_readMap he hne (hnhd ρ s hs.1 (hS ρ s hs))).continuousAt.comp
        (M.graph.diagram.strand_contDiff ρ).continuous.continuousAt).continuousWithinAt
  refine ⟨Kᶜ, hK.isClosed.isOpen_compl, ?_, fun z hz hzK => ?_⟩
  · rintro _ ⟨x, rfl⟩ hx
    obtain ⟨ρ, s, hs, hsx⟩ := mem_iUnion.1 hx
    have hint := isInteriorPoint_chart hne (hnhd ρ s hs.1 (hS ρ s hs))
    exact Double.IsConnectingManifold.not_isInteriorPoint_outEnd (W := M.toBordismB) x
      ((he.injective (hsx.trans (he.outEnd x).symm)) ▸ hint)
  obtain ⟨_, ρ, s, hs, hc, a₀, ha₀, b₀, hb₀, c₀, rfl⟩ := (mem_strandFigure_iff he hf).1 hz
  have htop : 1 - ε < (M.graph.diagram.strand ρ s).2.2 := lt_of_not_ge fun hle =>
    hzK (mem_iUnion.2 ⟨ρ, s, ⟨hs, hle⟩, rfl⟩)
  obtain ⟨a, ha, hx₁, hx₂, hfr, hcl, kd, hkd, hsign⟩ := hvert ρ s hs hc (by linarith)
  rw [if_pos rfl] at ha
  set zc := (M.graph.diagram.strand ρ s).2.2
  have hx : M.graph.diagram.strand ρ s = (a.1.1, a.1.2, zc) := Prod.ext hx₁ (Prod.ext hx₂ rfl)
  obtain ⟨-, hκ, hκ', hread, hvel, hpush⟩ := hall a ha zc
    ⟨by linarith [hεall a ha ha], hc.2.2⟩
  refine ⟨mk a ha, hmk a ha, κ a ha zc, hκ, hcl.trans (hcol a ha),
    (congrArg (readMap M e hne) hx).trans hread, ?_⟩
  let dE : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readMap M e hne) (a.1.1, a.1.2, zc)
  set o := outward (M.graph.diagram.graph.dir ρ)
  refine ⟨a₀ * o * kd * deriv (κ a ha) zc, b₀, c₀ * kd * deriv (κ a ha) zc, ?_, hb₀, ?_, ?_⟩
  · rw [← hpos a ha]
    have h1 : 0 < a₀ * -deriv (κ a ha) zc := mul_pos ha₀ (neg_pos.2 hκ')
    by_cases hp : a.2.2.2 = true
    · rw [if_pos hp] at hsign ⊢
      rw [one_mul] at hsign
      nlinarith [mul_pos h1 hsign]
    · rw [if_neg hp] at hsign ⊢
      nlinarith [mul_pos h1 hsign]
  · show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readMap M e hne)
      (M.graph.diagram.strand ρ s) ((a₀ * o) • deriv (M.graph.diagram.strand ρ) s) = _
    rw [hkd, hx]
    show dE ((a₀ * o) • ((0 : ℝ), (0 : ℝ), kd)) = _
    rw [show ((0 : ℝ), (0 : ℝ), kd) = kd • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, smul_smul,
      map_smul, show dE ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = _ from hvel, smul_smul]
  · show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readMap M e hne)
      (M.graph.diagram.strand ρ s)
      (b₀ • M.graph.diagram.framing ρ s + c₀ • deriv (M.graph.diagram.strand ρ) s) = _
    rw [hkd, hfr, hx]
    show dE (b₀ • (a.2.1.1, a.2.1.2, (0 : ℝ)) + c₀ • ((0 : ℝ), (0 : ℝ), kd)) = _
    rw [map_add, map_smul, show dE (a.2.1.1, a.2.1.2, (0 : ℝ)) = _ from hpush,
      show ((0 : ℝ), (0 : ℝ), kd) = kd • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, smul_smul,
      map_smul, show dE ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = _ from hvel, smul_smul]

/-- **The figure comes as close as wished to every mark.** -/
theorem exists_near_mark (he : D.IsConnectingManifold M.toBordismB e) (hf : HasFigureOf M e N)
    {m : MarkedPoint C D.surface.surface} (hm : m ∈ D.surface.marks) {Ω : Set (X.carrier × ℝ)}
    (hΩ : Ω ∈ 𝓝 (D.incl m.pt)) : ∃ z ∈ N.strandFigure D.height, z.1 ∈ Ω := by
  obtain ⟨a, ha, h, hP⟩ := M.graph.marks_top m hm
  obtain ⟨η₀, hη₀, hη₀2, -, -, hcov⟩ := exists_vertical_germs (M := M)
  obtain ⟨η, κ, hη, hle, hsmall, hall⟩ := exists_verticalRead he hP hη₀
  have hcont : ContinuousAt (fun σ => e (M.toBordismB.outCollar (halfLineMk σ, m.pt))) 0 :=
    (he.contMDiff.continuous.comp
      (M.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      (continuous_halfLineMk.prodMk continuous_const))).continuousAt
  have h0 : e (M.toBordismB.outCollar (halfLineMk 0, m.pt)) = D.incl m.pt := he.outEnd m.pt
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds (h0.symm ▸ hΩ))
  obtain ⟨z, hz, hzε⟩ := hsmall ε hε
  obtain ⟨-, hκ, -, hread, -, -⟩ := hall z hz
  obtain ⟨ρ, s, hs, hρ⟩ := hcov a ha z ⟨by linarith [hz.1], hz.2⟩
  have hc : M.graph.diagram.strand ρ s ∈ openCube :=
    M.graph.diagram.strand_mem_openCube ρ s (Ioo_subset_Icc_self hs) fun b _ hsb => by
      rw [hsb] at hs
      cases b <;> simp [level] at hs
  refine ⟨_, (mem_strandFigure_iff he hf).2
    ⟨h, ρ, s, Ioo_subset_Icc_self hs, hc, 1, one_pos, 1, one_pos, 0, rfl⟩, ?_⟩
  show readMap M e h (M.graph.diagram.strand ρ s) ∈ Ω
  rw [hρ, hread]
  exact hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hκ])

end DefectTQFT.FRS

end
