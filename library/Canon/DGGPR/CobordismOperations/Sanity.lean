/-
Tests for the operations on decorated cobordisms coloured by a category.
-/
import Canon.Bordism.Extended.Sanity
import Canon.Bordism.Lagrangian.Sanity
import Canon.CGP.DecoratedSurface.Sanity
import Canon.DGGPR.CobordismOperations
import Canon.DGGPR.DecoratedCobordism.Sanity
import Canon.LinearAlgebra.MaslovIndex.Sanity
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.CGP.CylinderNecessary
import Canon.Lemmas.CGP.EmptyUnion
import Canon.Lemmas.DGGPR.CylinderDirection
import Canon.Lemmas.DGGPR.LawsHold
import Canon.Lemmas.DGGPR.MappingCylinder
import Canon.Lemmas.DGGPR.PlainCobordism

/-!
# Tests for the operations on decorated cobordisms

The colours are the weight modules of the unrolled quantum group at `r = 2`.

* Gluing: empty cobordisms add their weights; along the torus three different Lagrangian lines
  shift the weight by one; a round unknot glued to the empty cobordism keeps its colour.
  Composites exist, identity cylinders are neutral up to diffeomorphism, also through marked
  points, and composition is associative.  A composite has no further ribbons in the middle surface.
* Disjoint union: the weights add and the colours are those of both pieces, as for two unknots
  of different colours; the union with the graph of the second piece alone fails, and the
  exchange of two copies of a surface is no disjoint union.
* Mapping cylinders: the empty cobordism is the identity exactly for the weight `0`; a sphere with
  two marked points has a cylinder with ribbons ending at both; every isomorphism has a cylinder,
  the Dehn twist one that is none of the inverse twist, an exchange one that is no identity;
  ribbons run downwards over negative marks and keep the framing.
* Two Lagrangian subspaces of one surface, marked or not, are joined by the cylinder of the
  identity of weight `0`; two such cylinders compose to the identity when they return to the
  first subspace, and along the torus to a cylinder of weight `1` when they pass on to a third.
-/

noncomputable section

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory QuantumGroup.UnrolledSl2
open RibbonGraphB Set DGGPR.DecoratedCobordism

namespace DGGPR.CobordismOperationsTest

/-- An empty set is the union of the images of two empty sets. -/
theorem eq_union_image_of_empty {α β γ : Type*} {A : Set α} {B : Set β} {D : Set γ} (hA : A = ∅)
    (hB : B = ∅) (hD : D = ∅) (f : β → α) (g : γ → α) : A = f '' B ∪ g '' D := by
  subst hA hB hD
  simp

/-- Cylinders without ribbons over one surface compose to the cylinder whose weight is the sum
less the Maslov index of the three Lagrangian subspaces. -/
theorem isGluing_plainCylinder_iff (F : BordismB.ClosedOrientedManifold 2)
    {L₁ L₂ L₃ : Submodule ℝ (singularCohomologyB ℝ F.carrier ℝ 1)} (h₁ : F.IsLagrangianB L₁)
    (h₂ : F.IsLagrangianB L₂) (h₃ : F.IsLagrangianB L₃)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ F.carrier ℝ 1)}
    (hβ : F.IsCupPairing (p := 1) (q := 1) ℝ β) (n₁ n₂ n : ℤ) :
    (plain (S := DecoratedSurface.ofExtended (C := WeightModuleB 2) ⟨F, L₁, h₁⟩)
        (S' := DecoratedSurface.ofExtended ⟨F, L₂, h₂⟩) rfl rfl (BordismB.cylinder F) n₁).IsGluing
      (plain (S' := DecoratedSurface.ofExtended ⟨F, L₃, h₃⟩) rfl rfl (BordismB.cylinder F) n₂)
      (plain rfl rfl (BordismB.cylinder F) n) ↔
      n = n₁ + n₂ - β.maslovIndexB L₁ L₂ L₃ := by
  constructor
  · rintro ⟨j₁, j₂, -, -, -, -, β', hβ', hw⟩
    have e := (BordismB.ClosedOrientedManifold.existsUnique_isCupPairing (p := 1) (q := 1) F
      ℝ).unique hβ' hβ
    subst e
    have e1 : (BordismB.cylinder F).pushLagrangian L₁ = L₁ := cylinder_pushLagrangian _ _
    have e2 : (BordismB.cylinder F).pullLagrangian L₃ = L₃ := cylinder_pullLagrangian _ _
    calc n = n₁ + n₂ - β'.maslovIndexB ((BordismB.cylinder F).pushLagrangian L₁) L₂
          ((BordismB.cylinder F).pullLagrangian L₃) := hw
      _ = n₁ + n₂ - β'.maslovIndexB L₁ L₂ L₃ :=
        congrArg (n₁ + n₂ - ·) (congrArg₂ (fun A B => β'.maslovIndexB A L₂ B) e1 e2)
  · intro hn
    obtain ⟨j₁, j₂, hj⟩ := BordismB.exists_isGluing_self_cylinder (BordismB.cylinder F)
    refine ⟨j₁, j₂, hj, ?_, ?_, ?_, β, hβ, ?_⟩
    · exact eq_union_image_of_empty (CobordismGraph.support_withoutRibbons rfl rfl _)
        (CobordismGraph.support_withoutRibbons rfl rfl _)
        (CobordismGraph.support_withoutRibbons rfl rfl _) _ _
    · refine eq_union_image_of_empty (Set.eq_empty_of_forall_notMem fun z hz => ?_)
        (congrArg Prod.fst (CobordismGraph.figure_withoutRibbons rfl rfl _))
        (congrArg Prod.fst (CobordismGraph.figure_withoutRibbons rfl rfl _)) _ _
      exact ((congrArg Prod.fst (CobordismGraph.figure_withoutRibbons rfl rfl _)).le hz.1 :
        z ∈ (∅ : Set _))
    · exact eq_union_image_of_empty
        (congrArg Prod.snd (CobordismGraph.figure_withoutRibbons rfl rfl _))
        (congrArg Prod.snd (CobordismGraph.figure_withoutRibbons rfl rfl _))
        (congrArg Prod.snd (CobordismGraph.figure_withoutRibbons rfl rfl _)) _ _
    · have e1 : (BordismB.cylinder F).pushLagrangian L₁ = L₁ := cylinder_pushLagrangian _ _
      have e2 : (BordismB.cylinder F).pullLagrangian L₃ = L₃ := cylinder_pullLagrangian _ _
      calc n = n₁ + n₂ - β.maslovIndexB L₁ L₂ L₃ := hn
        _ = n₁ + n₂ - β.maslovIndexB ((BordismB.cylinder F).pushLagrangian L₁) L₂
              ((BordismB.cylinder F).pullLagrangian L₃) := by rw [e1, e2]

/-- The three lines of the first winding class, of the second and of their sum shift the weight
of a composite along the torus by `1`. -/
theorem isGluing_torusCylinder_iff (n₁ n₂ n : ℤ) :
    (torusCylinder (C := WeightModuleB 2) (Manifold.FlatTorus.windingClassOne_ne_zero ℝ)
        (Manifold.FlatTorus.windingClassTwo_ne_zero ℝ) n₁).IsGluing
      (torusCylinder (Manifold.FlatTorus.windingClassTwo_ne_zero ℝ) CGP.windingClassSum_ne_zero n₂)
      (torusCylinder (Manifold.FlatTorus.windingClassOne_ne_zero ℝ) CGP.windingClassSum_ne_zero n) ↔
      n = n₁ + n₂ + 1 := by
  refine (isGluing_plainCylinder_iff flatTorus _ _ _
    (isIntersectionForm_flatTorus_periodForm ℝ) n₁ n₂ n).trans ?_
  have hμ : (Manifold.FlatTorus.periodForm ℝ).maslovIndexB
      (ℝ ∙ Manifold.FlatTorus.windingClassOne ℝ) (ℝ ∙ Manifold.FlatTorus.windingClassTwo ℝ)
      (ℝ ∙ (Manifold.FlatTorus.windingClassOne ℝ + Manifold.FlatTorus.windingClassTwo ℝ)) = -1 :=
    LinearMap.BilinForm.maslovIndex_span_singleton _ (Manifold.FlatTorus.periodForm_self ℝ)
      (Manifold.FlatTorus.periodForm_windingClassOne_windingClassTwo ℝ)
  constructor
  · intro h
    rw [h]
    erw [hμ]
    ring
  · intro h
    erw [hμ]
    rw [h]
    ring

/-- A cobordism of the empty surface glued to an empty cobordism keeps its manifold and graph,
and the weights add. -/
theorem isGluing_empty_right
    (M : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface (WeightModuleB 2))
      DecoratedSurface.empty) (m : ℤ) :
    M.IsGluing (empty m) ⟨M.toBordismB, M.graph, M.weight + m⟩ := by
  have hM : (empty (C := WeightModuleB 2) m).graph.figure = (∅, ∅) :=
    CobordismGraph.figure_withoutRibbons rfl rfl _
  have hs : (empty (C := WeightModuleB 2) m).graph.support = ∅ :=
    CobordismGraph.support_withoutRibbons rfl rfl _
  obtain ⟨β, hβ, -⟩ := (DecoratedSurface.empty : DecoratedSurface (WeightModuleB 2)).surface
    |>.exists_isIntersectionForm_isLagrangian_of_isEmpty ⊥
  refine ⟨id, fun w => isEmptyElim w, ?_, ?_, ?_, ?_, β, hβ, ?_⟩
  · exact BordismB.IsGluing.mk continuous_id (continuous_of_const fun w => isEmptyElim w)
      Function.injective_id (fun w => isEmptyElim w) (by simp)
      (fun _ w => isEmptyElim w)
      (fun w _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph w)
      (fun w _ => M.toBordismB.orientation.preservesAt_id w)
      (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun y => isEmptyElim y)
      ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
  · simp only [hs, image_empty, union_empty, image_id]
  · simp only [hM, range_eq_empty, mem_empty_iff_false, not_false_eq_true, and_true]
    rw [BordismFigure.map_id_eq]
    simp [BordismFigure.map]
  · simp only [hM]
    rw [BordismFigure.map_id_eq]
    simp [BordismFigure.map]
  · have hsub := CGP.DecoratedCobordism.subsingleton_singularCohomology_surface
      (CGP.DecoratedSurface.empty 2)
    have hsub' : Subsingleton (singularCohomologyB ℝ
        (DecoratedSurface.empty : DecoratedSurface (WeightModuleB 2)).surface.carrier ℝ 1) := hsub
    rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero]
    rfl

/-- A round unknot followed by the empty cobordism is the round unknot of the same colour with
the sum of the weights. -/
theorem isGluing_roundUnknot_empty_iff (Z Y : WeightModuleB 2) (d : Bool) (n m k : ℤ) :
    (roundUnknot Z d n).IsGluing (empty m) (roundUnknot Y d k) ↔ Y = Z ∧ k = n + m := by
  constructor
  · rintro ⟨j₁, j₂, -, -, hfig, -, β, -, hw⟩
    have hsub := CGP.DecoratedCobordism.subsingleton_singularCohomology_surface
      (CGP.DecoratedSurface.empty 2)
    have hsub' : Subsingleton (singularCohomologyB ℝ
        (DecoratedSurface.empty : DecoratedSurface (WeightModuleB 2)).surface.carrier ℝ 1) := hsub
    rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero] at hw
    refine ⟨?_, hw⟩
    have h1 := congrArg (fun A => (fun z => z.2.2.2) '' A) hfig
    have hr : range (j₁ ∘ (roundUnknot Z d n).toBordismB.outEnd) = ∅ :=
      range_eq_empty _
    have hM : (empty (C := WeightModuleB 2) m).graph.figure = (∅, ∅) :=
      CobordismGraph.figure_withoutRibbons rfl rfl _
    simp only [hr, mem_empty_iff_false, not_false_eq_true, and_true, ofPred_mem_eq, hM,
      BordismFigure.map, image_empty, union_empty, image_image] at h1
    rw [colours_roundUnknot, colours_roundUnknot] at h1
    exact singleton_eq_singleton_iff.1 h1
  · rintro ⟨rfl, rfl⟩
    exact isGluing_empty_right _ m

/-- Two empty cobordisms compose by adding their weights. -/
theorem isGluing_empty_iff (n₁ n₂ n : ℤ) :
    (empty (C := WeightModuleB 2) n₁).IsGluing (empty n₂) (empty n) ↔ n = n₁ + n₂ := by
  constructor
  · rintro ⟨j₁, j₂, -, -, -, -, β, -, hw⟩
    have hsub := CGP.DecoratedCobordism.subsingleton_singularCohomology_surface
      (CGP.DecoratedSurface.empty 2)
    have hsub' : Subsingleton (singularCohomologyB ℝ
        (DecoratedSurface.empty : DecoratedSurface (WeightModuleB 2)).surface.carrier ℝ 1) := hsub
    rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero] at hw
    exact hw
  · intro hn
    obtain ⟨j₁, j₂, hj, hs, h1, h2, c, hc⟩ :=
      CGP.DecoratedCobordism.isGluing_empty (r := 2) n₁ n₂
    obtain ⟨β, hβ, -⟩ := (DecoratedSurface.empty : DecoratedSurface (WeightModuleB 2)).surface
      |>.exists_isIntersectionForm_isLagrangian_of_isEmpty ⊥
    refine ⟨j₁, j₂, hj, Subsingleton.elim _ _, ?_, ?_, β, hβ, ?_⟩
    · ext z
      exact isEmptyElim z.1
    · ext w
      exact isEmptyElim (w.1 ⟨(0, 0), by simp [unitSquare]⟩)
    · have hsub := CGP.DecoratedCobordism.subsingleton_singularCohomology_surface
        (CGP.DecoratedSurface.empty 2)
      have hsub' : Subsingleton (singularCohomologyB ℝ
          (DecoratedSurface.empty : DecoratedSurface (WeightModuleB 2)).surface.carrier ℝ 1) :=
        hsub
      rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero]
      exact hn

/-- The graph of a composite is joined at the marked points of the middle surface. -/
theorem mem_support_of_isGluing {S S' S'' : DecoratedSurface (WeightModuleB 2)}
    {M₁ : DecoratedCobordism S S'} {M₂ : DecoratedCobordism S' S''}
    {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X) :
    ∃ (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
      ∀ p ∈ S'.marks, j₁ (M₁.toBordismB.outEnd p.pt) = j₂ (M₂.toBordismB.inEnd p.pt) ∧
        j₁ (M₁.toBordismB.outEnd p.pt) ∈ X.graph.support := by
  obtain ⟨j₁, j₂, hj, hsupp, -⟩ := h
  refine ⟨j₁, j₂, fun p hp => ⟨(hj.eq_iff _ _).2 ⟨p.pt, rfl, rfl⟩, ?_⟩⟩
  rw [hsupp]
  exact Or.inl ⟨_, Or.inr ⟨p.pt, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩

/-- The coupons of a composite are those of both pieces, coloured by the same morphisms. -/
theorem couponColours_of_isGluing {S S' S'' : DecoratedSurface (WeightModuleB 2)}
    {M₁ : DecoratedCobordism S S'} {M₂ : DecoratedCobordism S' S''}
    {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X) :
    Prod.snd '' X.graph.figure.2 =
      Prod.snd '' M₁.graph.figure.2 ∪ Prod.snd '' M₂.graph.figure.2 := by
  obtain ⟨j₁, j₂, -, -, -, h2, -⟩ := h
  rw [h2]
  simp only [BordismFigure.map, image_union, image_image]

/-- A composite of two cobordisms without ribbons and coupons has no ribbon either: none may lie in
the middle surface. -/
theorem figure_eq_empty_of_isGluing {S S' S'' : DecoratedSurface (WeightModuleB 2)}
    {M₁ : DecoratedCobordism S S'} {M₂ : DecoratedCobordism S' S''}
    {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X) (h₁ : M₁.graph.support = ∅)
    (h₂ : M₂.graph.support = ∅) : X.graph.figure.1 = ∅ := by
  obtain ⟨j₁, j₂, -, hs, -⟩ := h
  rw [h₁, h₂, image_empty, image_empty, union_empty] at hs
  exact eq_empty_of_forall_notMem fun z hz =>
    notMem_empty z.1 (hs.le (X.graph.fst_mem_of_mem_figure hz).1)

/-- The empty cobordism and a round unknot have the unknot beside the empty cobordism as their
disjoint union, with the same colour and the sum of the weights. -/
theorem isDisjointUnion_roundUnknot_iff (Z Y : WeightModuleB 2) (d : Bool) (m n k : ℤ) :
    (empty m).IsDisjointUnion (roundUnknot Z d n) (roundUnknotBeside Y d k) ↔
      Y = Z ∧ k = m + n := by
  have hM : (empty (C := WeightModuleB 2) m).graph.figure = (∅, ∅) :=
    CobordismGraph.figure_withoutRibbons rfl rfl _
  have hfig : ∀ W, (roundUnknot (C := WeightModuleB 2) W d n).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) CGP.SphereUnknot.chart
        ({z ∈ (Diagram.roundAnnulus W d).figure.1 | z.1 ∈ openCube},
          (Diagram.roundAnnulus W d).figure.2) := fun W => iSup_pos univ_nonempty
  have hfig' : ∀ W, (roundUnknotBeside (C := WeightModuleB 2) W d k).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) (Sum.inr ∘ CGP.SphereUnknot.chart :
          ℝ × ℝ × ℝ → ((empty (C := WeightModuleB 2) 0).toBordismB.sum (BordismB.sphere 2)).carrier)
        ({z ∈ (Diagram.roundAnnulus W d).figure.1 | z.1 ∈ openCube},
          (Diagram.roundAnnulus W d).figure.2) := fun W => iSup_pos univ_nonempty
  have hmap : ((roundUnknot Z d n).graph.figure.map
      (Sum.inr : (roundUnknot Z d n).toBordismB.carrier → ((empty (C := WeightModuleB 2)
        m).toBordismB.sum (roundUnknot Z d n).toBordismB).carrier)).1 =
      (roundUnknotBeside Z d k).graph.figure.1 := by
    rw [hfig Z, hfig' Z]
    simp only [Figure.image, BordismFigure.map]
    refine (Set.image_image _ _ _).trans (image_congr fun z hz => ?_)
    have hd := CGP.SphereUnknot.contMDiff_chart.mdifferentiable (by simp) z.1
    have hj : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1))
        (Sum.inr : (roundUnknot Z d n).toBordismB.carrier → ((empty (C := WeightModuleB 2)
          m).toBordismB.sum (roundUnknot Z d n).toBordismB).carrier)
        (CGP.SphereUnknot.chart z.1) := ContMDiff.inr.mdifferentiable (n := ∞) (by simp) _
    erw [mfderiv_comp z.1 hj hd]
    rfl
  constructor
  · rintro ⟨ψ, -, h1, -, hw⟩
    refine ⟨?_, hw⟩
    have h2 := congrArg (fun A => (fun z => z.2.2.2) '' A) h1
    simp only [hM, BordismFigure.map, image_empty, empty_union, image_image] at h2
    rw [colours_roundUnknot] at h2
    refine singleton_eq_singleton_iff.1 ?_
    rw [← colours_roundUnknotBeside Y d k, ← h2]
  · rintro ⟨rfl, rfl⟩
    have hc : ∀ W n', (roundUnknot (C := WeightModuleB 2) W d n').graph.figure.2 = ∅ := by
      intro W n'
      rw [show (roundUnknot W d n').graph.figure = _ from iSup_pos univ_nonempty]
      refine eq_empty_of_forall_notMem ?_
      rintro w ⟨w₀, ⟨c, -⟩, -⟩
      exact c.elim0
    have hc' : (roundUnknotBeside (C := WeightModuleB 2) Y d (m + n)).graph.figure.2 = ∅ := by
      rw [hfig' Y]
      refine eq_empty_of_forall_notMem ?_
      rintro w ⟨w₀, ⟨c, -⟩, -⟩
      exact c.elim0
    refine ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, ?_, ?_, rfl⟩
    · rw [hM]
      simp only [BordismFigure.map, image_empty, empty_union]
      exact hmap.symm
    · rw [hM, hc']
      simp [BordismFigure.map, hc]

/-- The empty cobordism is the identity of the empty surface exactly for the weight `0`. -/
theorem isMappingCylinder_empty_iff (n : ℤ) :
    (empty (C := WeightModuleB 2) n).IsMappingCylinder
      (Diffeomorph.refl (𝓡 2) (DecoratedSurface.empty :
        DecoratedSurface (WeightModuleB 2)).surface.carrier ∞) ↔ n = 0 := by
  constructor
  · rintro ⟨ψ, -, -, hw⟩
    exact hw
  · rintro rfl
    refine ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
              contMDiff_toFun := fun x => isEmptyElim x
              contMDiff_invFun := fun x => isEmptyElim x.2 },
      ⟨Manifold.Orientation.preserves_of_isEmpty _ _ _,
        1, one_pos, fun p _ => isEmptyElim p.2, fun p _ => isEmptyElim p.2⟩, ?_, rfl⟩
    refine Prod.ext ?_ ?_
    · ext z
      exact isEmptyElim z.1
    · ext w
      exact isEmptyElim (w.1 ⟨(0, 0), by simp [unitSquare]⟩)

/-- A sphere with two marked points has an identity cylinder, whose vertical ribbons end at both
of them. -/
theorem exists_isMappingCylinder_two_marks :
    ∃ (S : DecoratedSurface (WeightModuleB 2)) (M : DecoratedCobordism S S),
      S.marks.ncard = 2 ∧ M.graph.bottom.pts.Nonempty ∧
        M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) := by
  let S₀ := CGP.DecoratedSurface.Sanity.typicalSphere 2 (1 / 2 : ℂ)
  obtain ⟨⟨W, ⟨bottom, top, diagram, nhd, chart, hopen, hsupp, hsmooth, hinj, hpres, hbe, hmb,
    hte, hmt⟩, c, hin, hout, hcomp, n, hadm⟩, ψ, hψ, hfig, -, hw⟩ :=
    CGP.DecoratedCobordism.exists_isMappingCylinder_refl S₀
  let G : CobordismGraph (S := DecoratedCobordismTest.ofCGPSurface S₀)
      (S' := DecoratedCobordismTest.ofCGPSurface S₀) W :=
    { bottom := bottom
      top := top
      diagram := diagram
      nhd := nhd
      chart := chart
      isOpen_nhd := hopen
      support_subset_nhd := hsupp
      contMDiffOn_chart := hsmooth
      injOn_chart := hinj
      preservesAt_chart := hpres
      bottom_end := fun a ha => by
        obtain ⟨p, hp, h, he⟩ := hbe a ha
        exact ⟨_, ⟨p, hp, rfl⟩, h, he⟩
      marks_bottom := by
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨a, ha, h, he⟩ := hmb p hp
        exact ⟨a, ha, h, he⟩
      top_end := fun a ha => by
        obtain ⟨p, hp, h, he⟩ := hte a ha
        exact ⟨_, ⟨p, hp, rfl⟩, h, he⟩
      marks_top := by
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨a, ha, h, he⟩ := hmt p hp
        exact ⟨a, ha, h, he⟩ }
  have hne : S₀.marks.Nonempty := Set.insert_nonempty _ _
  refine ⟨DecoratedCobordismTest.ofCGPSurface S₀, ⟨W, G, 0⟩, ?_, ?_, ψ, hψ, ?_, rfl⟩
  · show ((fun p => _) '' S₀.marks).ncard = 2
    refine (Set.InjOn.ncard_image (fun p hp q hq h => S₀.injOn_pt hp hq
      (congrArg MarkedPoint.pt h :))).trans ?_
    rw [
      show S₀.marks.ncard = (CGP.MarkedPoint.pt '' S₀.marks).ncard from
        (S₀.injOn_pt.ncard_image).symm,
      show CGP.MarkedPoint.pt '' S₀.marks = {CGP.leftPole, CGP.rightPole} from
        Set.image_pair _ _ _]
    exact Set.ncard_pair CGP.rightPole_ne_leftPole.symm
  · obtain ⟨p, hp⟩ := hne
    obtain ⟨a, ha, -⟩ := hmb p hp
    exact ⟨a, ha⟩
  · have h1 := congrArg Prod.fst hfig
    have h2 := congrArg Prod.snd hfig
    simp only [CGP.CobordismGraph.figure, Prod.fst_iSup, Prod.snd_iSup] at h1 h2
    refine Prod.ext ?_ ?_
    · show (⨆ h, Figure.image (𝓡∂ (2 + 1)) (chart h) _).1 = _
      rw [Prod.fst_iSup]
      refine h1.trans ?_
      ext z
      constructor
      · rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
        exact ⟨_, ⟨p, hp, rfl⟩, t, ht, a, ha, b, hb, c, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, t, ht, a, ha, b, hb, c, rfl⟩
        exact ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
    · show (⨆ h, Figure.image (𝓡∂ (2 + 1)) (chart h) _).2 = ∅
      rw [Prod.snd_iSup]
      refine eq_empty_of_forall_notMem fun w hw => ?_
      obtain ⟨h, w₀, hw₀, -⟩ := mem_iUnion.1 hw
      have h3 : (chart h ∘ w₀.1, w₀.2) ∈ (⨆ h, ((fun w => (chart h ∘ w.1, w.2)) ''
          diagram.figure.2 : Set _)) := mem_iUnion.2 ⟨h, w₀, hw₀, rfl⟩
      exact (h2.le h3 : _ ∈ (∅ : Set _))

/-- The vertical ribbons of a mapping cylinder carry exactly the colours of the marked points. -/
theorem colours_of_isMappingCylinder {S S' : DecoratedSurface (WeightModuleB 2)}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M : DecoratedCobordism S S'}
    (h : M.IsMappingCylinder f) :
    (fun z => z.2.2.2) '' M.graph.figure.1 = MarkedPoint.colour '' S'.marks ∧
      M.graph.figure.2 = ∅ := by
  obtain ⟨ψ, -, hfig, -⟩ := h
  rw [hfig]
  refine ⟨Set.Subset.antisymm ?_ ?_, rfl⟩
  · rintro _ ⟨_, ⟨p, hp, t, -, a, -, b, -, c, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, ⟨p, hp, 1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- Composites exist, two of the same pieces are diffeomorphic, identity cylinders are neutral on
both sides and composition is associative, all up to diffeomorphism. -/
theorem category_laws {R S T U : DecoratedSurface (WeightModuleB 2)}
    (M : DecoratedCobordism R S) (N : DecoratedCobordism S T) (P : DecoratedCobordism T U)
    {I : DecoratedCobordism R R} (hI : I.IsMappingCylinder (Diffeomorph.refl _ _ _))
    {J : DecoratedCobordism S S} (hJ : J.IsMappingCylinder (Diffeomorph.refl _ _ _)) :
    (∀ X, I.IsGluing M X → X.IsDiffeomorphic M) ∧ (∀ X, M.IsGluing J X → X.IsDiffeomorphic M) ∧
      (∀ X Y, M.IsGluing N X → M.IsGluing N Y → X.IsDiffeomorphic Y) ∧
      ∃ MN NP A B, M.IsGluing N MN ∧ N.IsGluing P NP ∧ MN.IsGluing P A ∧ M.IsGluing NP B ∧
        A.IsDiffeomorphic B := by
  obtain ⟨MN, h₁⟩ := exists_isGluing M N
  obtain ⟨NP, h₂⟩ := exists_isGluing N P
  obtain ⟨A, h₃⟩ := exists_isGluing MN P
  obtain ⟨B, h₄⟩ := exists_isGluing M NP
  exact ⟨fun X h => refl_gluing hI h, fun X h => gluing_refl hJ h,
    fun X Y h h' => h.isDiffeomorphic_congr
      (DecoratedCobordismTest.isDiffeomorphic_equivalence.refl M)
      (DecoratedCobordismTest.isDiffeomorphic_equivalence.refl N) h',
    MN, NP, A, B, h₁, h₂, h₃, h₄,
    (cobordismLaws _).gluing_assoc M N P MN NP A B h₁ h₂ h₃ h₄⟩

/-- The admissible cobordisms are closed under composition, so they form a subcategory. -/
theorem isAdmissible_of_isGluing {R S T : DecoratedSurface (WeightModuleB 2)}
    {M : DecoratedCobordism R S} {N : DecoratedCobordism S T} {X : DecoratedCobordism R T}
    (h : M.IsGluing N X) (hM : M.IsAdmissible) (hN : N.IsAdmissible) : X.IsAdmissible :=
  h.isAdmissible hM hN

/-- Graphs glue through marked points: two identity cylinders over a sphere with two marked
points compose to the identity cylinder, with ribbons of the colours of the marks. -/
theorem exists_isGluing_two_marks :
    ∃ (S : DecoratedSurface (WeightModuleB 2)) (M X : DecoratedCobordism S S),
      S.marks.ncard = 2 ∧ M.IsMappingCylinder (Diffeomorph.refl _ _ _) ∧ M.IsGluing M X ∧
        X.IsDiffeomorphic M ∧
        (fun z => z.2.2.2) '' X.graph.figure.1 = MarkedPoint.colour '' S.marks := by
  obtain ⟨S, M, h2, -, hM⟩ := exists_isMappingCylinder_two_marks
  obtain ⟨X, hX⟩ := exists_isGluing M M
  have hd := refl_gluing hM hX
  refine ⟨S, M, X, h2, hM, hX, hd, ?_⟩
  rw [(DecoratedCobordismTest.invariants_of_isDiffeomorphic hd).2.1]
  obtain ⟨ψ, -, hfig, -⟩ := hM
  rw [hfig]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨p, hp, t, -, a, -, b, -, c, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, ⟨p, hp, 1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- The colours of a disjoint union are those of both pieces, and the weights add. -/
theorem colours_of_isDisjointUnion {S₁ S₁' S₂ S₂' : DecoratedSurface (WeightModuleB 2)}
    {M₁ : DecoratedCobordism S₁ S₁'} {M₂ : DecoratedCobordism S₂ S₂'}
    {X : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')} (h : M₁.IsDisjointUnion M₂ X) :
    (fun z => z.2.2.2) '' X.graph.figure.1 =
        (fun z => z.2.2.2) '' M₁.graph.figure.1 ∪ (fun z => z.2.2.2) '' M₂.graph.figure.1 ∧
      X.weight = M₁.weight + M₂.weight := by
  obtain ⟨ψ, -, h1, -, hw⟩ := h
  refine ⟨?_, hw⟩
  rw [h1]
  simp only [BordismFigure.map, image_union, image_image]

/-- The coupons of a disjoint union are those of both pieces, coloured by the same morphisms. -/
theorem couponColours_of_isDisjointUnion {S₁ S₁' S₂ S₂' : DecoratedSurface (WeightModuleB 2)}
    {M₁ : DecoratedCobordism S₁ S₁'} {M₂ : DecoratedCobordism S₂ S₂'}
    {X : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')} (h : M₁.IsDisjointUnion M₂ X) :
    Prod.snd '' X.graph.figure.2 =
      Prod.snd '' M₁.graph.figure.2 ∪ Prod.snd '' M₂.graph.figure.2 := by
  obtain ⟨ψ, -, -, h2, -⟩ := h
  rw [h2]
  simp only [BordismFigure.map, image_union, image_image]

/-- Two unknots of different colours have a disjoint union, admissible as soon as both are, with
both colours and the sum of the weights. -/
theorem exists_isDisjointUnion_unknots (Z Y : WeightModuleB 2) (d : Bool) (m n : ℤ) :
    ∃ X, (roundUnknot Z d m).IsDisjointUnion (roundUnknot Y d n) X ∧
      ((roundUnknot Z d m).IsAdmissible → (roundUnknot Y d n).IsAdmissible → X.IsAdmissible) ∧
      (fun z => z.2.2.2) '' X.graph.figure.1 = {Z, Y} ∧ X.weight = m + n := by
  obtain ⟨X, hA, hX⟩ := exists_isDisjointUnion (roundUnknot Z d m) (roundUnknot Y d n)
  obtain ⟨hc, hw⟩ := colours_of_isDisjointUnion hX
  refine ⟨X, hX, hA, ?_, hw⟩
  rw [hc, colours_roundUnknot, colours_roundUnknot, singleton_union]

/-- Coupons coloured by two endomorphisms of the unit object have a disjoint union, with both
endomorphisms as colours. -/
theorem exists_isDisjointUnion_coupons (f g : 𝟙_ (WeightModuleB 2) ⟶ 𝟙_ (WeightModuleB 2)) :
    ∃ X, (DecoratedCobordismTest.coupons f 0).IsDisjointUnion
        (DecoratedCobordismTest.coupons g 0) X ∧
      Prod.snd '' X.graph.figure.2 = {Arrow.mk f, Arrow.mk g} := by
  obtain ⟨X, -, hX⟩ := exists_isDisjointUnion (DecoratedCobordismTest.coupons f 0)
    (DecoratedCobordismTest.coupons g 0)
  refine ⟨X, hX, (couponColours_of_isDisjointUnion hX).trans ?_⟩
  rw [(DecoratedCobordismTest.figure_coupons f 0).2, (DecoratedCobordismTest.figure_coupons g 0).2,
    singleton_union]

/-- Every isomorphism of decorated surfaces has an admissible mapping cylinder, and two of them
are diffeomorphic. -/
theorem exists_isMappingCylinder_unique {S T : DecoratedSurface (WeightModuleB 2)}
    (f : SurfaceIso S T) :
    ∃ M : DecoratedCobordism S T, M.IsAdmissible ∧ M.IsMappingCylinder f.toDiffeomorph ∧
      ∀ M' : DecoratedCobordism S T, M'.IsMappingCylinder f.toDiffeomorph →
        M.IsDiffeomorphic M' := by
  obtain ⟨M, hA, hM⟩ := exists_isMappingCylinder f
  exact ⟨M, hA, hM, fun M' h => hM.isDiffeomorphic h⟩

/-- The direction: the Dehn twist of the torus has a mapping cylinder that is none of the inverse
twist. -/
theorem exists_isMappingCylinder_dehnTwist_typical
    (L : Submodule ℝ (singularCohomologyB ℝ (BordismB.flatTorus).carrier ℝ 1))
    (hL : BordismB.flatTorus.IsLagrangianB L) :
    ∃ M : DecoratedCobordism (DecoratedSurface.ofExtended ⟨BordismB.flatTorus, L, hL⟩ :
        DecoratedSurface (WeightModuleB 2))
        (DecoratedSurface.ofExtended ⟨BordismB.flatTorus, L, hL⟩),
      M.IsMappingCylinder Manifold.FlatTorus.dehnTwist ∧
        ¬ M.IsMappingCylinder Manifold.FlatTorus.dehnTwist.symm :=
  exists_isMappingCylinder_dehnTwist L hL

/-- With marked points allowed: the exchange of two copies of a surface has a mapping cylinder
that is no identity cylinder. -/
theorem exists_isMappingCylinder_sumComm {S : DecoratedSurface (WeightModuleB 2)}
    [Nonempty S.surface.carrier] :
    ∃ M : DecoratedCobordism (S.sum S) (S.sum S),
      M.IsMappingCylinder (SurfaceIso.sumComm S S).toDiffeomorph ∧
        ¬ M.IsMappingCylinder (Diffeomorph.refl _ _ _) :=
  not_isMappingCylinder_refl_of_sumComm

/-- The exchange is no disjoint union: a mapping cylinder of the exchange of two copies of a
non-empty surface is a disjoint union of no two cobordisms of the surface with itself, so in
particular not of two identity cylinders. -/
theorem not_isDisjointUnion_sumComm {S : DecoratedSurface (WeightModuleB 2)}
    [Nonempty S.surface.carrier] (A B : DecoratedCobordism S S)
    {M : DecoratedCobordism (S.sum S) (S.sum S)}
    (hM : M.IsMappingCylinder (SurfaceIso.sumComm S S).toDiffeomorph) :
    ¬ A.IsDisjointUnion B M := by
  rintro ⟨ψ, hψ, -⟩
  obtain ⟨x⟩ := ‹Nonempty S.surface.carrier›
  have h := (ψ.symm.continuous.image_connectedComponent_subset _)
    (mem_image_of_mem _ (hM.connected_ends (Sum.inl x)))
  have hin : ψ.symm (M.toBordismB.inEnd (Sum.inl x)) = Sum.inl (A.toBordismB.inEnd x) :=
    (congrArg ψ.symm (hψ.apply_inEnd (Sum.inl x)).symm).trans (ψ.symm_apply_apply _)
  have hout : ψ.symm (M.toBordismB.outEnd (Sum.inr x)) = Sum.inr (B.toBordismB.outEnd x) :=
    (congrArg ψ.symm (hψ.apply_outEnd (Sum.inr x)).symm).trans (ψ.symm_apply_apply _)
  replace h : ψ.symm (M.toBordismB.outEnd (Sum.inr x)) ∈
      connectedComponent (ψ.symm (M.toBordismB.inEnd (Sum.inl x))) := h
  rw [hin, hout] at h
  obtain ⟨y, hy⟩ : (Sum.inr (B.toBordismB.outEnd x) : (A.toBordismB.sum B.toBordismB).carrier) ∈
      range (Sum.inl : A.toBordismB.carrier → (A.toBordismB.sum B.toBordismB).carrier) :=
    isClopen_range_inl.connectedComponent_subset (mem_range_self (A.toBordismB.inEnd x)) h
  exact Sum.inl_ne_inr hy

/-- The ribbons of a cylinder run upwards over positive marks and downwards over negative ones,
and their framing projects to a positive multiple of that of the mark. -/
theorem directions_verticalFigure {S : DecoratedSurface (WeightModuleB 2)}
    {p : MarkedPoint (WeightModuleB 2) S.surface} (hp : p ∈ S.marks) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1)
    {v w : TangentSpace (𝓡∂ (2 + 1)) (CGP.cylinderPoint S.surface t p.pt)} {c : WeightModuleB 2}
    (h : (⟨CGP.cylinderPoint S.surface t p.pt, v, w, c⟩ :
        Σ z : (BordismB.cylinder S.surface).carrier,
          TangentSpace (𝓡∂ (2 + 1)) z × TangentSpace (𝓡∂ (2 + 1)) z × WeightModuleB 2) ∈
      (verticalFigure S (CGP.cylinderPoint S.surface)).1) :
    c = p.colour ∧
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => CGP.cylinderPoint S.surface s p.pt) t 1 ≠ 0) ∧
      (∃ a : ℝ, (if p.positive then 0 < a else a < 0) ∧
        v = a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun s => CGP.cylinderPoint S.surface s p.pt) t 1) ∧
      ∃ b > (0 : ℝ), mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (CGP.cylinderProj S.surface)
        (CGP.cylinderPoint S.surface t p.pt) w = (b • p.vec : EuclideanSpace ℝ (Fin 2)) :=
  exists_eq_of_mem_verticalFigure hp ht h

/-- The cylinder without ribbons over a surface, from one Lagrangian subspace to another, is a
mapping cylinder of the identity exactly for the weight `0`. -/
theorem isMappingCylinder_plainCylinder_iff (F : BordismB.ClosedOrientedManifold 2)
    {L L' : Submodule ℝ (singularCohomologyB ℝ F.carrier ℝ 1)} (h : F.IsLagrangianB L)
    (h' : F.IsLagrangianB L') (n : ℤ) :
    (plain (S := DecoratedSurface.ofExtended (C := WeightModuleB 2) ⟨F, L, h⟩)
        (S' := DecoratedSurface.ofExtended ⟨F, L', h'⟩) rfl rfl
        (BordismB.cylinder F) n).IsMappingCylinder
      (S' := DecoratedSurface.ofExtended ⟨F, L', h'⟩) (Diffeomorph.refl (𝓡 2) F.carrier ∞) ↔
      n = 0 := by
  constructor
  · rintro ⟨ψ, -, -, hw⟩
    exact hw
  · rintro rfl
    refine ⟨cylinderDiffeomorph F, CGP.isCylinderMap_cylinder F, ?_, rfl⟩
    refine (CobordismGraph.figure_withoutRibbons rfl rfl _).trans (Prod.ext ?_ rfl)
    refine (eq_empty_of_forall_notMem ?_).symm
    rintro z ⟨p, hp, -⟩
    exact hp

/-- The lines of the two winding classes of the torus are different Lagrangian subspaces, and they
are joined by a mapping cylinder of the identity of the torus. -/
theorem exists_isMappingCylinder_distinct_lagrangians :
    ∃ (L L' : Submodule ℝ (singularCohomologyB ℝ (BordismB.flatTorus).carrier ℝ 1))
      (hL : BordismB.flatTorus.IsLagrangianB L) (hL' : BordismB.flatTorus.IsLagrangianB L'),
      L ≠ L' ∧ ∃ M : DecoratedCobordism
          (DecoratedSurface.ofExtended ⟨BordismB.flatTorus, L, hL⟩ :
            DecoratedSurface (WeightModuleB 2))
          (DecoratedSurface.ofExtended ⟨BordismB.flatTorus, L', hL'⟩),
        M.IsMappingCylinder (S' := DecoratedSurface.ofExtended ⟨BordismB.flatTorus, L', hL'⟩)
          (Diffeomorph.refl (𝓡 2) BordismB.flatTorus.carrier ∞) := by
  refine ⟨Submodule.span ℝ {Manifold.FlatTorus.windingClassOne ℝ},
    Submodule.span ℝ {Manifold.FlatTorus.windingClassTwo ℝ},
    ⟨_, isIntersectionForm_flatTorus_periodForm ℝ,
      Manifold.FlatTorus.isLagrangian_periodForm_span_singleton
        (Manifold.FlatTorus.windingClassOne_ne_zero ℝ)⟩,
    ⟨_, isIntersectionForm_flatTorus_periodForm ℝ,
      Manifold.FlatTorus.isLagrangian_periodForm_span_singleton
        (Manifold.FlatTorus.windingClassTwo_ne_zero ℝ)⟩,
    fun h => windingClassTwo_notMem_span_windingClassOne
      (h.symm.le (Submodule.mem_span_singleton_self _)),
    _, (isMappingCylinder_plainCylinder_iff _ _ _ 0).2 rfl⟩

/-- With marked points: a decorated surface and the same surface and marks with any other
Lagrangian subspace are joined by an admissible mapping cylinder of the identity. -/
theorem exists_isMappingCylinder_change_lagrangian (S : DecoratedSurface (WeightModuleB 2))
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL : S.surface.IsLagrangianB L) :
    ∃ M : DecoratedCobordism S
        ({ S with lagrangian := L, isLagrangian := hL } : DecoratedSurface (WeightModuleB 2)),
      M.IsAdmissible ∧ M.IsMappingCylinder (S' := { S with lagrangian := L, isLagrangian := hL })
        (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ∧
        (fun z => z.2.2.2) '' M.graph.figure.1 = MarkedPoint.colour '' S.marks := by
  obtain ⟨⟨W, G, n⟩, hA, hM⟩ := DecoratedCobordism.exists_isMappingCylinder_refl S
  let M : DecoratedCobordism S
      ({ S with lagrangian := L, isLagrangian := hL } : DecoratedSurface (WeightModuleB 2)) :=
    ⟨W,
      { bottom := G.bottom
        top := G.top
        diagram := G.diagram
        nhd := G.nhd
        chart := G.chart
        isOpen_nhd := G.isOpen_nhd
        support_subset_nhd := G.support_subset_nhd
        contMDiffOn_chart := G.contMDiffOn_chart
        injOn_chart := G.injOn_chart
        preservesAt_chart := G.preservesAt_chart
        bottom_end := G.bottom_end
        marks_bottom := G.marks_bottom
        top_end := G.top_end
        marks_top := G.marks_top }, n⟩
  have hM' : M.IsMappingCylinder (S' := { S with lagrangian := L, isLagrangian := hL })
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) := hM
  exact ⟨M, hA, hM', (colours_of_isMappingCylinder hM').1⟩

/-- Along one surface the cylinders of the identity from `L` to `L'` and back compose to the
identity cylinder of `L`. -/
theorem isGluing_lagrangian_cylinders_back (F : BordismB.ClosedOrientedManifold 2)
    {L L' : Submodule ℝ (singularCohomologyB ℝ F.carrier ℝ 1)} (h : F.IsLagrangianB L)
    (h' : F.IsLagrangianB L') {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ F.carrier ℝ 1)}
    (hβ : F.IsCupPairing (p := 1) (q := 1) ℝ β) (hβ' : ∀ x, β x x = 0) :
    (plain (S := DecoratedSurface.ofExtended (C := WeightModuleB 2) ⟨F, L, h⟩)
        (S' := DecoratedSurface.ofExtended ⟨F, L', h'⟩) rfl rfl (BordismB.cylinder F) 0).IsGluing
      (plain (S' := DecoratedSurface.ofExtended ⟨F, L, h⟩) rfl rfl (BordismB.cylinder F) 0)
      (plain rfl rfl (BordismB.cylinder F) 0) := by
  refine (isGluing_plainCylinder_iff F h h' h hβ 0 0 0).2 ?_
  rw [LinearMap.BilinForm.maslovIndex_self_outer _ hβ', sub_zero, add_zero]

/-- On to a third line: the cylinders of weight `0` through the lines of the two winding classes
and of their sum compose to weight `1`, so their composite is no mapping cylinder. -/
theorem isGluing_lagrangian_cylinders_torus :
    (torusCylinder (C := WeightModuleB 2) (Manifold.FlatTorus.windingClassOne_ne_zero ℝ)
        (Manifold.FlatTorus.windingClassTwo_ne_zero ℝ) 0).IsGluing
      (torusCylinder (Manifold.FlatTorus.windingClassTwo_ne_zero ℝ) CGP.windingClassSum_ne_zero 0)
      (torusCylinder (Manifold.FlatTorus.windingClassOne_ne_zero ℝ) CGP.windingClassSum_ne_zero 1) :=
  (isGluing_torusCylinder_iff 0 0 1).2 (by norm_num)

/-- A diffeomorphism which has a mapping cylinder preserves the orientations of the surfaces. -/
theorem preserves_of_isMappingCylinder {S T : DecoratedSurface (WeightModuleB 2)}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier} {M : DecoratedCobordism S T}
    (h : M.IsMappingCylinder f) : S.surface.orientation.Preserves T.surface.orientation f := by
  obtain ⟨ψ, hψ, -⟩ := h
  exact hψ.preserves

end DGGPR.CobordismOperationsTest

end
