/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.BridgedVectors
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Loops.Space
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.SphereLine
import Canon.DefectTQFT.Proofs.RT.Finite
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Extension
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.QuantumRepresentation
import Canon.Lemmas.CGP.UnitBall.Halves
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.LoopFilling

/-!
# Bridged vectors span every space

In a theory of a modular category, if the coloured loops in the standard handlebodies span the
spaces of their surfaces, then the carried vectors of fillings over the point span the space of
every extended X-surface.  A coloured graph in a bordism is a filling over the point; the sphere
has a line, spanned by the ball; components and Lagrangian subspaces are joined by the closure
properties of the spans.

## Main definitions

* `ShortProofs.SurgeryHQFT.pointFilling`: a coloured graph as a filling over the point.
* `ShortProofs.SurgeryHQFT.changeW`: the cylinder between two Lagrangian subspaces.

## Main results

* `ShortProofs.SurgeryHQFT.exists_changeW_inverse`: changes of the subspace are invertible.
* `ShortProofs.SurgeryHQFT.bridgedSpan_eq_top_of_loops`: the spans are the whole spaces.
-/

open Set CategoryTheory TensorCat DGGPR HQFT DefectTQFT AlgebraicTopology
open FieldTheoryResults.HQFTUnique FieldTheoryResults.SurgeryHQFT DefectTQFT.MappingCylinder
open SkeinStructure.GraphBasis
open scoped Manifold ContDiff

noncomputable section

universe v' v u

namespace ShortProofs.SurgeryHQFT

section Change

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type v} [Field k] (E : ExtendedHQFT X x k)

/-- A cylinder between two Lagrangian subspaces of one surface. -/
@[reducible] def changeW (M : ExtendedXSurface X x)
    (L : Submodule ℝ (singularCohomologyB ℝ M.toXManifold.M ℝ 1))
    (hL : (toClosedSurface M.toXManifold).IsLagrangianB L) (n : ℤ) : WeightedXCobordism X x where
  toXCobordism := M.toXManifold.cylinderCobordism
  lagrangian₀ := M.lagrangian
  isLagrangian₀ := M.isLagrangian
  lagrangian₁ := L
  isLagrangian₁ := hL
  weight := n

/-- **A change of the Lagrangian subspace is undone by the opposite change** of a suitable
weight. -/
theorem exists_changeW_inverse (M : ExtendedXSurface X x)
    (L : Submodule ℝ (singularCohomologyB ℝ M.toXManifold.M ℝ 1))
    (hL : (toClosedSurface M.toXManifold).IsLagrangianB L) :
    ∃ n : ℤ, ∀ a : E.space M, E.τ (changeW ⟨M.toXManifold, L, hL⟩ M.lagrangian M.isLagrangian n)
      (E.τ (changeW M L hL 0) a) = a := by
  let M' : ExtendedXSurface X x := ⟨M.toXManifold, L, hL⟩
  let C := changeW M L hL 0
  let C' : ℤ → WeightedXCobordism X x := changeW M' M.lagrangian M.isLagrangian
  obtain ⟨β, hβ, -⟩ := C.isLagrangian₁
  let m := β.maslovIndexB C.pushLagrangian C.lagrangian₁
    ((C' 0).pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
      ⟨(isoRefl M').toXHomeomorph.toDiffeomorph,
        (isoRefl M').toXHomeomorph.toDiffeomorph.continuous⟩))
  refine ⟨m, fun a => ?_⟩
  let F : C.base₁.Iso (C' m).base₀ := isoRefl M'
  let e₀ : C.base₀.Iso (cylW M 0).base₀ := isoRefl M
  let e₁ : (C' m).base₁.Iso (cylW M 0).base₁ := isoRefl M
  have hg : WeightedXCobordism.IsGluing C (C' m) (cylW M 0) F
      (SurfaceModel.cylGluing x M.toXManifold) :=
    ⟨(isoRefl M).map_lagrangian, (isoRefl M).map_lagrangian, β, hβ,
      show (0 : ℤ) = 0 + m - m by omega⟩
  have h := LinearMap.congr_fun (E.τ_gluing (W₀ := C) (W₁ := C' m) (W := cylW M 0) F
    (SurfaceModel.cylGluing x M.toXManifold) e₀ e₁ rfl rfl hg) a
  have h₁ : E.τ (cylW M 0) (E.act e₀ a) = a :=
    (congrArg (E.τ (cylW M 0)) (act_eq_refl E (isoRefl M) (fun _ => rfl) a)).trans (τ_cylW M E a)
  have h₂ : E.act e₁ (E.τ (C' m) (E.act F (E.τ C a))) = E.τ (C' m) (E.τ C a) :=
    (act_eq_refl E (isoRefl M) (fun _ => rfl) _).trans
      (congrArg (E.τ (C' m)) (act_eq_refl E (isoRefl M') (fun _ => rfl) _))
  exact h₂.symm.trans (h.symm.trans h₁)

end Change

section Colours

variable {k : Type v} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [BraidedCategory A]
  {V : XCobordism.{0} PUnit.{1} PUnit.unit 2} [IsEmpty V.base₀.M]
  {Γ : FieldTheoryResults.SurgeryHQFT.RibbonGraph V.toCobordism}

variable (k) in
/-- A coloured graph as a filling over the point. -/
def pointFilling (γ : GraphColours Γ A) :
    Filling (BraidedGCrossed.overPUnit k A) pointConcat where
  bare := V
  isEmpty₀ := inferInstance
  graph := Γ
  map := ContinuousMap.const _ PUnit.unit
  map_basepoint _ _ _ := rfl
  colouring := colouringOfTracks pointConcat (ContinuousMap.const _ PUnit.unit)
    (fun _ => Path.refl PUnit.unit) (fun _ => Path.refl PUnit.unit) _ γ.colour
    (fun _ => Or.inl rfl) fun c =>
      (rowIso k γ.colour _).inv ≫ eqToHom (congrArg RibbonGraphB.tensorList
        (by simp [List.map_ofFn, Function.comp_def])) ≫ γ.hom c ≫
      eqToHom (congrArg RibbonGraphB.tensorList (by simp [List.map_ofFn, Function.comp_def])) ≫
      (rowIso k γ.colour _).hom

/-- The colours of the filling are those given. -/
theorem fillingColours_pointFilling (γ : GraphColours Γ A) :
    fillingColours (pointFilling k γ) = γ := by
  obtain ⟨colour, hom⟩ := γ
  refine congrArg (GraphColours.mk colour) (funext fun c => ?_)
  simp [pointFilling, colouringOfTracks]
  erw [Iso.hom_inv_id_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

end Colours

variable {k : Type v} [Field k] [IsAlgClosed k] {A : Type (v + 1)} [Category.{v} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [BraidedCategory A] [RigidCategory A] {θ : 𝟭 A ≅ 𝟭 A} {D : k}
  (hθ : TensorCat.IsModular k θ)
  (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D)
  (hfin : ∀ T : DecoratedSurface A, T.marks = ∅ → Module.Finite k (Z.obj T))

include hθ hD in
/-- **Coloured graphs in one bordism give the whole span**: if their vectors span the space of its
surface, so do the bridged vectors on every connected surface diffeomorphic to it. -/
theorem bridgedSpan_eq_top_of_bordism (S : DecoratedSurface A) (hS : S.marks = ∅)
    (V : BordismB (DecoratedSurface.empty : DecoratedSurface A).surface S.surface)
    (p₀ : S.surface.carrier)
    (hB : ∀ m : S.surface.carrier, ∃! q, q ∈ ({p₀} : Set S.surface.carrier) ∧
      q ∈ connectedComponent m)
    (hspan : Submodule.span k {v | ∃ (Γ : FieldTheoryResults.SurgeryHQFT.RibbonGraph
        (bareOfBordism V {p₀} hB).toCobordism) (γ : GraphColours Γ A)
        (T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface A)) (S' := S) V),
      T.figure = γ.figure ∧
        v = DefectTQFT.fillingVector Z.map Z.unit ⟨V, T, 0⟩} = ⊤)
    (M : ExtendedXSurface PUnit.{1} PUnit.unit)
    (e : M.toXManifold.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (he : M.toXManifold.orientation.IsPreserving
      (SphereCobordism.ofOrientation S.surface.orientation) e)
    (hbase : e '' M.toXManifold.basepoints = {p₀}) :
    bridgedSpan Z.isGraphTQFT.1 hfin M = ⊤ := by
  let bare := bareOfBordism V {p₀} hB
  let f : M.toXManifold.XHomeomorph bare.xBase₁ :=
    { toDiffeomorph := e
      isPreserving := he
      image_basepoints := hbase
      charMap_comp := fun _ => rfl }
  let L' := M.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
    (⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩ : C(M.toXManifold.M, bare.xBase₁.M)))
  have hL' : (toClosedSurface bare.xBase₁).IsLagrangianB L' :=
    isLagrangianB_comap_xHomeomorph f M.isLagrangian
  let M₀ : ExtendedXSurface PUnit.{1} PUnit.unit := ⟨bare.xBase₁, L', hL'⟩
  let g : M.Iso M₀ :=
    ⟨f, Submodule.map_comap_eq_of_surjective (surjective_map_diffeomorph f.toDiffeomorph) _⟩
  have hor : (toClosedSurface bare.xBase₁).orientation = S.surface.orientation :=
    SphereCobordism.toOrientation_ofOrientation _
  have hVor : bare.orientation.toOrientation = V.orientation :=
    SphereCobordism.toOrientation_ofOrientation _
  let r : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (rtSurface (C := A) M₀).surface.carrier :=
    Diffeomorph.refl (𝓡 2) S.surface.carrier ∞
  have hid : S.surface.orientation.Preserves (rtSurface (C := A) M₀).surface.orientation r :=
    hor.symm ▸ Manifold.Orientation.Preserves.id _
  have hm : MarkedPoint.map r '' S.marks = (rtSurface (C := A) M₀).marks :=
    (congrArg (MarkedPoint.map _ '' ·) hS).trans (image_empty _)
  obtain ⟨φ, hφ, -⟩ := exists_isCylinderOperator Z.isGraphTQFT.1 (S := S)
    (T := rtSurface M₀) r hid hm
  suffices h : ∀ y, φ.hom.hom y ∈ bridgedSpan Z.isGraphTQFT.1 hfin M₀ by
    refine Submodule.eq_top_iff'.2 fun a => ?_
    let E := rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin
    have hy : φ.hom.hom (φ.toLinearEquiv.symm (E.act g a)) = E.act g a :=
      φ.toLinearEquiv.apply_symm_apply _
    have := act_mem_bridgedSpan Z.isGraphTQFT.1 hfin (isoSymm g) (hy ▸ h _)
    rwa [act_symm_apply, LinearEquiv.symm_apply_apply] at this
  intro y
  have hy : y ∈ (⊤ : Submodule k (Z.obj S)) := Submodule.mem_top
  rw [← hspan] at hy
  induction hy using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨Γ, γ, T, hT, rfl⟩ := hv
    have : IsEmpty bare.base₀.M := inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)
    let P : ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat :=
      ⟨pointFilling k (V := bare) γ, L', hL', 0⟩
    let d := bridgedCobordism P
    have hd : d.graph.figure = γ.figure :=
      ((fillingColours P.toFilling).figure_toDecorated (baseOutlet bare) L' hL' 0).trans
        (congrArg GraphColours.figure (fillingColours_pointFilling γ))
    obtain ⟨c, -, hc⟩ := DefectTQFT.RT.exists_fillingVector_of_boundary hθ hD Z
      (W' := V) (W := d.toBordismB) hid hm hφ (Diffeomorph.refl (𝓡∂ (2 + 1)) V.carrier ∞)
      (show V.orientation.Preserves bare.orientation.toOrientation id from
        hVor.symm ▸ Manifold.Orientation.Preserves.id _)
      (fun y => (baseOutlet_collar (V := bare) y).symm) 0 0
    have hsupp := support_eq_of_figure (S := (DecoratedSurface.empty : DecoratedSurface A))
      (T := rtSurface M₀) rfl rfl d.graph
    have hoff : Disjoint d.graph.support (range d.toBordismB.outEnd) := by
      rw [disjoint_right]
      rintro _ ⟨m, rfl⟩ hy
      have hb : d.toBordismB.outEnd m ∈ (𝓡∂ (2 + 1)).boundary d.toBordismB.carrier := by
        rw [d.toBordismB.boundary_eq]
        exact Or.inr ⟨_, by simp [Manifold.halfLineMk], rfl⟩
      obtain ⟨h, q, hq, hqy⟩ := mem_iUnion.1 ((support_eq_of_marks_empty
        (S := (DecoratedSurface.empty : DecoratedSurface A)) (S' := rtSurface M₀)
        rfl rfl d.graph).subset hy)
      rw [← hqy, ← d.toBordismB.range_boundaryMap] at hb
      obtain ⟨z, hz⟩ := hb
      exact d.graph.chart_ne_boundaryMap h (d.graph.support_subset_nhd hq) z hz.symm
    refine (congrArg (· ∈ bridgedSpan Z.isGraphTQFT.1 hfin M₀) (hc T d.graph d.graph.support
      (d.graph.isClosed_support (S := (DecoratedSurface.empty : DecoratedSurface A))) hoff
      (fun z hz => hsupp.ge (Or.inl ⟨z, hz, rfl⟩))
      (fun w hw q => hsupp.ge (Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩)))
      ((BordismFigure.map_id_eq _).trans (hT.trans hd.symm)))).mpr ?_
    refine Submodule.smul_mem _ _ ?_
    exact (congrArg (· ∈ bridgedSpan Z.isGraphTQFT.1 hfin M₀)
      (act_eq_refl _ (isoRefl M₀) (fun _ => rfl) _)).mp
      (act_bridgedVector_mem Z.isGraphTQFT.1 hfin (M := M₀) P (isoRefl M₀))
  | zero => exact (map_zero φ.hom.hom).symm ▸ zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

include hθ hD in
/-- **The ball spans the space of a sphere.** -/
theorem bridgedSpan_eq_top_of_sphere (M : ExtendedXSurface PUnit.{1} PUnit.unit)
    (e : M.toXManifold.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (BordismB.ClosedOrientedManifold.sphere 2).carrier)
    (he : M.toXManifold.orientation.IsPreserving
      (SphereCobordism.ofOrientation (BordismB.ClosedOrientedManifold.sphere 2).orientation) e)
    {p₀ : (BordismB.ClosedOrientedManifold.sphere 2).carrier}
    (hbase : e '' M.toXManifold.basepoints = {p₀}) :
    bridgedSpan Z.isGraphTQFT.1 hfin M = ⊤ := by
  let S : DecoratedSurface A := DecoratedSurface.ofExtended
    ⟨BordismB.ClosedOrientedManifold.sphere 2, ⊥,
      BordismB.ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere ⊥⟩
  have : ConnectedSpace S.surface.carrier := Manifold.connectedSpace_sphere 2
  have : Subsingleton (singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  have hB : ∀ m : S.surface.carrier, ∃! q, q ∈ ({p₀} : Set S.surface.carrier) ∧
      q ∈ connectedComponent m := fun m => ⟨p₀, ⟨rfl, by
    rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩, fun q hq => hq.1⟩
  obtain ⟨B', j₁, j₂, hg, -⟩ := CGP.UnitBall.exists_isGluing_ball
  have hv := fillingVector_ne_zero hθ hD Z (S := S) rfl hg
  have hfinite : Module.Finite k (Z.obj S) := RT.finite_obj hθ hD Z S
  have h1 : Module.finrank k (Z.obj S) = 1 := le_antisymm
    (finrank_obj_le_one hθ hD Z S rfl)
    (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hv⟩)
  refine bridgedSpan_eq_top_of_bordism hθ hD Z hfin S rfl B'.reverse p₀ hB (top_le_iff.1 ?_)
    M e he hbase
  rw [← (finrank_eq_one_iff_of_nonzero _ hv).1 h1]
  refine Submodule.span_mono (singleton_subset_iff.2
    ⟨emptyGraph _, ⟨fun a => a.1.elim0, fun c => c.elim0⟩, _, ?_, rfl⟩)
  refine (CobordismGraph.figure_withoutRibbons rfl rfl _).trans
    (Prod.ext (Set.eq_empty_of_forall_notMem ?_).symm (Set.eq_empty_of_forall_notMem ?_).symm)
  · rintro _ ⟨⟨c, _⟩, -⟩
    exact c.elim0
  · rintro _ ⟨c, -⟩
    exact c.elim0

include hθ hD in
/-- **Connected surfaces**: the span is the space if the loops span. -/
theorem bridgedSpan_eq_top_of_connectedSpace
    (hloops : ∀ g (hg : 0 < g) p₀, Submodule.span k (loopVectors Z hg p₀) = ⊤)
    (M : ExtendedXSurface PUnit.{1} PUnit.unit) [ConnectedSpace M.toXManifold.M] :
    bridgedSpan Z.isGraphTQFT.1 hfin M = ⊤ := by
  have : ConnectedSpace (toClosedSurface M.toXManifold).carrier :=
    inferInstanceAs (ConnectedSpace M.toXManifold.M)
  have : ConnectedSpace (toClosedSurface M.toXManifold).toOther.carrier :=
    inferInstanceAs (ConnectedSpace M.toXManifold.M)
  obtain ⟨g, e, he, p, -, hp⟩ := exists_genus M.toXManifold
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have : Subsingleton
        (singularCohomologyB ℝ (toClosedSurface M.toXManifold).carrier ℝ 1) := by
      have := (toClosedSurface M.toXManifold).finiteDimensional_cohomologyOne
      refine (Module.finrank_zero_iff (R := ℝ)).1 ?_
      have h := (toClosedSurface M.toXManifold).finrank_cohomologyOne_add_eulerChar
        ((Canon.StandardSurface.hasEulerChar_surface 0).of_homeomorph e.toHomeomorph.symm)
      rw [Nat.card_of_subsingleton (Classical.arbitrary _)] at h
      push_cast at h
      omega
    obtain ⟨φ, hφ, -⟩ := Spanning.exists_diffeomorph_sphere_vectors_of_subsingleton
      (toClosedSurface M.toXManifold) (ι := Empty) (p := Empty.elim) (q := Empty.elim)
      (fun a => a.elim) (fun a => a.elim) (fun a => a.elim) (fun a => a.elim)
    refine bridgedSpan_eq_top_of_sphere hθ hD Z hfin M φ (fun m => ?_) (p₀ := φ p) ?_
    · refine (ManifoldOrientation.preservesAt_toOrientation_iff M.toXManifold.orientation _ m).1 ?_
      rw [SphereCobordism.toOrientation_ofOrientation]
      exact hφ m
    · rw [hp, image_singleton]
      rfl
  · refine bridgedSpan_eq_top_of_bordism hθ hD Z hfin (loopSurface g) (range_eq_empty _)
      (Model.bordism g) (e p) (existsUnique_model_basepoint g (e p)) ?_ M e he ?_
    · refine top_le_iff.1 ((hloops g hg (e p)).ge.trans (Submodule.span_mono ?_))
      rintro _ ⟨γ, T, hT, rfl⟩
      exact ⟨modelLoops hg (e p), γ, T, hT, rfl⟩
    · rw [hp, image_singleton]
      rfl

include hθ hD in
/-- **The bridged vectors span every space if the loops span.** -/
theorem bridgedSpan_eq_top_of_loops {X : Type v'} [TopologicalSpace X] {x : X}
    (hloops : ∀ g (hg : 0 < g) p₀, Submodule.span k (loopVectors Z hg p₀) = ⊤)
    (M : ExtendedXSurface X x) : bridgedSpan Z.isGraphTQFT.1 hfin M = ⊤ := by
  suffices h : ∀ (c : ℕ) (N : XManifold.{0} PUnit.{1} PUnit.unit 2),
      Nat.card (ConnectedComponents N.M) = c → ∀ L hL,
        bridgedSpan Z.isGraphTQFT.1 hfin (⟨N, L, hL⟩ : ExtendedXSurface _ _) = ⊤ from
    h _ (forgetSurface M).toXManifold rfl M.lagrangian M.isLagrangian
  intro c
  induction c using Nat.strong_induction_on with | _ c ih => ?_
  intro N hc L hL
  let E := rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin
  rcases isEmpty_or_nonempty N.M with hN | ⟨⟨p⟩⟩
  · refine Submodule.eq_top_iff'.2 fun a => ?_
    have hu := unit_mem_bridgedSpan Z.isGraphTQFT.1 hfin (⟨N, L, hL⟩ : ExtendedXSurface _ _) hN
    have ha := Submodule.smul_mem _ (E.unitIso ⟨N, L, hL⟩ hN a) hu
    rwa [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply] at ha
  by_cases hall : ∀ q, q ∈ connectedComponent p
  · have : ConnectedSpace (⟨N, L, hL⟩ : ExtendedXSurface _ _).toXManifold.M :=
      { toPreconnectedSpace := ⟨(eq_univ_of_forall hall : connectedComponent p = univ) ▸
          isPreconnected_connectedComponent⟩, toNonempty := ⟨p⟩ }
    exact bridgedSpan_eq_top_of_connectedSpace hθ hD Z hfin hloops _
  obtain ⟨q, hq⟩ := not_forall.1 hall
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) N.M
  have : DiscreteTopology (ConnectedComponents N.M) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  have : Finite (ConnectedComponents N.M) := finite_of_compact_of_discrete
  let U : TopologicalSpace.Opens N.M := ⟨connectedComponent p, isOpen_connectedComponent⟩
  have hU : IsClosed (U : Set N.M) := isClosed_connectedComponent
  have hcard : ∀ (U : TopologicalSpace.Opens N.M) (hU : IsClosed (U : Set N.M)) (b : N.M),
      b ∉ U → Nat.card (ConnectedComponents (restrictManifold N U hU).M) < c := fun U hU b hb =>
    hc ▸ card_connectedComponents_piece_lt U.2.isOpenEmbedding_subtypeVal
      (Subtype.range_coe.symm ▸ hU) (fun h => hb (Subtype.range_coe.le h))
  obtain ⟨L₁, hL₁⟩ := BordismB.ClosedOrientedManifold.exists_isLagrangianB
    (toClosedSurface (restrictManifold N U hU))
  obtain ⟨L₂, hL₂⟩ := BordismB.ClosedOrientedManifold.exists_isLagrangianB
    (toClosedSurface (restrictManifold N ⟨(U : Set N.M)ᶜ, hU.isOpen_compl⟩
      (isClosed_compl_iff.2 U.2)))
  have h₁ := ih _ (hcard U hU q hq) (restrictManifold N U hU) rfl L₁ hL₁
  have h₂ := ih _ (hcard _ (isClosed_compl_iff.2 U.2) p fun h =>
    (show p ∉ connectedComponent p from h) mem_connectedComponent)
    (restrictManifold N ⟨(U : Set N.M)ᶜ, hU.isOpen_compl⟩ (isClosed_compl_iff.2 U.2)) rfl L₂ hL₂
  let M₀ := unionSurface ⟨_, L₁, hL₁⟩ ⟨_, L₂, hL₂⟩ (restrictUnion N U hU)
  let D₀ := unionData ⟨_, L₁, hL₁⟩ ⟨_, L₂, hL₂⟩ (restrictUnion N U hU)
  have hD₀ : ∀ t, (E.tensorIso D₀).symm t ∈ bridgedSpan Z.isGraphTQFT.1 hfin M₀ := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y z =>
      exact tensor_mem_bridgedSpan Z.isGraphTQFT.1 hfin D₀ (h₁ ▸ Submodule.mem_top)
        (h₂ ▸ Submodule.mem_top)
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  have key : ∀ b : E.space M₀, b ∈ bridgedSpan Z.isGraphTQFT.1 hfin M₀ := fun b =>
    LinearEquiv.symm_apply_apply (E.tensorIso D₀) b ▸ hD₀ (E.tensorIso D₀ b)
  refine Submodule.eq_top_iff'.2 fun a => ?_
  obtain ⟨n, hn⟩ := exists_changeW_inverse E (⟨N, L, hL⟩ : ExtendedXSurface _ _) M₀.lagrangian
    M₀.isLagrangian
  exact hn a ▸ τ_mem_bridgedSpan Z.isGraphTQFT.1 hfin (changeW M₀ L hL n) (key _)

end ShortProofs.SurgeryHQFT

end
