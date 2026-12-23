/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.SpherePair
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Spanning
import Canon.Lemmas.Bordism.GluingDomains

/-!
# A graph off given boxes with a non-zero closed value

A closed connected manifold is a punctured manifold closed by a ball, and a ball closes the
punctured sphere to the sphere, whose number is not zero.  The punctured manifold spans what the
punctured sphere does, so some coloured graph in it has a closed value other than zero; its boxes
are then moved off given ones.

## Main results

* `ShortProofs.SurgeryHQFT.exists_boxedVectors_ne_zero`: some boxed vector is not zero.
* `ShortProofs.SurgeryHQFT.exists_closed_ne_zero`: with boxes off those of a given graph.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory DGGPR Set Function Filter HQFT DefectTQFT
open SkeinStructure.GraphBasis FieldTheoryResults.SurgeryHQFT Metric

noncomputable section

universe w v' v u

namespace ShortProofs.SurgeryHQFT

/-- All points of a bordism between empty surfaces are interior. -/
theorem isInteriorPoint_of_closed {m : ℕ} {M N : BordismB.ClosedOrientedManifold m}
    [IsEmpty M.carrier] [IsEmpty N.carrier] (W : BordismB M N) (x : W.carrier) :
    (𝓡∂ (m + 1)).IsInteriorPoint x := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro h
  have h' : x ∈ (𝓡∂ (m + 1)).boundary W.carrier := h
  rw [W.boundary_eq] at h'
  rcases h' with ⟨p, -, -⟩ | ⟨p, -, -⟩ <;> exact isEmptyElim p.2

/-- A closed connected bordism is a ball and a connected puncture glued along a sphere. -/
theorem exists_ballCut {N : BordismB.ClosedOrientedManifold 2} [IsEmpty N.carrier]
    (W : BordismB (BordismB.ClosedOrientedManifold.empty 2) N) [ConnectedSpace W.carrier] :
    ∃ (i : EuclideanSpace ℝ (Fin (2 + 1)) → W.carrier)
      (B : BordismB (BordismB.ClosedOrientedManifold.empty 2)
        (BordismB.ClosedOrientedManifold.sphere 2))
      (V : BordismB (BordismB.ClosedOrientedManifold.sphere 2) N) (jB : B.carrier → W.carrier)
      (jV : V.carrier → W.carrier),
      W.IsBall i ∧ IsGluing B V W jB jV ∧ range jB = i '' closedBall 0 1 ∧
        (∀ z : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1,
          jB (B.outEnd z) = i (z : EuclideanSpace ℝ (Fin (2 + 1)))) ∧
        ConnectedSpace V.carrier := by
  obtain ⟨p⟩ := (inferInstance : Nonempty W.carrier)
  obtain ⟨i, hi, -, -⟩ := exists_isBall_subset (isInteriorPoint_of_closed W p)
    (univ_mem (f := 𝓝 p))
  obtain ⟨B, V, jB, jV, hG, hV, hrB, hr, hin, hend⟩ := exists_isGluing_ball two_pos hi
  exact ⟨i, B, V, jB, jV, hi, hG, hrB, fun z => ((hG.eq_iff _ _).2 ⟨z, rfl, rfl⟩).trans (hin z),
    IsPuncture.connectedSpace two_pos (W := W) (i := i) ⟨hi, jV, hV, hr, hin, hend⟩⟩

/-- Balls cut out of two bordisms are equivalent fillings of the sphere. -/
theorem ballPiece_equiv {N N' : BordismB.ClosedOrientedManifold 2}
    {W : BordismB (BordismB.ClosedOrientedManifold.empty 2) N}
    {W' : BordismB (BordismB.ClosedOrientedManifold.empty 2) N'}
    {i : EuclideanSpace ℝ (Fin (2 + 1)) → W.carrier}
    {i' : EuclideanSpace ℝ (Fin (2 + 1)) → W'.carrier}
    {B B' : BordismB (BordismB.ClosedOrientedManifold.empty 2)
      (BordismB.ClosedOrientedManifold.sphere 2)}
    {jB : B.carrier → W.carrier} {jB' : B'.carrier → W'.carrier}
    (hi : W.IsBall i) (hi' : W'.IsBall i') (hB : IsDomain W.orientation B jB)
    (hB' : IsDomain W'.orientation B' jB') (hr : range jB = i '' closedBall 0 1)
    (hr' : range jB' = i' '' closedBall 0 1)
    (hout : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1,
      jB (B.outEnd z) = i (z : EuclideanSpace ℝ (Fin (2 + 1))))
    (hout' : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1,
      jB' (B'.outEnd z) = i' (z : EuclideanSpace ℝ (Fin (2 + 1)))) : B.Equiv B' := by
  have h : i ∘ (invFun i ∘ jB) = jB := funext fun b => invFun_eq (by
    obtain ⟨v, -, hv⟩ := hr.subset (mem_range_self b)
    exact ⟨v, hv⟩)
  have h' : i' ∘ (invFun i' ∘ jB') = jB' := funext fun b => invFun_eq (by
    obtain ⟨v, -, hv⟩ := hr'.subset (mem_range_self b)
    exact ⟨v, hv⟩)
  have hd : IsDomain (Manifold.Orientation.euclidean (2 + 1)) B (invFun i ∘ jB) :=
    IsDomain.lift (F := i) (by rwa [h]) hi.2.1 hi.1 hi.2.2
  have hd' : IsDomain (Manifold.Orientation.euclidean (2 + 1)) B' (invFun i' ∘ jB') :=
    IsDomain.lift (F := i') (by rwa [h']) hi'.2.1 hi'.1 hi'.2.2
  refine hd.equiv hd' ?_ (fun x => isEmptyElim x) fun z => ?_
  · have e : range (invFun i ∘ jB) = closedBall 0 1 := hi.2.1.image_injective
      ((range_comp i _).symm.trans ((congrArg range h).trans hr))
    have e' : range (invFun i' ∘ jB') = closedBall 0 1 := hi'.2.1.image_injective
      ((range_comp i' _).symm.trans ((congrArg range h').trans hr'))
    exact e.trans e'.symm
  · show invFun i (jB (B.outEnd z)) = invFun i' (jB' (B'.outEnd z))
    exact ((congrArg (invFun i) (hout z)).trans (leftInverse_invFun hi.2.1 _)).trans
      ((congrArg (invFun i') (hout' z)).trans (leftInverse_invFun hi'.2.1 _)).symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {k : Type w} [Field k] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  [BraidedCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A ball cut out of a closed connected bordism does not kill the vector of the rest, if the
number of the closed bordism is not zero. -/
theorem map_ball_fillingVector_ne_zero (hT : IsLocalTheory θ obj map μ u)
    {E : BordismB.ExtendedSurface}
    (hE : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ E.surface.carrier ℝ 1))
    {V : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface E.surface}
    {B : BordismB E.surface (DecoratedSurface.empty : DecoratedSurface C).surface}
    {Y : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface
      (DecoratedSurface.empty : DecoratedSurface C).surface} {jV : V.carrier → Y.carrier}
    {jB : B.carrier → Y.carrier} (hG : V.IsGluing B Y jV jB)
    (hY : u.inv.hom ((u.hom ≫ map (DecoratedCobordism.plain (C := C)
      (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) rfl rfl Y 0)).hom (1 : k)) ≠ 0) :
    (map (DecoratedCobordism.plain (S := DecoratedSurface.ofExtended E)
      (S' := DecoratedSurface.empty) rfl rfl B 0)).hom (fillingVector map u
        (DecoratedCobordism.plain (S := DecoratedSurface.empty)
          (S' := DecoratedSurface.ofExtended E) rfl rfl V 0)) ≠ 0 := fun h0 => by
  refine hY ?_
  rw [hT.functor.map_comp _ _ _ (isGluing_plain_plain (C := C) (S := DecoratedSurface.empty)
    (T := DecoratedSurface.ofExtended E) (U := DecoratedSurface.empty) rfl rfl rfl hE hG 0),
    ← Category.assoc]
  exact (congrArg _ h0).trans (map_zero _)

/-- A boxed vector of a piece which the rest of a closed bordism does not kill gives a boxed vector
of the whole other than zero. -/
theorem exists_boxedVectors_of_isGluing (hT : IsLocalTheory θ obj map μ u)
    {E : BordismB.ExtendedSurface}
    (hE : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ E.surface.carrier ℝ 1))
    {V : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface E.surface}
    {B : BordismB E.surface ExtendedSurface.empty.surface}
    {Y : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface
      ExtendedSurface.empty.surface} {jV : V.carrier → Y.carrier}
    {jB : B.carrier → Y.carrier} (hG : V.IsGluing B Y jV jB) {P : Set E.surface.carrier}
    (hP : ∀ m : E.surface.carrier, ∃! p, p ∈ P ∧ p ∈ connectedComponent m)
    (hB : ∀ m : ExtendedSurface.empty.surface.carrier,
      ∃! p, p ∈ (∅ : Set ExtendedSurface.empty.surface.carrier) ∧ p ∈ connectedComponent m)
    {x : obj (DecoratedSurface.ofExtended E)} (hx : x ∈ boxedVectors map u P hP V univ)
    (hx0 : (map (DecoratedCobordism.plain (S := DecoratedSurface.ofExtended E)
      (S' := DecoratedSurface.empty) rfl rfl B 0)).hom x ≠ 0) :
    ∃ y ∈ boxedVectors map u (∅ : Set ExtendedSurface.empty.surface.carrier) hB Y univ,
      y ≠ 0 := by
  obtain ⟨Γ, γ, T, l, -, hTγ, rfl⟩ := hx
  have hV := hG.isDomain_left
  obtain ⟨Γ₁, γ₁, hγ₁, -, -⟩ := exists_map_boxes
    (V' := bareOfBordism Y (∅ : Set ExtendedSurface.empty.surface.carrier) hB) γ (j := jV)
    isOpen_univ (subset_univ _) hV.2.1.contMDiffOn hV.1.injOn fun z _ _ => by
      show (bareOfBordism V P hP).orientation.toOrientation.PreservesAt
        (bareOfBordism Y (∅ : Set ExtendedSurface.empty.surface.carrier)
          hB).orientation.toOrientation jV z
      rw [show (bareOfBordism V P hP).orientation.toOrientation = V.orientation from
          SphereCobordism.toOrientation_ofOrientation _,
        show (bareOfBordism Y (∅ : Set ExtendedSurface.empty.surface.carrier)
          hB).orientation.toOrientation = Y.orientation from
          SphereCobordism.toOrientation_ofOrientation _]
      exact Manifold.Orientation.preserves_iff_forall_preservesAt.1 hV.2.2.2 z
  obtain ⟨T₁, hT₁, -⟩ := exists_graph_of_colours γ₁
  have hX := isGluing_plain_right (C := C) (S := DecoratedSurface.empty)
    (T := DecoratedSurface.ofExtended E) (U := DecoratedSurface.empty) rfl rfl rfl hE hG
    (hT₁.trans (hγ₁.trans (congrArg (fun F : BordismFigure C V.carrier => F.map jV) hTγ.symm))) l
  refine ⟨_, ⟨Γ₁, γ₁, T₁, l, subset_univ _, hT₁, rfl⟩, fun h0 => hx0 ?_⟩
  have h1 : (u.hom ≫ map (⟨Y, T₁, l⟩ : DecoratedCobordism (DecoratedSurface.empty :
    DecoratedSurface C) DecoratedSurface.empty)).hom (1 : k) = 0 := h0
  rw [hT.functor.map_comp _ _ _ hX, ← Category.assoc] at h1
  exact h1

omit [BraidedCategory C] [Preadditive C] [Linear k C] in
/-- The vector of a bordism without ribbons is boxed. -/
theorem fillingVector_mem_boxedVectors {E : BordismB.ExtendedSurface} {P : Set E.surface.carrier}
    (hP : ∀ m : E.surface.carrier, ∃! p, p ∈ P ∧ p ∈ connectedComponent m)
    (V : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface E.surface) :
    fillingVector map u (DecoratedCobordism.plain (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.ofExtended E) rfl rfl V 0) ∈ boxedVectors map u P hP V univ := by
  let γ : GraphColours (emptyGraph (bareOfBordism V P hP).toCobordism) C :=
    ⟨fun a => a.1.elim0, fun c => c.elim0⟩
  have hγ : γ.figure = (∅, ∅) := by
    refine Prod.ext (eq_empty_of_forall_notMem ?_) (eq_empty_of_forall_notMem ?_)
    · rintro z ⟨a, -⟩
      exact a.1.elim0
    · rintro z ⟨c, -⟩
      exact c.elim0
  exact ⟨_, γ, _, 0, subset_univ _, (CobordismGraph.figure_withoutRibbons _ _ _).trans hγ.symm, rfl⟩

/-- **Some boxed vector of a closed connected manifold is not zero**, in a local theory in which
the number of the sphere is not zero. -/
theorem exists_boxedVectors_ne_zero (hT : IsLocalTheory θ obj map μ u) {G : C}
    (htrade : HasTradeLaw map u G (𝟙_ C)) {a : k} (ha : a ≠ 0)
    (hloop : RibbonDiagramB.eval θ (loopExpr (𝟙_ C)) =
      a • RibbonDiagramB.eval θ (RibbonDiagramB.id FreeMonoidalCategory.unit))
    (hsphere : u.inv.hom ((u.hom ≫ map (DecoratedCobordism.plain (C := C)
      (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) rfl rfl
      (BordismB.sphere 2) 0)).hom (1 : k)) ≠ 0)
    (W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface
      ExtendedSurface.empty.surface) [ConnectedSpace W.carrier]
    (hB : ∀ m : ExtendedSurface.empty.surface.carrier,
      ∃! p, p ∈ (∅ : Set ExtendedSurface.empty.surface.carrier) ∧ p ∈ connectedComponent m) :
    ∃ x ∈ boxedVectors map u (∅ : Set ExtendedSurface.empty.surface.carrier) hB W univ,
      x ≠ 0 := by
  -- balls in the manifold and in the sphere
  have : ConnectedSpace W.reverse.carrier := ‹ConnectedSpace W.carrier›
  obtain ⟨i, B, V, jB, jV, hi, hG, hr, hout, hVc⟩ := exists_ballCut W.reverse
  have : ConnectedSpace (BordismB.sphere 2).reverse.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num))
      (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) zero_le_one)
  obtain ⟨i', B', V', jB', jV', hi', hG', hr', hout', hVc'⟩ :=
    exists_ballCut (BordismB.sphere 2).reverse
  let E : BordismB.ExtendedSurface := CGP.extendedSphere
  have hE : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ E.surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  -- the ball does not kill the punctured sphere
  have hne := map_ball_fillingVector_ne_zero (E := E) hT hE (isGluing_of_reverse hG')
    hsphere
  have hNN : map (DecoratedCobordism.plain (C := C) (S := DecoratedSurface.ofExtended E)
      (S' := DecoratedSurface.empty) rfl rfl B'.reverse 0) =
      map (DecoratedCobordism.plain (S := DecoratedSurface.ofExtended E)
        (S' := DecoratedSurface.empty) rfl rfl B.reverse 0) := by
    obtain ⟨ψ, hψ, hin, hψout⟩ := ballPiece_equiv hi' hi hG'.isDomain_left hG.isDomain_left hr' hr
      hout' hout
    refine hT.functor.map_congr _ _ ⟨ψ, ⟨Manifold.Orientation.neg_preserves_iff.2
      (Manifold.Orientation.reverses_neg_iff.2 hψ), hψout, hin⟩, ?_, rfl⟩
    exact (map_figure_withoutRibbons (C := C) (S := DecoratedSurface.ofExtended E)
      (T := DecoratedSurface.empty) rfl rfl B'.reverse ψ).trans
        (CobordismGraph.figure_withoutRibbons (C := C) (S := DecoratedSurface.ofExtended E)
          (S' := DecoratedSurface.empty) rfl rfl B.reverse).symm
  -- nor does it kill every boxed vector of the puncture
  obtain ⟨P, hP⟩ := exists_basepoints E.surface
  have : ConnectedSpace V.reverse.carrier := hVc
  have : ConnectedSpace V'.reverse.carrier := hVc'
  have : Nonempty E.surface.carrier := BordismB.ClosedOrientedManifold.nonempty_sphere_carrier 2
  by_contra hcon
  push Not at hcon
  have hker := Submodule.span_le (p := LinearMap.ker (map (DecoratedCobordism.plain (C := C)
    (S := DecoratedSurface.ofExtended E) (S' := DecoratedSurface.empty) rfl rfl B.reverse
      0)).hom).2 (fun x hx => LinearMap.mem_ker.2 (by_contra fun hx0 => by
    obtain ⟨y, hy, hy0⟩ :=
      exists_boxedVectors_of_isGluing hT hE (isGluing_of_reverse hG) hP hB hx hx0
    exact hy0 (hcon y hy)))
    (boxedVectors_subset_span hT htrade ha hloop (V := V.reverse)
      (fillingVector_mem_boxedVectors hP V'.reverse))
  exact hne ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hNN) _).trans
    (LinearMap.mem_ker.1 hker))

section Modular

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {r : k} {X : Type v'} [TopologicalSpace X] {x : X}

/-- **A graph off given boxes with a non-zero closed value.**  In a theory of a modular category
every closed connected manifold has, at each weight, a coloured graph with boxes off those of a
given graph whose number is not zero. -/
theorem exists_closed_ne_zero (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) {W : XCobordism.{0} X x 2}
    [IsEmpty W.base₀.M] [IsEmpty W.base₁.M] [ConnectedSpace W.W] (Γ₀ : RibbonGraph W.toCobordism)
    (n : ℤ) :
    ∃ (Γ : RibbonGraph W.toCobordism) (γ : GraphColours Γ C),
      Disjoint (boxSet Γ) (boxSet Γ₀) ∧
        DefectTQFT.closedValue Z.map Z.unit (γ.closed n) ≠ 0 := by
  obtain ⟨G, htrade⟩ := exists_hasTradeLaw hθ hr Z (𝟙_ C)
  let O : Outlet W ExtendedSurface.empty.surface := emptyOutlet W
  let V : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface
      ExtendedSurface.empty.surface := extendedOutletBordism C O
  have : ConnectedSpace V.carrier := ‹ConnectedSpace W.W›
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty (C := PUnit.{1})
  have hB : ∀ m : ExtendedSurface.empty.surface.carrier,
      ∃! p, p ∈ (∅ : Set ExtendedSurface.empty.surface.carrier) ∧ p ∈ connectedComponent m :=
    fun m => isEmptyElim m
  obtain ⟨y, hy, hy0⟩ := exists_boxedVectors_ne_zero (isLocalTheory hθ hr Z) htrade one_ne_zero
    ((eval_loopExpr_unit hθ).trans (one_smul k _).symm) (closedValue_sphere_ne_zero hθ hr Z 0) V hB
  -- moved off the given boxes
  let γ₀ : GraphColours Γ₀ C := ⟨fun _ => 𝟙_ C, fun _ => 0⟩
  obtain ⟨Γ₀', -, -, hΓ₀'⟩ := exists_sameBoxes
    (U' := bareOfBordism V (∅ : Set ExtendedSurface.empty.surface.carrier) hB) γ₀
    (j := fun p => p) contMDiff_id injective_id fun z => by
      rw [show (bareOfBordism V (∅ : Set ExtendedSurface.empty.surface.carrier)
        hB).orientation.toOrientation = V.orientation from
          SphereCobordism.toOrientation_ofOrientation _]
      exact V.orientation.preservesAt_id z
  obtain ⟨Γ₁, γ₁, T₁, l, hΓ₁, hT₁, rfl⟩ :=
    boxedVectors_subset_span_off (E := ExtendedSurface.empty) Z.isGraphTQFT.1 Γ₀' hy
  obtain ⟨Γ₂, γ₂, hγ₂, hΓ₂⟩ := exists_sameBoxes (U' := W) γ₁
    (j := fun p => p) contMDiff_id injective_id fun z => by
      rw [show (bareOfBordism V (∅ : Set ExtendedSurface.empty.surface.carrier)
        hB).orientation.toOrientation = V.orientation from
          SphereCobordism.toOrientation_ofOrientation _]
      exact V.orientation.preservesAt_id z
  refine ⟨Γ₂, γ₂, ?_, fun h0 => hy0 ?_⟩
  · rw [hΓ₂]
    exact disjoint_left.2 fun p ⟨q, hq, e⟩ h₀ => hΓ₁ hq (hΓ₀'.ge ⟨p, h₀, e.symm⟩)
  let M : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty := ⟨V, T₁, l⟩
  -- the number of the moved graph is that of its vector
  have hM : Z.map M = Z.map (γ₂.closed l) := by
    refine Z.isGraphTQFT.1.map_congr M (γ₂.closed l)
      ⟨Diffeomorph.refl (𝓡∂ (2 + 1)) V.carrier ∞, isBordismEquiv_of_eq_off
        (Diffeomorph.refl (𝓡∂ (2 + 1)) V.carrier ∞)
        (Manifold.Orientation.preserves_diffeomorph_refl _) isCompact_empty (empty_subset _)
        fun _ _ => rfl, ?_, rfl⟩
    exact ((BordismFigure.map_id_eq _).trans hT₁).trans
      ((BordismFigure.map_id_eq _).symm.trans (hγ₂.symm.trans (γ₂.figure_closed l).symm))
  obtain ⟨c, hc⟩ := DefectTQFT.MappingCylinder.exists_weightFactor Z.isGraphTQFT.1
  show (Z.unit.hom ≫ Z.map M).hom (1 : k) = 0
  rw [hM]
  show (Z.unit.hom ≫ Z.map (DefectTQFT.MappingCylinder.reweight (γ₂.closed n) l)).hom (1 : k) = 0
  rw [hc, Linear.comp_smul]
  have : (Z.unit.hom ≫ Z.map (γ₂.closed n)).hom (1 : k) = 0 :=
    Z.unit.toLinearEquiv.symm.map_eq_zero_iff.1 h0
  rw [ModuleCat.hom_smul, LinearMap.smul_apply, this, smul_zero]

end Modular

end ShortProofs.SurgeryHQFT

end
