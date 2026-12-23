/-
A local modification of a graph with a class which is not zero, in space minus an axis.
-/
import Canon.Lemmas.CGP.Modification.HalfSpaceSphere
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# A local modification with a class which winds around an axis

Euclidean 3-space minus the axis of the third coordinate, charted over the half-space, is an
oriented 3-manifold with a class of first cohomology which takes a given value `a` on the
circles around the axis.  Its restrictions to the complement of a graph drawn in a coordinate
cube vanish on the meridians of the graph.  Hence they can be added to both classes of a local
modification.

## Main definitions and results

* `CGP.axisComplement`: space minus the axis.
* `CGP.axisCube`: a coordinate cube of it which is an open embedding of space.
* `CGP.exists_modification_axisSpace`: the graphs and classes of a local modification `(T, ω)`,
  `(T', ω')` such that outside every compact set there is a loop on which `ω` takes the value
  `a`.
-/

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB RibbonSkein AlgebraicTopology
  QuantumGroup.UnrolledSl2
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

/-- Euclidean 3-space minus the axis of the third coordinate. -/
def axisComplement : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{v | ((v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I ≠ 0},
    isOpen_ne_fun (by fun_prop) continuous_const⟩

/-- The first two coordinates of a point off the axis, as a complex number. -/
def axisFunction (v : ↥axisComplement) : ℂ :=
  (((v : EuclideanSpace ℝ (Fin 3)) 0 : ℝ) : ℂ) +
    (((v : EuclideanSpace ℝ (Fin 3)) 1 : ℝ) : ℂ) * Complex.I

/-- The function `axisFunction` is continuous. -/
theorem continuous_axisFunction : Continuous axisFunction := by
  unfold axisFunction
  fun_prop

/-- The function `axisFunction` has no zero. -/
theorem axisFunction_ne_zero (v : ↥axisComplement) : axisFunction v ≠ 0 :=
  v.2

/-- The map of space that applies the exponential to the first coordinate. -/
def expFirst (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.exp p.1, p.2)

/-- The image of space under `expFirst` avoids the axis. -/
theorem ofCoords3_expFirst_mem (p : ℝ × ℝ × ℝ) : Skein.ofCoords3 (expFirst p) ∈ axisComplement := by
  intro h
  have h0 := congrArg Complex.re h
  simp [Skein.ofCoords3_apply, expFirst] at h0
  simp [Complex.exp_ofReal_re, Real.exp_ne_zero] at h0

/-- A coordinate cube of space minus the axis: the first coordinate goes through the
exponential. -/
def axisCube (p : ℝ × ℝ × ℝ) : ↥axisComplement :=
  ⟨Skein.ofCoords3 (expFirst p), ofCoords3_expFirst_mem p⟩

/-- The coordinate cube is an open embedding of space. -/
theorem isOpenEmbedding_axisCube : Topology.IsOpenEmbedding axisCube := by
  have he : Topology.IsOpenEmbedding (Skein.ofCoords3 : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :=
    (Homeomorph.mk ⟨Skein.ofCoords3, Knot.coords3, Skein.coords3_ofCoords3,
      Skein.ofCoords3_coords3⟩ Skein.ofCoords3.continuous Knot.coords3.continuous).isOpenEmbedding
  have hexp : Topology.IsOpenEmbedding expFirst :=
    Real.isOpenEmbedding_exp.prodMap Topology.IsOpenEmbedding.id
  exact Topology.IsOpenEmbedding.of_comp axisCube axisComplement.isOpen.isOpenEmbedding_subtypeVal
    (he.comp hexp)

/-- The orientation of space minus the axis induced by the standard one of Euclidean space. -/
def axisOrientation : Manifold.Orientation (𝓡 3) ↥axisComplement :=
  (Manifold.Orientation.euclidean 3).restrictOpens axisComplement

/-- The coordinate cube of space minus the axis is oriented. -/
theorem isOrientedCube_axisCube : IsOrientedCube axisOrientation axisCube := by
  have hs : ContDiff ℝ ∞ expFirst :=
    (Real.contDiff_exp.comp contDiff_fst).prodMk contDiff_snd
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ axisCube :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 (Skein.ofCoords3.contMDiff.comp hs.contMDiff)
  refine ⟨hc, fun p => ?_, isOpenEmbedding_axisCube.injective.injOn⟩
  have h1 : HasFDerivAt expFirst
      (((Real.exp p.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((hasFDerivAt_fst (𝕜 := ℝ)).exp).prodMk hasFDerivAt_snd
  have hpos : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) expFirst p := by
    refine preservesAt_space_of_det3_pos ?_
    rw [h1.fderiv]
    simp [det3, Real.exp_pos]
  have h2 := (preserves_ofCoords3 (expFirst p)).comp hpos
    (Skein.ofCoords3.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    (hs.contMDiff.mdifferentiableAt (by simp))
  exact Manifold.Orientation.PreservesAt.of_comp_left
    ((Manifold.Orientation.euclidean 3).restrictOpens_preserves axisComplement (axisCube p)) h2
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((hc p).mdifferentiableAt (by simp))

/-- Space minus the axis, charted over the half-space. -/
abbrev AxisSpace : Type :=
  Manifold.OverHalfSpace 3 ↥axisComplement

/-- The standard orientation of space minus the axis charted over the half-space. -/
def axisSpaceOrientation : Manifold.Orientation (𝓡∂ (2 + 1)) AxisSpace :=
  Manifold.OverHalfSpace.orientation 3 axisOrientation

/-- The identity from space minus the axis to the same charted over the half-space. -/
def toAxisSpace : ↥axisComplement ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ AxisSpace :=
  Manifold.OverHalfSpace.diffeomorph 3 ↥axisComplement ∞

/-- The identity preserves orientation. -/
theorem preserves_toAxisSpace : axisOrientation.Preserves axisSpaceOrientation toAxisSpace :=
  Manifold.ModelChange.preserves_equiv _ _ _

/-- The coordinate cube, in space minus the axis charted over the half-space. -/
theorem isOrientedCube_toAxisSpace_axisCube :
    IsOrientedCube axisSpaceOrientation (toAxisSpace ∘ axisCube) :=
  isOrientedCube_axisCube.comp_diffeomorph _ preserves_toAxisSpace

/-- The circle of radius `1` around the axis at the height `h`. -/
def axisLoopPoint (h : ℝ) (z : Circle) : AxisSpace :=
  toAxisSpace ⟨Skein.ofCoords3 ((z : ℂ).re, (z : ℂ).im, h), by
    intro he
    have h0 : ((z : ℂ).re : ℂ) + ((z : ℂ).im : ℂ) * Complex.I = 0 := by
      simp [Skein.ofCoords3_apply] at he
    rw [Complex.re_add_im] at h0
    exact Circle.coe_ne_zero z h0⟩

/-- The circles around the axis leave every compact set. -/
theorem exists_axisLoopPoint_notMem {K : Set AxisSpace} (hK : IsCompact K) :
    ∃ h : ℝ, ∀ z, axisLoopPoint h z ∉ K := by
  have hc : Continuous fun v : AxisSpace =>
      ((toAxisSpace.symm v : ↥axisComplement) : EuclideanSpace ℝ (Fin 3)) 2 := by
    have := toAxisSpace.symm.continuous
    fun_prop
  obtain ⟨b, hb⟩ := (hK.image hc).bddAbove
  refine ⟨b + 1, fun z hz => ?_⟩
  have h1 := hb ⟨_, hz, rfl⟩
  simp [axisLoopPoint, Skein.ofCoords3_apply] at h1
  linarith

/-- The direction around the axis, on the complement of a set of space minus the axis charted
over the half-space. -/
def axisDirection (S : Set AxisSpace) : C(↥Sᶜ, Circle) :=
  direction (F := fun v => axisFunction (toAxisSpace.symm v))
    (continuous_axisFunction.comp toAxisSpace.symm.continuous)
    fun _ hm => absurd hm (axisFunction_ne_zero _)

variable {A : Type*} [AddCommGroup A]

/-- The class of the complement of a set which takes the value `a` on the circles around the
axis. -/
def axisClass (S : Set AxisSpace) (a : A) : singularCohomologyB ℤ ↥Sᶜ A 1 :=
  singularCohomologyB.map ℤ A 1 (axisDirection S) (circleValueClass A a)

/-- The classes of the complements of two sets agree on the complement of a larger set. -/
theorem map_axisClass_eq {S S' U : Set AxisSpace} (a : A) (ι : C(↥Uᶜ, ↥Sᶜ)) (ι' : C(↥Uᶜ, ↥S'ᶜ))
    (hι : ∀ y, (ι y : AxisSpace) = y) (hι' : ∀ y, (ι' y : AxisSpace) = y) :
    singularCohomologyB.map ℤ A 1 ι (axisClass S a) =
      singularCohomologyB.map ℤ A 1 ι' (axisClass S' a) := by
  rw [axisClass, axisClass, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    ← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  congr 2
  ext1 y
  exact Circle.unitVector_congr
    (congrArg (fun v => axisFunction (toAxisSpace.symm v)) ((hι y).trans (hι' y).symm))
    (axisFunction_ne_zero _) (axisFunction_ne_zero _)

/-- Adding the pull-back along a map to the circle which is constant on the complement of a
larger set does not change the class there. -/
theorem map_add_axisClass_eq {S S' U : Set AxisSpace} (a b : A) (ℓ : C(↥S'ᶜ, Circle))
    (ι : C(↥Uᶜ, ↥Sᶜ)) (ι' : C(↥Uᶜ, ↥S'ᶜ)) (hι : ∀ y, (ι y : AxisSpace) = y)
    (hι' : ∀ y, (ι' y : AxisSpace) = y) (hℓ : ∀ y, ℓ (ι' y) = 1) :
    singularCohomologyB.map ℤ A 1 ι' (singularCohomologyB.map ℤ A 1 ℓ (circleValueClass A b) +
        axisClass S' a) = singularCohomologyB.map ℤ A 1 ι (axisClass S a) := by
  rw [map_add, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    show ℓ.comp ι' = ContinuousMap.const _ 1 from ContinuousMap.ext hℓ, map_const_circleValueClass,
    zero_add, map_axisClass_eq a ι ι' hι hι']

/-- The class around the axis vanishes on the meridians of every graph: a meridian bounds a disc
which avoids the axis. -/
theorem evalLoop_axisClass_of_isMeridian {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {T : InManifold C axisSpaceOrientation} {e : Set AxisSpace}
    {μ : C(Circle, ↥(T.support)ᶜ)} (hμ : T.IsMeridian e μ) (a : A) :
    singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ) (axisClass T.support a) = 0 := by
  obtain ⟨N, β, -, hdisc, hβ, -, -, hmeet, -, hμz⟩ := hμ
  have hw := winding_disc_of_ne_zero (S := T.support)
    (F := fun v => axisFunction (toAxisSpace.symm v))
    (continuous_axisFunction.comp toAxisSpace.symm.continuous)
    (fun _ hm => absurd hm (axisFunction_ne_zero _)) hdisc hβ.continuousOn hmeet
    (axisFunction_ne_zero _) μ hμz
  rw [axisClass, evalLoop_map_circleValueClass]
  erw [hw]
  exact zero_zsmul a

/-- The circle of radius `1` around the axis at the height `h`, as a closed curve in the
complement of a set which it avoids; the class around the axis takes the value `a` on it. -/
theorem exists_evalLoop_axisClass {S : Set AxisSpace} {h : ℝ}
    (hS : ∀ z, axisLoopPoint h z ∉ S) (a : A) :
    ∃ (y : ↥Sᶜ) (γ : Path y y), (∀ t, ∃ z, (γ t : AxisSpace) = axisLoopPoint h z) ∧
      singularCohomologyB.evalLoop ℤ A γ (axisClass S a) = a := by
  have hc : Continuous (axisLoopPoint h) := by
    refine toAxisSpace.continuous.comp (Continuous.subtype_mk ?_ _)
    fun_prop
  set μ : C(Circle, ↥Sᶜ) := ⟨fun z => ⟨axisLoopPoint h z, hS z⟩, hc.subtype_mk _⟩
  refine ⟨_, FundamentalGroup.circleLoop μ, fun t => ⟨_, rfl⟩, ?_⟩
  rw [axisClass, evalLoop_map_circleValueClass]
  rw [Circle.winding_of_hasFDerivAt_pos (h := fun w => w) continuous_id rfl (fun w hw _ => hw)
    (hasFDerivAt_id 0) (by simp) _ fun s => ?_, toAdd_ofAdd, one_zsmul]
  refine ⟨1, one_pos, ?_⟩
  show Complex.exp _ = ((1 : ℝ) : ℂ) * ((axisDirection S (μ (Circle.exp (2 * Real.pi * s))) :
    Circle) : ℂ)
  show Complex.exp _ = ((1 : ℝ) : ℂ) * ((Circle.unitVector (axisFunction _) (axisFunction_ne_zero _)
    : Circle) : ℂ)
  have he : axisFunction (toAxisSpace.symm (μ (Circle.exp (2 * Real.pi * s)) : AxisSpace)) =
      (Circle.exp (2 * Real.pi * s) : ℂ) := by
    simp [μ, axisLoopPoint, axisFunction, Skein.ofCoords3_apply]
  rw [Circle.coe_unitVector, he, Circle.norm_coe, Circle.coe_exp]
  push_cast
  simp

/-- A circle around the axis which avoids two sets and a third one is a closed curve in the
complement of each of the two, on which the class around the axis takes the value `a`. -/
theorem exists_loops_axisClass {S S' K : Set AxisSpace} {h : ℝ}
    (hS : ∀ z, axisLoopPoint h z ∉ S) (hS' : ∀ z, axisLoopPoint h z ∉ S')
    (hK : ∀ z, axisLoopPoint h z ∉ K) (a : A) :
    ∃ (y : ↥Sᶜ) (γ : Path y y) (y' : ↥S'ᶜ) (γ' : Path y' y'),
      (∀ t, (γ t : AxisSpace) = γ' t) ∧ (∀ t, (γ t : AxisSpace) ∉ K) ∧
        singularCohomologyB.evalLoop ℤ A γ (axisClass S a) = a := by
  obtain ⟨y, γ, hγ, hval⟩ := exists_evalLoop_axisClass hS a
  have hout : ∀ t, (γ t : AxisSpace) ∉ S' := fun t ht => by
    obtain ⟨z, hz⟩ := hγ t
    exact hS' z (hz ▸ ht)
  refine ⟨y, γ, _, ⟨⟨fun t => ⟨(γ t : AxisSpace), hout t⟩,
    (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩, rfl, Subtype.ext ?_⟩,
    fun _ => rfl, fun t ht => ?_, hval⟩
  · show (γ 1 : AxisSpace) = γ 0
    rw [γ.target, γ.source]
  · obtain ⟨z, hz⟩ := hγ t
    exact hK z (hz ▸ ht)

variable {r : ℕ} [NeZero r]

/-- The ribbon graph `Γ` of a local modification with `P = V_α ⊗ V_{-α}` and `f = g = Id_P`. -/
abbrev typicalBigon (r : ℕ) [NeZero r] (α : ℂ) :
    RibbonDiagramB (WeightModuleB r)
      (FreeMonoidalCategory.of (typicalModule r α ⊗ typicalModule r (-α), true))
      (FreeMonoidalCategory.of (typicalModule r α ⊗ typicalModule r (-α), true)) :=
  RibbonDiagramB.bigon (𝟙 _) (𝟙 _)

/-- The coordinate cube in which the edge is modified. -/
abbrev axisSlab : ℝ × ℝ × ℝ → AxisSpace :=
  (toAxisSpace ∘ axisCube) ∘ slab

/-- **The graphs and classes of a local modification with a class which is not zero.**  In space
minus an axis, let `α` be a complex number and `a` any value.  There are graphs `T`, `T'` which
differ by a graph `Γ` in the image of a cube, and classes `ω`, `ω'` which agree away from it,
the second compatible, such that outside every compact set there is a closed curve in the
complement of both graphs on which `ω` takes the value `a`. -/
theorem exists_modification_axisSpace (α : ℂ)
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ (T T' : InManifold (WeightModuleB r) axisSpaceOrientation)
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      ManifoldFigure.part T.figure (axisSlab '' Icc 0 1) =
          Figure.image (𝓡∂ (2 + 1)) axisSlab (RibbonDiagramB.figure
            (RibbonDiagramB.id (FreeMonoidalCategory.of
              (typicalModule r α ⊗ typicalModule r (-α), true)))) ∧
      ManifoldFigure.part T'.figure (axisSlab '' Icc 0 1) =
          Figure.image (𝓡∂ (2 + 1)) axisSlab (typicalBigon r α).figure ∧
      ManifoldFigure.part T.figure (axisSlab '' Icc 0 1)ᶜ =
          ManifoldFigure.part T'.figure (axisSlab '' Icc 0 1)ᶜ ∧
      (∃ (ι : C(↥(T.support ∪ axisSlab '' Icc 0 1)ᶜ, ↥(T.support)ᶜ))
          (ι' : C(↥(T.support ∪ axisSlab '' Icc 0 1)ᶜ, ↥(T'.support)ᶜ)),
        (∀ y, (ι y : AxisSpace) = y) ∧ (∀ y, (ι' y : AxisSpace) = y) ∧
          singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w =
            singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι' w') ∧
      IsCompatible r T' w' ∧
      ∀ K : Set AxisSpace, IsCompact K →
        ∃ (y : ↥(T.support)ᶜ) (γ : Path y y) (y' : ↥(T'.support)ᶜ) (γ' : Path y' y'),
          (∀ t, (γ t : AxisSpace) = γ' t) ∧ (∀ t, (γ t : AxisSpace) ∉ K) ∧
          singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w = a := by
  let P : WeightModuleB r := typicalModule r α ⊗ typicalModule r (-α)
  let A : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit
    (FreeMonoidalCategory.of (P, true)) := RibbonDiagramB.coupon _ _ 0
  let B : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (P, true))
    FreeMonoidalCategory.unit := RibbonDiagramB.coupon _ _ 0
  have hφ := isOpenEmbedding_axisCube
  have hc := isOrientedCube_axisCube
  have hβ := isOrientedCube_toAxisSpace_axisCube
  have hψ := preserves_toAxisSpace
  have hcompat := isCompatible_bigonGraph (𝟙 P) (𝟙 P) A B hφ hc
    (hasDegree_zero_typicalModule_tensor_neg α) (hasDegree_neg_typicalModule_neg α)
    (fun _ hz => colour_eq_of_mem_figure_coupon_unit_of _ hz ▸
      hasDegree_zero_typicalModule_tensor_neg α)
    (fun _ hz => colour_eq_of_mem_figure_coupon_of_unit _ hz ▸
      hasDegree_zero_typicalModule_tensor_neg α)
  have hcar : (bigonGraph hc (𝟙 P) (𝟙 P) A B).Carries toAxisSpace
      (cubeGraph hβ (A.comp ((RibbonDiagramB.bigon (𝟙 P) (𝟙 P)).comp B))) := by
    rw [show cubeGraph hβ (A.comp ((RibbonDiagramB.bigon (𝟙 P) (𝟙 P)).comp B)) = _ from
      cubeGraph_comp_diffeomorph hc toAxisSpace hψ _]
    exact InManifold.carries_mapDiffeomorph _ _ hψ
  obtain ⟨ℓ', hℓ', htriple⟩ := exists_isTripleDiffeomorphism_map toAxisSpace hψ hcar
    (bigonDirection hφ hc (𝟙 P) (𝟙 P) A B)
    (circleValueClass (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
  have hparts := part_figure_cubeGraph_comp hβ A B
  have hsub := support_cubeGraph_comp_subset hβ A B
    (RibbonDiagramB.bigon (𝟙 P) (𝟙 P)) (RibbonDiagramB.id (FreeMonoidalCategory.of (P, true)))
  refine ⟨cubeGraph hβ (A.comp ((RibbonDiagramB.id (FreeMonoidalCategory.of (P, true))).comp B)),
    cubeGraph hβ (A.comp ((RibbonDiagramB.bigon (𝟙 P) (𝟙 P)).comp B)), axisClass _ a,
    singularCohomologyB.map ℤ _ 1 ℓ' (circleValueClass _
      ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) + axisClass _ a,
    (hparts (RibbonDiagramB.id _)).1, (hparts (RibbonDiagramB.bigon (𝟙 P) (𝟙 P))).1,
    (hparts (RibbonDiagramB.id _)).2.trans (hparts (RibbonDiagramB.bigon (𝟙 P) (𝟙 P))).2.symm,
    ?_, ?_, fun K hK => ?_⟩
  · refine ⟨⟨fun y => ⟨y.1, fun h => y.2 (Or.inl h)⟩, continuous_subtype_val.subtype_mk _⟩,
      ⟨fun y => ⟨y.1, fun h => y.2 (hsub h)⟩, continuous_subtype_val.subtype_mk _⟩,
      fun _ => rfl, fun _ => rfl, ?_⟩
    refine (map_add_axisClass_eq a _ ℓ' _ _ (fun _ => rfl) (fun _ => rfl) fun y => ?_).symm
    obtain ⟨hy, e⟩ := hℓ' ⟨y.1, fun h => y.2 (hsub h)⟩
    refine e.trans (bigonDirection_eq_one hφ hc (𝟙 P) (𝟙 P) A B
      (cubeFunction_eq_one hφ.injective ?_))
    rintro ⟨_, ⟨q, hq, rfl⟩, hqe⟩
    refine y.2 (Or.inr ⟨q, hq, ?_⟩)
    show toAxisSpace (axisCube (slab q)) = y.1
    rw [hqe, Diffeomorph.apply_symm_apply]
  · intro e X he μ hμ
    rw [map_add, evalLoop_axisClass_of_isMeridian hμ, add_zero]
    exact htriple.isCompatible_iff.2 hcompat e X he μ hμ
  · obtain ⟨h, hh⟩ := exists_axisLoopPoint_notMem
      (hK.union (isCompact_Icc.image hβ.1.continuous :
        IsCompact ((toAxisSpace ∘ axisCube) '' Icc (0 : ℝ × ℝ × ℝ) 1)))
    have hout : ∀ (D : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit
        FreeMonoidalCategory.unit) z, axisLoopPoint h z ∉ (cubeGraph hβ D).support :=
      fun D z hz => hh z (Or.inr (support_cubeGraph_subset hβ D hz))
    exact exists_loops_axisClass (hout _) (hout _) (fun z hz => hh z (Or.inl hz)) a

end CGP
