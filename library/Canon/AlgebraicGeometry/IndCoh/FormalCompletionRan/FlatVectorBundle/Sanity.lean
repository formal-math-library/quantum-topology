import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Algebra.Group.ULift
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.Reedy.Basic
import Mathlib.CategoryTheory.Category.Cat.Adjunction
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.CategoryTheory.Category.Cat.Op
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Mathlib.Algebra.Module.GradedModule
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.CategoryTheory.Triangulated.TStructure.Induced
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.Lie.Character
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Lie.Extension
import Mathlib.Algebra.Lie.Loop
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.RingTheory.PicardGroup
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.Algebra.Homology.Double
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.Algebra.Category.ModuleCat.Pseudofunctor
import Mathlib.Algebra.DualNumber
import Canon.AlgebraicGeometry.IndCoh.FormalCompletionRan.FlatVectorBundle
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.Topology.CWComplex.Abstract.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section

/-- The trivial bundle core is flat. -/
theorem trivialVectorBundleCore_isFlat :
    (trivialVectorBundleCore (R := ℝ) (B := ℝ) (F := ℝ) Unit).IsFlat :=
  fun _ _ => IsLocallyConstant.const _

/-- A bundle core on `ℝ` with two charts and transition functions `x ↦ e^{±x}`. -/
def expVectorBundleCore : VectorBundleCore ℝ ℝ ℝ Bool where
  baseSet _ := Set.univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := true
  mem_baseSet_at _ := Set.mem_univ _
  coordChange i j x :=
    Real.exp (x * ((if j then 1 else 0) - (if i then 1 else 0))) • ContinuousLinearMap.id ℝ ℝ
  coordChange_self i x _ v := by
    simp only [sub_self, mul_zero, Real.exp_zero, one_smul, ContinuousLinearMap.id_apply]
  continuousOn_coordChange i j :=
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).smul
      continuous_const).continuousOn
  coordChange_comp i j k x _ v := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      ← mul_assoc, ← Real.exp_add]
    ring_nf

/-- A bundle whose transition function `x ↦ e^x` is not locally constant is not flat. -/
theorem expVectorBundleCore_not_isFlat : ¬ expVectorBundleCore.IsFlat := by
  intro h
  have : PreconnectedSpace
      ↥(expVectorBundleCore.baseSet false ∩ expVectorBundleCore.baseSet true) :=
    Subtype.preconnectedSpace (by
      show _root_.IsPreconnected (Set.univ ∩ Set.univ : Set ℝ)
      rw [Set.inter_self]; exact isPreconnected_univ)
  have hl : IsLocallyConstant fun x : ↥(expVectorBundleCore.baseSet false ∩
      expVectorBundleCore.baseSet true) => expVectorBundleCore.coordChange false true x :=
    h false true
  have e := hl.apply_eq_of_preconnectedSpace ⟨0, Set.mem_univ _, Set.mem_univ _⟩
    ⟨1, Set.mem_univ _, Set.mem_univ _⟩
  have h1 : Real.exp 0 = Real.exp 1 := by
    simpa only [expVectorBundleCore, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, mul_one, ite_true, Bool.false_eq_true, ite_false, sub_zero, zero_mul, one_mul]
      using congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) e
  exact absurd (Real.exp_injective h1) (by norm_num)

/-- The order of the two charts in the overlap does not matter: flatness read on
`Z.baseSet j ∩ Z.baseSet i` is the same predicate as flatness read on
`Z.baseSet i ∩ Z.baseSet j`, for every bundle core. The two overlaps are the same set, and the
identity map between the two subtypes is continuous both ways.
See more: Frenkel, Langlands correspondence for loop groups, §1.2.2, unnumbered, pdf p. 25.
Catalogue: rt-def-flat-vector-bundle. -/
theorem VectorBundleCore.isFlat_iff_forall_isLocallyConstant_inter_comm {R B F ι : Type*}
    [NontriviallyNormedField R] [NormedAddCommGroup F] [NormedSpace R F] [TopologicalSpace B]
    (Z : VectorBundleCore R B F ι) :
    Z.IsFlat ↔
      ∀ i j, IsLocallyConstant fun x : ↥(Z.baseSet j ∩ Z.baseSet i) => Z.coordChange i j x := by
  constructor
  · intro h i j
    exact (h i j).comp_continuous
      (f := fun x : ↥(Z.baseSet j ∩ Z.baseSet i) =>
        (⟨x.1, x.2.2, x.2.1⟩ : ↥(Z.baseSet i ∩ Z.baseSet j)))
      (continuous_subtype_val.subtype_mk _)
  · intro h i j
    exact (h i j).comp_continuous
      (f := fun x : ↥(Z.baseSet i ∩ Z.baseSet j) =>
        (⟨x.1, x.2.2, x.2.1⟩ : ↥(Z.baseSet j ∩ Z.baseSet i)))
      (continuous_subtype_val.subtype_mk _)

/-- At the discrete topology `⊥` on the base, every bundle core is flat: every function on a
discrete space is locally constant. This is a true collapse of the notion, not a defect: a
discrete space is a real manifold of dimension `0`, where the source's notion degenerates
in the same way.
See more: Frenkel, Langlands correspondence for loop groups, §1.2.2, unnumbered, pdf p. 25.
Catalogue: rt-def-flat-vector-bundle. -/
theorem VectorBundleCore.isFlat_of_topology_eq_bot {R B F ι : Type*} [NontriviallyNormedField R]
    [NormedAddCommGroup F] [NormedSpace R F] (Z : @VectorBundleCore R B F _ _ _ ⊥ ι) :
    @VectorBundleCore.IsFlat R B F ι _ _ _ ⊥ Z := by
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  intro i j
  exact IsLocallyConstant.of_discrete _

/-- At the indiscrete topology `⊤` on the base, every bundle core is flat: a transition function
is continuous on its overlap, the overlap bears the indiscrete topology, and a continuous map
from an indiscrete space to the Hausdorff space `F →L[R] F` is constant. The source's regime (a
real manifold, hence Hausdorff) excludes `⊤` on a base with two points or more.
See more: Frenkel, Langlands correspondence for loop groups, §1.2.2, unnumbered, pdf p. 25.
Catalogue: rt-def-flat-vector-bundle. -/
theorem VectorBundleCore.isFlat_of_topology_eq_top {R B F ι : Type*} [NontriviallyNormedField R]
    [NormedAddCommGroup F] [NormedSpace R F] (Z : @VectorBundleCore R B F _ _ _ ⊤ ι) :
    @VectorBundleCore.IsFlat R B F ι _ _ _ ⊤ Z := by
  let _ : TopologicalSpace B := ⊤
  intro i j
  have hc : Continuous fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => Z.coordChange i j x :=
    (Z.continuousOn_coordChange i j).domRestrict
  refine IsLocallyConstant.of_constant _ fun x y => ?_
  have hmem : ∀ U : Set (F →L[R] F), IsOpen U →
      Z.coordChange i j x ∈ U → Z.coordChange i j y ∈ U := by
    intro U hU hx
    obtain ⟨t, ht, hte⟩ := isOpen_induced_iff.1 (hc.isOpen_preimage U hU)
    have hx' : x ∈ Subtype.val ⁻¹' t := by rw [hte]; exact hx
    rcases (TopologicalSpace.isOpen_top_iff t).1 ht with rfl | rfl
    · exact (Set.notMem_empty (x : B) hx').elim
    · have hy' : y ∈ Subtype.val ⁻¹' (Set.univ : Set B) := trivial
      rw [hte] at hy'
      exact hy'
  by_contra h
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation h
  exact Set.disjoint_left.1 hUV (hmem U hU hxU) hyV

/-- Coordinate changes are mutually inverse: on an overlap, the coordinate change from `j` to `i`
undoes the coordinate change from `i` to `j`. So each coordinate change of a bundle core is an
invertible continuous linear map of the fibre there.
See more: Goldman, Invariant functions on Lie groups and Hamiltonian flows of surface group
representations, §2.1, unnumbered, p. 274.
Catalogue: rt-def-flat-vector-bundle. -/
theorem VectorBundleCore.coordChange_comp_coordChange_of_mem {R B F ι : Type*}
    [NontriviallyNormedField R] [NormedAddCommGroup F] [NormedSpace R F] [TopologicalSpace B]
    (Z : VectorBundleCore R B F ι) (i j : ι) (x : B) (hx : x ∈ Z.baseSet i ∩ Z.baseSet j) :
    (Z.coordChange j i x).comp (Z.coordChange i j x) = ContinuousLinearMap.id R F := by
  ext v
  simp [Z.coordChange_comp i j i x ⟨hx, hx.1⟩ v, Z.coordChange_self i x hx.1 v]

/-- Helper for the holonomy model: a point of the unit circle other than `1` and `-1` has
non-zero imaginary part.
See more: Goldman, Invariant functions on Lie groups and Hamiltonian flows of surface group
representations, §2.1, unnumbered, p. 274.
Catalogue: rt-def-flat-vector-bundle. -/
theorem holonomyCircle_im_ne_zero (z : Circle) (h1 : (z : ℂ) ≠ 1) (h2 : (z : ℂ) ≠ -1) :
    (z : ℂ).im ≠ 0 := by
  intro h
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply, h, mul_zero, add_zero, mul_self_eq_one_iff] at hn
  rcases hn with hn | hn
  · exact h1 (Complex.ext (by simpa using hn) (by simpa using h))
  · exact h2 (Complex.ext (by simpa using hn) (by simpa using h))

/-- The two charts of the circle used by the holonomy model: the circle without `1` (chart
`false`) and the circle without `-1` (chart `true`). Their overlap is the upper and the lower
open half circle.
See more: Goldman, Invariant functions on Lie groups and Hamiltonian flows of surface group
representations, §2.1, unnumbered, p. 274.
Catalogue: rt-def-flat-vector-bundle. -/
def holonomyCircleChart (i : Bool) : Set Circle :=
  {z : Circle | (z : ℂ) ≠ if i then -1 else 1}

/-- The coordinate changes of the flat bundle on the circle with holonomy `A`: the identity
on the upper half circle, and `A` (from chart `false` to chart `true`) or `A⁻¹` (back) on the
lower half circle.
See more: Goldman, Invariant functions on Lie groups and Hamiltonian flows of surface group
representations, §2.1, unnumbered, p. 274.
Catalogue: rt-def-flat-vector-bundle. -/
def holonomyCircleChange {R F : Type*} [NontriviallyNormedField R] [NormedAddCommGroup F]
    [NormedSpace R F] (A : (F →L[R] F)ˣ) (i j : Bool) (z : Circle) : F →L[R] F :=
  if i = j then 1 else if 0 < (z : ℂ).im then 1 else if i then ↑A⁻¹ else ↑A

/-- The coordinate changes of the holonomy model are locally constant on each overlap.
See more: Goldman, Invariant functions on Lie groups and Hamiltonian flows of surface group
representations, §2.1, unnumbered, p. 274.
Catalogue: rt-def-flat-vector-bundle. -/
theorem holonomyCircleChange_isLocallyConstant {R F : Type*} [NontriviallyNormedField R]
    [NormedAddCommGroup F] [NormedSpace R F] (A : (F →L[R] F)ˣ) (i j : Bool) :
    IsLocallyConstant fun z : ↥(holonomyCircleChart i ∩ holonomyCircleChart j) =>
      holonomyCircleChange A i j z := by
  by_cases hij : i = j
  · refine IsLocallyConstant.of_constant _ fun x y => ?_
    simp [holonomyCircleChange, hij]
  · rw [IsLocallyConstant.iff_exists_open]
    intro x
    have hx : ((x : Circle) : ℂ).im ≠ 0 := by
      obtain ⟨x, hxi, hxj⟩ := x
      simp only [holonomyCircleChart, Set.mem_ofPred_eq] at hxi hxj
      exact holonomyCircle_im_ne_zero x (by cases i <;> cases j <;> simp_all)
        (by cases i <;> cases j <;> simp_all)
    have hc : Continuous fun y : ↥(holonomyCircleChart i ∩ holonomyCircleChart j) =>
        ((y : Circle) : ℂ).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val)
    rcases hx.lt_or_gt with h | h
    · refine ⟨{y | ((y : Circle) : ℂ).im < 0}, isOpen_lt hc continuous_const, h, fun y hy => ?_⟩
      have hy' : ((y : Circle) : ℂ).im < 0 := hy
      simp [holonomyCircleChange, hij, not_lt.2 hy'.le, not_lt.2 h.le]
    · refine ⟨{y | 0 < ((y : Circle) : ℂ).im}, isOpen_lt continuous_const hc, h, fun y hy => ?_⟩
      have hy' : 0 < ((y : Circle) : ℂ).im := hy
      simp [holonomyCircleChange, hij, hy', h]

/-- The flat bundle on the circle `S¹` with holonomy `A ∈ GL(F)`: the bundle associated to the
representation `n ↦ A ^ n` of `π₁(S¹) ≅ ℤ` on the fibre, written by the clutching of two arcs
rather than as the quotient of `ℝ × F` by `ℤ`. The circle is a closed oriented connected smooth
manifold, Goldman's standing setting.
See more: Goldman, Invariant functions on Lie groups and Hamiltonian flows of surface group
representations, §2.1, unnumbered, p. 274.
Catalogue: rt-def-flat-vector-bundle. -/
def holonomyCircle {R F : Type*} [NontriviallyNormedField R] [NormedAddCommGroup F]
    [NormedSpace R F] (A : (F →L[R] F)ˣ) : VectorBundleCore R Circle F Bool where
  baseSet := holonomyCircleChart
  isOpen_baseSet _ := isOpen_ne_fun continuous_subtype_val continuous_const
  indexAt z := decide ((z : ℂ) = 1)
  mem_baseSet_at z := by
    by_cases h : (z : ℂ) = 1 <;> simp [holonomyCircleChart, h] <;> norm_num
  coordChange := holonomyCircleChange A
  coordChange_self i x _ v := by simp [holonomyCircleChange]
  continuousOn_coordChange i j :=
    continuousOn_iff_continuous_domRestrict.2
      (holonomyCircleChange_isLocallyConstant A i j).continuous
  coordChange_comp i j k x _ v := by
    have h1 : (↑A⁻¹ : F →L[R] F) ((↑A : F →L[R] F) v) = v :=
      congrArg (fun L : F →L[R] F => L v) A.inv_mul
    have h2 : (↑A : F →L[R] F) ((↑A⁻¹ : F →L[R] F) v) = v :=
      congrArg (fun L : F →L[R] F => L v) A.mul_inv
    cases i <;> cases j <;> cases k <;> by_cases h : 0 < (x : ℂ).im <;>
      simp [holonomyCircleChange, h, h1, h2]

/-- The holonomy model is flat, for every holonomy `A`.
See more: Goldman, Invariant functions on Lie groups and Hamiltonian flows of surface group
representations, §2.1, unnumbered, p. 274.
Catalogue: rt-def-flat-vector-bundle. -/
theorem holonomyCircle_isFlat {R F : Type*} [NontriviallyNormedField R] [NormedAddCommGroup F]
    [NormedSpace R F] (A : (F →L[R] F)ˣ) : (holonomyCircle A).IsFlat :=
  fun i j => holonomyCircleChange_isLocallyConstant A i j

/-- The source's example: a representation `ρ` of the fundamental group of the circle (`ℤ`,
written multiplicatively) on the fibre gives a flat vector bundle over the circle, with holonomy
`ρ` of the generator. `ρ` is arbitrary, so the holonomy is arbitrary.
See more: Goldman, Invariant functions on Lie groups and Hamiltonian flows of surface group
representations, §2.1, unnumbered, p. 274 (the example of the flat bundle over the circle
built from a representation of its fundamental group).
Catalogue: rt-def-flat-vector-bundle. -/
theorem holonomyCircle_representation_isFlat {R F : Type*} [NontriviallyNormedField R]
    [NormedAddCommGroup F] [NormedSpace R F] (ρ : Multiplicative ℤ →* (F →L[R] F)ˣ) :
    (holonomyCircle (ρ (Multiplicative.ofAdd 1))).IsFlat :=
  holonomyCircle_isFlat _

/-- The holonomy model is not the trivial bundle: at `-i` its coordinate change from chart
`false` to chart `true` is the given holonomy `A`.
See more: Goldman, Invariant functions on Lie groups and Hamiltonian flows of surface group
representations, §2.1, unnumbered, p. 274.
Catalogue: rt-def-flat-vector-bundle. -/
theorem holonomyCircle_coordChange_neg_I {R F : Type*} [NontriviallyNormedField R]
    [NormedAddCommGroup F] [NormedSpace R F] (A : (F →L[R] F)ˣ) :
    (holonomyCircle A).coordChange false true (Circle.exp (-(Real.pi / 2))) = A := by
  show holonomyCircleChange A false true _ = _
  simp [holonomyCircleChange]

/-- A representation of the fundamental group `π₁(S¹) ≅ ℤ` (written multiplicatively) on the
complex line `V = ℂ`: the generator acts by `-1`. It is a representation `π₁(S¹) → GL_1(ℂ)` that
is not trivial.
See more: Goldman, Invariant functions on Lie groups and Hamiltonian flows of surface group
representations, §2.1, unnumbered, p. 274.
Catalogue: rt-def-flat-vector-bundle. -/
def holonomyCircleSignRep : Multiplicative ℤ →* (ℂ →L[ℂ] ℂ)ˣ :=
  zpowersHom (ℂ →L[ℂ] ℂ)ˣ (-1)

/-- The source's example at closed parameters: the flat complex line bundle over the circle
associated to the representation `holonomyCircleSignRep` of `π₁(S¹) ≅ ℤ` on `ℂ` (generator
acting by `-1`) is flat, and it is not the trivial bundle: its coordinate change at `-i`, from
chart `false` to chart `true`, is the holonomy `-1`, not the identity.
The fundamental group is written as `ℤ`, not as Mathlib's `FundamentalGroup Circle 1`: the
identification `π₁(S¹) ≅ ℤ` is not in Mathlib.
See more: Goldman, Invariant functions on Lie groups and Hamiltonian flows of surface group
representations, §2.1, unnumbered, p. 274 (the example of the flat bundle over the circle
built from a representation of its fundamental group).
Catalogue: rt-def-flat-vector-bundle. -/
theorem holonomyCircle_signRep_isFlat_and_ne_one :
    (holonomyCircle (holonomyCircleSignRep (Multiplicative.ofAdd 1))).IsFlat ∧
      (holonomyCircle (holonomyCircleSignRep (Multiplicative.ofAdd 1))).coordChange false true
        (Circle.exp (-(Real.pi / 2))) ≠ 1 := by
  refine ⟨holonomyCircle_representation_isFlat holonomyCircleSignRep, ?_⟩
  rw [holonomyCircle_coordChange_neg_I]
  intro h
  have h1 := congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) h
  norm_num [holonomyCircleSignRep, zpowersHom_apply] at h1

