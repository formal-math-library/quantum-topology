/-
Tests for the fundamental class of a closed oriented manifold.
-/
import Canon.Bordism.FundamentalClass
import Canon.Bordism.FundamentalChain
import Canon.Bordism.FundamentalCycle.Sanity
import Canon.Bordism.Witnesses.Interval
import Canon.Lemmas.Bordism.BoundaryConvention
import Canon.Lemmas.Bordism.FundamentalClass
import Canon.Lemmas.Bordism.PointFundamentalCycle
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.SingularCohomology.Zero
import Canon.Lemmas.Triangulation.TopSimplices
import Canon.Triangulation.FundamentalClass

/-!
# Tests for `BordismB.ClosedOrientedManifold.fundamentalClass`

* The chain of Mathlib's complex given by a finitely supported function on the singular
  simplices has that function as its coefficients.
* The class does not depend on the fundamental cycle chosen: it is the class of every
  fundamental cycle, and the cycles whose class it is are exactly the fundamental cycles.
* Pairing with a cohomology class is evaluating a representing cocycle on any fundamental
  cycle.  In dimension zero the pairing with the constant cocycle `1` is the sum of the signs of
  the points: `1` for the positive point and `-1` for the negative point.  So the fundamental
  class of the positive point is not zero, and neither zero, nor its negative, nor its double is
  the fundamental class of the positive point; it generates the homology of the point freely.
  The fundamental class of the circle `ℝ / ℤ` is the class of the standard cycle, the path from
  `0` to `1`; that of the torus `ℝ² / ℤ²` is the class of the unit square cut along its
  diagonal, the cup product of the two winding cocycles pairs to `1` with it, and so it is not
  zero and is not its own negative.
* Reversing the orientation changes the sign of the class, and the class of the negative point
  is minus that of the positive point.  The class of a disjoint union is the sum of the images
  of the classes of the two parts; an orientation-preserving diffeomorphism carries the class to
  the class; the two ends of a bordism have the same fundamental class in the homology of the
  bordism; the class of the empty manifold is zero.
* An oriented triangulation has the fundamental class of the manifold exactly when its signs
  induce the orientation of the manifold; on the sphere `Sⁿ` the class is that of the boundary
  of the `(n + 1)`-simplex.
-/

namespace BordismB

universe u

open CategoryTheory Simplicial Opposite AlgebraicTopology
open scoped Manifold ContDiff

variable {m : ℕ}

/-! ### Chains given by their coefficients -/

/-- The chain picked by `singularChainHom z` has the function `z` as its coefficients: it is the
chain `∑ z σ • σ`. -/
theorem singularChainLinearEquivFinsupp_singularChainHom_apply {X : Type u}
    [TopologicalSpace X] {d : ℕ} (z : singularChain X d) :
    singularChainLinearEquivFinsupp ℤ X d ((singularChainHom z).hom (ULift.up 1)) = z :=
  singularChainLinearEquivFinsupp_singularChainHom z

/-- The chain picked for a single singular simplex with coefficient `1` is the chain of the
simplex. -/
theorem singularChainHom_single_one {X : Type u} [TopologicalSpace X] {d : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋d⦌) :
    (singularChainHom (Finsupp.single σ 1)).hom (ULift.up 1) = singularSimplexChain ℤ σ := by
  rw [singularChainHom_hom_apply]
  exact (Finsupp.sum_single_index (zero_smul ℤ (singularSimplexChain ℤ σ))).trans
    (one_smul ℤ (singularSimplexChain ℤ σ))

/-! ### Independence of the chosen cycle -/

/-- **The choice is harmless.** The fundamental class is the class of every fundamental cycle
`y`: the class of the chain `∑ y σ • σ` of Mathlib's singular chain complex. -/
theorem ClosedOrientedManifold.fundamentalClass_eq_of_fundamentalCycle
    (Y : ClosedOrientedManifold m) (y : FundamentalCycle Y) :
    Y.fundamentalClass =
      (((TopCat.toSSet.obj (TopCat.of Y.carrier)).chainComplex
            (ModuleCat.of ℤ (ULift.{0} ℤ))).liftCycles (singularChainHom y.chain) _ rfl
          (singularChainHom_comp_d _ y.boundary_chain_eq_zero _) ≫
        ((TopCat.toSSet.obj (TopCat.of Y.carrier)).chainComplex
          (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ m).hom (ULift.up 1) :=
  (Y.fundamentalClass_eq_cycleClass y.isFundamentalCycle).trans
    (liftCycles_singularChainHom_homologyπ _ _).symm

/-- The fundamental class is the homology class of the chain of every fundamental cycle. -/
theorem ClosedOrientedManifold.fundamentalClass_eq_cycleClass_chain
    (Y : ClosedOrientedManifold m) (y : FundamentalCycle Y) :
    Y.fundamentalClass = cycleClass ℤ (singularChainComplexB ℤ Y.carrier) m
      ((singularChainLinearEquivFinsupp ℤ Y.carrier m).symm y.chain) :=
  Y.fundamentalClass_eq_cycleClass y.isFundamentalCycle

/-- **The representatives are the fundamental cycles.** A singular cycle `z` of a closed
oriented manifold represents the fundamental class if and only if it is a fundamental cycle: at
every point it restricts to the local orientation. -/
theorem ClosedOrientedManifold.cycleClass_eq_fundamentalClass_iff_isFundamentalCycle
    (Y : ClosedOrientedManifold m) (z : singularChain Y.carrier m)
    (hz : singularChainBoundary Y.carrier m z = 0) :
    cycleClass ℤ (singularChainComplexB ℤ Y.carrier) m
        ((singularChainLinearEquivFinsupp ℤ Y.carrier m).symm z) = Y.fundamentalClass ↔
      Manifold.IsFundamentalCycle Y.orientation z :=
  Y.cycleClass_eq_fundamentalClass_iff hz

/-- Two singular cycles that represent the fundamental class differ by a boundary. -/
theorem ClosedOrientedManifold.exists_boundary_eq_sub_of_cycleClass_eq_fundamentalClass
    (Y : ClosedOrientedManifold m) (z z' : singularChain Y.carrier m)
    (hz : singularChainBoundary Y.carrier m z = 0)
    (hz' : singularChainBoundary Y.carrier m z' = 0)
    (h : cycleClass ℤ (singularChainComplexB ℤ Y.carrier) m
      ((singularChainLinearEquivFinsupp ℤ Y.carrier m).symm z) = Y.fundamentalClass)
    (h' : cycleClass ℤ (singularChainComplexB ℤ Y.carrier) m
      ((singularChainLinearEquivFinsupp ℤ Y.carrier m).symm z') = Y.fundamentalClass) :
    ∃ c : singularChain Y.carrier (m + 1), singularChainBoundary Y.carrier (m + 1) c = z - z' :=
  ((Y.cycleClass_eq_fundamentalClass_iff hz').1 h').exists_boundary_eq_sub
    ((Y.cycleClass_eq_fundamentalClass_iff hz).1 h)

/-! ### Pairing with cohomology classes -/

/-- **Evaluation.** The Kronecker pairing of the class of a cocycle `φ` with the fundamental
class is the value of `φ` on any fundamental cycle. -/
theorem ClosedOrientedManifold.kronecker_mk_fundamentalClass_eq_linearCombination
    (Y : ClosedOrientedManifold m) {A : Type} [AddCommGroup A]
    (φ : singularCocyclesB ℤ Y.carrier A m) (y : FundamentalCycle Y) :
    singularCohomologyB.kronecker ℤ Y.carrier A m (Submodule.Quotient.mk φ) Y.fundamentalClass =
      Finsupp.linearCombination ℤ (φ : singularCochain Y.carrier A m) y.chain :=
  Y.kronecker_mk_fundamentalClass φ y.isFundamentalCycle

/-- The constant function `1` on the points of a space is a `0`-cocycle. -/
theorem one_mem_singularCocyclesB_zero (X : Type) [TopologicalSpace X] :
    (fun _ => (1 : ℤ)) ∈ singularCocyclesB ℤ X ℤ 0 :=
  (mem_singularCocycles_zero_iff (R := ℤ) (X := X) (A := ℤ)).2 fun _ _ _ => rfl

open Classical in
/-- **Dimension zero.** The pairing of the constant cocycle `1` with the fundamental class of a
closed oriented manifold of dimension zero, a finite set of points with signs, is the sum of the
signs. -/
theorem ClosedOrientedManifold.kronecker_one_fundamentalClass (S : ClosedOrientedManifold 0) :
    singularCohomologyB.kronecker ℤ S.carrier ℤ 0
        (Submodule.Quotient.mk ⟨fun _ => 1, one_mem_singularCocyclesB_zero S.carrier⟩)
        S.fundamentalClass =
      ∑ᶠ x : S.carrier,
        if S.orientation.toFun x = (Manifold.Orientation.euclidean 0).toFun 0 then (1 : ℤ)
        else -1 := by
  obtain ⟨y⟩ := FundamentalCycle.nonempty S
  rw [S.kronecker_mk_fundamentalClass ⟨fun _ => 1, one_mem_singularCocyclesB_zero S.carrier⟩
    y.isFundamentalCycle]
  exact linearCombination_one_of_isFundamentalCycle S y.isFundamentalCycle

/-- **The positive point.** The constant cocycle `1` pairs to `1` with the fundamental class of
the positive point. -/
theorem kronecker_one_fundamentalClass_point :
    singularCohomologyB.kronecker ℤ point.carrier ℤ 0
      (Submodule.Quotient.mk ⟨fun _ => 1, one_mem_singularCocyclesB_zero point.carrier⟩)
      point.fundamentalClass = 1 := by
  obtain ⟨y⟩ := FundamentalCycle.nonempty point
  rw [point.kronecker_mk_fundamentalClass
    ⟨fun _ => 1, one_mem_singularCocyclesB_zero point.carrier⟩ y.isFundamentalCycle]
  exact linearCombination_one_of_isFundamentalCycle_point y.isFundamentalCycle

/-- **The negative point.** The constant cocycle `1` pairs to `-1` with the fundamental class of
the negative point. -/
theorem kronecker_one_fundamentalClass_negPoint :
    singularCohomologyB.kronecker ℤ negPoint.carrier ℤ 0
      (Submodule.Quotient.mk ⟨fun _ => 1, one_mem_singularCocyclesB_zero negPoint.carrier⟩)
      negPoint.fundamentalClass = -1 := by
  obtain ⟨y⟩ := FundamentalCycle.nonempty negPoint
  rw [negPoint.kronecker_mk_fundamentalClass
    ⟨fun _ => 1, one_mem_singularCocyclesB_zero negPoint.carrier⟩ y.isFundamentalCycle]
  exact linearCombination_one_of_isFundamentalCycle_negPoint y.isFundamentalCycle

/-- **Not the fundamental class.** No integer multiple of the fundamental class of the positive
point other than the class itself is the fundamental class: not zero, not its negative, not its
double. -/
theorem zsmul_fundamentalClass_point_eq_iff (n : ℤ) :
    n • point.fundamentalClass = point.fundamentalClass ↔ n = 1 := by
  obtain ⟨K, hK⟩ : ∃ K : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of point.carrier) →ₗ[ℤ] ℤ,
      K point.fundamentalClass = 1 :=
    ⟨_, kronecker_one_fundamentalClass_point⟩
  constructor
  · intro h
    have h1 := congrArg K h
    rw [map_zsmul, hK] at h1
    simpa using h1
  · rintro rfl
    exact one_zsmul _

/-- The fundamental class of the positive point is not zero. -/
theorem fundamentalClass_point_ne_zero : point.fundamentalClass ≠ 0 := by
  intro h
  have h1 := (zsmul_fundamentalClass_point_eq_iff 0).1 (by rw [zero_zsmul, h])
  exact zero_ne_one h1

/-- The negative of the fundamental class of the positive point is not its fundamental
class. -/
theorem neg_fundamentalClass_point_ne : -point.fundamentalClass ≠ point.fundamentalClass := by
  intro h
  have h1 := (zsmul_fundamentalClass_point_eq_iff (-1)).1 (by rw [neg_one_zsmul, h])
  norm_num at h1

/-- **Generator.** The fundamental class of the positive point generates the homology of the
point freely: every class in `H_0` is a unique integer multiple of it. -/
theorem existsUnique_eq_zsmul_fundamentalClass_point
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of point.carrier)) :
    ∃! n : ℤ, h = n • point.fundamentalClass := by
  obtain ⟨K, hK⟩ : ∃ K : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of point.carrier) →ₗ[ℤ] ℤ,
      K point.fundamentalClass = 1 :=
    ⟨_, kronecker_one_fundamentalClass_point⟩
  have huniq : ∀ n n' : ℤ, n • point.fundamentalClass = n' • point.fundamentalClass → n = n' := by
    intro n n' hn
    have h1 := congrArg K hn
    rw [map_zsmul, map_zsmul, hK] at h1
    simpa using h1
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ (K := singularChainComplexB ℤ point.carrier) 0 h
  obtain ⟨y⟩ := FundamentalCycle.nonempty point
  obtain ⟨p⟩ : Nonempty ((TopCat.toSSet.obj (TopCat.of point.carrier)) _⦋0⦌) :=
    ⟨(TopCat.toSSetObjEquiv (TopCat.of point.carrier) (op ⦋0⦌)).symm
      (ContinuousMap.const _ (0 : EuclideanSpace ℝ (Fin 0)))⟩
  have hy : y.chain = Finsupp.single p 1 :=
    (exists_fundamentalCycle_point_iff p y.chain).1 ⟨y, rfl⟩
  have hz : singularChainLinearEquivFinsupp ℤ point.carrier 0 x =
      singularChainLinearEquivFinsupp ℤ point.carrier 0 x p • y.chain := by
    rw [hy]
    ext q
    have hq : q = p :=
      (TopCat.toSSetObjEquiv (TopCat.of point.carrier) (op ⦋0⦌)).injective
        (ContinuousMap.ext fun t =>
          Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
    subst hq
    simp
  have hx' : x = singularChainLinearEquivFinsupp ℤ point.carrier 0 x p •
      (singularChainLinearEquivFinsupp ℤ point.carrier 0).symm y.chain := by
    apply (singularChainLinearEquivFinsupp ℤ point.carrier 0).injective
    rw [map_zsmul, LinearEquiv.apply_symm_apply]
    exact hz
  have key : cycleClass ℤ (singularChainComplexB ℤ point.carrier) 0 x =
      singularChainLinearEquivFinsupp ℤ point.carrier 0 x p •
        cycleClass ℤ (singularChainComplexB ℤ point.carrier) 0
          ((singularChainLinearEquivFinsupp ℤ point.carrier 0).symm y.chain) :=
    (congrArg (cycleClass ℤ (singularChainComplexB ℤ point.carrier) 0)
        (hx'.trans (int_smul_eq_zsmul _ _ _).symm)).trans
      ((cycleClass_smul ℤ 0 _ _ (isCycle_zero ℤ _)).trans (int_smul_eq_zsmul _ _ _))
  have key' := key.trans (congrArg (singularChainLinearEquivFinsupp ℤ point.carrier 0 x p • ·)
    (point.fundamentalClass_eq_cycleClass y.isFundamentalCycle)).symm
  exact ⟨singularChainLinearEquivFinsupp ℤ point.carrier 0 x p, key',
    fun n hn => huniq _ _ (hn.symm.trans key')⟩

/-- **The standard circle.** The fundamental class of the circle `ℝ / ℤ` with its standard
orientation is the class of the standard cycle: the path `t ↦ t` from `0` to `1` of the real
line, read in the quotient. -/
theorem fundamentalClass_circle :
    (⟨Manifold.FlatTorus 1, Manifold.FlatTorus.orientation 1⟩ :
        ClosedOrientedManifold 1).fundamentalClass =
      cycleClass ℤ (singularChainComplexB ℤ (Manifold.FlatTorus 1)) 1
        ((singularChainLinearEquivFinsupp ℤ (Manifold.FlatTorus 1) 1).symm
          (affineChain (Manifold.FlatTorus.projMap 1) ![0, EuclideanSpace.single 0 1])) :=
  ClosedOrientedManifold.fundamentalClass_eq_cycleClass
    (⟨Manifold.FlatTorus 1, Manifold.FlatTorus.orientation 1⟩ : ClosedOrientedManifold 1)
    Manifold.isFundamentalCycle_circle

/-- **The torus.** The fundamental class of the torus `ℝ² / ℤ²` with its standard orientation is
the class of the unit square cut along its diagonal, read in the quotient: the triangle with the
vertices `0, e₀, e₀ + e₁` minus the triangle with the vertices `0, e₁, e₀ + e₁`. -/
theorem fundamentalClass_flatTorus :
    flatTorus.fundamentalClass =
      cycleClass ℤ (singularChainComplexB ℤ flatTorus.carrier) 2
        ((singularChainLinearEquivFinsupp ℤ flatTorus.carrier 2).symm
          (affineChain (Manifold.FlatTorus.projMap 2)
              ![0, EuclideanSpace.single 0 1,
                EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1] -
            affineChain (Manifold.FlatTorus.projMap 2)
              ![0, EuclideanSpace.single 1 1,
                EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1])) :=
  flatTorus.fundamentalClass_eq_cycleClass Manifold.isFundamentalCycle_torus

/-- **The torus.** The cup product of the two winding cocycles of the torus `ℝ² / ℤ²` pairs to
`1` with the fundamental class of the torus with its standard orientation. -/
theorem kronecker_cup_winding_fundamentalClass_flatTorus :
    singularCohomologyB.kronecker ℤ flatTorus.carrier ℤ 2
      (Submodule.Quotient.mk ⟨cochainCup (LinearMap.mul ℤ ℤ) 1 1
        (Manifold.FlatTorus.windingCocycleOne ℤ).1 (Manifold.FlatTorus.windingCocycleTwo ℤ).1,
        cochainCup_mem_singularCocycles (LinearMap.mul ℤ ℤ)
          (Manifold.FlatTorus.windingCocycleOne ℤ).2 (Manifold.FlatTorus.windingCocycleTwo ℤ).2⟩)
      flatTorus.fundamentalClass = 1 := by
  obtain ⟨y⟩ := FundamentalCycle.nonempty flatTorus
  exact (flatTorus.kronecker_mk_fundamentalClass _ y.isFundamentalCycle).trans
    (Manifold.FlatTorus.linearCombination_cochainCup_winding_of_isFundamentalCycle
      y.isFundamentalCycle)

/-- The fundamental class of the torus is not zero, and its negative is not the fundamental
class: the class sees the orientation. -/
theorem fundamentalClass_flatTorus_ne :
    flatTorus.fundamentalClass ≠ 0 ∧ -flatTorus.fundamentalClass ≠ flatTorus.fundamentalClass := by
  obtain ⟨K, hK⟩ : ∃ K : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of flatTorus.carrier) →ₗ[ℤ] ℤ,
      K flatTorus.fundamentalClass = 1 :=
    ⟨_, kronecker_cup_winding_fundamentalClass_flatTorus⟩
  constructor
  · intro h
    rw [h, map_zero] at hK
    exact zero_ne_one hK
  · intro h
    have h1 := congrArg K h
    rw [map_neg, hK] at h1
    norm_num at h1

/-! ### Orientation reversal, disjoint unions, diffeomorphisms -/

/-- **Reversal.** The fundamental class of the manifold with the opposite orientation is the
negative of the fundamental class. -/
theorem ClosedOrientedManifold.fundamentalClass_reverse_eq_neg (Y : ClosedOrientedManifold m) :
    (Y.reverse.fundamentalClass : ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y.carrier)) =
      -Y.fundamentalClass :=
  Y.fundamentalClass_reverse

/-- The fundamental class of the negative point is the negative of the fundamental class of the
positive point. -/
theorem fundamentalClass_negPoint :
    (negPoint.fundamentalClass : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of point.carrier)) =
      -point.fundamentalClass :=
  point.fundamentalClass_reverse

/-- **Disjoint unions.** The fundamental class of a disjoint union of two closed oriented
manifolds is the sum of the images of their fundamental classes under the two inclusions: the
fundamental class is the sum of those of the parts. -/
theorem ClosedOrientedManifold.fundamentalClass_sum_eq_add (Y Y' : ClosedOrientedManifold m) :
    ((Y.sum Y').fundamentalClass : ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Y.carrier ⊕ Y'.carrier))) =
      (HomologicalComplex.homologyMap (singularChainMap ℤ
          (ContinuousMap.sumInl : C(Y.carrier, Y.carrier ⊕ Y'.carrier))) m).hom
          Y.fundamentalClass +
        (HomologicalComplex.homologyMap (singularChainMap ℤ
          (ContinuousMap.sumInr : C(Y'.carrier, Y.carrier ⊕ Y'.carrier))) m).hom
          Y'.fundamentalClass :=
  Y.fundamentalClass_sum Y'

/-- **Diffeomorphisms.** An orientation-preserving diffeomorphism of closed oriented manifolds
carries the fundamental class to the fundamental class. -/
theorem ClosedOrientedManifold.homologyMap_fundamentalClass_eq {Y Y' : ClosedOrientedManifold m}
    (ψ : Y.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ Y'.carrier) (hψ : Y.orientation.Preserves Y'.orientation ψ) :
    (HomologicalComplex.homologyMap (singularChainMap ℤ
        (⟨ψ, ψ.continuous⟩ : C(Y.carrier, Y'.carrier))) m).hom Y.fundamentalClass =
      Y'.fundamentalClass :=
  ClosedOrientedManifold.homologyMap_fundamentalClass ψ hψ

/-- **Bordisms.** The fundamental classes of the two ends of a bordism have the same image in
the homology of the bordism. -/
theorem homologyMap_inEnd_fundamentalClass_eq {S S' : ClosedOrientedManifold m}
    (W : BordismB S S') :
    (HomologicalComplex.homologyMap (singularChainMap ℤ W.inEnd) m).hom S.fundamentalClass =
      (HomologicalComplex.homologyMap (singularChainMap ℤ W.outEnd) m).hom S'.fundamentalClass :=
  homologyMap_inEnd_fundamentalClass W

/-- **The empty manifold.** Its fundamental class is zero. -/
theorem fundamentalClass_empty (m : ℕ) : (ClosedOrientedManifold.empty m).fundamentalClass = 0 := by
  obtain ⟨y⟩ := FundamentalCycle.nonempty (ClosedOrientedManifold.empty m)
  rw [(ClosedOrientedManifold.empty m).fundamentalClass_eq_cycleClass y.isFundamentalCycle,
    y.chain_eq_zero_of_isEmpty, map_zero]
  exact cycleClass_zero ℤ m

/-! ### Triangulations and the sphere -/

/-- **Triangulations.** The fundamental class of an oriented triangulation of a closed oriented
manifold, the class of the sum of the top-dimensional simplices with their signs, is the
fundamental class of the manifold if and only if the signs induce the orientation of the
manifold. -/
theorem ClosedOrientedManifold.fundamentalClass_eq_iff_isFundamental
    (Y : ClosedOrientedManifold m) {T : TriangulationB Y.carrier} (o : T.Orientation m) :
    T.fundamentalClass o = Y.fundamentalClass ↔ o.IsFundamental Y.orientation :=
  (Y.fundamentalClass_eq_iff o).trans o.isFundamentalCycle_singularChain_iff

/-- **The sphere.** The fundamental class of the sphere `Sⁿ` with its standard orientation is
the class of the boundary of the `(n + 1)`-simplex, in which the simplex opposite the vertex `a`
has the sign `(-1) ^ a`. -/
theorem fundamentalClass_unitSphere (n : ℕ) :
    (Manifold.sphereTriangulation n).fundamentalClass (Manifold.sphereTriangulationOrientation n) =
      (unitSphere n).fundamentalClass :=
  ((unitSphere n).fundamentalClass_eq_iff _).2 (Manifold.isFundamentalCycle_sphereTriangulation n)

end BordismB
