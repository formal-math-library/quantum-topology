import Canon.Bordism.FundamentalClass.Sanity
import Canon.Bordism.PoincareDual
import Canon.Lemmas.Bordism.BoundaryConvention
import Canon.Lemmas.Bordism.FundamentalClassMap
import Canon.Lemmas.Bordism.PoincareDual
import Canon.Lemmas.Manifold.TorusCap

/-!
# Tests of the Poincaré dual of a cohomology class

General properties, for a closed oriented manifold `M` of dimension `q + p` and classes in
`H^p(M; ℤ)`: every class has exactly one Poincaré dual; the dual of the class of a cocycle `α`
is the class of the cap product of `α` with any cycle representing the fundamental class; the
dual is additive; reversing the orientation changes its sign; the Kronecker pairing of a class
with the dual of `γ` is the value on the fundamental class of the cup product with `γ` on the
right; the dual of the unit class is the fundamental class itself, and not its negative.

Values: on the torus `ℝ² / ℤ²`, the dual of the winding class in the second direction is the
class of the loop in the first direction, the dual of the winding class in the first direction
is the class of the loop in the second direction run backwards, the dual of the generator of the
top cohomology pairs to `1` with the unit class, as the class of a point does, and the dual is
injective on the combinations of the two winding classes; on the circle, the dual of the unit
class is the class of the loop that runs once around; on the positive point and on the sphere
`S³` it is the fundamental class, which is not zero.
-/

namespace PoincareDualSanity

open CategoryTheory AlgebraicTopology BordismB

section Properties

variable {q p : ℕ} {M : ClosedOrientedManifold (q + p)}
  {γ γ' : singularCohomologyB ℤ M.carrier ℤ p}
  {y y' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of M.carrier)}

/-- **Existence and uniqueness.** Every cohomology class of a closed oriented manifold has
exactly one Poincaré dual: the relation is a map from cohomology to homology. -/
theorem existsUnique_isPoincareDual (M : ClosedOrientedManifold (q + p))
    (γ : singularCohomologyB ℤ M.carrier ℤ p) : ∃! y, M.IsPoincareDual γ y :=
  ClosedOrientedManifold.existsUnique_isPoincareDual M γ

/-- A cohomology class has at most one Poincaré dual, whichever fundamental cycle and whichever
cocycle are used to form it. -/
theorem eq_of_isPoincareDual (h : M.IsPoincareDual γ y) (h' : M.IsPoincareDual γ y') : y = y' :=
  h.eq h'

/-- **The cap product with the fundamental class.** The Poincaré dual of the class of a cocycle
`α` is the class of the cap product of `α` with `μ`, for every cycle `μ` whose class is the
fundamental class of the manifold. -/
theorem isPoincareDual_mk_iff_of_cycleClass_eq_fundamentalClass
    (α : singularCocyclesB ℤ M.carrier ℤ p) {μ : singularChain M.carrier (q + p)}
    (hμ : singularChainBoundary M.carrier (q + p) μ = 0)
    (h : cycleClass ℤ (singularChainComplexB ℤ M.carrier) (q + p)
      ((singularChainLinearEquivFinsupp ℤ M.carrier (q + p)).symm μ) = M.fundamentalClass) :
    M.IsPoincareDual (Submodule.Quotient.mk α) y ↔
      y = cycleClass ℤ (singularChainComplexB ℤ M.carrier) q
        ((singularChainLinearEquivFinsupp ℤ M.carrier q).symm
          (capChain q p (q + p) (α : singularCochain M.carrier ℤ p) μ)) :=
  ClosedOrientedManifold.isPoincareDual_mk_iff α ((M.cycleClass_eq_fundamentalClass_iff hμ).1 h)

/-- **Additivity.** The Poincaré dual of a sum of two classes is the sum of their duals. -/
theorem isPoincareDual_add (h : M.IsPoincareDual γ y) (h' : M.IsPoincareDual γ' y') :
    M.IsPoincareDual (γ + γ') (y + y') :=
  h.add h'

/-- The Poincaré dual of an integer multiple of a class is the multiple of the dual. -/
theorem isPoincareDual_zsmul (r : ℤ) (h : M.IsPoincareDual γ y) :
    M.IsPoincareDual (r • γ) (r • y) :=
  h.zsmul r

/-- The Poincaré dual of the class zero is zero, and nothing else. -/
theorem isPoincareDual_zero_iff : M.IsPoincareDual 0 y ↔ y = 0 :=
  ⟨fun h => h.eq (ClosedOrientedManifold.isPoincareDual_zero M),
    fun h => h ▸ ClosedOrientedManifold.isPoincareDual_zero M⟩

/-- **Orientation.** The Poincaré dual is taken with respect to the orientation: for the
opposite orientation the dual of a class is the negative of its dual. -/
theorem isPoincareDual_reverse_iff :
    M.reverse.IsPoincareDual γ y ↔ M.IsPoincareDual γ (-y) :=
  ClosedOrientedManifold.isPoincareDual_reverse_iff

/-- **The cap product is adjoint to the cup product on the right.** The Kronecker pairing of the
class of a cocycle `ψ`, with values in any abelian group `A`, with the Poincaré dual of the class
of `α` is the pairing with the fundamental class of the class of the cup product `ψ ⌣ α`:
`⟨ψ, PD(α)⟩ = ⟨ψ ⌣ α, [M]⟩`. -/
theorem kronecker_eq_of_isPoincareDual {A : Type} [AddCommGroup A]
    {α : singularCocyclesB ℤ M.carrier ℤ p} (h : M.IsPoincareDual (Submodule.Quotient.mk α) y)
    (ψ : singularCocyclesB ℤ M.carrier A q) :
    singularCohomologyB.kronecker ℤ M.carrier A q (Submodule.Quotient.mk ψ) y =
      singularCohomologyB.kronecker ℤ M.carrier A (q + p)
        (Submodule.Quotient.mk ⟨cochainCup (LinearMap.lsmul ℤ A).flip q p
          (ψ : singularCochain M.carrier A q) (α : singularCochain M.carrier ℤ p),
          cochainCup_mem_singularCocycles _ ψ.2 α.2⟩) M.fundamentalClass :=
  h.kronecker_eq ψ

/-- For integral cocycles, the Kronecker pairing of the class of `ψ` with the Poincaré dual of
the class of `α` is the value of the cup product `ψ ⌣ α` on every fundamental cycle. -/
theorem kronecker_eq_linearCombination_of_isPoincareDual
    {α : singularCocyclesB ℤ M.carrier ℤ p} (h : M.IsPoincareDual (Submodule.Quotient.mk α) y)
    (ψ : singularCocyclesB ℤ M.carrier ℤ q) {μ : singularChain M.carrier (q + p)}
    (hμ : Manifold.IsFundamentalCycle M.orientation μ) :
    singularCohomologyB.kronecker ℤ M.carrier ℤ q (Submodule.Quotient.mk ψ) y =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) q p
        (ψ : singularCochain M.carrier ℤ q) (α : singularCochain M.carrier ℤ p)) μ :=
  h.kronecker_eq_linearCombination ψ hμ

end Properties

section Unit

variable {q : ℕ}

/-- **The dual of the unit class is the fundamental class.** The Poincaré dual of the class of
the constant cocycle `1` in `H^0(M; ℤ)` is the fundamental class of `M`. -/
theorem isPoincareDual_one_iff (M : ClosedOrientedManifold (q + 0))
    (h1 : (fun _ => (1 : ℤ)) ∈ singularCocyclesB ℤ M.carrier ℤ 0)
    {y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M.carrier)} :
    M.IsPoincareDual (Submodule.Quotient.mk ⟨fun _ => 1, h1⟩) y ↔ y = M.fundamentalClass :=
  ⟨fun h => h.eq (ClosedOrientedManifold.isPoincareDual_fundamentalClass M _ rfl),
    fun h => h ▸ ClosedOrientedManifold.isPoincareDual_fundamentalClass M _ rfl⟩

/-- **The sign.** On a non-empty manifold of positive dimension, the negative of the fundamental
class is not the Poincaré dual of the unit class. -/
theorem not_isPoincareDual_one_neg_fundamentalClass {d : ℕ} (M : ClosedOrientedManifold (d + 1))
    [Nonempty M.carrier] (h1 : (fun _ => (1 : ℤ)) ∈ singularCocyclesB ℤ M.carrier ℤ 0) :
    ¬ ClosedOrientedManifold.IsPoincareDual (q := d + 1) (p := 0) M
      (Submodule.Quotient.mk ⟨fun _ => 1, h1⟩) (-M.fundamentalClass) := by
  intro h
  have h2 := (isPoincareDual_one_iff (q := d + 1) M h1).1 h
  refine M.nsmul_fundamentalClass_ne_zero (n := 2) two_ne_zero ?_
  rw [two_nsmul]
  nth_rewrite 1 [← h2]
  exact neg_add_cancel _

/-- On a non-empty manifold of positive dimension, zero is not the Poincaré dual of the unit
class. -/
theorem not_isPoincareDual_one_zero {d : ℕ} (M : ClosedOrientedManifold (d + 1))
    [Nonempty M.carrier] (h1 : (fun _ => (1 : ℤ)) ∈ singularCocyclesB ℤ M.carrier ℤ 0) :
    ¬ ClosedOrientedManifold.IsPoincareDual (q := d + 1) (p := 0) M
      (Submodule.Quotient.mk ⟨fun _ => 1, h1⟩) 0 :=
  fun h => M.fundamentalClass_ne_zero ((isPoincareDual_one_iff (q := d + 1) M h1).1 h).symm

end Unit

section Torus

open Manifold.FlatTorus

/-- **The torus.** The Poincaré dual of the winding class in the second direction of the torus
`ℝ² / ℤ²` is the class of the lower side of the unit square: the loop in the first direction. -/
theorem isPoincareDual_windingCocycleTwo_flatTorus :
    ClosedOrientedManifold.IsPoincareDual (q := 1) (p := 1) flatTorus
      (Submodule.Quotient.mk (windingCocycleTwo ℤ))
      (cycleClass ℤ (singularChainComplexB ℤ flatTorus.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ flatTorus.carrier 1).symm
          (affineChain (projMap 2) ![pt 0 0, pt 1 0]))) :=
  (ClosedOrientedManifold.isPoincareDual_mk_iff (q := 1) (p := 1) (M := flatTorus)
    (windingCocycleTwo ℤ) isFundamentalCycle_fundamentalCycle).2
    (congrArg (fun c => cycleClass ℤ (singularChainComplexB ℤ flatTorus.carrier) 1
      ((singularChainLinearEquivFinsupp ℤ flatTorus.carrier 1).symm c))
      capChain_windingCocycleTwo_fundamentalCycle.symm)

/-- **The torus.** The Poincaré dual of the winding class in the first direction of the torus
`ℝ² / ℤ²` is the class of the left side of the unit square with the sign `-1`: the loop in the
second direction, run backwards. -/
theorem isPoincareDual_windingCocycleOne_flatTorus :
    ClosedOrientedManifold.IsPoincareDual (q := 1) (p := 1) flatTorus
      (Submodule.Quotient.mk (windingCocycleOne ℤ))
      (cycleClass ℤ (singularChainComplexB ℤ flatTorus.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ flatTorus.carrier 1).symm
          (-affineChain (projMap 2) ![pt 0 0, pt 0 1]))) :=
  (ClosedOrientedManifold.isPoincareDual_mk_iff (q := 1) (p := 1) (M := flatTorus)
    (windingCocycleOne ℤ) isFundamentalCycle_fundamentalCycle).2
    (congrArg (fun c => cycleClass ℤ (singularChainComplexB ℤ flatTorus.carrier) 1
      ((singularChainLinearEquivFinsupp ℤ flatTorus.carrier 1).symm c))
      capChain_windingCocycleOne_fundamentalCycle.symm)

/-- The pairing of the class of a `1`-cocycle `ψ` of the torus with the Poincaré dual of the
class of a `1`-cocycle `α`: the value of `ψ` on the lower side of the unit square times the
value of `α` on the left side, minus the value of `ψ` on the left side times the value of `α`
on the lower side. -/
theorem kronecker_of_isPoincareDual_flatTorus (ψ α : singularCocyclesB ℤ (Manifold.FlatTorus 2) ℤ 1)
    {y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of flatTorus.carrier)}
    (h : ClosedOrientedManifold.IsPoincareDual (q := 1) (p := 1) flatTorus
      (Submodule.Quotient.mk α) y) :
    singularCohomologyB.kronecker ℤ flatTorus.carrier ℤ 1 (Submodule.Quotient.mk ψ) y =
      ψ.1 (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0)) *
          α.1 (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 0 1)) -
        ψ.1 (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 0 1)) *
          α.1 (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0)) :=
  (ClosedOrientedManifold.IsPoincareDual.kronecker_eq_linearCombination (q := 1) (p := 1)
    (M := flatTorus) h ψ isFundamentalCycle_fundamentalCycle).trans
    (linearCombination_cochainCup_fundamentalCycle ψ.1 α.1)

/-- **The side of the cap product.** On the torus, the first winding class pairs to `1` with the
Poincaré dual of the second. -/
theorem kronecker_windingCocycleOne_of_isPoincareDual_windingCocycleTwo
    {y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of flatTorus.carrier)}
    (h : ClosedOrientedManifold.IsPoincareDual (q := 1) (p := 1) flatTorus
      (Submodule.Quotient.mk (windingCocycleTwo ℤ)) y) :
    singularCohomologyB.kronecker ℤ flatTorus.carrier ℤ 1
      (Submodule.Quotient.mk (windingCocycleOne ℤ)) y = 1 := by
  rw [kronecker_of_isPoincareDual_flatTorus _ _ h, windingCocycleOne_lower, windingCocycleOne_left,
    windingCocycleTwo_lower, windingCocycleTwo_left]
  norm_num

/-- **The side of the cap product.** On the torus, the second winding class pairs to `-1` with
the Poincaré dual of the first: the cap product evaluates the class on back faces. -/
theorem kronecker_windingCocycleTwo_of_isPoincareDual_windingCocycleOne
    {y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of flatTorus.carrier)}
    (h : ClosedOrientedManifold.IsPoincareDual (q := 1) (p := 1) flatTorus
      (Submodule.Quotient.mk (windingCocycleOne ℤ)) y) :
    singularCohomologyB.kronecker ℤ flatTorus.carrier ℤ 1
      (Submodule.Quotient.mk (windingCocycleTwo ℤ)) y = -1 := by
  rw [kronecker_of_isPoincareDual_flatTorus _ _ h, windingCocycleOne_lower, windingCocycleOne_left,
    windingCocycleTwo_lower, windingCocycleTwo_left]
  norm_num

/-- On the torus, zero is not the Poincaré dual of the second winding class, and the dual of
the first winding class is not the dual of the second. -/
theorem not_isPoincareDual_windingCocycleTwo_flatTorus :
    ¬ ClosedOrientedManifold.IsPoincareDual (q := 1) (p := 1) flatTorus
        (Submodule.Quotient.mk (windingCocycleTwo ℤ)) 0 ∧
      ∀ y, ClosedOrientedManifold.IsPoincareDual (q := 1) (p := 1) flatTorus
          (Submodule.Quotient.mk (windingCocycleOne ℤ)) y →
        ¬ ClosedOrientedManifold.IsPoincareDual (q := 1) (p := 1) flatTorus
          (Submodule.Quotient.mk (windingCocycleTwo ℤ)) y := by
  refine ⟨fun h => ?_, fun y h h' => ?_⟩
  · have h1 := kronecker_windingCocycleOne_of_isPoincareDual_windingCocycleTwo h
    rw [map_zero] at h1
    exact zero_ne_one h1
  · have h1 := kronecker_windingCocycleOne_of_isPoincareDual_windingCocycleTwo h'
    rw [kronecker_of_isPoincareDual_flatTorus _ _ h, windingCocycleOne_lower,
      windingCocycleOne_left] at h1
    norm_num at h1

/-- **Injectivity on the torus.** On the torus, a combination of the two winding classes whose
Poincaré dual is zero is the zero combination. -/
theorem eq_zero_of_isPoincareDual_zsmul_add_zsmul_zero (a b : ℤ)
    (h : ClosedOrientedManifold.IsPoincareDual (q := 1) (p := 1) flatTorus
      (a • (Submodule.Quotient.mk (windingCocycleOne ℤ) :
          singularCohomologyB ℤ flatTorus.carrier ℤ 1) +
        b • (Submodule.Quotient.mk (windingCocycleTwo ℤ) :
          singularCohomologyB ℤ flatTorus.carrier ℤ 1)) 0) : a = 0 ∧ b = 0 := by
  obtain ⟨y₁, h₁⟩ := ClosedOrientedManifold.exists_isPoincareDual (q := 1) (p := 1) flatTorus
    (Submodule.Quotient.mk (windingCocycleOne ℤ))
  obtain ⟨y₂, h₂⟩ := ClosedOrientedManifold.exists_isPoincareDual (q := 1) (p := 1) flatTorus
    (Submodule.Quotient.mk (windingCocycleTwo ℤ))
  have h0 := ((h₁.zsmul a).add (h₂.zsmul b)).eq h
  have e11 := kronecker_of_isPoincareDual_flatTorus (windingCocycleOne ℤ) _ h₁
  have e12 := kronecker_windingCocycleOne_of_isPoincareDual_windingCocycleTwo h₂
  have e21 := kronecker_windingCocycleTwo_of_isPoincareDual_windingCocycleOne h₁
  have e22 := kronecker_of_isPoincareDual_flatTorus (windingCocycleTwo ℤ) _ h₂
  have k1 := congrArg (singularCohomologyB.kronecker ℤ flatTorus.carrier ℤ 1
    (Submodule.Quotient.mk (windingCocycleOne ℤ))) h0
  have k2 := congrArg (singularCohomologyB.kronecker ℤ flatTorus.carrier ℤ 1
    (Submodule.Quotient.mk (windingCocycleTwo ℤ))) h0
  rw [map_add, map_zsmul, map_zsmul, map_zero, e11, e12] at k1
  rw [map_add, map_zsmul, map_zsmul, map_zero, e21, e22] at k2
  simp only [smul_eq_mul] at k1 k2
  constructor
  · linarith
  · linarith

/-- **The top degree.** On the torus, the Poincaré dual of the class of the cup product of the
two winding cocycles, which pairs to `1` with the fundamental class, is a class of degree zero
that pairs to `1` with the unit class, as the class of a point does. -/
theorem kronecker_one_of_isPoincareDual_cup_flatTorus
    {y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of flatTorus.carrier)}
    (h : ClosedOrientedManifold.IsPoincareDual (q := 0) (p := 2) flatTorus
      (Submodule.Quotient.mk ⟨cochainCup (LinearMap.mul ℤ ℤ) 1 1 (windingCocycleOne ℤ).1
        (windingCocycleTwo ℤ).1, cochainCup_mem_singularCocycles (LinearMap.mul ℤ ℤ)
          (windingCocycleOne ℤ).2 (windingCocycleTwo ℤ).2⟩) y) :
    singularCohomologyB.kronecker ℤ flatTorus.carrier ℤ 0
      (Submodule.Quotient.mk ⟨fun _ => 1, one_mem_singularCocyclesB_zero flatTorus.carrier⟩)
      y = 1 := by
  have hc : ∀ β : singularCochain (Manifold.FlatTorus 2) ℤ 2,
      cochainCup (LinearMap.mul ℤ ℤ) 0 2 (fun _ => (1 : ℤ)) β = β := fun β =>
    funext fun s => by
      rw [cochainCup_const_left]
      simp
  refine (ClosedOrientedManifold.IsPoincareDual.kronecker_eq_linearCombination (q := 0) (p := 2)
    (M := flatTorus) h _ isFundamentalCycle_fundamentalCycle).trans ?_
  refine (congrArg (fun f => Finsupp.linearCombination ℤ f fundamentalCycle) (hc _)).trans ?_
  exact linearCombination_cochainCup_winding_of_isFundamentalCycle
    isFundamentalCycle_fundamentalCycle

/-- **The torus, the unit class.** The Poincaré dual of the unit class of the torus is the class
of the unit square cut along its diagonal, and not its negative. -/
theorem isPoincareDual_one_flatTorus :
    ClosedOrientedManifold.IsPoincareDual (q := 2) (p := 0) flatTorus
        (Submodule.Quotient.mk ⟨fun _ => 1, one_mem_singularCocyclesB_zero flatTorus.carrier⟩)
        (cycleClass ℤ (singularChainComplexB ℤ flatTorus.carrier) 2
          ((singularChainLinearEquivFinsupp ℤ flatTorus.carrier 2).symm
            (affineChain (projMap 2)
                ![0, EuclideanSpace.single 0 1,
                  EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1] -
              affineChain (projMap 2)
                ![0, EuclideanSpace.single 1 1,
                  EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1]))) ∧
      ¬ ClosedOrientedManifold.IsPoincareDual (q := 2) (p := 0) flatTorus
        (Submodule.Quotient.mk ⟨fun _ => 1, one_mem_singularCocyclesB_zero flatTorus.carrier⟩)
        (-flatTorus.fundamentalClass) :=
  ⟨(isPoincareDual_one_iff (q := 2) flatTorus _).2 fundamentalClass_flatTorus.symm, fun h =>
    fundamentalClass_flatTorus_ne.2 ((isPoincareDual_one_iff (q := 2) flatTorus _).1 h)⟩

end Torus

section Examples

/-- **The circle.** The Poincaré dual of the unit class of the circle `ℝ / ℤ` with its standard
orientation is the class of the loop that runs once around: the path `t ↦ t` from `0` to `1` of
the real line, read in the quotient. -/
theorem isPoincareDual_one_circle :
    ClosedOrientedManifold.IsPoincareDual (q := 1) (p := 0)
      (⟨Manifold.FlatTorus 1, Manifold.FlatTorus.orientation 1⟩ : ClosedOrientedManifold 1)
      (Submodule.Quotient.mk ⟨fun _ => 1, one_mem_singularCocyclesB_zero (Manifold.FlatTorus 1)⟩)
      (cycleClass ℤ (singularChainComplexB ℤ (Manifold.FlatTorus 1)) 1
        ((singularChainLinearEquivFinsupp ℤ (Manifold.FlatTorus 1) 1).symm
          (affineChain (Manifold.FlatTorus.projMap 1) ![0, EuclideanSpace.single 0 1]))) :=
  (isPoincareDual_one_iff (q := 1)
    (⟨Manifold.FlatTorus 1, Manifold.FlatTorus.orientation 1⟩ : ClosedOrientedManifold 1) _).2
    fundamentalClass_circle.symm

/-- **The point.** The Poincaré dual of the unit class of the positive point is its fundamental
class, which is not zero. -/
theorem isPoincareDual_one_point :
    ClosedOrientedManifold.IsPoincareDual (q := 0) (p := 0) point
        (Submodule.Quotient.mk ⟨fun _ => 1, one_mem_singularCocyclesB_zero point.carrier⟩)
        point.fundamentalClass ∧
      ¬ ClosedOrientedManifold.IsPoincareDual (q := 0) (p := 0) point
        (Submodule.Quotient.mk ⟨fun _ => 1, one_mem_singularCocyclesB_zero point.carrier⟩) 0 :=
  ⟨(isPoincareDual_one_iff (q := 0) point _).2 rfl, fun h =>
    fundamentalClass_point_ne_zero ((isPoincareDual_one_iff (q := 0) point _).1 h).symm⟩

/-- **The sphere.** The Poincaré dual of the unit class of the sphere `S³` is its fundamental
class: the class of the boundary of the `4`-simplex. -/
theorem isPoincareDual_one_unitSphere :
    ClosedOrientedManifold.IsPoincareDual (q := 3) (p := 0) (unitSphere 3)
      (Submodule.Quotient.mk ⟨fun _ => 1, one_mem_singularCocyclesB_zero (unitSphere 3).carrier⟩)
      ((Manifold.sphereTriangulation 3).fundamentalClass
        (Manifold.sphereTriangulationOrientation 3)) :=
  (isPoincareDual_one_iff (q := 3) (unitSphere 3) _).2 (fundamentalClass_unitSphere 3)

end Examples

end PoincareDualSanity
