/-
The Hurewicz homomorphism in degree one.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Lemmas.FundamentalGroup.EdgeLoops

/-!
# The Hurewicz homomorphism in degree one

## Main definitions

* `FurtherTheorems.hurewicz x`: the homomorphism `π₁(X, x) → H₁(X; ℤ)`.
-/

open AlgebraicTopology CategoryTheory Simplicial

namespace FurtherTheorems

variable {X : Type} [TopologicalSpace X] {x : X}

/-- The singular 1-simplex `(t₀, t₁) ↦ γ(t₁)` of a loop `γ`, which runs through the loop in its
direction. -/
noncomputable def loopSimplex (γ : Path x x) : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ :=
  Hurewicz.mapSimplex 1 ⟨fun t => γ.extend (t 1),
    γ.continuous_extend.comp ((continuous_apply 1).comp continuous_subtype_val)⟩

theorem loopSimplex_eq (γ : Path x x) : loopSimplex γ = Hurewicz.pathSimplex γ :=
  (Hurewicz.pathSimplex_eq γ).symm

/-- Homotopic loops have the same homology class. -/
theorem cycleClass_loopSimplex_congr {γ δ : Path x x} (h : γ.Homotopic δ) :
    cycleClass ℤ (singularChainComplexB ℤ X) 1
        ((singularChainLinearEquivFinsupp ℤ X 1).symm (Finsupp.single (loopSimplex γ) 1)) =
      cycleClass ℤ (singularChainComplexB ℤ X) 1
        ((singularChainLinearEquivFinsupp ℤ X 1).symm (Finsupp.single (loopSimplex δ) 1)) := by
  rw [loopSimplex_eq, loopSimplex_eq, (Hurewicz.cycleClass_single_pathSimplex γ).2,
    (Hurewicz.cycleClass_single_pathSimplex δ).2, Path.Homotopic.Quotient.eq.2 h]

/-- The homology class of a loop, as a function of its homotopy class. -/
noncomputable def loopHomologyClass (a : Path.Homotopic.Quotient x x) :
    (singularHomologyB ℤ 1).obj (TopCat.of X) :=
  Quotient.lift (s := Path.Homotopic.setoid x x)
    (fun γ => cycleClass ℤ (singularChainComplexB ℤ X) 1
      ((singularChainLinearEquivFinsupp ℤ X 1).symm (Finsupp.single (loopSimplex γ) 1)))
    (fun _ _ h => cycleClass_loopSimplex_congr h) a

theorem loopHomologyClass_eq_loopClass (a : Path.Homotopic.Quotient x x) :
    loopHomologyClass a =
      Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
        (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x
        (Additive.ofMul (FundamentalGroup.fromPath a)) := by
  induction a using Path.Homotopic.Quotient.ind with | mk γ =>
  refine Eq.trans ?_ (Hurewicz.cycleClass_single_pathSimplex γ).2
  rw [← loopSimplex_eq]
  rfl

theorem loopHomologyClass_one :
    loopHomologyClass (FundamentalGroup.toPath (1 : FundamentalGroup X x)) = 0 := by
  have h := map_zero
    (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x)
  rw [loopHomologyClass_eq_loopClass]
  exact h

theorem loopHomologyClass_mul (a b : FundamentalGroup X x) :
    loopHomologyClass (FundamentalGroup.toPath (a * b)) =
      loopHomologyClass (FundamentalGroup.toPath a) +
        loopHomologyClass (FundamentalGroup.toPath b) := by
  have h := map_add
    (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x)
    (Additive.ofMul a) (Additive.ofMul b)
  rw [loopHomologyClass_eq_loopClass, loopHomologyClass_eq_loopClass,
    loopHomologyClass_eq_loopClass]
  exact h

variable (x) in
/-- The **Hurewicz homomorphism** `π₁(X, x) → H₁(X; ℤ)`: the class of a loop goes to the homology
class of the loop, which is a singular 1-cycle.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.17.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Proposition 52.2 and the Definition after it;
Sossinsky, Topology-2; Cohen, Bundles, Homotopy, and Manifolds, Lemma 7.20
Convention: the fundamental group is written additively; a loop γ is a map of the unit interval, and [S¹] is the cell t ↦ exp(2πit), which runs once counterclockwise around the circle, so that α_*[S¹] is the class of the singular simplex (t₀, t₁) ↦ γ(t₁). -/
noncomputable def hurewicz :
    Additive (FundamentalGroup X x) →+ (singularHomologyB ℤ 1).obj (TopCat.of X) where
  toFun a := loopHomologyClass (FundamentalGroup.toPath a.toMul)
  map_zero' := loopHomologyClass_one
  map_add' a b := loopHomologyClass_mul a.toMul b.toMul

end FurtherTheorems
