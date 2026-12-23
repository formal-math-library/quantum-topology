/-
Tests for the Hurewicz homomorphism in degree one.
-/
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.FurtherTheorems.Hurewicz

/-!
# Tests for `FurtherTheorems.hurewicz`

* The Hurewicz theorem: for a path-connected space the homomorphism is onto, and its kernel is the
  commutator subgroup.
* It is natural, and a cohomology class of degree one takes on the image of a loop the value of a
  cocycle on the loop.
* The first homology of the circle is the group of integers, with the number of turns as the class
  of a loop.
-/

namespace FurtherTheorems.HurewiczSanity

open AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X}

/-- The homomorphism in terms of chains with other coefficients. -/
theorem hurewicz_eq_loopClass (a : Additive (FundamentalGroup X x)) :
    hurewicz x a = Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x a :=
  loopHomologyClass_eq_loopClass _

/-- **The Hurewicz theorem**: the homomorphism is onto. -/
theorem hurewicz_surjective [PathConnectedSpace X] : Function.Surjective (hurewicz x) := fun y => by
  obtain ⟨a, rfl⟩ := Hurewicz.loopClass_surjective (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x y
  exact ⟨a, hurewicz_eq_loopClass a⟩

/-- **The Hurewicz theorem**: the kernel is the commutator subgroup. -/
theorem hurewicz_eq_zero_iff [PathConnectedSpace X] (g : FundamentalGroup X x) :
    hurewicz x (Additive.ofMul g) = 0 ↔ g ∈ commutator (FundamentalGroup X x) := by
  rw [hurewicz_eq_loopClass]
  exact Hurewicz.loopClass_eq_zero_iff _ x g

/-- The homomorphism is natural. -/
theorem map_hurewicz (f : C(X, Y)) (g : FundamentalGroup X x) :
    ((singularHomologyB ℤ 1).map (TopCat.ofHom f)).hom (hurewicz x (Additive.ofMul g)) =
      hurewicz (f x) (Additive.ofMul (FundamentalGroup.map f x g)) := by
  rw [hurewicz_eq_loopClass, hurewicz_eq_loopClass]
  exact Hurewicz.loopClass_map _ f x (Additive.ofMul g)

/-- A cohomology class takes on the image of a loop the value of a cocycle on the loop. -/
theorem kronecker_hurewicz (φ : singularCocyclesB ℤ X ℤ 1) (γ : Path x x) :
    singularCohomologyB.kronecker ℤ X ℤ 1 (Submodule.Quotient.mk φ)
        (hurewicz x (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) =
      (φ : singularCochain X ℤ 1) (SingularSimplex.ofPath γ) := by
  have h := kronecker_mk_cycleClass_symm φ _ (Hurewicz.cycleClass_single_pathSimplex γ).1
  rw [Finsupp.linearCombination_single, one_smul, Hurewicz.pathSimplex_eq_ofPath] at h
  rw [← h, ← Hurewicz.pathSimplex_eq_ofPath, ← loopSimplex_eq]
  rfl

/-- On the circle the loop that runs `n` times around has the class `n`, for an isomorphism of the
first homology with the integers. -/
theorem exists_addEquiv_hurewicz_circle :
    ∃ e : (singularHomologyB ℤ 1).obj (TopCat.of Circle) ≃+ ℤ, ∀ n : ℤ,
      e (hurewicz (Circle.exp 0) (Additive.ofMul
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 n))))) = n := by
  refine ⟨(Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    (ULift.moduleEquiv (R := ℤ) (M := ℤ))).toAddEquiv, fun n => ?_⟩
  rw [hurewicz_eq_loopClass]
  exact Hurewicz.circleHomologyOneEquiv_loop _ 0 n

end FurtherTheorems.HurewiczSanity
