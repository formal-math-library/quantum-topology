import Canon.Lemmas.AlgebraicTopology.CoboundaryClass
import Canon.Lemmas.AlgebraicTopology.RelativeCup
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.SingularCohomology.Zero

/-!
# The relative cup product of two points modulo one

The two-point space `Bool` modulo the point `false` is the `0`-sphere with its base point.  A
function on it that vanishes at `false` is a relative cocycle of degree `0`; its class vanishes
only if the function does, and the relative cup product of two such classes is the class of the
function with the paired value at `true`.  So `H⁰(Bool, {false}; R)` is a copy of `R`, with its
multiplication.

## Main definitions and statements

* `AlgebraicTopology.boolCocycle R a`: the relative `0`-cocycle of `(Bool, {false})` with the
  value `a` at `true`.
* `AlgebraicTopology.mk_boolCocycle_eq_zero_iff`: its class vanishes exactly when `a = 0`.
* `AlgebraicTopology.mk_boolCocycle_injective`: different values give different classes.
* `AlgebraicTopology.relativeCupProduct_mk_boolCocycle`: the cup product of two such classes.
-/

universe v v' v'' w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable (R : Type w) [CommRing R]
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B]
  {C : Type v''} [AddCommGroup C] [Module R C]

/-- The relative `0`-cocycle of the two-point space `Bool` modulo the point `false` with the
value `a` at `true`: the cochain of the function that is `a` at `true` and `0` at `false`. -/
noncomputable def boolCocycle (a : A) : relativeCocycles R Bool A {false} 0 :=
  ⟨functionCochain A (fun b : Bool => if b then a else 0), by
    refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_,
      mem_singularCocycles_zero_iff.2 fun x y hxy => ?_⟩
    · change (if SingularSimplex.toMap σ default then a else 0) = 0
      rw [show SingularSimplex.toMap σ default = false from hσ default]
      rfl
    · obtain ⟨γ⟩ := hxy
      have h := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
        γ.continuous (x := 0) (y := 1)
      rw [γ.source, γ.target] at h
      rw [h]⟩

variable {R}

/-- The value of the cocycle on a singular `0`-simplex. -/
theorem boolCocycle_apply (a : A) (σ : (TopCat.toSSet.obj (TopCat.of Bool)) _⦋0⦌) :
    (boolCocycle R a : singularCochain Bool A 0) σ =
      if SingularSimplex.toMap σ default then a else 0 :=
  rfl

/-- The class of the cocycle with the value `a` at `true` vanishes exactly when `a = 0`. -/
theorem mk_boolCocycle_eq_zero_iff (a : A) :
    (Submodule.Quotient.mk (boolCocycle R a) : relativeCohomology R Bool A {false} 0) = 0 ↔
      a = 0 := by
  rw [relativeCohomology.mk_eq_zero_iff, mem_relativeCoboundaries_zero_iff]
  constructor
  · intro h0
    have h1 := congrFun h0 (SingularSimplex.vertexAt true)
    change functionCochain A (fun b : Bool => if b then a else 0)
      (SingularSimplex.vertexAt true) = 0 at h1
    rwa [functionCochain_vertexAt] at h1
  · rintro rfl
    funext σ
    rw [boolCocycle_apply]
    simp

/-- Cocycles with different values at `true` have different classes. -/
theorem mk_boolCocycle_injective :
    Function.Injective fun a : A =>
      (Submodule.Quotient.mk (boolCocycle R a) : relativeCohomology R Bool A {false} 0) := by
  intro a b h
  rw [relativeCohomology.mk_eq_mk_iff, mem_relativeCoboundaries_zero_iff] at h
  have h1 := congrFun h (SingularSimplex.vertexAt true)
  change functionCochain A (fun c : Bool => if c then a else 0) (SingularSimplex.vertexAt true) -
    functionCochain A (fun c : Bool => if c then b else 0) (SingularSimplex.vertexAt true) = 0
    at h1
  rw [functionCochain_vertexAt, functionCochain_vertexAt] at h1
  exact sub_eq_zero.1 h1

/-- The relative cup product of the classes with the values `a` and `b` at `true` is the class
with the value `m a b` at `true`. -/
theorem relativeCupProduct_mk_boolCocycle (m : A →ₗ[R] B →ₗ[R] C) (a : A) (b : B) :
    relativeCupProduct m
        (Submodule.Quotient.mk (boolCocycle R a) : relativeCohomology R Bool A {false} 0)
        (Submodule.Quotient.mk (boolCocycle R b) : relativeCohomology R Bool B {false} 0) =
      (Submodule.Quotient.mk (boolCocycle R (m a b)) : relativeCohomology R Bool C {false} 0) := by
  rw [relativeCupProduct_mk_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))
  show cochainCup m 0 0 (boolCocycle R a : singularCochain Bool A 0)
    (boolCocycle R b : singularCochain Bool B 0) σ = _
  rw [cochainCup_degree_zero_apply, boolCocycle_apply, boolCocycle_apply]
  show _ = if SingularSimplex.toMap σ default then m a b else 0
  split_ifs <;> simp

end AlgebraicTopology
