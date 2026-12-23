/-
The class of a map to the circle, relative to a base point: values on loops are winding numbers.
-/
import Canon.AlgebraicTopology.RelativePath
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.TorusLoop

/-!
# The relative class of a map to the circle

A continuous map `ℓ : X → S¹` and an element `a` of a module `A` give a class of `H^1(X; A)`, the
pull-back of the class of the circle which takes the value `a` on the loop that runs once
counterclockwise around the circle.  It is the class of a cocycle that vanishes on the constant
simplices, so it lifts to a class relative to any set with at most one point.

## Main definitions and results

* `AlgebraicTopology.circleCochain A a`: a singular `1`-cocycle of the circle whose value on a
  loop is the winding number of the loop times `a`.
* `AlgebraicTopology.windingClass R A ℓ T hT a`: the class of `H^1(X, T; A)` of the pull-back
  of this cocycle along `ℓ`, for a subset `T` of `X` with at most one point.
* `AlgebraicTopology.evalLoop_windingClass`: its value on a loop `γ` of `X` is the winding number
  of the loop `ℓ ∘ γ` of the circle times `a`.
-/

universe v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X : Type} [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- The homomorphism from the fundamental group of the circle to `A` which sends the class of
winding number `k` to `k • a`. -/
noncomputable def windingHom (a : A) : Additive (FundamentalGroup Circle (Circle.exp 0)) →+ A :=
  ((zmultiplesAddHom A a).comp (AddEquiv.additiveMultiplicative ℤ).toAddMonoidHom).comp
    (MonoidHom.toAdditive (Circle.fundamentalGroupEquiv (Circle.exp 0)).toMonoidHom)

theorem windingHom_apply (a : A) (g : FundamentalGroup Circle (Circle.exp 0)) :
    windingHom A a (Additive.ofMul g) =
      Multiplicative.toAdd (Circle.fundamentalGroupEquiv (Circle.exp 0) g) • a :=
  rfl

/-- A singular `1`-cocycle of the circle with values in `A` whose value on a loop is the winding
number of the loop times `a`. -/
noncomputable def circleCochain (a : A) : singularCochain Circle A 1 :=
  SingularCochain.homCochain (Circle.exp 0) (windingHom A a)

theorem circleCochain_mem_oneCocycles (a : A) :
    circleCochain A a ∈ SingularCochain.oneCocycles Circle A :=
  SingularCochain.homCochain_mem_oneCocycles _ _

/-- The value of the cocycle of the circle on a loop is the winding number of the loop times
`a`. -/
theorem circleCochain_ofPath (a : A) {z : Circle} (γ : Path z z) :
    circleCochain A a (SingularSimplex.ofPath γ) =
      Multiplicative.toAdd (Circle.fundamentalGroupEquiv z
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) • a := by
  rw [circleCochain, SingularCochain.homCochain_ofPath, SingularCochain.conjValue,
    windingHom_apply]
  congr 2
  rw [← Circle.fundamentalGroupEquiv_mulEquivOfPath
    (PathConnectedSpace.somePath (Circle.exp 0) z).symm]
  congr 1
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_mk, Path.symm_symm]
  congr 1
  rw [Path.Homotopic.Quotient.trans_assoc]
  rfl

variable {A}

/-- The pull-back of the cocycle of the circle along a map `ℓ : X → S¹` is a relative cocycle of
`X` modulo any subset with at most one point: it is a cocycle, and it vanishes on the constant
simplices. -/
theorem singularCochainMap_circleCochain_mem_relativeCocycles (ℓ : C(X, Circle)) {T : Set X}
    (hT : T.Subsingleton) (a : A) :
    singularCochainMap R A 1 ℓ (circleCochain A a) ∈ relativeCocycles R X A T 1 := by
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [relativeCochains, LinearMap.mem_ker, singularCochainMap_restrict_eq_zero_iff]
    intro σ hσ
    rw [singularCochainMap_apply, ← SingularSimplex.ofPath_edgePath σ,
      SingularSimplex.toSSet_map_ofPath, circleCochain, SingularCochain.homCochain_ofPath]
    have hconst : ∀ s, SingularSimplex.toMap σ s =
        SingularSimplex.toMap σ (stdSimplex.vertex 0) := fun s => hT (hσ s) (hσ _)
    rw [SingularCochain.conjValue_congr (Circle.exp 0) (windingHom A a)
      ((SingularSimplex.edgePath σ).map ℓ.continuous)
      (Path.refl (ℓ (SingularSimplex.toMap σ (stdSimplex.vertex 0)))) rfl
      (congrArg ℓ (hconst _)) (fun t => congrArg ℓ (hconst _)),
      ← SingularCochain.homCochain_ofPath]
    exact SingularCochain.map_ofPath_refl (circleCochain_mem_oneCocycles A a) _
  · have h : circleCochain A a ∈ singularCocyclesB R Circle A 1 := by
      rw [singularCocycles_one_eq]
      exact circleCochain_mem_oneCocycles A a
    exact (singularCocycleMap R A 1 ℓ ⟨_, h⟩).2

/-- The class of `H^1(X, T; A)` of a continuous map `ℓ : X → S¹` and an element `a` of `A`, for
a subset `T` of `X` with at most one point: the class of the pull-back along `ℓ` of the cocycle
of the circle whose value on a loop is its winding number times `a`. -/
noncomputable def windingClass (ℓ : C(X, Circle)) (T : Set X) (hT : T.Subsingleton) (a : A) :
    relativeCohomology R X A T 1 :=
  Submodule.Quotient.mk ⟨singularCochainMap R A 1 ℓ (circleCochain A a),
    singularCochainMap_circleCochain_mem_relativeCocycles R ℓ hT a⟩

/-- The value of the class of a map `ℓ : X → S¹` on a loop `γ` of `X` is the winding number of
the loop `ℓ ∘ γ` of the circle times `a`. -/
theorem evalLoop_windingClass (ℓ : C(X, Circle)) (T : Set X) (hT : T.Subsingleton) (a : A)
    {x : X} (γ : Path x x) :
    relativeCohomology.evalLoop R A T γ (windingClass R ℓ T hT a) =
      Multiplicative.toAdd (Circle.fundamentalGroupEquiv (ℓ x)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map ℓ.continuous)))) • a := by
  rw [windingClass, relativeCohomology.evalLoop_mk]
  change circleCochain A a
    ((TopCat.toSSet.map (TopCat.ofHom ℓ)).app (op ⦋1⦌) (SingularSimplex.ofPath γ)) = _
  rw [SingularSimplex.toSSet_map_ofPath, circleCochain_ofPath]

end AlgebraicTopology
