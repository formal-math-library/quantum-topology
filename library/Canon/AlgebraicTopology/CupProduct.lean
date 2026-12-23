import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# The cup product in singular cohomology

The cup product of cochains (`AlgebraicTopology.cochainCup`) satisfies the Leibniz rule, so on
singular cochains it sends two cocycles to a cocycle, and to a coboundary when one factor is a
coboundary.  It therefore induces a bilinear product on singular cohomology classes.

## Main definition

* `AlgebraicTopology.cupProductB m`: the cup product
  `Hᵖ(X; A) →ₗ[R] H^q(X; B) →ₗ[R] H^(p+q)(X; C)` of a topological space `X`, for a bilinear
  pairing `m : A →ₗ[R] B →ₗ[R] C` of coefficient modules.
-/

universe u v v' v'' w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B]
  {C : Type v''} [AddCommGroup C] [Module R C]

/-- The singular cohomology class of the cup product of two singular cocycles, as a bilinear map
on cocycles. -/
noncomputable def cocycleCup (m : A →ₗ[R] B →ₗ[R] C) (p q : ℕ) :
    singularCocyclesB R X A p →ₗ[R] singularCocyclesB R X B q →ₗ[R]
      singularCohomologyB R X C (p + q) :=
  LinearMap.mk₂ R
    (fun φ ψ => Submodule.Quotient.mk
      ⟨cochainCup (m := m) p q φ.1 ψ.1, cochainCup_mem_singularCocycles _ φ.2 ψ.2⟩)
    (fun _ _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (by simp)))
    (fun _ _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (by simp)))
    (fun _ _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (by simp)))
    (fun _ _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (by simp)))

/-- The **cup product** in the singular cohomology of a topological space `X`, with respect to a
bilinear pairing `m : A →ₗ[R] B →ₗ[R] C` of the coefficient modules: the `R`-bilinear map
`Hᵖ(X; A) × H^q(X; B) → H^(p+q)(X; C)` sending the classes of singular cocycles `φ` and `ψ` to
the class of the cocycle `cochainCup m p q φ ψ`, whose value on a singular `(p + q)`-simplex is
`m` of the value of `φ` on its front `p`-face and the value of `ψ` on its back `q`-face.  For a
commutative ring of coefficients take `m = LinearMap.mul R R`; this is the product that makes
`H^*(X; R)` a graded ring.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.70.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §81.2, Definition and Lemmas 81.2–81.3;
Rognes, Lecture Notes on Algebraic Topology II (2012)
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.78.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §81.2, Definition and Lemmas 81.2–81.3;
Rognes, Lecture Notes on Algebraic Topology II (2012)
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.74.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §81.2, Definition and Lemmas 81.2–81.3;
Rognes, Lecture Notes on Algebraic Topology II (2012)
Convention: given on cocycles by the Alexander–Whitney formula, the class of `α ∪ β` with `(α ∪ β)(σ) = α(front p-face of σ) · β(back q-face of σ)` and no sign; coefficients are three modules with a bilinear pairing, the source's case of a ring `R` being the pairing `LinearMap.mul R R`. -/
noncomputable def cupProductB (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ} :
    singularCohomologyB R X A p →ₗ[R] singularCohomologyB R X B q →ₗ[R]
      singularCohomologyB R X C (p + q) :=
  LinearMap.liftQ₂ _ _ (cocycleCup (m := m) p q)
    (fun _ hφ => LinearMap.ext fun ψ =>
      (Submodule.Quotient.mk_eq_zero _).mpr
        (cochainCup_mem_singularCoboundaries_left _ hφ ψ.2))
    (fun _ hψ => LinearMap.ext fun φ =>
      (Submodule.Quotient.mk_eq_zero _).mpr
        (cochainCup_mem_singularCoboundaries_right _ φ.2 hψ))

end AlgebraicTopology
