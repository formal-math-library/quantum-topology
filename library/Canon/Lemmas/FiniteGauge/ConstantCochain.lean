/-
The cochain of a principal bundle for a constant function of three group elements.
-/
import Canon.FiniteGauge.CharClass
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.SingularCohomology.Basic

/-!
# The cochain of a constant function

A constant function of three group elements is a `3`-cocycle only if its value is `1`.  Its
cochain on a principal bundle is constant, whatever the bundle and the chosen points, and the
value of this cochain on the boundary of a singular `4`-simplex, whose five faces enter with
alternating signs, is the constant itself.  So for a constant other than `1` the values of the
cochain on two homologous cycles differ.
-/

universe u v w

open AlgebraicTopology CategoryTheory Simplicial

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {A : Type w}

/-- The cochain of a constant function takes the constant on every singular simplex. -/
theorem charCochain_const (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}) (c : A)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋3⦌) :
    P.charCochain S (fun _ _ _ => c) σ = Additive.ofMul c :=
  rfl

/-- The value of the cochain of the constant function `c` on the boundary of a singular
`4`-simplex is `c`: the five faces enter with the signs `+`, `-`, `+`, `-`, `+`. -/
theorem linearCombination_charCochain_const_boundary_single [CommGroup A]
    (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}) (c : A)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋4⦌) :
    Finsupp.linearCombination ℤ (P.charCochain S fun _ _ _ => c)
        (singularChainBoundary X 4 (Finsupp.single σ 1)) = Additive.ofMul c := by
  rw [← linearCombination_singularCoboundary_eq (R := ℤ), Finsupp.linearCombination_single,
    one_smul, singularCoboundary_apply_eq_sum, Fin.sum_univ_five]
  simp only [charCochain_const]
  norm_num

end PrincipalBundleB

end FiniteGauge
