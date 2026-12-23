/-
The dual category O* of the Borel algebra and its prefundamental representations.
-/
import Canon.QuantumGroup.QuantumAffineBorel
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# The dual category `O*` of `U_q(𝔟)`

The graded dual of a diagonalisable module over the Borel algebra `U_q(𝔟)` is the sum of the duals
of its weight spaces, on which the algebra acts through the inverse of the antipode.  The weights of
the modules of `O*` grow where those of category `O` decrease, and the graded dual exchanges the
two.  The positive and negative prefundamental representations of `O*` are the modules whose graded
duals are the negative and positive ones of category `O`.

## Main definitions

* `FurtherNotions.IsGradedDual V D`: `D` is the graded dual of `V`.
* `FurtherNotions.IsCategoryODual V`: `V` lies in the category `O*`.
* `FurtherNotions.IsDualPrefundamental i a s V`: `V` is the prefundamental representation `R^±_{i,a}`.
-/

namespace FurtherNotions

open QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- `D` is the graded dual `V^* = ⊕_ω V_ω^*` of a module `V` that is the sum of its weight spaces
`V_ω`, with the action `(x u)(v) = u(S⁻¹(x) v)` of `U_q(𝔟)`, where `S` is the antipode
(`FurtherNotions.GradedDual.isGradedDual_iff_directSum`).  Here this is an identification of `D` with
the linear forms on `V` that vanish on all but finitely many `V_ω`, and the rule for the action is
asked for the generators `x = k_i^{±1}, e_i, e_0`: `S⁻¹(k_i) = k_i⁻¹` and `S⁻¹(e_i) = -e_i k_i⁻¹`.
For an indecomposable datum of finite type and `q` no root of unity the antipode exists
(`GarsideBaxter.Borel.exists_borelAntipode`), and every diagonalisable module has a graded dual
(`FurtherNotions.GradedDual.exists_isGradedDual`), which is unique up to isomorphism
(`FurtherNotions.GradedDual.nonempty_equiv_of_isGradedDual`).

See more: frenkel-hernandez-baxter-s-relations p.12
See more: frenkel-hernandez-baxter-s-relations p.7
Convention: `S` is the antipode of p.7, `S(e_i) = -k_i⁻¹ e_i`, so `S⁻¹(e_i) = -e_i k_i⁻¹`, also for `i = 0`; the rule is asked for the generators, so it holds for the algebra. A property: the graded dual exists and is unique up to isomorphism. The nonzero factor of `e_0` does not matter. -/
def IsGradedDual (V D : ModuleCat.{0} (borel C q)) : Prop :=
  (⨆ ω : I → ℂˣ, Borel.weightSpace C q V ω) = ⊤ ∧
    ∃ φ : D →ₗ[ℂ] Module.Dual ℂ V, Function.Injective φ ∧
      (∀ l : Module.Dual ℂ V, l ∈ LinearMap.range φ ↔
        {ω : I → ℂˣ | ∃ v ∈ Borel.weightSpace C q V ω, l v ≠ 0}.Finite) ∧
      ∀ (u : D) (v : V), (∀ s i, φ (Borel.k C q s i • u) v = φ u (Borel.k C q (-s) i • v)) ∧
        (∀ i, φ (Borel.e C q i • u) v = -φ u (Borel.e C q i • Borel.k C q (-1) i • v)) ∧
        ∀ l j (h : IsHighestRootPath C l j),
          φ ((⟨toLoop C q (eZero C q l j),
              Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, h, rfl⟩))⟩ : borel C q) • u) v =
            -φ u ((⟨toLoop C q (eZero C q l j),
              Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, h, rfl⟩))⟩ : borel C q) •
                Borel.kZero C q (-1) • v)

/-- `V` lies in the dual category `O*`: it is the sum of its weight spaces, and its graded dual lies
in category `O`. For an indecomposable datum of finite type and `q` no root of unity this means that
`V` is the sum of finite-dimensional weight spaces, whose weights lie in finitely many cones
`λ + ∑_i ℕ α_i` (`FurtherNotions.GradedDual.isCategoryODual_iff_weightSpace`).

See more: frenkel-hernandez-baxter-s-relations p.12
Convention: the objects of the full subcategory `O*`; being the sum of the weight spaces is part of `IsGradedDual`. Meant for a datum of finite type and `q` no root of unity, as category `O` is; any datum and any `q ≠ 0` are allowed. -/
def IsCategoryODual (V : ModuleCat.{0} (borel C q)) : Prop :=
  ∃ D : ModuleCat.{0} (borel C q), IsGradedDual C q V D ∧ Borel.IsCategoryO C q D

/-- `V` is the prefundamental representation `R^±_{i,a}` of the category `O*`, `s` its sign: the
module of `O*` whose graded dual is the prefundamental representation `L^∓_{i,a}` of category `O`.
For `q` not a root of unity it exists (`FurtherNotions.GradedDual.exists_isDualPrefundamental`) and is
unique up to isomorphism (`FurtherNotions.GradedDual.nonempty_equiv_of_isDualPrefundamental`).

See more: frenkel-hernandez-baxter-s-relations p.12
Convention: a property; that such a module exists and is unique up to isomorphism is a theorem. -/
def IsDualPrefundamental (i : I) (a : ℂˣ) (s : ℤˣ) (V : ModuleCat.{0} (borel C q)) : Prop :=
  IsCategoryODual C q V ∧ ∃ D : ModuleCat.{0} (borel C q), IsGradedDual C q V D ∧
    Borel.IsSimpleOfLWeight C q D (Borel.prefundamentalLWeight i a (-s))

end FurtherNotions
