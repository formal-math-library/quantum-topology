import Canon.Lemmas.DrinfeldCategory.TwistPackageDegenerate
import Canon.Lemmas.DrinfeldCategory.TwistPackageDescent
import Canon.Lemmas.DrinfeldCategory.TwistPackageField
import Canon.Lemmas.QuantumGroup.HadicPBW.BaseChangeRMatrix

/-!
# The twist package of `U_h(𝔤)` over a commutative `ℚ`-algebra, with its constant terms

Let `k` be a commutative `ℚ`-algebra, `C` a Cartan datum of finite type and `g` a Lie algebra
over `k`, finite and free as a module, with Chevalley generators `eᵢ`, `fᵢ`, `hᵢ` of the type of
`C` and a nondegenerate invariant symmetric form `B` with `B(hᵢ, hᵢ) · c · dᵢ = 1` for all `i`.
The Drinfeld–Jimbo algebra `U_h(𝔤)` at `q = e^{-c ℏ}` has a twist package
(`QuantumGroup.UhB.IsTwistPackage`) for the Casimir tensor of `B` whose isomorphism `ψ` onto
`U(g)[[ℏ]]` is the identity on the generators modulo `ℏ`: the constant terms of `ψ(Eᵢ)`,
`ψ(Fᵢ)`, `ψ(Hᵢ)` are `eᵢ`, `fᵢ`, `hᵢ`.

## Main statements

* `QuantumGroup.UhB.exists_isTwistPackage_of_rat`: the twist package with these constant terms,
  from the universal R-matrix of `U_h(𝔤)` over the rational numbers.
-/

open PowerSeries
open scoped TensorProduct

universe u

namespace QuantumGroup.UhB

/-- **The twist package with its constant terms.**  Let `k` be a commutative `ℚ`-algebra, `C` a
Cartan datum of finite type with a reduced word `w` of the longest element, `g` a Lie algebra
over `k`, finite and free as a module, with Chevalley generators `b` of the type of `C`, and
`B` a nondegenerate invariant symmetric form on `g` with `B(hᵢ, hᵢ) · c · dᵢ = 1` for all `i`.
If the product `R̃ R̊` along `w` is a universal R-matrix of `U_h(𝔤)` over the rational numbers
at the parameter `-1`, then `U_h(𝔤)` over `k` at the parameter `-c` has a twist package `(F, ψ)`
for the Casimir tensor of `B` in which the constant terms of `ψ(Eᵢ)`, `ψ(Fᵢ)`, `ψ(Hᵢ)` are the
generators `eᵢ`, `fᵢ`, `hᵢ` of `g`. -/
theorem exists_isTwistPackage_of_rat {k : Type u} [CommRing k] [Algebra ℚ k] {I : Type}
    [Fintype I] [DecidableEq I] (C : CartanDatum I) (hC : C.IsFiniteType)
    {g : Type u} [LieRing g] [LieAlgebra k g] [Module.Finite k g] [Module.Free k g]
    {H : LieSubalgebra k g} (b : LieAlgebra.Basis I H) (hb : ∀ i j, b.A i j = C.cartan j i)
    (B : LinearMap.BilinForm k g) (hB : Function.Bijective B) (hsymm : B.IsSymm)
    (hinv : B.lieInvariant g) (c : k) (hc : ∀ i, B (b.h i) (b.h i) * (c * C.d i) = 1)
    (w : List I) (hw : C.IsLongestWord w)
    (hRℚ : Hadic.IsUniversalRMatrix ℚ (comul ℚ C (-1))
      (rMatrix.quasi ℚ C (-1) w * rMatrix.cartan ℚ C (-1) 1)) :
    ∃ (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
      (ψ : UhB k C (PowerSeries.C (-c)) ≃ₐ[k⟦X⟧]
        Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
      IsTwistPackage k C (PowerSeries.C (-c)) g (LieAlgebra.casimirTensor B) w F ψ ∧
      (∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries
          (ψ (UhB.E k C (PowerSeries.C (-c)) i))) = UniversalEnvelopingAlgebra.ι k (b.e i)) ∧
      (∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries
          (ψ (UhB.F k C (PowerSeries.C (-c)) i))) = UniversalEnvelopingAlgebra.ι k (b.f i)) ∧
      ∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries
          (ψ (UhB.H k C (PowerSeries.C (-c)) i))) = UniversalEnvelopingAlgebra.ι k (b.h i) := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · have : Subsingleton (UniversalEnvelopingAlgebra k g) := Module.subsingleton k _
    obtain ⟨F, ψ, h⟩ := exists_isTwistPackage_of_subsingleton k C (PowerSeries.C (-c)) g
      (LieAlgebra.casimirTensor B) w
    exact ⟨F, ψ, h, fun i => Subsingleton.elim _ _, fun i => Subsingleton.elim _ _,
      fun i => Subsingleton.elim _ _⟩
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · have : Subsingleton g := b.subsingleton_of_isEmpty
    obtain ⟨F, ψ, h⟩ := exists_isTwistPackage_of_isEmpty k C (PowerSeries.C (-c)) g
      (LieAlgebra.casimirTensor B) w
    exact ⟨F, ψ, h, fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  have hcu : IsUnit c :=
    IsUnit.of_mul_eq_one (B (b.h i₀) (b.h i₀) * C.d i₀) (by rw [← hc i₀]; ring)
  have hRℚ' : Hadic.IsUniversalRMatrix ℚ (comul ℚ C (PowerSeries.C (-1)))
      (rMatrix.quasi ℚ C (PowerSeries.C (-1)) w *
        rMatrix.cartan ℚ C (PowerSeries.C (-1)) (-PowerSeries.C (-1))) :=
    isUniversalRMatrix_of_rat ℚ C isUnit_one w hRℚ
  exact exists_isTwistPackage_of_isUnit C b hb B hB hsymm hinv hcu hc w
    fun L _ _ _ H' b' hb' B' hB' hs' hi' hd' =>
      exists_isTwistPackage_of_field C hC b' hb' B' hB' hs' hi' one_ne_zero hd' w hw hRℚ'

end QuantumGroup.UhB
