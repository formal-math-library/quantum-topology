/-
The de Rham value of the first crystalline class of an invertible function.
-/
import Canon.Lemmas.ComplementaryLemmas.Crystalline.Comparison
import Canon.Lemmas.ComplementaryLemmas.Crystalline.InvertibleFunction

/-!
# The de Rham value of the class of an invertible function

The de Rham value of the first crystalline class of an invertible function `t` is `dt / t`.

## Main results

* `ComplementaryLemmas.Crystalline.isDeRhamValue_logCocycle`
-/

universe u

open CategoryTheory AlgebraicGeometry AbelianScheme KaehlerDifferential
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.Crystalline

open DeRham Thickening DividedPowerLog

attribute [local instance] sectionsAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {X : Over (Spec (.of k))}

variable {a : (T : Thickening p X) → T.sectionsˣ} {T T' : Thickening p X}

/-- The quotient of the pull-backs of a lifting by two morphisms reduces to one. -/
theorem IsCompatible.proj_mul_sub_one (ha : IsCompatible a) (u v : T ⟶ T') :
    T'.proj (sectionsHom u (a T) * sectionsHom v ↑(a T)⁻¹ - 1) = 0 := by
  rw [map_sub, map_mul, ha u, ← ha v, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one,
    sub_self]

/-- The difference of the values of the cocycle of a family at two morphisms. -/
theorem logCocycle_sub (ha : IsCompatible a) (u v : T ⟶ T') :
    (logCocycle ha).1 T T' u - (logCocycle ha).1 T T' v =
      log T'.dpow (sectionsHom u (a T) * sectionsHom v ↑(a T)⁻¹ - 1) := by
  have h : sectionsHom v ↑(a T)⁻¹ * sectionsHom v (a T) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  change log T'.dpow (sectionsHom u (a T) * ↑(a T')⁻¹ - 1) -
    log T'.dpow (sectionsHom v (a T) * ↑(a T')⁻¹ - 1) = _
  rw [sub_eq_iff_eq_add, ← log_mul_sub_one T' (ha.proj_mul_sub_one u v) (ha.proj_sub_one v)]
  congr 2
  linear_combination (-(sectionsHom u (a T) * ↑(a T')⁻¹)) * h

/-- On an affine open, the lifting of an invertible function is its restriction. -/
theorem lift_trivialThickening (t : Γ(X.left, ⊤)ˣ) (U : X.left.affineOpens) :
    lift t (trivialThickening p U) = Units.map
      (restrictSections X (le_top : U.1 ≤ ⊤) : Γ(X.left, ⊤) →* Γ(X.left, U.1)) t :=
  Units.ext ((proj_lift t (trivialThickening p U)).trans (valueHom_trivialThickening U _))

/-- The cocycle of an invertible function vanishes at the inclusions of affine opens. -/
theorem logCocycle_restriction (t : Γ(X.left, ⊤)ˣ) {U V : X.left.affineOpens} (h : V.1 ≤ U.1) :
    (logCocycle (isCompatible_lift t)).1 _ _ (restriction p h) = 0 := by
  change log (trivialThickening p V).dpow (sectionsHom (restriction p h)
    (lift t (trivialThickening p U)) * ↑(lift t (trivialThickening p V))⁻¹ - 1) = 0
  have h1 : sectionsHom (restriction p h) (lift t (trivialThickening p U)) =
      lift t (trivialThickening p V) := by
    rw [lift_trivialThickening, lift_trivialThickening]
    exact restrictSections_comp X le_top h _
  rw [h1, Units.mul_inv, sub_self, log_zero]

/-- **The de Rham value of the class of an invertible function `t` is `dt / t`**. -/
theorem isDeRhamValue_logCocycle (t : Γ(X.left, ⊤)ˣ) :
    IsDeRhamValue p (logCocycle (isCompatible_lift t))
      (fun U => restrictSections X (le_top : U.1 ≤ ⊤) (↑t⁻¹ : Γ(X.left, ⊤)) •
        D k Γ(X.left, U.1) (restrictSections X (le_top : U.1 ≤ ⊤) (t : Γ(X.left, ⊤))), 0) where
  form U := by
    let S := Γ(X.left, U.1)
    let s : S := restrictSections X (le_top : U.1 ≤ ⊤) (t : Γ(X.left, ⊤))
    let s' : S := restrictSections X (le_top : U.1 ≤ ⊤) (↑t⁻¹ : Γ(X.left, ⊤))
    have hs : s' * s = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have h : (s' ⊗ₜ[k] (1 : S)) * (1 ⊗ₜ[k] s - s ⊗ₜ[k] (1 : S)) =
        (1 ⊗ₜ[k] s) * (s' ⊗ₜ[k] 1) - 1 := by
      simp only [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, hs, mul_one, one_mul]
      rfl
    refine (cotangentToQuotientSquare_smul_D s s').trans ?_
    rw [h, logCocycle_sub, log_eq_self]
    · rw [lift_trivialThickening]
      rfl
    · exact (isCompatible_lift t).proj_mul_sub_one _ _
    · classical exact fun n hn =>
        DividedPowers.OfSquareZero.dpow_of_two_le (ker_toDiagonal_sq _) hn _
  function U V W hU hV := by
    refine (map_zero _).trans ?_
    exact ((congrArg₂ _ (logCocycle_restriction t hV) (logCocycle_restriction t hU)).trans
      (sub_self _)).symm

end ComplementaryLemmas.Crystalline
