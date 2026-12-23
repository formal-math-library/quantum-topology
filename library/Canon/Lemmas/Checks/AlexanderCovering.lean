/-
The Alexander polynomials of a tame knot are the orders of the first homology of the infinite
cyclic covering of its complement.
-/
import Canon.Lemmas.Alexander.CyclicCover
import Canon.Lemmas.Alexander.TameKnotModule

/-!
# The Alexander polynomial as the order of the homology of the infinite cyclic covering

The Alexander polynomials of a space are defined by its fundamental group: they are the orders of
the abelianised commutator subgroup. For a tame knot in the 3-sphere they are the orders of the
first integral homology of the infinite cyclic covering of the knot complement, on which the
variable `T` acts as a generating deck transformation
(`Checks.AlexanderCovering.isAlexanderPolynomial_iff_isOrder_homology`); it does not matter which
of the two generators is taken.
-/

open LaurentPolynomial Metric

namespace Checks.AlexanderCovering

/-- An additive isomorphism of modules over the integral Laurent polynomials that commutes with
multiplication by `T` commutes with multiplication by every Laurent polynomial. -/
theorem map_smul_of_map_T_smul {M N : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M]
    [AddCommGroup N] [Module ℤ[T;T⁻¹] N] (e : M ≃+ N)
    (he : ∀ m, e ((T 1 : ℤ[T;T⁻¹]) • m) = (T 1 : ℤ[T;T⁻¹]) • e m) (a : ℤ[T;T⁻¹]) (m : M) :
    e (a • m) = a • e m := by
  have hT : ∀ (n : ℤ) (m : M), e ((T n : ℤ[T;T⁻¹]) • m) = (T n : ℤ[T;T⁻¹]) • e m := by
    intro n
    induction n using Int.induction_on with
    | zero => intro m; simp [T_zero]
    | succ n ih =>
      intro m
      rw [T_add, mul_smul, ih, he, mul_smul]
    | pred n ih =>
      intro m
      have h : (T (-(n : ℤ)) : ℤ[T;T⁻¹]) = T 1 * T (-(n : ℤ) - 1) := by
        rw [← T_add]
        congr 1
        ring
      have h1 := ih m
      rw [h, mul_smul, mul_smul, he] at h1
      exact ((isUnit_T 1).smul_left_cancel).1 h1
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, add_smul]
  | C_mul_T n c =>
    have hC : ∀ (c : ℤ), (C c : ℤ[T;T⁻¹]) = (c : ℤ[T;T⁻¹]) := fun c => by simp
    rw [mul_smul, mul_smul, hC, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul, hT]

/-- **The Alexander polynomial is the order of the homology of the infinite cyclic covering.** Let
`p : E → S³ ∖ C` be an infinite cyclic covering of the complement of a tame knot, with `E` path
connected, and let the module `N` over the integral Laurent polynomials be the first integral
homology of `E`, on which `T` acts as the deck transformation `y ↦ 1 +ᵥ y`. Then the Alexander
polynomials of the knot are the orders of `N`. -/
theorem isAlexanderPolynomial_iff_isOrder_homology
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hC : Knot.IsTameKnot C)
    {E : Type} [TopologicalSpace E] [PathConnectedSpace E] [AddAction ℤ E] {p : E → ↥Cᶜ}
    (hp : IsAddQuotientCoveringMap p ℤ) {N : Type*} [AddCommGroup N] [Module ℤ[T;T⁻¹] N]
    (Φ : N ≃+ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)))
    (hΦ : ∀ m, Φ ((T 1 : ℤ[T;T⁻¹]) • m) =
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom (Φ m))
    (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial ↥Cᶜ Δ ↔ Module.IsOrderB ℤ[T;T⁻¹] N Δ := by
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  obtain ⟨Ψ, hΨ⟩ := Alexander.exists_addEquiv_homology_vadd hp e
  have hψ := Alexander.surjective_inv (Hurewicz.monodromyInt_surjective hp e)
  obtain ⟨-, n, P, -, hP, hA⟩ :=
    Alexander.Module.exists_square_presentation_of_isTameKnot hC (p e) _ hψ
  have hN : Module.IsOrderB ℤ[T;T⁻¹] N P.det :=
    hP.map_ringEquiv (RingEquiv.refl _) (Ψ.trans Φ.symm)
      (map_smul_of_map_T_smul _ fun m => Φ.injective (by simp [hΨ, hΦ]))
  rw [hA.iff_associated_of_isTameKnot hC]
  exact ⟨fun h => hN.of_associated h.symm, fun h => h.associated hN⟩

end Checks.AlexanderCovering
