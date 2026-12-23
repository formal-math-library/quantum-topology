import Canon.Lemmas.LinkPoly.SymmetrizedAlexanderKnot

/-!
# The Conway polynomial by its two properties, and the Alexander polynomial

The library defines the Conway polynomial of an oriented diagram by a state sum.  The source
defines it by two properties, the value on the unknot and the relation between three diagrams that
differ at one crossing, and obtains the Alexander polynomial from it by a change of variable.
This file proves that the library's polynomials are these.

* `conway_properties`, `conway_eq`: the Conway polynomial has the two properties, and it is the only
  invariant of oriented diagrams that has them.
* `exists_symmetrizedAlexander_eq`: for a knot, the change of variable gives the Alexander
  polynomial of the complement of the knot, the generator of the order ideal of the first homology
  of the infinite cyclic covering, normalised to be symmetric with the value `1` at `1`.
-/

open Diagram LaurentPolynomial LinkPoly
open scoped Manifold

namespace Checks.LinkPoly

/-- **The two properties of the Conway polynomial.**  The Conway polynomial, with integer
coefficients and the variable `z`, does not change under relabellings and oriented Reidemeister
moves, is `1` on the round circle, and satisfies `∇(L₊) - ∇(L₋) = z ∇(L₀)`. -/
theorem conway_properties :
    (∀ D D' : Σ D : PD, D.Orientation,
      (PD.IsoCarrying D.1 D'.1 D.2.out D'.2.out ∨ ∃ τ, PD.IsOrientedReidemeisterMove τ D D') →
        conway D.1 D.2 = conway D'.1 D'.2) ∧
    (∀ D : Σ D : PD, D.Orientation, D.1.numCrossings = 0 → D.1.loops = 1 → conway D.1 D.2 = 1) ∧
    ∀ Dp Dm D0 : Σ D : PD, D.Orientation, PD.IsSkeinTriple Dp Dm D0 →
      conway Dp.1 Dp.2 - conway Dm.1 Dm.2 = Polynomial.X * conway D0.1 D0.2 := by
  refine ⟨fun D D' h => isHomflyPT_conway.invariant D D' Fact.out Fact.out h,
    isHomflyPT_conway.unknot, fun Dp Dm D0 h => ?_⟩
  simpa using isHomflyPT_conway.skein Dp Dm D0 Fact.out h

/-- **The two properties determine the Conway polynomial.**  A function on oriented diagrams with
values in the polynomials in `z` that does not change under relabellings and oriented Reidemeister
moves, is `1` on the round circle and satisfies `P(L₊) - P(L₋) = z P(L₀)` is the Conway polynomial
on every diagram with at least one component. -/
theorem conway_eq (P : (Σ D : PD, D.Orientation) → Polynomial ℤ)
    (hinv : ∀ D D' : Σ D : PD, D.Orientation,
      (PD.IsoCarrying D.1 D'.1 D.2.out D'.2.out ∨ ∃ τ, PD.IsOrientedReidemeisterMove τ D D') →
        P D = P D')
    (hone : ∀ D : Σ D : PD, D.Orientation, D.1.numCrossings = 0 → D.1.loops = 1 → P D = 1)
    (hskein : ∀ Dp Dm D0 : Σ D : PD, D.Orientation, PD.IsSkeinTriple Dp Dm D0 →
      P Dp - P Dm = Polynomial.X * P D0)
    (D : PD) (o : D.Orientation) (hD : 0 < D.numCrossings + D.loops) :
    P ⟨D, o⟩ = conway D o := by
  have hP : IsHomflyPT (1 : (Polynomial ℤ)ˣ) Polynomial.X P :=
    ⟨fun X Y _ _ h => hinv X Y h, hone, fun Dp Dm D0 _ h => by simpa using hskein Dp Dm D0 h⟩
  exact hP.eq_of_isPlanar (IsRegular.of_ne_zero Polynomial.X_ne_zero).left isHomflyPT_conway D o
    D.isPlanar hD

/-- The powers of the unit `T ^ 2` of the ring of Laurent polynomials are the even powers of
`T`. -/
theorem val_unit_T_two_zpow (n : ℤ) :
    (((isUnit_T (R := ℤ) 2).unit ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (2 * n) := by
  have hinv : (((isUnit_T (R := ℤ) 2).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-2) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [IsUnit.unit_spec, ← T_add]
    simp
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add, mul_add, mul_one]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih, hinv, ← T_add]
    congr 1
    ring

/-- **The change of variable gives the Alexander polynomial.**  Let `D` be an oriented diagram of a
knot `K` in the 3-sphere.  The Laurent polynomial `∇(t ^ (1 / 2) - t ^ (-1 / 2))`, where `∇` is the
Conway polynomial of `D`, is a Laurent polynomial `Δ(t)`, and `Δ` is the Alexander polynomial of the
complement of `K`, normalised to be symmetric under `t ↦ t⁻¹` with `Δ(1) = 1`. -/
theorem exists_symmetrizedAlexander_eq
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {D : PD}
    {o : D.Orientation} (hD : D.IsDiagramOfSphere o K) :
    ∃ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ ∧
      symmetrizedAlexander D o = eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T 2).unit Δ := by
  obtain ⟨Δ, hΔ, -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K
  refine ⟨Δ, hΔ, (symmetrizedAlexander_eq_mapDomain_of_isDiagramOfSphere hD hΔ).trans ?_⟩
  clear hΔ
  induction Δ using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [AddMonoidAlgebra.mapDomain_add, hp, hq, map_add]
  | C_mul_T n a =>
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.mapDomain_single, single_eq_C_mul_T,
      single_eq_C_mul_T, map_mul, eval₂_C, eval₂_T, val_unit_T_two_zpow]
    simp

end Checks.LinkPoly
