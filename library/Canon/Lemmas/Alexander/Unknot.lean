/-
The Alexander polynomials of the unknot, a space without Alexander polynomials, and existence.
-/
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.RingTheory.ModuleOrderLaurent
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Knot.OpenBookFibration
import Canon.Knot.Complement

/-!
# The Alexander polynomial of the unknot

The complement of the unknot in the three-sphere is an open solid torus, homeomorphic to the
product of the circle and the open unit disc. Its fundamental group is infinite cyclic, so its
Alexander module is zero and its Alexander polynomials are the units `± T ^ n` of `ℤ[T;T⁻¹]`:
the unknot has Alexander polynomial `1`.

* `Alexander.isAlexanderPolynomial_iff_of_homeomorph`: homeomorphic spaces have the same
  Alexander polynomials.
* `Alexander.isAlexanderPolynomial_circle_prod_ball_iff`: the open solid torus.
* `Alexander.isAlexanderPolynomial_unknot_complement_iff`: the complement of the parametrized
  unknot `Knot.unknot.toSphere` of the three-sphere.
* `Alexander.isAlexanderPolynomial_greatCircleCompl_iff`: the complement of the great circle
  `Sphere3.greatCircle`, the same subset of the three-sphere.
* `Alexander.not_isAlexanderPolynomial_torus`: the torus has no Alexander polynomial, its first
  homology being of rank two.

## Existence

The ring `ℤ[T;T⁻¹]` has greatest common divisors, so every Alexander module has an order. Hence
a path connected space whose fundamental group has a surjection onto the infinite cyclic group
with kernel the commutator subgroup, that is, a space with infinite cyclic first homology, has an
Alexander polynomial; together with `Alexander.IsAlexanderPolynomial.associated_or` this says
that the Alexander polynomial of such a space exists and is unique up to units and `T ↦ T⁻¹`.

* `Alexander.exists_isOrder_module`: the Alexander module of `(G, φ)` has an order.
* `Alexander.exists_isAlexanderPolynomial_iff`: a space has an Alexander polynomial exactly when
  it is path connected and its fundamental group maps onto the infinite cyclic group with kernel
  the commutator subgroup.
-/

open LaurentPolynomial

namespace Alexander

/-- Homeomorphic spaces have the same Alexander polynomials. -/
theorem isAlexanderPolynomial_iff_of_homeomorph {C D : Type*} [TopologicalSpace C]
    [TopologicalSpace D] (h : C ≃ₜ D) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial C Δ ↔ IsAlexanderPolynomial D Δ :=
  ⟨fun hΔ => hΔ.of_homeomorph h, fun hΔ => hΔ.of_homeomorph h.symm⟩

/-- The unit circle is path connected. -/
theorem pathConnectedSpace_circle : PathConnectedSpace Circle :=
  (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective.pathConnectedSpace
    (AddCircle.homeomorphCircle (T := 1) one_ne_zero).continuous

/-- The open unit disc of the complex plane is simply connected. -/
theorem simplyConnectedSpace_ball : SimplyConnectedSpace (Metric.ball (0 : ℂ) 1) :=
  have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_ball_self one_pos⟩
  inferInstance

/-- The Alexander polynomials of the open solid torus, the product of the circle and the open
unit disc, are the units of `ℤ[T;T⁻¹]`. -/
theorem isAlexanderPolynomial_circle_prod_ball_iff (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial (Circle × Metric.ball (0 : ℂ) 1) Δ ↔ IsUnit Δ :=
  have := pathConnectedSpace_circle
  have := simplyConnectedSpace_ball
  isAlexanderPolynomial_iff_isUnit_of_mulEquiv _
    (FundamentalGroup.circleProdEquiv 1 ⟨0, Metric.mem_ball_self one_pos⟩) Δ

/-- The Alexander polynomials of the unknot of the three-sphere, that is, of the complement of
the link `Knot.unknot.toSphere`, are the units `± T ^ n` of `ℤ[T;T⁻¹]`. -/
theorem isAlexanderPolynomial_unknot_complement_iff (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.unknot.toSphere.complement) Δ ↔ IsUnit Δ := by
  have h : ↥(Knot.unknot.toSphere.complement) ≃ₜ Circle × Metric.ball (0 : ℂ) 1 :=
    (Homeomorph.setCongr Knot.OpenBook.compl_carrier_unknot_toSphere).trans
      Knot.OpenBook.homeomorph
  rw [isAlexanderPolynomial_iff_of_homeomorph h, isAlexanderPolynomial_circle_prod_ball_iff]

/-- The Alexander polynomials of the complement of the great circle `x 2 = x 3 = 0` in the
three-sphere are the units `± T ^ n` of `ℤ[T;T⁻¹]`. -/
theorem isAlexanderPolynomial_greatCircleCompl_iff (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Sphere3.greatCircleᶜ) Δ ↔ IsUnit Δ := by
  have h0 : (Sphere3.greatCircleᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      Knot.OpenBook.axisᶜ := by
    congr 1
    ext x
    exact Knot.OpenBook.mem_axis_iff.symm
  rw [isAlexanderPolynomial_iff_of_homeomorph
      ((Homeomorph.setCongr h0).trans Knot.OpenBook.homeomorph),
    isAlexanderPolynomial_circle_prod_ball_iff]

/-- The torus has no Alexander polynomial: its fundamental group is commutative and not cyclic,
so its first homology has rank two. -/
theorem not_isAlexanderPolynomial_torus (Δ : ℤ[T;T⁻¹]) :
    ¬ IsAlexanderPolynomial (Circle × Circle) Δ := by
  rintro ⟨-, ⟨z, w⟩, φ, hφ, hker, -⟩
  let e := FundamentalGroup.torusEquiv z w
  have hcomm : commutator (FundamentalGroup (Circle × Circle) (z, w)) = ⊥ := by
    rw [commutator_eq_bot_iff]
    exact ⟨⟨fun a b => e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp (hker.trans hcomm)
  let a := e.symm (Multiplicative.ofAdd 1, 1)
  let b := e.symm (1, Multiplicative.ofAdd 1)
  have hab : a ^ (φ b).toAdd = b ^ (φ a).toAdd := by
    apply hinj
    rw [map_zpow, map_zpow]
    apply Multiplicative.toAdd.injective
    simp [mul_comm]
  have h2 := congrArg e hab
  simp only [map_zpow, a, b, MulEquiv.apply_symm_apply] at h2
  have h3 := congrArg (fun p => (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)) h2
  simp at h3
  have ha : a = 1 := by
    apply hinj
    rw [map_one]
    apply Multiplicative.toAdd.injective
    simpa using h3.2.symm
  have h4 : (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) = 1 := by
    have h5 := congrArg e ha
    rwa [map_one, MulEquiv.apply_symm_apply] at h5
  have h6 := congrArg (fun p : Multiplicative ℤ × Multiplicative ℤ => Multiplicative.toAdd p.1) h4
  simp at h6

/-! ### Existence -/

/-- The Alexander module of a group with a surjection onto the infinite cyclic group has an
order. -/
theorem exists_isOrder_module {G : Type*} [Group G] (φ : G →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) :
    ∃ Δ : ℤ[T;T⁻¹], _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ :=
  _root_.Module.exists_isOrder_laurent_int _

/-- A space has an Alexander polynomial exactly when it is path connected and its fundamental
group, at some base point, has a surjective homomorphism onto the infinite cyclic group whose
kernel is the commutator subgroup. -/
theorem exists_isAlexanderPolynomial_iff (C : Type*) [TopologicalSpace C] :
    (∃ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial C Δ) ↔
      PathConnectedSpace C ∧ ∃ (x : C) (φ : FundamentalGroup C x →* Multiplicative ℤ),
        Function.Surjective φ ∧ φ.ker = commutator (FundamentalGroup C x) := by
  constructor
  · rintro ⟨Δ, hC, x, φ, hφ, hker, -⟩
    exact ⟨hC, x, φ, hφ, hker⟩
  · rintro ⟨hC, x, φ, hφ, hker⟩
    obtain ⟨Δ, hΔ⟩ := exists_isOrder_module φ hφ
    exact ⟨Δ, hC, x, φ, hφ, hker, hΔ⟩

end Alexander
