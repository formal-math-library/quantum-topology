/-
The unknot satisfies the hypotheses and the conclusion of the Fox–Milnor theorem.
-/
import Canon.Lemmas.TopManifold.SubmanifoldBasic
import Canon.Lemmas.TopManifold.SliceDiscBasic
import Canon.Lemmas.TopManifold.SmoothLink
import Canon.Lemmas.Alexander.Unknot
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.LaurentPolynomial.FoxMilnor

/-!
# The unknot and the Fox–Milnor theorem

The standard unknot of the unit sphere of `ℝ⁴` is the map `(a, b) ↦ (a, b, 0, 0)` from the unit
circle of `ℝ²`, with image the great circle `x₂ = x₃ = 0`.  This file checks, with complete
proofs, that it satisfies every hypothesis of the Fox–Milnor theorem in the form of
`Canon/FoxMilnor/Statements.lean`, and that the conclusion holds for it:

* it is a knot in the `3`-sphere, in the topological category;
* it is topologically slice: its image bounds the flat disc `x₂ = x₃ = 0` in the closed unit
  ball;
* its Alexander polynomials are the units `± T ^ n`, among them `1`;
* every one of them is `± T ^ n * f(T) * f(T⁻¹)` with `f = 1`, and its determinant is `1`.

The great circle is also the image of the parametrized unknot `Knot.unknot.toSphere`, and the
parametrization of every smooth knot of the `3`-sphere is a knot in the topological category.
-/

open LaurentPolynomial Metric
open scoped Manifold

namespace FoxMilnor

/-- The standard unknot is a knot in the `3`-sphere, in the topological category. -/
theorem unknot_isLocallyFlatKnot : TopManifold.IsLocallyFlatKnot TopManifold.greatCircleKnot :=
  TopManifold.isLocallyFlatKnot_greatCircleKnot

/-- The image of the standard unknot is the great circle. -/
theorem range_unknot : Set.range TopManifold.greatCircleKnot = Sphere3.greatCircle :=
  TopManifold.range_greatCircleKnot

/-- The standard unknot is topologically slice in the closed unit ball of `ℝ⁴`. -/
theorem unknot_isTopologicallySlice :
    TopManifold.IsTopologicallySlice
      ({p | ∃ t, (TopManifold.greatCircleKnot t : EuclideanSpace ℝ (Fin 4)) = p} :
        Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  convert TopManifold.isTopologicallySlice_sphere_greatCircle using 1
  ext p
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨_, TopManifold.range_greatCircleKnot ▸ Set.mem_range_self t, ht⟩
  · rintro ⟨q, hq, hqp⟩
    rw [← TopManifold.range_greatCircleKnot] at hq
    obtain ⟨t, rfl⟩ := hq
    exact ⟨t, hqp⟩

/-- The Alexander polynomials of the standard unknot are the units `± T ^ n`. -/
theorem unknot_isAlexanderPolynomial_iff (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial ↥(Set.range TopManifold.greatCircleKnot)ᶜ Δ ↔
      ∃ n : ℤ, Δ = T n ∨ Δ = -T n := by
  rw [range_unknot, Alexander.isAlexanderPolynomial_greatCircleCompl_iff, int_isUnit_iff]

/-- The constant `1` is an Alexander polynomial of the standard unknot. -/
theorem unknot_isAlexanderPolynomial_one :
    Alexander.IsAlexanderPolynomial ↥(Set.range TopManifold.greatCircleKnot)ᶜ 1 :=
  (unknot_isAlexanderPolynomial_iff 1).2 ⟨0, Or.inl (by simp)⟩

/-- The conclusion of the Fox–Milnor theorem holds for the standard unknot: each of its
Alexander polynomials is `± T ^ n * f(T) * f(T⁻¹)` with `f = 1`, and `f(1) = 1`. -/
theorem unknot_factorization (Δ : ℤ[T;T⁻¹])
    (hΔ : Alexander.IsAlexanderPolynomial ↥(Set.range TopManifold.greatCircleKnot)ᶜ Δ) :
    ∃ f : ℤ[T;T⁻¹],
      (eval₂ (RingHom.id ℤ) 1 f = 1 ∨ eval₂ (RingHom.id ℤ) 1 f = -1) ∧
        ∃ n : ℤ, Δ = T n * (f * invert f) ∨ Δ = -(T n * (f * invert f)) := by
  obtain ⟨n, h⟩ := (unknot_isAlexanderPolynomial_iff Δ).1 hΔ
  refine ⟨1, Or.inl (map_one _), n, ?_⟩
  simpa using h

/-- The determinant of the standard unknot is `1`, the square of an odd integer. -/
theorem unknot_determinant (Δ : ℤ[T;T⁻¹])
    (hΔ : Alexander.IsAlexanderPolynomial ↥(Set.range TopManifold.greatCircleKnot)ᶜ Δ) :
    |eval₂ (RingHom.id ℤ) (-1) Δ| = 1 := by
  rw [range_unknot] at hΔ
  exact abs_eval₂_neg_one_of_isUnit
    ((Alexander.isAlexanderPolynomial_greatCircleCompl_iff Δ).1 hΔ)

/-- The great circle is the image of the parametrized unknot of the `3`-sphere. -/
theorem carrier_unknot_toSphere : Knot.unknot.toSphere.carrier = Sphere3.greatCircle := by
  rw [Knot.OpenBook.carrier_unknot_toSphere]
  ext x
  exact Knot.OpenBook.mem_axis_iff

/-- The parametrization of a smooth knot of the `3`-sphere, read on the unit circle of `ℝ²`, is a
knot in the topological category with the same image: the knots of the obstruction to
concordance are knots in the sense of the Fox–Milnor theorem. -/
theorem isLocallyFlatKnot_toCircle
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    TopManifold.IsLocallyFlatKnot (K.toCircle 0 ∘ Circle.homeomorphEuclideanSphere.symm) ∧
      Set.range (K.toCircle 0 ∘ Circle.homeomorphEuclideanSphere.symm) = K.carrier :=
  ⟨K.isLocallyFlatKnot_toCircle, K.range_toCircle_comp_homeomorphEuclideanSphere_symm⟩

end FoxMilnor
