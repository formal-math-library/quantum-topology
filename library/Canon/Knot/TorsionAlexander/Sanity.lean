/-
Tests for the Alexander polynomial of a knot defined through Reidemeister torsion.
-/
import Canon.Knot.TorsionAlexander
import Canon.Lemmas.Alexander.ExteriorRatFunc
import Canon.Lemmas.Alexander.ExteriorMeridian
import Canon.Lemmas.Alexander.KnotComplement
import Canon.Lemmas.Alexander.TorusKnot
import Canon.Lemmas.GroupTheory.AbelianizationEquiv
import Canon.Lemmas.HomologySphere.ThreeSphere
import Canon.Lemmas.Knot.MilnorFibreCharts
import Canon.Lemmas.LaurentPolynomial.ToLaurentUnit
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold3.PoincareSphere
import Canon.Lemmas.Manifold3.ProjectiveSpace
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Tests for the Alexander polynomial defined through Reidemeister torsion

## Knots of integral homology 3-spheres (`Knot.Link.IsTorsionAlexanderPolynomial`)

* For a knot `K` of the 3-sphere the Alexander polynomials defined through torsion are the
  polynomials that are Alexander polynomials of the complement of `K` in the sense of
  `Alexander.IsAlexanderPolynomial`, orders of the Alexander module
  (`isTorsionAlexanderPolynomial_iff`).
* Values: the unknot has the Alexander polynomials `± t ^ n`, the trefoil and its mirror
  image `± t ^ n (t ^ 2 - t + 1)` and the torus knot `T(2, 5)`
  `± t ^ n (t ^ 4 - t ^ 3 + t ^ 2 - t + 1)`.
* Every knot of the 3-sphere has an Alexander polynomial; two of them differ by a unit
  `± t ^ n` of `ℤ[t, t⁻¹]`, and every polynomial that differs from one by such a unit is one.
  The value at `1` is `± 1` and the polynomial is symmetric up to a unit.
* Milnor's theorem in the normalisation of Davis and Kirk: every torsion of the exterior of a
  knot of the 3-sphere, for every tube, base point, homomorphism onto `ℤ`, triangulation, lifts
  and order of the basis, is not zero, and its inverse is `t ^ m (t - 1) / Δ` for an Alexander
  polynomial `Δ` (`exists_isTorsionAlexanderPolynomial_of_isSimplicialTorsion`).  The tube, the
  base point and the identification of the first homology with `ℤ` do not matter
  (`isTorsionAlexanderPolynomial_iff_forall`).
* The ambient manifold: a knot with an Alexander polynomial lies in a smooth closed connected
  3-manifold whose fundamental group is perfect.  The knots of Euclidean 3-space, which is not
  compact, and of real projective 3-space, whose first homology has order two, have no Alexander
  polynomial.  The Poincaré homology sphere, which is not simply connected, is an admissible
  ambient manifold: for its knots the definition is the condition on the torsion alone.
* In every integral homology sphere: an Alexander polynomial is not zero, with `Δ` also `-Δ` and
  `t Δ` are Alexander polynomials, the identifications of the abelianised group with `ℤ` are the
  homomorphisms onto `ℤ` whose kernel is the commutator subgroup, and a knot with an Alexander
  polynomial has an exterior with infinite cyclic first singular homology.

## Knots of the 3-sphere as subsets (`Knot.IsAlexanderPolynomialOfSphereKnot`)

* The Alexander polynomials of the image of a parametrized knot are those of the knot, whatever
  the parametrization (`isAlexanderPolynomialOfSphereKnot_carrier_iff`).
* Values: the great circle `x₂ = x₃ = 0` has the Alexander polynomials `± t ^ n`, and the curve
  `(√2 z₁)² = (√2 z₂)³` of the unit sphere of `ℂ²`, a trefoil, has `± t ^ n (t ^ 2 - t + 1)`.
* The empty set, a point and the whole sphere have no Alexander polynomial; a subset has one
  exactly when it is the image of a parametrized knot, and then two of them differ by a unit of
  `ℤ[t, t⁻¹]`.
-/

namespace TorsionAlexanderSanity

open scoped Manifold ContDiff
open Alexander

/-! ### The Alexander polynomial of a knot of an integral homology 3-sphere -/

/-- Property (the source's notion for the 3-sphere). For a knot `K` of the 3-sphere, a
polynomial is an Alexander polynomial of `K` defined through Reidemeister torsion exactly when
it is an Alexander polynomial of the complement of `K` in the sense of
`Alexander.IsAlexanderPolynomial`: an order of the Alexander module, the first homology of the
infinite cyclic covering. -/
theorem isTorsionAlexanderPolynomial_iff
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (Δ : Polynomial ℤ) :
    K.IsTorsionAlexanderPolynomial Δ ↔
      IsAlexanderPolynomial ↥K.complement (Polynomial.toLaurent Δ) := by
  constructor
  · rintro ⟨-, -, N, x₀, e, ρ, σ, hρ, hσ, -, h⟩
    obtain ⟨Δ₀, hΔ₀⟩ := exists_isAlexanderPolynomial_knot_complement K
    obtain ⟨-, u, hu⟩ := isSimplicialTorsion_exterior_ratFunc K N
      (e.toMonoidHom.comp Abelianization.of) (Abelianization.surjective_mulEquiv_comp_of e) ρ hρ
      hΔ₀ hσ
    rw [hu, inv_div, ← laurentToRatFunc_toLaurent, div_eq_mul_inv, div_eq_mul_inv] at h
    rw [laurentToRatFunc_injective (inv_injective (mul_left_cancel₀ ratFunc_X_sub_one_ne_zero h))]
    exact hΔ₀.of_associated ⟨u, mul_comm _ _⟩
  · intro hΔ
    obtain ⟨N⟩ := Knot.Tube.nonempty_sphere K
    have := K.pathConnectedSpace_complement_knot
    obtain ⟨x₀⟩ := N.pathConnectedSpace_exterior.nonempty
    obtain ⟨a, ha, hker, -⟩ := Knot.Tube.exists_monoidHom_exterior_meridian K N x₀
    obtain ⟨e, rfl⟩ := Abelianization.exists_mulEquiv_comp_of_eq a ha hker
    obtain ⟨ρ, hρ⟩ := exists_rankOne_ratFunc (e.toMonoidHom.comp Abelianization.of)
    have hσ := isSimplicialTorsion_exterior_of_unit K N _ ha ρ hρ hΔ 1
    refine ⟨inferInstance, HomologySphere.isIntegralHomologySphere_unitSphere, N, x₀, e, ρ, _, hρ,
      hσ, (isSimplicialTorsion_exterior_ratFunc K N _ ha ρ hρ hΔ hσ).1, ?_⟩
    rw [Units.val_one, one_mul, laurentToRatFunc_toLaurent, inv_div]

open Polynomial in
/-- Value. The Alexander polynomials of the unknot are the polynomials `t ^ n` and `-t ^ n`. -/
theorem isTorsionAlexanderPolynomial_unknot_iff (Δ : ℤ[X]) :
    Knot.unknot.toSphere.IsTorsionAlexanderPolynomial Δ ↔ ∃ n : ℕ, Δ = X ^ n ∨ Δ = -X ^ n := by
  rw [isTorsionAlexanderPolynomial_iff, isAlexanderPolynomial_unknot_complement_iff,
    LaurentPolynomial.isUnit_toLaurent_int_iff]

/-- Example. The constant `1` is an Alexander polynomial of the unknot: the torsion of its
exterior, a solid torus, is `t - 1`. -/
theorem isTorsionAlexanderPolynomial_unknot_one :
    Knot.unknot.toSphere.IsTorsionAlexanderPolynomial 1 :=
  (isTorsionAlexanderPolynomial_unknot_iff 1).2 ⟨0, Or.inl (pow_zero _).symm⟩

open Polynomial in
/-- Example. So is `-t`: the polynomial is determined only up to a sign and a power of `t`. -/
theorem isTorsionAlexanderPolynomial_unknot_neg_X :
    Knot.unknot.toSphere.IsTorsionAlexanderPolynomial (-X) :=
  (isTorsionAlexanderPolynomial_unknot_iff (-X)).2 ⟨1, Or.inr (by rw [pow_one])⟩

open Polynomial in
/-- Non-example. The polynomial `t - 1`, the torsion itself, is not an Alexander polynomial of
the unknot. -/
theorem not_isTorsionAlexanderPolynomial_unknot_X_sub_one :
    ¬ Knot.unknot.toSphere.IsTorsionAlexanderPolynomial (X - 1) := by
  rw [isTorsionAlexanderPolynomial_unknot_iff]
  rintro ⟨n, h | h⟩
  · have h1 := congrArg (Polynomial.eval 1) h
    simp at h1
  · have h1 := congrArg (Polynomial.eval 1) h
    simp at h1

open Polynomial in
/-- Value. The Alexander polynomials of the trefoil, the torus knot `T(2, 3)`, are the
polynomials `t ^ n (t ^ 2 - t + 1)` and their negatives. -/
theorem isTorsionAlexanderPolynomial_trefoil_iff (h : Int.gcd 2 3 = 1) (Δ : ℤ[X]) :
    (Knot.torusKnot 2 3 h).IsTorsionAlexanderPolynomial Δ ↔
      ∃ n : ℕ, Δ = X ^ n * (X ^ 2 - X + 1) ∨ Δ = -(X ^ n * (X ^ 2 - X + 1)) := by
  rw [isTorsionAlexanderPolynomial_iff, isAlexanderPolynomial_torusKnot_two_three_complement_iff,
    ← LaurentPolynomial.associated_toLaurent_iff (by simp)]
  have h1 : toLaurent (X ^ 2 - X + 1 : ℤ[X]) =
      LaurentPolynomial.T 2 - LaurentPolynomial.T 1 + 1 := by
    rw [map_add, map_sub, map_one, toLaurent_X_pow, toLaurent_X]
    rfl
  rw [h1]

open Polynomial in
/-- Example. The polynomial `t ^ 2 - t + 1` is an Alexander polynomial of the trefoil: the
torsion of its exterior is `(t - 1) / (t ^ 2 - t + 1)`. -/
theorem isTorsionAlexanderPolynomial_trefoil (h : Int.gcd 2 3 = 1) :
    (Knot.torusKnot 2 3 h).IsTorsionAlexanderPolynomial (X ^ 2 - X + 1) :=
  (isTorsionAlexanderPolynomial_trefoil_iff h _).2 ⟨0, Or.inl (by rw [pow_zero, one_mul])⟩

/-- Non-example. The constant `1`, an Alexander polynomial of the unknot, is not an Alexander
polynomial of the trefoil. -/
theorem not_isTorsionAlexanderPolynomial_trefoil_one (h : Int.gcd 2 3 = 1) :
    ¬ (Knot.torusKnot 2 3 h).IsTorsionAlexanderPolynomial 1 := by
  rw [isTorsionAlexanderPolynomial_iff, map_one]
  exact not_isAlexanderPolynomial_torusKnot_two_three_complement_of_isUnit h isUnit_one

open Polynomial in
/-- Value. The Alexander polynomials of the torus knot `T(2, 5)` are the polynomials
`t ^ n (t ^ 4 - t ^ 3 + t ^ 2 - t + 1)` and their negatives. -/
theorem isTorsionAlexanderPolynomial_torusKnot_two_five_iff (h : Int.gcd 2 5 = 1) (Δ : ℤ[X]) :
    (Knot.torusKnot 2 5 h).IsTorsionAlexanderPolynomial Δ ↔
      ∃ n : ℕ, Δ = X ^ n * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) ∨
        Δ = -(X ^ n * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1)) := by
  rw [isTorsionAlexanderPolynomial_iff, isAlexanderPolynomial_torusKnot_two_five_complement_iff,
    ← LaurentPolynomial.associated_toLaurent_iff (by simp)]
  have h1 : toLaurent (X ^ 4 - X ^ 3 + X ^ 2 - X + 1 : ℤ[X]) =
      LaurentPolynomial.T 4 - LaurentPolynomial.T 3 + LaurentPolynomial.T 2 -
        LaurentPolynomial.T 1 + 1 := by
    simp only [map_add, map_sub, map_one, toLaurent_X_pow, toLaurent_X]
    rfl
  rw [h1]

open Polynomial in
/-- Value. The torus knot `T(-3, 2)`, a mirror image of the trefoil, has the Alexander
polynomials of the trefoil: the Alexander polynomial does not tell a knot from its mirror
image. -/
theorem isTorsionAlexanderPolynomial_torusKnot_neg_three_two_iff (h : Int.gcd (-3) 2 = 1)
    (Δ : ℤ[X]) :
    (Knot.torusKnot (-3) 2 h).IsTorsionAlexanderPolynomial Δ ↔
      ∃ n : ℕ, Δ = X ^ n * (X ^ 2 - X + 1) ∨ Δ = -(X ^ n * (X ^ 2 - X + 1)) := by
  rw [isTorsionAlexanderPolynomial_iff,
    isAlexanderPolynomial_torusKnot_neg_three_two_complement_iff,
    ← LaurentPolynomial.associated_toLaurent_iff (by simp)]
  have h1 : toLaurent (X ^ 2 - X + 1 : ℤ[X]) =
      LaurentPolynomial.T 2 - LaurentPolynomial.T 1 + 1 := by
    rw [map_add, map_sub, map_one, toLaurent_X_pow, toLaurent_X]
    rfl
  rw [h1]

/-- Property. Every knot of the 3-sphere has an Alexander polynomial: the torsion of its
exterior is `(t - 1) / Δ` for a polynomial `Δ` with integer coefficients. -/
theorem exists_isTorsionAlexanderPolynomial
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ Δ : Polynomial ℤ, K.IsTorsionAlexanderPolynomial Δ := by
  obtain ⟨Δ₀, hΔ₀⟩ := exists_isAlexanderPolynomial_knot_complement K
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow Δ₀
  refine ⟨p, (isTorsionAlexanderPolynomial_iff K p).2 ?_⟩
  rw [hp]
  exact hΔ₀.of_associated ⟨(LaurentPolynomial.isUnit_T n).unit, rfl⟩

/-- Property. The Alexander polynomial of a knot of the 3-sphere is well defined up to
multiplication by `± t ^ n`: given one Alexander polynomial `Δ`, a polynomial is an Alexander
polynomial exactly when it differs from `Δ` by a unit of `ℤ[t, t⁻¹]`. -/
theorem isTorsionAlexanderPolynomial_iff_associated
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {Δ Δ' : Polynomial ℤ} (h : K.IsTorsionAlexanderPolynomial Δ) :
    K.IsTorsionAlexanderPolynomial Δ' ↔
      Associated (Polynomial.toLaurent Δ) (Polynomial.toLaurent Δ') := by
  rw [isTorsionAlexanderPolynomial_iff] at h ⊢
  exact ⟨fun h' => (h.associated_or h').elim id fun h1 => h1.trans h'.associated_invert_of_knot,
    fun h' => h.of_associated h'⟩

/-- Value (Milnor). Let `N` be a tube of a knot `K` of the 3-sphere, `a` a homomorphism from the
fundamental group of its exterior onto `ℤ` and `ρ` the representation of rank one over `ℚ(t)`
with `ρ g = t ^ a(g)`.  Every torsion `σ` of the exterior for `ρ`, computed on any finite
triangulation with any lifts and any order of the basis, is not zero: the twisted chain complex
is acyclic.  Its inverse is `t ^ m (t - 1) / Δ` for an integer `m` and an Alexander polynomial
`Δ` of `K`. -/
theorem exists_isTorsionAlexanderPolynomial_of_isSimplicialTorsion
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (N : Knot.Tube K) {x₀ : ↥N.exterior}
    (a : FundamentalGroup ↥N.exterior x₀ →* Multiplicative ℤ) (ha : Function.Surjective a)
    (ρ : FundamentalGroup ↥N.exterior x₀ →* Matrix.GeneralLinearGroup (Fin 1) (RatFunc ℚ))
    (hρ : ∀ g, (ρ g : Matrix (Fin 1) (Fin 1) (RatFunc ℚ)) 0 0 =
      RatFunc.X ^ Multiplicative.toAdd (a g))
    {σ : RatFunc ℚ} (hσ : TriangulationB.IsSimplicialTorsion x₀ ρ σ) :
    σ ≠ 0 ∧ ∃ (Δ : Polynomial ℤ) (m : ℤ), K.IsTorsionAlexanderPolynomial Δ ∧
      σ⁻¹ = RatFunc.X ^ m * ((RatFunc.X - 1) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Δ.map (Int.castRingHom ℚ))) := by
  obtain ⟨Δ₀, hΔ₀⟩ := exists_isAlexanderPolynomial_knot_complement K
  obtain ⟨h0, u, hu⟩ := isSimplicialTorsion_exterior_ratFunc K N a ha ρ hρ hΔ₀ hσ
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow ((u : LaurentPolynomial ℤ) * Δ₀)
  refine ⟨h0, p, n, (isTorsionAlexanderPolynomial_iff K p).2 ?_, ?_⟩
  · rw [hp]
    refine hΔ₀.of_associated ⟨u * (LaurentPolynomial.isUnit_T n).unit, ?_⟩
    rw [Units.val_mul, IsUnit.unit_spec]
    ring
  · have h1 : laurentToRatFunc ((u : LaurentPolynomial ℤ) * Δ₀) * RatFunc.X ^ (n : ℤ) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := by
      rw [← laurentToRatFunc_toLaurent, hp, map_mul _ ((u : LaurentPolynomial ℤ) * Δ₀),
        laurentToRatFunc_T]
    rw [hu, inv_div, ← h1, mul_comm (laurentToRatFunc _) (RatFunc.X ^ (n : ℤ)), ← mul_div_assoc,
      mul_div_mul_left _ _ (zpow_ne_zero _ RatFunc.X_ne_zero)]

/-- Property. The tube, the base point and the identification of the first homology with `ℤ`
do not matter: a polynomial `Δ` is an Alexander polynomial of a knot of the 3-sphere exactly when
`(t - 1) / Δ` is the inverse of a torsion of the exterior of every tube, for every base point
and every homomorphism `a` of the fundamental group onto `ℤ`, with `ρ g = t ^ a(g)`. -/
theorem isTorsionAlexanderPolynomial_iff_forall
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (Δ : Polynomial ℤ) :
    K.IsTorsionAlexanderPolynomial Δ ↔
      ∀ (N : Knot.Tube K) (x₀ : ↥N.exterior)
        (a : FundamentalGroup ↥N.exterior x₀ →* Multiplicative ℤ), Function.Surjective a →
        ∀ ρ : FundamentalGroup ↥N.exterior x₀ →* Matrix.GeneralLinearGroup (Fin 1) (RatFunc ℚ),
          (∀ g, (ρ g : Matrix (Fin 1) (Fin 1) (RatFunc ℚ)) 0 0 =
            RatFunc.X ^ Multiplicative.toAdd (a g)) →
          ∃ σ, TriangulationB.IsSimplicialTorsion x₀ ρ σ ∧
            (RatFunc.X - 1) / algebraMap (Polynomial ℚ) (RatFunc ℚ)
              (Δ.map (Int.castRingHom ℚ)) = σ⁻¹ := by
  constructor
  · intro h N x₀ a ha ρ hρ
    rw [isTorsionAlexanderPolynomial_iff] at h
    refine ⟨_, isSimplicialTorsion_exterior_of_unit K N a ha ρ hρ h 1, ?_⟩
    rw [Units.val_one, one_mul, laurentToRatFunc_toLaurent, inv_div]
  · intro h
    obtain ⟨N⟩ := Knot.Tube.nonempty_sphere K
    have := K.pathConnectedSpace_complement_knot
    obtain ⟨x₀⟩ := N.pathConnectedSpace_exterior.nonempty
    obtain ⟨a, ha, hker, -⟩ := Knot.Tube.exists_monoidHom_exterior_meridian K N x₀
    obtain ⟨e, rfl⟩ := Abelianization.exists_mulEquiv_comp_of_eq a ha hker
    obtain ⟨ρ, hρ⟩ := exists_rankOne_ratFunc (e.toMonoidHom.comp Abelianization.of)
    obtain ⟨σ, hσ, hσΔ⟩ := h N x₀ _ ha ρ hρ
    obtain ⟨Δ₀, hΔ₀⟩ := exists_isAlexanderPolynomial_knot_complement K
    exact ⟨inferInstance, HomologySphere.isIntegralHomologySphere_unitSphere, N, x₀, e, ρ, σ, hρ,
      hσ, (isSimplicialTorsion_exterior_ratFunc K N _ ha ρ hρ hΔ₀ hσ).1, hσΔ⟩

/-- Property. The value at `1` of an Alexander polynomial of a knot of the 3-sphere is `1` or
`-1`. -/
theorem IsTorsionAlexanderPolynomial.eval_one
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Δ : Polynomial ℤ}
    (h : K.IsTorsionAlexanderPolynomial Δ) : Δ.eval 1 = 1 ∨ Δ.eval 1 = -1 := by
  rw [isTorsionAlexanderPolynomial_iff] at h
  have h1 := h.eval₂_one_of_knot
  rw [show (1 : ℤ) = ((1 : ℤˣ) : ℤ) from rfl, LaurentPolynomial.eval₂_toLaurent,
    Polynomial.eval₂_id] at h1
  exact h1

/-- Property. An Alexander polynomial of a knot of the 3-sphere is symmetric up to a unit: the
polynomials `Δ(t⁻¹)` and `Δ(t)` differ by a factor `± t ^ n`. -/
theorem IsTorsionAlexanderPolynomial.associated_invert
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {Δ : Polynomial ℤ} (h : K.IsTorsionAlexanderPolynomial Δ) :
    Associated (LaurentPolynomial.invert (Polynomial.toLaurent Δ)) (Polynomial.toLaurent Δ) := by
  rw [isTorsionAlexanderPolynomial_iff] at h
  exact h.associated_invert_of_knot

section AnyManifold

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Knot.Link (𝓡 3) Y 1}

/-- Property (the ambient manifold). A knot with an Alexander polynomial lies in a smooth
integral homology 3-sphere: the ambient manifold is smooth, Hausdorff, compact and connected, and
the abelianisation of its fundamental group, its first homology group, is trivial at every base
point. -/
theorem IsTorsionAlexanderPolynomial.ambient {Δ : Polynomial ℤ}
    (h : K.IsTorsionAlexanderPolynomial Δ) :
    IsManifold (𝓡 3) ∞ Y ∧ T2Space Y ∧ CompactSpace Y ∧ ConnectedSpace Y ∧
      ∀ y : Y, Subsingleton (Abelianization (FundamentalGroup Y y)) := by
  obtain ⟨hY, hS, -⟩ := h
  have := hS.2.2.2.2.1
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) Y
  exact ⟨hY, hS.2.1, hS.2.2.1, hS.2.2.2.2.1, fun y =>
    (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv y).mp hS.2.2.2.2.2⟩

/-- Non-example (outside the source's setting). No knot of Euclidean 3-space has an Alexander
polynomial in this sense, because the space is not compact.  So the unknot of `ℝ³` has none,
while its image in the 3-sphere has the Alexander polynomials `± t ^ n`. -/
theorem not_isTorsionAlexanderPolynomial_euclideanSpace
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (Δ : Polynomial ℤ) :
    ¬ K.IsTorsionAlexanderPolynomial Δ := fun h =>
  not_compactSpace_iff.2 inferInstance (IsTorsionAlexanderPolynomial.ambient h).2.2.1

/-- Non-example (outside the source's setting). No knot of real projective 3-space, the orbit
space of the unit quaternions under `{1, -1}`, has an Alexander polynomial in this sense: the
space is a smooth closed connected 3-manifold, but its first homology group has order two. -/
theorem not_isTorsionAlexanderPolynomial_projectiveSpace
    (K : Knot.Link (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup) 1)
    (Δ : Polynomial ℤ) : ¬ K.IsTorsionAlexanderPolynomial Δ := fun h =>
  Manifold3.SphereQuotient.not_subsingleton_abelianization_signSubgroup
    (Manifold3.SphereQuotient.mk Quaternion.signSubgroup 1)
    ((IsTorsionAlexanderPolynomial.ambient h).2.2.2.2 _)

/-- Non-example. In every integral homology sphere, the zero polynomial is not an Alexander
polynomial: the torsion is a non-zero rational function, and `(t - 1) / 0` is not. -/
theorem not_isTorsionAlexanderPolynomial_zero : ¬ K.IsTorsionAlexanderPolynomial 0 := by
  rintro ⟨-, -, N, x₀, e, ρ, σ, -, -, hσ, h⟩
  rw [Polynomial.map_zero, map_zero, div_zero] at h
  exact inv_ne_zero hσ h.symm

open Polynomial in
/-- Property. In every integral homology sphere, with `Δ` also `-Δ` and `t Δ` are Alexander
polynomials of a knot: the polynomial is determined at most up to a sign and a power of `t`.  The
sign comes from the order of the basis and the power of `t` from the lifts of the simplices. -/
theorem IsTorsionAlexanderPolynomial.neg_and_X_mul {Δ : ℤ[X]}
    (h : K.IsTorsionAlexanderPolynomial Δ) :
    K.IsTorsionAlexanderPolynomial (-Δ) ∧ K.IsTorsionAlexanderPolynomial (X * Δ) := by
  obtain ⟨hY, hS, N, x₀, e, ρ, σ, hρ, hσ, hσ0, h⟩ := h
  have : Nonempty ↥N.exterior := ⟨x₀⟩
  constructor
  · exact ⟨hY, hS, N, x₀, e, ρ, -σ, hρ, hσ.neg, neg_ne_zero.2 hσ0,
      by rw [Polynomial.map_neg, map_neg, div_neg, h, inv_neg]⟩
  · obtain ⟨g, hg⟩ := Abelianization.surjective_mulEquiv_comp_of e (Multiplicative.ofAdd 1)
    have hdet : (ρ g : Matrix (Fin 1) (Fin 1) (RatFunc ℚ)).det = RatFunc.X := by
      rw [Matrix.det_fin_one, hρ]
      change RatFunc.X ^ Multiplicative.toAdd ((e.toMonoidHom.comp Abelianization.of) g) = _
      rw [hg, toAdd_ofAdd, zpow_one]
    have h1 := hσ.det_mul g
    rw [hdet] at h1
    refine ⟨hY, hS, N, x₀, e, ρ, _, hρ, h1, mul_ne_zero RatFunc.X_ne_zero hσ0, ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_X, map_mul, RatFunc.algebraMap_X, mul_inv, ← h,
      div_mul_eq_div_div_swap, div_eq_inv_mul _ RatFunc.X]

/-- Property. In a smooth integral homology sphere, the identifications of the abelianised
fundamental group of an exterior with `ℤ`, composed with the abelianisation, are the
homomorphisms of the fundamental group onto `ℤ` whose kernel is the commutator subgroup; so `Δ`
is an Alexander polynomial exactly when `(t - 1) / Δ` is the inverse of a non-zero torsion for
such a homomorphism. -/
theorem isTorsionAlexanderPolynomial_iff_exists_monoidHom [IsManifold (𝓡 3) ∞ Y]
    (hY : Manifold3.IsIntegralHomologySphere (𝓡 3) Y) (Δ : Polynomial ℤ) :
    K.IsTorsionAlexanderPolynomial Δ ↔
      ∃ (N : Knot.Tube K) (x₀ : ↥N.exterior)
        (a : FundamentalGroup ↥N.exterior x₀ →* Multiplicative ℤ),
        Function.Surjective a ∧ a.ker = commutator (FundamentalGroup ↥N.exterior x₀) ∧
          ∃ (ρ : FundamentalGroup ↥N.exterior x₀ →*
              Matrix.GeneralLinearGroup (Fin 1) (RatFunc ℚ)) (σ : RatFunc ℚ),
            (∀ g, (ρ g : Matrix (Fin 1) (Fin 1) (RatFunc ℚ)) 0 0 =
              RatFunc.X ^ Multiplicative.toAdd (a g)) ∧
            TriangulationB.IsSimplicialTorsion x₀ ρ σ ∧ σ ≠ 0 ∧
            (RatFunc.X - 1) / algebraMap (Polynomial ℚ) (RatFunc ℚ)
              (Δ.map (Int.castRingHom ℚ)) = σ⁻¹ := by
  constructor
  · rintro ⟨-, -, N, x₀, e, h⟩
    exact ⟨N, x₀, _, Abelianization.surjective_mulEquiv_comp_of e,
      Abelianization.ker_mulEquiv_comp_of e, h⟩
  · rintro ⟨N, x₀, a, ha, hker, h⟩
    obtain ⟨e, rfl⟩ := Abelianization.exists_mulEquiv_comp_of_eq a ha hker
    exact ⟨inferInstance, hY, N, x₀, e, h⟩

end AnyManifold

/-- Property (the ambient manifold). The Poincaré homology sphere, the orbit space of the unit
quaternions under the binary icosahedral group, is an admissible ambient manifold although it is
not simply connected: a polynomial `Δ` for which `(t - 1) / Δ` is the inverse of a non-zero
torsion of an exterior of a knot `K` in it, twisted by a homomorphism of the fundamental group
onto `ℤ` whose kernel is the commutator subgroup, is an Alexander polynomial of `K`. -/
theorem isTorsionAlexanderPolynomial_poincareSphere
    {K : Knot.Link (𝓡 3) Manifold3.PoincareSphere 1} {N : Knot.Tube K} {x₀ : ↥N.exterior}
    {a : FundamentalGroup ↥N.exterior x₀ →* Multiplicative ℤ} (ha : Function.Surjective a)
    (hker : a.ker = commutator (FundamentalGroup ↥N.exterior x₀))
    {ρ : FundamentalGroup ↥N.exterior x₀ →* Matrix.GeneralLinearGroup (Fin 1) (RatFunc ℚ)}
    (hρ : ∀ g, (ρ g : Matrix (Fin 1) (Fin 1) (RatFunc ℚ)) 0 0 =
      RatFunc.X ^ Multiplicative.toAdd (a g))
    {σ : RatFunc ℚ} (hσ : TriangulationB.IsSimplicialTorsion x₀ ρ σ) (h0 : σ ≠ 0)
    {Δ : Polynomial ℤ}
    (hΔ : (RatFunc.X - 1) / algebraMap (Polynomial ℚ) (RatFunc ℚ)
      (Δ.map (Int.castRingHom ℚ)) = σ⁻¹) :
    K.IsTorsionAlexanderPolynomial Δ ∧ ¬ SimplyConnectedSpace Manifold3.PoincareSphere := by
  have hY : Manifold3.IsIntegralHomologySphere (𝓡 3) Manifold3.PoincareSphere :=
    ⟨by simp, inferInstance, inferInstance, Manifold3.PoincareSphere.boundarylessManifold,
      inferInstance, (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv
        (Manifold3.PoincareSphere.mk 1)).mpr inferInstance⟩
  exact ⟨(isTorsionAlexanderPolynomial_iff_exists_monoidHom hY Δ).2
    ⟨N, x₀, a, ha, hker, ρ, σ, hρ, hσ, h0, hΔ⟩, Manifold3.PoincareSphere.not_simplyConnectedSpace⟩

/-- Property. A knot with an Alexander polynomial has a tube whose exterior is path connected
with infinite cyclic first singular homology, as Alexander duality gives for the exterior of a
knot of an integral homology sphere. -/
theorem IsTorsionAlexanderPolynomial.exists_homology_one_addEquiv_int {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {K : Knot.Link (𝓡 3) Y 1}
    {Δ : Polynomial ℤ} (h : K.IsTorsionAlexanderPolynomial Δ) :
    ∃ N : Knot.Tube K, PathConnectedSpace ↥N.exterior ∧
      Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥N.exterior)) ≃+ ℤ) := by
  obtain ⟨-, -, N, x₀, e, ρ, σ, -, ⟨-, γ, -, -, -⟩, -, -⟩ := h
  have hj : ∀ x, Joined x₀ x := fun x => ⟨(γ x).out⟩
  have hpc : PathConnectedSpace ↥N.exterior := ⟨⟨x₀⟩, fun x y => (hj x).symm.trans (hj y)⟩
  exact ⟨N, hpc, ⟨((Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ)
    x₀).symm.trans (MulEquiv.toAdditive e)).trans (AddEquiv.additiveMultiplicative ℤ)⟩⟩

/-! ### Knots of the 3-sphere as subsets -/

/-- Property. The Alexander polynomials of the image of a parametrized knot of the 3-sphere are
those of the knot: they do not depend on the parametrization of the subset. -/
theorem isAlexanderPolynomialOfSphereKnot_carrier_iff
    (k : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (Δ : Polynomial ℤ) :
    Knot.IsAlexanderPolynomialOfSphereKnot k.carrier Δ ↔ k.IsTorsionAlexanderPolynomial Δ := by
  refine ⟨?_, fun h => ⟨k, rfl, h⟩⟩
  rintro ⟨k', hk', h⟩
  rw [isTorsionAlexanderPolynomial_iff] at h ⊢
  have hc : k'.complement = k.complement :=
    TopologicalSpace.Opens.ext (by change k'.carrierᶜ = k.carrierᶜ; rw [hk'])
  rw [← hc]
  exact h

open Polynomial in
/-- Value. The Alexander polynomials of the great circle `x₂ = x₃ = 0` of the 3-sphere are the
polynomials `t ^ n` and `-t ^ n`. -/
theorem isAlexanderPolynomialOfSphereKnot_greatCircle_iff (Δ : ℤ[X]) :
    Knot.IsAlexanderPolynomialOfSphereKnot
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} Δ ↔
      ∃ n : ℕ, Δ = X ^ n ∨ Δ = -X ^ n := by
  have hset : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} =
      Knot.unknot.toSphere.carrier := by
    rw [Knot.OpenBook.carrier_unknot_toSphere]
    ext x
    exact Knot.OpenBook.mem_axis_iff.symm
  rw [hset, isAlexanderPolynomialOfSphereKnot_carrier_iff, isTorsionAlexanderPolynomial_unknot_iff]

open Polynomial in
/-- Value. In the complex coordinates `z₁ = x₀ + i x₁` and `z₂ = x₂ + i x₃` of `ℝ⁴ = ℂ²`, the
points of the 3-sphere with `(√2 z₁) ^ 2 = (√2 z₂) ^ 3` form a trefoil, the link of the cusp.
Its Alexander polynomials are the polynomials `t ^ n (t ^ 2 - t + 1)` and their negatives. -/
theorem isAlexanderPolynomialOfSphereKnot_cusp_iff (Δ : ℤ[X]) :
    Knot.IsAlexanderPolynomialOfSphereKnot
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          ((√2 : ℂ) * (((x : EuclideanSpace ℝ (Fin 4)) 0 : ℂ) +
            ((x : EuclideanSpace ℝ (Fin 4)) 1 : ℂ) * Complex.I)) ^ 2 =
          ((√2 : ℂ) * (((x : EuclideanSpace ℝ (Fin 4)) 2 : ℂ) +
            ((x : EuclideanSpace ℝ (Fin 4)) 3 : ℂ) * Complex.I)) ^ 3} Δ ↔
      ∃ n : ℕ, Δ = X ^ n * (X ^ 2 - X + 1) ∨ Δ = -(X ^ n * (X ^ 2 - X + 1)) := by
  have h23 : Int.gcd 2 3 = 1 := by decide
  have hset : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      ((√2 : ℂ) * (((x : EuclideanSpace ℝ (Fin 4)) 0 : ℂ) +
        ((x : EuclideanSpace ℝ (Fin 4)) 1 : ℂ) * Complex.I)) ^ 2 =
      ((√2 : ℂ) * (((x : EuclideanSpace ℝ (Fin 4)) 2 : ℂ) +
        ((x : EuclideanSpace ℝ (Fin 4)) 3 : ℂ) * Complex.I)) ^ 3} =
      (Knot.torusKnot 2 3 h23).carrier := by
    have h1 := Knot.Milnor.carrier_torusKnot (p := 2) (q := 3) (by norm_num) h23
    rw [show (Knot.torusKnot 2 3 h23).carrier = Knot.Milnor.zeroSet 2 3 from h1]
    ext x
    exact sub_eq_zero.symm
  rw [hset, isAlexanderPolynomialOfSphereKnot_carrier_iff,
    isTorsionAlexanderPolynomial_trefoil_iff]

/-- Non-example. The empty set is not a knot and has no Alexander polynomial. -/
theorem not_isAlexanderPolynomialOfSphereKnot_empty (Δ : Polynomial ℤ) :
    ¬ Knot.IsAlexanderPolynomialOfSphereKnot
      (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) Δ := by
  rintro ⟨k, hk, -⟩
  have h : k 0 0 ∈ k.carrier := Set.mem_iUnion.2 ⟨0, Set.mem_range_self 0⟩
  rw [hk] at h
  exact h

/-- Non-example. A point is not a knot and has no Alexander polynomial. -/
theorem not_isAlexanderPolynomialOfSphereKnot_singleton
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Δ : Polynomial ℤ) :
    ¬ Knot.IsAlexanderPolynomialOfSphereKnot {p} Δ := by
  rintro ⟨k, hk, -⟩
  have h0 : k 0 0 ∈ k.carrier := Set.mem_iUnion.2 ⟨0, Set.mem_range_self 0⟩
  have h1 : k 0 1 ∈ k.carrier := Set.mem_iUnion.2 ⟨0, Set.mem_range_self 1⟩
  rw [hk, Set.mem_singleton_iff] at h0 h1
  obtain ⟨-, m, hm⟩ := k.injective (h0.trans h1.symm)
  -- `-1` is not a multiple of `2π`
  rcases lt_trichotomy m 0 with hneg | rfl | hpos
  · have h2 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    nlinarith [Real.pi_gt_three]
  · norm_num at hm
  · have h2 : (0 : ℝ) < m := by exact_mod_cast hpos
    nlinarith [Real.pi_pos]

/-- Non-example. The whole 3-sphere is not a knot and has no Alexander polynomial. -/
theorem not_isAlexanderPolynomialOfSphereKnot_univ (Δ : Polynomial ℤ) :
    ¬ Knot.IsAlexanderPolynomialOfSphereKnot
      (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) Δ := by
  rintro ⟨k, hk, -⟩
  obtain ⟨x⟩ := k.pathConnectedSpace_complement_knot.nonempty
  have h : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ k.carrierᶜ := x.2
  rw [hk] at h
  exact h (Set.mem_univ _)

/-- Property. A subset of the 3-sphere has an Alexander polynomial exactly when it is a knot, the
image of a parametrized knot. -/
theorem exists_isAlexanderPolynomialOfSphereKnot_iff
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    (∃ Δ, Knot.IsAlexanderPolynomialOfSphereKnot K Δ) ↔
      ∃ k : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, k.carrier = K := by
  constructor
  · rintro ⟨Δ, k, hk, -⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨Δ, hΔ⟩ := exists_isTorsionAlexanderPolynomial k
    exact ⟨Δ, k, rfl, hΔ⟩

/-- Property. The Alexander polynomial of a knot of the 3-sphere, as a subset, is determined up
to a sign and a power of `t`: two Alexander polynomials of the same subset differ by a unit of
`ℤ[t, t⁻¹]`. -/
theorem IsAlexanderPolynomialOfSphereKnot.associated
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {Δ Δ' : Polynomial ℤ}
    (h : Knot.IsAlexanderPolynomialOfSphereKnot K Δ)
    (h' : Knot.IsAlexanderPolynomialOfSphereKnot K Δ') :
    Associated (Polynomial.toLaurent Δ) (Polynomial.toLaurent Δ') := by
  obtain ⟨k, rfl, hk⟩ := h
  exact (isTorsionAlexanderPolynomial_iff_associated hk).1
    ((isAlexanderPolynomialOfSphereKnot_carrier_iff k Δ').1 h')

end TorsionAlexanderSanity
