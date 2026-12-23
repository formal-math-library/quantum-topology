/-
The A-polynomials of the two trefoil knots in the 3-sphere, with peripheral pairs.
-/
import Canon.Knot.PeripheralPair
import Canon.Lemmas.APolynomial.Basic

/-!
# The A-polynomials of the two trefoil knots

The right-handed trefoil is the torus knot `T(2, 3)` and the left-handed trefoil the torus knot
`T(2, -3)` of the 3-sphere.  Each of them has a peripheral pair, a meridian with the preferred
longitude, for which the group of the knot has an A-polynomial:
`(l - 1) * (l * m ^ 6 + 1)` for the right-handed trefoil and `(l - 1) * (l + m ^ 6)` for the
left-handed one.

For `T(2, 3)` the eigenvalue pairs are those of `TrefoilKnot.eigenvalueSet_eq`.  For `T(2, -3)`
they are obtained by a reflection: the complex conjugation of the second coordinate of `ℂ² = ℝ⁴`
maps `T(2, -3)` onto `T(2, 3)` and carries the tube of `T(2, -3)` twisted `6` times relative to
the Clifford torus to the tube of `T(2, 3)` twisted `-6` times, keeping the base point and the
meridian and reversing the parallel.  So the eigenvalue pairs `(l, m)` of the left-handed trefoil
are the pairs for which `(l⁻¹, m)` is an eigenvalue pair of the right-handed one, and the curve
`l * m ^ 6 = -1` becomes `l + m ^ 6 = 0`.

## Main results

* `APolynomial.eigenvalueSet_homeomorph`, `APolynomial.mem_eigenvalueSet_inv_left_iff`: the
  eigenvalue set under a homeomorphism and under the inversion of the first marked element.
* `Knot.TorusKnotTube.complementMirror`: the homeomorphism of the complement of `T(p, -q)` onto
  the complement of `T(p, q)`, with its effect on the loops of the boundary tori of the tubes.
* `APolynomial.eigenvalueSet_leftTrefoil`: the eigenvalue pairs of the left-handed trefoil.
* `APolynomial.exists_isPeripheralPair_isAPolynomial_rightTrefoil`,
  `APolynomial.exists_isPeripheralPair_isAPolynomial_leftTrefoil`: the A-polynomials of the two
  trefoils, for a peripheral pair.
-/

open scoped Manifold
open Metric Real unitInterval

noncomputable section

section

/-!
## Eigenvalue sets under homeomorphisms and inversion
-/

namespace APolynomial

open Matrix SL2Triangular

/-- A homeomorphism carries the eigenvalue set of the classes of two loops to the eigenvalue set
of the classes of their images. -/
theorem eigenvalueSet_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) {x : X} {y : Y} (a b : Path x x) (a' b' : Path y y)
    (ha : ∀ s, f (a s) = a' s) (hb : ∀ s, f (b s) = b' s) :
    eigenvalueSet (FundamentalGroup X x)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b)) =
      eigenvalueSet (FundamentalGroup Y y)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a'))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b')) := by
  have hxy : f x = y := by
    have h0 := ha 0
    rwa [a.source, a'.source] at h0
  subst hxy
  obtain rfl : a.map f.continuous = a' := Path.ext (funext ha)
  obtain rfl : b.map f.continuous = b' := Path.ext (funext hb)
  exact (eigenvalueSet_map_mulEquiv (MulEquiv.ofBijective (FundamentalGroup.map (f : C(X, Y)) x)
    (FundamentalGroup.map_homeomorph_bijective f x)) _ _).symm

/-- Replacing the first marked element by its inverse inverts the first coordinate of the points
of the eigenvalue set. -/
theorem mem_eigenvalueSet_inv_left_iff {G : Type*} [Group G] (ℓ μ : G) (x : Fin 2 → ℂ) :
    x ∈ eigenvalueSet G ℓ⁻¹ μ ↔ ![(x 0)⁻¹, x 1] ∈ eigenvalueSet G ℓ μ := by
  constructor
  · rintro ⟨ρ, h1, h2, h3, h4⟩
    rw [map_inv] at h1 h3
    have h5 : (ρ ℓ) 1 0 = 0 := by
      have := inv_apply_one_zero_eq_zero h1
      rwa [inv_inv] at this
    refine ⟨ρ, h5, h2, ?_, ?_⟩
    · rw [inv_apply_zero_zero_eq_inv h5] at h3
      simp [← h3]
    · simpa using h4
  · rintro ⟨ρ, h1, h2, h3, h4⟩
    refine ⟨ρ, ?_, h2, ?_, ?_⟩
    · rw [map_inv]
      exact inv_apply_one_zero_eq_zero h1
    · rw [map_inv, inv_apply_zero_zero_eq_inv h1, h3]
      simp
    · simpa using h4

end APolynomial

end

section

/-!
## The reflection that exchanges `T(p, -q)` and `T(p, q)`
-/

namespace Knot

/-- The reflection of `ℝ⁴ = ℂ²` in the hyperplane `x₃ = 0`, as a linear isometry: the complex
conjugation of the second complex coordinate. -/
def conjSnd : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 4 => if i = 3 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

/-- The conjugation of the second complex coordinate changes the sign of the second angle of a
polar point. -/
theorem conjSnd_torusPoint (r₁ r₂ θ ψ : ℝ) :
    conjSnd (torusPoint r₁ r₂ θ ψ) = torusPoint r₁ r₂ θ (-ψ) := by
  ext i
  fin_cases i <;> simp [conjSnd, torusPoint]

/-- The conjugation of the second complex coordinate, as a homeomorphism of the 3-sphere. -/
def sphereConjSnd :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  conjSnd.toHomeomorph.subtype (fun y => by simp)

/-- The point of `ℝ⁴` underlying the image of a point of the sphere. -/
theorem coe_sphereConjSnd (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (sphereConjSnd y : EuclideanSpace ℝ (Fin 4)) = conjSnd y.1 := rfl

namespace TorusKnotTube

/-- The conjugation of the second complex coordinate carries the tube of `T(p, -q)` twisted `k`
times to the tube of `T(p, q)` twisted `-k` times, with the parameter of the knot reversed. -/
theorem conjSnd_tubeFun (p q k : ℤ) (t : ℝ) (w : ℂ) :
    conjSnd (tubeFun p (-q) k (t, w)) = tubeFun p q (-k) (-t, w) := by
  have hb : bend p q (-k) (-t, w) = bend p (-q) k (t, w) := by
    unfold bend eps SphereTube.rho SphereTube.twist
    push_cast
    ring_nf
  unfold tubeFun
  rw [conjSnd_torusPoint, hb]
  congr 1 <;> push_cast <;> ring

/-- The conjugation of the second complex coordinate carries the torus knot `T(p, -q)` to the
torus knot `T(p, q)` with the parameter reversed. -/
theorem sphereConjSnd_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) (h' : Int.gcd p (-q) = 1)
    (i : Fin 1) (t : ℝ) :
    sphereConjSnd (torusKnot p (-q) h' i t) = torusKnot p q h i (-t) := by
  apply Subtype.ext
  rw [coe_sphereConjSnd, coe_torusKnot, coe_torusKnot, conjSnd_torusPoint]
  congr 1 <;> push_cast <;> ring

/-- A point of the sphere is off the torus knot `T(p, -q)` exactly when its image under the
conjugation of the second complex coordinate is off the torus knot `T(p, q)`. -/
theorem mem_complement_torusKnot_neg_iff (p q : ℤ) (h : Int.gcd p q = 1)
    (h' : Int.gcd p (-q) = 1) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ (torusKnot p (-q) h').complement ↔ sphereConjSnd x ∈ (torusKnot p q h).complement := by
  rw [Link.mem_complement, Link.mem_complement]
  constructor
  · intro hx i t ht
    refine hx i (-t) (sphereConjSnd.injective ?_)
    rw [sphereConjSnd_torusKnot p q h h', neg_neg, ht]
  · intro hx i t ht
    exact hx i (-t) (by rw [← ht, sphereConjSnd_torusKnot p q h h'])

/-- The complement of the torus knot `T(p, -q)` is homeomorphic to the complement of the torus
knot `T(p, q)`, by the conjugation of the second complex coordinate. -/
def complementMirror (p q : ℤ) (h : Int.gcd p q = 1) (h' : Int.gcd p (-q) = 1) :
    (torusKnot p (-q) h').complement ≃ₜ (torusKnot p q h).complement :=
  sphereConjSnd.subtype (mem_complement_torusKnot_neg_iff p q h h')

/-- The homeomorphism of the complements carries the loops on the boundary torus of the tube of
`T(p, -q)` twisted `k` times to loops on the boundary torus of the tube of `T(p, q)` twisted `-k`
times: the loop that winds `a` times around the meridian and `b` times along the knot goes to
the loop that winds `a` times around the meridian and `-b` times along the knot. -/
theorem complementMirror_torusLoop (p q : ℤ) (h : Int.gcd p q = 1) (h' : Int.gcd p (-q) = 1)
    (k a b : ℤ) (s : I) :
    complementMirror p q h h' ((tube p (-q) h' k).torusLoop 0 a b s) =
      (tube p q h (-k)).torusLoop 0 a (-b) s := by
  apply Subtype.ext
  apply Subtype.ext
  show conjSnd (tubeFun p (-q) k (_, _)) = tubeFun p q (-k) (_, _)
  rw [conjSnd_tubeFun]
  congr 2
  push_cast
  ring

end TorusKnotTube

end Knot

end

section

/-!
## The two trefoil knots
-/

open MvPolynomial PlaneLocus Knot Knot.TorusKnotTube

namespace APolynomial

/-- The left-handed trefoil `T(2, -3)` in the 3-sphere, with the meridian class and the parallel
class of its tube twisted `6` times relative to the Clifford torus: the eigenvalue set of the
group of the knot consists of the points with `m ≠ 0` of the line `l = 1` and of the curve
`l + m ^ 6 = 0`. -/
theorem eigenvalueSet_leftTrefoil (h : Int.gcd 2 (-3) = 1) :
    eigenvalueSet
      (FundamentalGroup (torusKnot 2 (-3) h).complement ((tube 2 (-3) h 6).basePoint 0))
      ((tube 2 (-3) h 6).parallelClass 0) ((tube 2 (-3) h 6).meridianClass 0) =
      {x | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 0 + x 1 ^ 6 = 0)} := by
  have h3 : Int.gcd 2 3 = 1 := by decide
  have key := eigenvalueSet_homeomorph (complementMirror 2 3 h3 h)
    ((tube 2 (-3) h 6).torusLoop 0 0 1) ((tube 2 (-3) h 6).torusLoop 0 1 0)
    ((tube 2 3 h3 (-6)).torusLoop 0 0 1).symm ((tube 2 3 h3 (-6)).torusLoop 0 1 0)
    (fun s => by
      rw [complementMirror_torusLoop, Path.symm_apply]
      apply Subtype.ext
      apply Subtype.ext
      show tubeFun 2 3 (-6) (_, _) = tubeFun 2 3 (-6) (_, _)
      rw [← tubeFun_add_two_pi]
      congr 2
      · rw [unitInterval.coe_symm_eq]
        push_cast
        ring
      · simp)
    (fun s => by
      rw [complementMirror_torusLoop, neg_zero])
  ext v
  have h1 : v ∈ eigenvalueSet
      (FundamentalGroup (torusKnot 2 (-3) h).complement ((tube 2 (-3) h 6).basePoint 0))
      ((tube 2 (-3) h 6).parallelClass 0) ((tube 2 (-3) h 6).meridianClass 0) ↔
      ![(v 0)⁻¹, v 1] ∈ eigenvalueSet
        (FundamentalGroup (torusKnot 2 3 h3).complement ((tube 2 3 h3 (-6)).basePoint 0))
        ((tube 2 3 h3 (-6)).parallelClass 0) ((tube 2 3 h3 (-6)).meridianClass 0) := by
    rw [← mem_eigenvalueSet_inv_left_iff]
    exact Set.ext_iff.1 key v
  rw [h1, TrefoilKnot.eigenvalueSet_eq]
  show (v 1 ≠ 0 ∧ ((v 0)⁻¹ = 1 ∨ (v 0)⁻¹ * v 1 ^ 6 = -1)) ↔
    (v 1 ≠ 0 ∧ (v 0 = 1 ∨ v 0 + v 1 ^ 6 = 0))
  refine and_congr_right fun hm => or_congr inv_eq_one ?_
  constructor
  · intro h2
    have h0 : v 0 ≠ 0 := by
      rintro h0
      rw [h0, inv_zero, zero_mul] at h2
      norm_num at h2
    field_simp at h2
    linear_combination h2
  · intro h2
    have h0 : v 0 ≠ 0 := by
      rintro h0
      rw [h0, zero_add] at h2
      exact hm (pow_eq_zero_iff (by norm_num) |>.1 h2)
    field_simp
    linear_combination h2

/-- The left-handed trefoil `T(2, -3)` in the 3-sphere: the group of the knot, with the parallel
class of the zero-framed tube as longitude and its meridian class as meridian, has A-polynomial
`(X 0 - 1) * (X 0 + X 1 ^ 6)`, that is `(l - 1) * (l + m ^ 6)`. -/
theorem isAPolynomial_leftTrefoil (h : Int.gcd 2 (-3) = 1) :
    IsAPolynomial
      (FundamentalGroup (torusKnot 2 (-3) h).complement ((tube 2 (-3) h 6).basePoint 0))
      ((tube 2 (-3) h 6).parallelClass 0) ((tube 2 (-3) h 6).meridianClass 0)
      ((X 0 - 1) * (X 0 + X 1 ^ 6)) :=
  isAPolynomial_of_eigenvalueSet_eq_trefoil_mirror (eigenvalueSet_leftTrefoil h)

/-- The right-handed trefoil `T(2, 3)` in the 3-sphere has a peripheral pair `(μ, ℓ)`, a meridian
with the preferred longitude in the sense of `Knot.IsPeripheralPair`, for which the group of the
knot has A-polynomial `(X 0 - 1) * (X 0 * X 1 ^ 6 + 1)`: the longitude is the first marked element
and the meridian the second. -/
theorem exists_isPeripheralPair_isAPolynomial_rightTrefoil :
    ∃ (x : (Knot.torusKnot 2 3 (by decide)).complement) (μ ℓ : FundamentalGroup _ x),
      Knot.IsPeripheralPair (Knot.torusKnot 2 3 (by decide)) μ ℓ ∧
        IsAPolynomial (FundamentalGroup _ x) ℓ μ ((X 0 - 1) * (X 0 * X 1 ^ 6 + 1)) :=
  ⟨_, _, _, TrefoilKnot.isPeripheralPair,
    isAPolynomial_of_eigenvalueSet_eq_trefoil TrefoilKnot.eigenvalueSet_eq⟩

/-- The left-handed trefoil `T(2, -3)` in the 3-sphere has a peripheral pair `(μ, ℓ)`, a meridian
with the preferred longitude in the sense of `Knot.IsPeripheralPair`, for which the group of the
knot has A-polynomial `(X 0 - 1) * (X 0 + X 1 ^ 6)`: the longitude is the first marked element and
the meridian the second. -/
theorem exists_isPeripheralPair_isAPolynomial_leftTrefoil :
    ∃ (x : (Knot.torusKnot 2 (-3) (by decide)).complement) (μ ℓ : FundamentalGroup _ x),
      Knot.IsPeripheralPair (Knot.torusKnot 2 (-3) (by decide)) μ ℓ ∧
        IsAPolynomial (FundamentalGroup _ x) ℓ μ ((X 0 - 1) * (X 0 + X 1 ^ 6)) :=
  ⟨_, _, _, ⟨_, (isZeroFramed_tube_iff 2 (-3) (by decide) 6).2 (by norm_num),
    preservesOrientation_tube 2 (-3) (by decide) _, Path.refl _,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩, isAPolynomial_leftTrefoil _⟩

end APolynomial

end
