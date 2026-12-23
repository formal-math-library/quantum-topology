import Canon.Casson.Basic.Sanity
import Canon.Casson.Walker
import Canon.Lemmas.Alexander.ConwayNormalized
import Canon.Lemmas.Casson.WalkerOrderTwo
import Canon.Lemmas.Casson.WalkerValues
import Canon.Lemmas.Knot.TorusKnotFraming
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Knot.TubeLoops
import Canon.Manifold3.HomologySphere.Sanity
import Canon.Manifold3.RationalHomologySphere.Sanity
import Canon.NumberTheory.ArithmeticFunction.DedekindSum.Sanity

/-!
# Tests for the characterisation of Walker's invariant

No function is shown here to be Walker's invariant: that one exists is his theorem.

* `Γ` on the trefoil, on `1 + t`, and its independence of a unit.
* The jump of the surgery formula: `n Γ` for the slope `1/n` on a null-homologous knot, twice
  Casson's jump; the lens space values `-s(1, p)` for integral slopes, odd in `p`; knots whose
  rational longitude has order `2`, where the formula agrees with the continued fractions
  `[2, f, 2]` and `[4, f, 4]`; it depends neither on `x` nor on the sign of `y`.
* Lens spaces exist on which every Walker invariant is `∓1/18`, opposite for the two orientations.
* What data give a rational longitude; a knot in a rational homology sphere has one of order `2`,
  and there the surgeries with slope `p/1` change every Walker invariant by
  `-s(1, p) + 1/(8 p)`.
* On the zero-framed trefoil `(1, 0)` is the meridian and `(0, 1)` the longitude; the value on its
  surgery with slope `1/n` is `2 n`.
* Constant functions, zero included, fail the definition.
-/

noncomputable section

namespace Casson.WalkerSanity

open scoped Manifold LaurentPolynomial
open IsWalkerInvariant AddMonoidAlgebra

/-- The Laurent polynomial `t⁻¹ - 1 + t` of the trefoil. -/
def trefoil : AddMonoidAlgebra ℤ ℤ := single (-1) 1 + single 0 (-1) + single 1 1

/-- Value. `Γ` of the trefoil is `Δ''(1) = 2`. -/
theorem gamma_trefoil : gamma trefoil = 2 := by
  simp only [gamma, trefoil, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single]
  rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
    Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
    Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
    Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
    Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
    Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)]
  simp only [Finsupp.sum_single_index, Int.cast_zero, zero_mul]
  norm_num

/-- Value. `Γ` of `1 + t`, whose symmetric form is `t^(-1/2) + t^(1/2)`, is `1/4`. -/
theorem gamma_one_add : gamma (single 0 1 + single 1 1) = 1 / 4 := by
  simp only [gamma, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single]
  rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
    Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
    Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)]
  simp only [Finsupp.sum_single_index, Int.cast_zero, zero_mul]
  norm_num

/-- `Γ` does not see a unit: `-t³ (1 + t)` has the value of `1 + t`. -/
theorem gamma_unit_mul :
    gamma (single 3 (-1) * (single 0 1 + single 1 1)) = 1 / 4 := by
  simp only [gamma, mul_add, single_mul_single, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_single]
  rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
    Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
    Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)]
  simp only [Finsupp.sum_single_index, Int.cast_zero, zero_mul]
  norm_num

/-- The sum for a negative second argument changes its sign. -/
theorem signedDedekindSum_neg (h k : ℤ) : signedDedekindSum h (-k) = -signedDedekindSum h k := by
  simp [signedDedekindSum, Int.sign_neg]

/-- Value. On a knot with rational longitude the parallel, `δ = 1`, the slope `1/n` changes the
invariant by `n Γ`, twice the change of Casson's invariant. -/
theorem surgeryJump_reciprocal (n : ℤ) (Γ : ℚ) :
    surgeryJump (1, 0) (0, 1) (1, n) 1 Γ = (n : ℚ) * Γ := by
  simp [surgeryJump, bracket, signedDedekindSum, dedekindSum]
  ring

/-- Value. Integral surgery with framing `p ≠ 0` changes it by `-s(1, p) + Γ / p`: the first term
is the invariant of the lens space. -/
theorem surgeryJump_integral (p : ℤ) (Γ : ℚ) :
    surgeryJump (1, 0) (0, 1) (p, 1) 1 Γ = -signedDedekindSum 1 p + Γ / p := by
  simp [surgeryJump, bracket, signedDedekindSum, dedekindSum, Int.sign_neg, div_eq_mul_inv]

/-- Value. The surgery on the unknot with framing `3` has `λ_W = -1/18`, with `-3` it has
`1/18`: `|H₁| / 2` times these are Lescop's values `∓1/12`. -/
theorem surgeryJump_lens :
    surgeryJump (1, 0) (0, 1) (3, 1) 1 0 = -1 / 18 ∧
      surgeryJump (1, 0) (0, 1) (-3, 1) 1 0 = 1 / 18 := by
  constructor <;> decide +kernel

/-- Value. In `ℝP³ # ℝP³` the knot joining the two unknots of framing `2` has the rational
longitude `2 (μ + λ)` and `Γ = 1/4`; the surgery with framing `3` changes the invariant by
`1/16`. -/
theorem surgeryJump_order_two : surgeryJump (1, 0) (1, 1) (3, 1) 2 (1 / 4) = 1 / 16 := by
  decide +kernel

/-- Consistency at order two. In `ℝP³ # ℝP³`, given by two unknots with framing `2`, the knot
that links both once has the rational longitude `2 (μ + λ)` and `Γ = 1/4`. Its surgery with
framing `f` is also the surgery on one unknot with the slope of the continued fraction `[2, f, 2]`,
`(4 f - 4) / (2 f - 1)`; the two readings of the formula agree. -/
theorem surgeryJump_chain_two :
    ∀ f ∈ ([-6, -5, -4, -3, -2, -1, 0, 2, 3, 4, 5, 6, 7, 8] : List ℤ),
      surgeryJump (1, 0) (1, 1) (f, 1) 2 (1 / 4) =
        surgeryJump (1, 0) (0, 1) (4 * f - 4, 2 * f - 1) 1 0 := by
  decide +kernel

/-- Consistency at order two with `L(4, 1) # L(4, 1)`: the rational longitude is `2 (μ + 2 λ)`,
`Γ = 5/4` is that of `1 + t + t² + t³`, the value before the surgery is `-2 s(1, 4)`, and the
chain `[4, f, 4]` has the slope `(16 f - 8) / (4 f - 1)`. -/
theorem surgeryJump_chain_four :
    ∀ f ∈ ([-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7] : List ℤ),
      -2 * signedDedekindSum 1 4 + surgeryJump (0, -1) (1, 2) (f, 1) 2 (5 / 4) =
        surgeryJump (1, 0) (0, 1) (16 * f - 8, 4 * f - 1) 1 0 := by
  decide +kernel

/-- The jump does not depend on the class `x` with `⟨x, y⟩ = 1`: any other is `x + k y`. -/
theorem surgeryJump_add_mul (x y b : ℤ × ℤ) (k : ℤ) (δ : ℕ) (Γ : ℚ) :
    surgeryJump (x.1 + k * y.1, x.2 + k * y.2) y b δ Γ = surgeryJump x y b δ Γ := by
  have key : ∀ a : ℤ × ℤ,
      signedDedekindSum (bracket (x.1 + k * y.1, x.2 + k * y.2) a) (bracket y a) =
        signedDedekindSum (bracket x a) (bracket y a) := fun a => by
    rw [show bracket (x.1 + k * y.1, x.2 + k * y.2) a = bracket x a + k * bracket y a by
      simp [bracket]; ring, signedDedekindSum, signedDedekindSum]
    congr 1
    generalize bracket y a = m
    conv_lhs => rw [show k * m = k * m.sign * (m.natAbs : ℤ) by
      rw [mul_assoc, Int.sign_mul_natAbs]]
    exact DedekindSumSanity.dedekindSum_add_mul _ _ _
  simp only [surgeryJump, key]

/-- The jump sees a rational longitude only up to the sign of `y`. -/
theorem surgeryJump_neg (x y b : ℤ × ℤ) (δ : ℕ) (Γ : ℚ) :
    surgeryJump (-x.1, -x.2) (-y.1, -y.2) b δ Γ = surgeryJump x y b δ Γ := by
  have hb : ∀ u a : ℤ × ℤ, bracket (-u.1, -u.2) a = -bracket u a := fun u a => by
    simp [bracket]; ring
  have hs : ∀ h m : ℤ, signedDedekindSum (-h) (-m) = signedDedekindSum h m := fun h m => by
    simp [signedDedekindSum, Int.sign_neg, DedekindSumSanity.dedekindSum_neg_left]
  have h2 : bracket (1, 0) (-y.1, -y.2) = -bracket (1, 0) y := by simp [bracket]
  have h3 : bracket b (-y.1, -y.2) = -bracket b y := by simp [bracket]; ring
  simp only [surgeryJump, hb, hs, h2, h3]
  push_cast
  ring

/-- Value. There are lens spaces, the surgeries with slopes `3` and `-3` on the unknot, on which
every function with the properties of Walker's invariant is `-1/18` and `1/18`: it changes its
sign with the orientation, and `3/2` times it is Lescop's value `∓1/12`. -/
theorem exists_lens_value (h11 : Int.gcd 1 1 = 1) :
    ∃ (M N : BordismB.ClosedOrientedManifold 3)
      (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
      (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier),
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
        (Knot.TorusKnotTube.tube 1 1 h11 (-(1 * 1))) (fun _ => 3) (fun _ => 1) M.orientation ∧
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
        (Knot.TorusKnotTube.tube 1 1 h11 (-(1 * 1))) (fun _ => -3) (fun _ => 1) N.orientation ∧
      ∀ lam, IsWalkerInvariant lam → lam M hM = -1 / 18 ∧ lam N hN = -lam M hM := by
  obtain ⟨M, hMs, hM⟩ := exists_isOrientedDehnSurgery_unknot h11 (p := 3) (by norm_num)
  obtain ⟨N, hNs, hN⟩ := exists_isOrientedDehnSurgery_unknot h11 (p := -3) (by norm_num)
  refine ⟨M, N, hM, hN, hMs, hNs, fun lam h => ⟨?_, eq_neg_of_unknot h h11 3 M N hM hN hMs hNs⟩⟩
  rw [eq_neg_dedekindSum_of_unknot h h11 3 M hM hMs]
  decide +kernel

/-- Value. On every lens space given by a slope `p` on the unknot a function with the properties
of Walker's invariant is `-s(1, p)`, so opposite slopes give opposite values. -/
theorem lens_value (lam : ∀ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → ℚ)
    (h : IsWalkerInvariant lam) (h11 : Int.gcd 1 1 = 1) (p : ℤ)
    (M : BordismB.ClosedOrientedManifold 3) (hM)
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
      (Knot.TorusKnotTube.tube 1 1 h11 (-(1 * 1))) (fun _ => p) (fun _ => 1) M.orientation) :
    lam M hM = -signedDedekindSum 1 p :=
  eq_neg_dedekindSum_of_unknot h h11 p M hM hs

/-- Law. On a knot of the 3-sphere with a zero-framed tube the surgery formula alone fixes the
value on every slope, `p/q` included. -/
theorem sphere_knot_value (lam : ∀ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → ℚ) (h : IsWalkerInvariant lam)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    (hT : T.IsZeroFramed) (φ : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) {Δ : AddMonoidAlgebra ℤ ℤ}
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (Alexander.Module φ hφ) Δ) (b : ℤ × ℤ)
    (N : BordismB.ClosedOrientedManifold 3) (hN)
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => b.1)
      (fun _ => b.2) N.orientation) :
    lam N hN = surgeryJump (1, 0) (0, 1) b 1 (gamma Δ) :=
  eq_surgeryJump_of_isZeroFramed h hT φ hφ hΔ b N hN hs

/-- A longitude of order `2`: `y` is `(0, 1)` and its image is the element of order `2`. The
same classes do not give a longitude of order `1`, nor does a class of infinite order give one. -/
theorem isLongitude_two :
    IsLongitude (fun a => (a.2 : ZMod 2)) (1, 0) (0, 1) 2 ∧
      ¬ IsLongitude (fun a => (a.2 : ZMod 2)) (1, 0) (0, 1) 1 ∧
        ¬ IsLongitude (fun a => a.2) (1, 0) (0, 1) 0 := by
  have h : addOrderOf (((1 : ℤ) : ℤ) : ZMod 2) = 2 := by
    rw [Int.cast_one, ZMod.addOrderOf_one]
  refine ⟨⟨rfl, two_pos, h⟩, fun h' => ?_, fun h' => lt_irrefl 0 h'.2.1⟩
  rw [IsLongitude, h] at h'
  exact absurd h'.2.2 (by norm_num)

/-- Value. In some rational homology sphere a knot has a rational longitude of order `2`, its
parallel `(0, 1)`, and the order `1 + t` of its Alexander module has `Γ = 1/4`. For `p ≠ 0` its
surgery with slope `p/1` is a rational homology sphere again, and every function with the
properties of Walker's invariant changes there by `-s(1, p) + 1/(8 p)`: both `(δ² - 1)/12` and
`Γ` are `1/4`, over `(δ · 1)(δ · p)`. -/
theorem exists_surgery_order_two :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (K : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K)
      (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier),
      IsLongitude (torusClass T) (1, 0) (0, 1) 2 ∧
      (∃ (φ : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ)
        (hφ : Function.Surjective φ) (Δ : AddMonoidAlgebra ℤ ℤ),
        Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (Alexander.Module φ hφ) Δ ∧ gamma Δ = 1 / 4) ∧
      ∀ p : ℤ, p ≠ 0 →
        ∃ (N : BordismB.ClosedOrientedManifold 3)
          (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier),
          Manifold3.IsOrientedDehnSurgery M.orientation T (fun _ => p) (fun _ => 1)
            N.orientation ∧
          ∀ lam, IsWalkerInvariant lam →
            lam N hN - lam M hM = -signedDedekindSum 1 p + 1 / (8 * p) := by
  obtain ⟨M, K, T, hM, hT, hl, hqhs, φ, hφ, Δ, hΔ, hΓ⟩ := exists_isLongitude_two
  refine ⟨M, K, T, hM, hl, ⟨φ, hφ, Δ, hΔ, hΓ⟩, fun p hp => ?_⟩
  obtain ⟨N, hs⟩ := Manifold3.exists_closed_isOrientedDehnSurgery M T hT (p := fun _ => p)
    (q := fun _ => 1) fun _ => isCoprime_one_right
  refine ⟨N, hqhs N p 1 hp hs, hs, fun lam h => ?_⟩
  rw [h.2.2.1 M N hM (hqhs N p 1 hp hs) K T (p, 1) (1, 0) (0, 1) 2 φ hφ Δ hs hl hΔ, hΓ]
  simp [surgeryJump, bracket, signedDedekindSum, dedekindSum, Int.sign_neg]
  field_simp
  ring

/-- The factor against Casson's invariant: the constant `2` extends the constant `1`, and the
constant `1` does not. -/
theorem extendsCasson_const :
    ExtendsCasson (fun _ _ => 2) (fun _ _ _ _ _ _ _ => 1) ∧
      ¬ ExtendsCasson (fun _ _ => 1) (fun _ _ _ _ _ _ _ => 1) := by
  refine ⟨fun _ _ _ => by norm_num, fun h => ?_⟩
  have h1 := h { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
                 orientation := Manifold.sphereOrientation 3 }
    Manifold3.RationalHomologySphereSanity.isRationalHomologySphere_sphere.1
    Manifold3.isIntegralHomologySphere_sphere
  norm_num at h1

/-- Non-example. A constant function other than zero is not Walker's invariant: the value on the
3-sphere is `0`. -/
theorem not_isWalkerInvariant_const {c : ℚ} (hc : c ≠ 0) :
    ¬ IsWalkerInvariant fun _ _ => c := fun h =>
  hc (h.2.1 (Manifold.sphereOrientation 3)
    Manifold3.RationalHomologySphereSanity.isRationalHomologySphere_sphere.1)

/-- On the zero-framed tube of the trefoil the class `(1, 0)` is the meridian, of infinite order,
and `(0, 1)` is the parallel, the longitude of order `1`. -/
theorem torusClass_trefoil (h23 : Int.gcd 2 3 = 1) :
    IsLongitude (torusClass (Knot.TorusKnotTube.tube 2 3 h23 (-(2 * 3)))) (1, 0) (0, 1) 1 ∧
      ∀ n : ℤ, torusClass (Knot.TorusKnotTube.tube 2 3 h23 (-(2 * 3))) (n, 0) = 0 → n = 0 := by
  set T := Knot.TorusKnotTube.tube 2 3 h23 (-(2 * 3)) with hT
  have h0 : T.IsZeroFramed := Knot.TorusKnotTube.isZeroFramed_tube 2 3 h23
  have hpar : Abelianization.of (T.parallelClass 0) = 1 :=
    (T.isZeroFramed_iff_abelianization_of_eq_one (T.torusLoop 0 0 1)
      fun s => by simp [Knot.Tube.torusLoop]).1 h0
  refine ⟨⟨by simp [bracket], one_pos, ?_⟩, fun n hn => ?_⟩
  · have ht : torusClass T (0, 1) = 0 := by simp [torusClass, hpar]
    rw [ht, addOrderOf_zero]
  · have h1 : Abelianization.of (T.meridianClass 0 ^ n) = 1 := by
      have e : T.meridianClass 0 ^ n = T.meridianClass 0 ^ n * T.parallelClass 0 ^ (0 : ℤ) := by
        simp
      rw [e]
      exact Additive.ofMul.injective (hn.trans ofMul_one.symm)
    let h := Homeomorph.setCongr (Knot.Tube.coe_complement_knot (Knot.torusKnot 2 3 h23))
    let f := FundamentalGroup.map
      (h : C((Knot.torusKnot 2 3 h23).complement,
        ↥(Set.range (Knot.torusKnot 2 3 h23 0))ᶜ)) (T.basePoint 0)
    have he : f (T.meridianClass 0) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.meridianLoop 0)) := by
      have hp : (T.torusLoop 0 1 0).map h.continuous = T.meridianLoop 0 := by
        ext s
        simp [Knot.Tube.torusLoop, Knot.Tube.meridianLoop]
        rfl
      rw [← hp]
      rfl
    have h2 := congrArg (Abelianization.map f) h1
    rw [Abelianization.map_of, map_zpow, he, map_one] at h2
    exact Knot.TorusKnotTube.meridianHomology_zpow_injective 2 3 h23 _
      (show T.meridianHomology 0 ^ n = T.meridianHomology 0 ^ (0 : ℤ) by
        rw [zpow_zero]; exact (map_zpow Abelianization.of _ n).symm.trans h2)

/-- Value. On the surgery with slope `1/n` on the trefoil every function with the properties of
Walker's invariant is `2 n`: it follows from the sphere and surgery clauses alone. -/
theorem trefoil_surgery_eq (lam : ∀ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → ℚ)
    (h : IsWalkerInvariant lam) (h23 : Int.gcd 2 3 = 1) (n : ℤ)
    (N : BordismB.ClosedOrientedManifold 3) (hN)
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
      (Knot.TorusKnotTube.tube 2 3 h23 (-(2 * 3))) (fun _ => 1) (fun _ => n) N.orientation) :
    lam N hN = 2 * n := by
  obtain ⟨hΔ, -⟩ := (Alexander.isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff
    h23 _).2 rfl
  obtain ⟨φ, hφ, -, hord⟩ := hΔ.forall_basepoint
    ((Knot.TorusKnotTube.tube 2 3 h23 (-(2 * 3))).basePoint 0)
  have hS : Manifold3.IsRationalHomologySphere (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold3.RationalHomologySphereSanity.isRationalHomologySphere_sphere.1
  have e := h.2.2.1
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
    N hS hN _ (Knot.TorusKnotTube.tube 2 3 h23 (-(2 * 3))) (1, n) (1, 0) (0, 1) 1 φ hφ _ hs
    (torusClass_trefoil h23).1 hord
  rw [h.2.1 (Manifold.sphereOrientation 3) hS, sub_zero] at e
  have hg : gamma (LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) = 2 := by
    rw [show (LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) = trefoil by
      show (single (1 : ℤ) (1 : ℤ) - single 0 1 + single (-1) 1 : AddMonoidAlgebra ℤ ℤ) =
        single (-1) 1 + single 0 (-1) + single 1 1
      rw [AddMonoidAlgebra.single_neg]
      abel]
    exact gamma_trefoil
  rw [e, surgeryJump_reciprocal, hg]
  ring

/-- Value. The group of the trefoil has a surjection onto the integers whose Alexander module has
the order `t - 1 + 1/t`, so the surgery formula makes every Walker invariant `2 n` on the surgery
with slope `1/n`. -/
theorem isWalkerInvariant_trefoil_order (h23 : Int.gcd 2 3 = 1) :
    ∃ (φ : FundamentalGroup (Knot.torusKnot 2 3 h23).complement
          ((Knot.TorusKnotTube.tube 2 3 h23 (-(2 * 3))).basePoint 0) →* Multiplicative ℤ)
      (hφ : Function.Surjective φ),
      Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ)
          (LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1)) ∧
        ∀ lam, IsWalkerInvariant lam → ∀ (n : ℤ) (N : BordismB.ClosedOrientedManifold 3) (hN),
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
            (Knot.TorusKnotTube.tube 2 3 h23 (-(2 * 3))) (fun _ => 1) (fun _ => n) N.orientation →
          lam N hN = 2 * n := by
  obtain ⟨hΔ, -⟩ := (Alexander.isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff
    h23 _).2 rfl
  obtain ⟨φ, hφ, -, hord⟩ := hΔ.forall_basepoint
    ((Knot.TorusKnotTube.tube 2 3 h23 (-(2 * 3))).basePoint 0)
  exact ⟨φ, hφ, hord, fun lam h n N hN hs => trefoil_surgery_eq lam h h23 n N hN hs⟩

/-- Non-example. The zero function is not Walker's invariant: it has the clauses on the sphere
and under diffeomorphisms, and fails the surgery formula on the trefoil. -/
theorem not_isWalkerInvariant_zero : ¬ IsWalkerInvariant fun _ _ => 0 := fun h => by
  obtain ⟨N, i1, i2, i3, i4, oN, hs, hN⟩ :=
    Manifold3.exists_isOrientedDehnSurgery_torusKnot_and_isIntegralHomologySphere 2 3 rfl 1
  have : CompactSpace N := hN.2.2.1
  have e := trefoil_surgery_eq _ h rfl 1 ⟨N, oN⟩
    (Manifold3.RationalHomologySphereSanity.isIntegralHomologySphere_iff.1 hN).1 hs
  norm_num at e

end Casson.WalkerSanity

end
