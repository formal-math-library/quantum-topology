/-
Tests for the characterisation of the HOMFLY polynomial.
-/
import Canon.Diagram.Presents.Sanity
import Canon.Homfly.Invariant
import Canon.Homfly.Witnesses.HopfValue
import Canon.Knot.ConwayPolynomial
import Canon.Knot.JonesPolynomial
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Homfly.InvariantSpecialization
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.Homfly.SmoothingCount
import Canon.Lemmas.Knot.SkeinTriple.Mirror
import Canon.Lemmas.Knot.SkeinTripleSphere
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.LinkPoly.ConwayDescent
import Canon.Lemmas.LinkPoly.HomflyExistence
import Canon.Lemmas.LinkPoly.KauffmanChain
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.SkeinInduction.KinkBall
import Canon.LinkPoly.Homfly
import Canon.LinkPoly.Homfly.Sanity
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Homfly

namespace InvariantSanity

open scoped Manifold

open Knot

variable {R : Type*} [CommRing R]

/-! ### Skein triples in balls and skein triples of diagrams -/

/-- The kink: for every `n` there is a skein triple in a ball of the 3-sphere whose links `L₊` and
`L₋` are equivalent to the trivial link with `n + 1` components and whose link `L₀` is equivalent
to the trivial link with `n + 2` components. -/
theorem exists_isSkeinTriple_unlink (n : ℕ) :
    ∃ (Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 2)),
      Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0 ∧
        Kp.Equivalent (unlink (n + 1)).toSphere ∧ Km.Equivalent (unlink (n + 1)).toSphere ∧
          K0.Equivalent (unlink (n + 2)).toSphere := by
  obtain ⟨Kp, Km, K0, hT, hp, hm, h0⟩ := exists_isSkeinTriple_unlink_ball n
  exact ⟨Kp.toSphere, Km.toSphere, K0.toSphere, hT.toSphere,
    (Link.isotopic_toSphere_iff.2 hp).equivalent, (Link.isotopic_toSphere_iff.2 hm).equivalent,
    (Link.isotopic_toSphere_iff.2 h0).equivalent⟩

/-- Three links which form a skein triple in a ball of the 3-sphere form a skein triple of
oriented links in the sense of diagrams (`Diagram.IsLinkSkeinTriple`): they have diagrams which
differ at one crossing, positive for `L₊`, negative for `L₋` and smoothed for `L₀`. -/
theorem isLinkSkeinTriple_of_isSkeinTriple {n m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0) :
    Diagram.IsLinkSkeinTriple Kp Km K0 :=
  h.isLinkSkeinTriple

/-- An invariant of oriented links that is `1` on the unknot and satisfies the skein relation on
all the triples of links with diagrams that differ at one crossing (`Diagram.IsLinkSkeinTriple`)
has `Homfly.IsHomflyPolynomial` when `z` is not a zero divisor: the skein triples in balls are
among those triples. -/
theorem isHomflyPolynomial_of_forall_isLinkSkeinTriple {a : Rˣ} {z : R} (hz : IsLeftRegular z)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h1 : ∀ (n : ℕ)
      (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)),
      K.Equivalent K' → P n K = P n K')
    (h2 : P 0 unknot.toSphere = 1)
    (h3 : ∀ (n m : ℕ)
      (Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)),
      Diagram.IsLinkSkeinTriple Kp Km K0 →
        (a : R) * P n Kp - ((a⁻¹ : Rˣ) : R) * P n Km = z * P m K0) :
    IsHomflyPolynomial a z P :=
  ⟨h1, h2, fun n m Kp Km K0 hT => h3 n m Kp Km K0 hT.isLinkSkeinTriple, hz⟩

/-- A function with `Homfly.IsHomflyPolynomial` satisfies the skein relation on every triple of
links with diagrams that differ at one crossing, positive for `L₊`, negative for `L₋` and smoothed
for `L₀`. -/
theorem skein_of_isLinkSkeinTriple {a : Rˣ} {z : R}
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : IsHomflyPolynomial a z P) {n m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    (hT : Diagram.IsLinkSkeinTriple Kp Km K0) :
    (a : R) * P n Kp - ((a⁻¹ : Rˣ) : R) * P n Km = z * P m K0 :=
  h.linkSkein hT

/-- When `z` is not a zero divisor, `Homfly.IsHomflyPolynomial` says the same with the skein
triples of diagrams in the place of the skein triples in balls: an invariant that is `1` on the
unknot and satisfies the skein relation on the triples of links with diagrams that differ at one
crossing. -/
theorem isHomflyPolynomial_iff_forall_isLinkSkeinTriple {a : Rˣ} {z : R} (hz : IsLeftRegular z)
    (P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R) :
    IsHomflyPolynomial a z P ↔
      (∀ (n : ℕ)
        (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)),
        K.Equivalent K' → P n K = P n K') ∧
      P 0 unknot.toSphere = 1 ∧
      ∀ (n m : ℕ)
        (Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
        (K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)),
        Diagram.IsLinkSkeinTriple Kp Km K0 →
          (a : R) * P n Kp - ((a⁻¹ : Rˣ) : R) * P n Km = z * P m K0 :=
  ⟨fun h => ⟨h.1, h.2.1, fun _ _ _ _ _ hT => h.linkSkein hT⟩,
    fun h => isHomflyPolynomial_of_forall_isLinkSkeinTriple hz h.1 h.2.1 h.2.2⟩

/-- The three links of a skein triple in a ball of the 3-sphere have components: `L₊` and `L₋`
at least one, which passes through the ball, and `L₀` at least one.  So the skein relation only
involves links with at least one component. -/
theorem isSkeinTriple_pos {n m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0) : 0 < n ∧ 0 < m := by
  refine ⟨?_, h.pos⟩
  obtain ⟨-, -, ⟨i, -⟩, -⟩ := h
  exact i.pos

/-- The links `L₊` and `L₋` of a skein triple in a ball of the 3-sphere are different: they pass
through the centre of the ball at different heights.  So no pair `(K, K)` is the pair
`(L₊, L₋)` of a skein triple. -/
theorem isSkeinTriple_ne {n m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0) : Kp ≠ Km :=
  h.ne

/-- The orientation of the 3-sphere decides which crossing is positive: `(L₊, L₋, L₀)` is a skein
triple for the opposite orientation exactly when `(L₋, L₊, L₀)` is a skein triple for the
standard one. -/
theorem isSkeinTriple_neg_iff {n m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} :
    Knot.IsSkeinTriple (-Manifold.sphereOrientation 3) Kp Km K0 ↔
      Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Km Kp K0 :=
  Knot.isSkeinTriple_neg_iff

/-! ### The specialisation `z = a - a⁻¹` -/

/-- `Homfly.IsHomflyPolynomial` holds for the constant function `1` when `z = a - a⁻¹` is not a zero
divisor: the specialisation of the HOMFLY polynomial at `z = a - a⁻¹` is `1` on every link. -/
theorem isHomflyPolynomial_one (a : Rˣ) (ha : IsLeftRegular ((a : R) - ((a⁻¹ : Rˣ) : R))) :
    IsHomflyPolynomial a ((a : R) - ((a⁻¹ : Rˣ) : R)) (fun _ _ => 1) :=
  ⟨fun _ _ _ _ => rfl, rfl, fun _ _ _ _ _ _ => by ring, ha⟩

/-! ### The trivial links -/

/-- The trivial link with one component is the unknot. -/
theorem unlink_one : unlink 1 = unknot := by
  refine Link.ext fun i t => ?_
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  show unlinkCurve ((0 : Fin 1) : ℕ) t = unknotCurve t
  rw [Fin.val_zero, unlinkCurve_zero]

/-- A function with `Homfly.IsHomflyPolynomial` satisfies
`z P(Oₙ₊₂) = (a - a⁻¹) P(Oₙ₊₁)` on the trivial links `Oₖ` with `k` components: the skein relation
of a curl in one circle. -/
theorem unlink_succ {a : Rˣ} {z : R}
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : IsHomflyPolynomial a z P) (n : ℕ) :
    z * P (n + 1) (unlink (n + 2)).toSphere =
      ((a : R) - ((a⁻¹ : Rˣ) : R)) * P n (unlink (n + 1)).toSphere := by
  obtain ⟨Kp, Km, K0, hT, hp, hm, h0⟩ := exists_isSkeinTriple_unlink_ball n
  have h1 := h.2.2.1 n (n + 1) Kp.toSphere Km.toSphere K0.toSphere hT.toSphere
  rw [h.1 n _ _ (Link.isotopic_toSphere_iff.2 hp).equivalent,
    h.1 n _ _ (Link.isotopic_toSphere_iff.2 hm).equivalent,
    h.1 (n + 1) _ _ (Link.isotopic_toSphere_iff.2 h0).equivalent] at h1
  rw [← h1]
  ring

/-- A function with `Homfly.IsHomflyPolynomial` satisfies `zⁿ P(Oₙ₊₁) = (a - a⁻¹)ⁿ`: the value
`((a - a⁻¹) / z)ⁿ` of the HOMFLY polynomial on the trivial link with `n + 1` components. -/
theorem unlink_value {a : Rˣ} {z : R}
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : IsHomflyPolynomial a z P) (n : ℕ) :
    z ^ n * P n (unlink (n + 1)).toSphere = ((a : R) - ((a⁻¹ : Rˣ) : R)) ^ n := by
  induction n with
  | zero =>
    have h1 := h.2.1
    rw [← unlink_one] at h1
    rw [pow_zero, pow_zero, one_mul]
    exact h1
  | succ n ih =>
    have h1 := unlink_succ h n
    rw [pow_succ, pow_succ, mul_assoc, h1, ← ih]
    ring

/-- The constant function `1` has `Homfly.IsHomflyPolynomial` exactly for `z = a - a⁻¹`, not a
zero divisor. -/
theorem isHomflyPolynomial_one_iff (a : Rˣ) (z : R) :
    IsHomflyPolynomial a z (fun _ _ => 1) ↔
      z = (a : R) - ((a⁻¹ : Rˣ) : R) ∧ IsLeftRegular z := by
  constructor
  · intro h
    have h1 := unlink_value h 1
    exact ⟨by simpa using h1, h.2.2.2⟩
  · rintro ⟨rfl, ha⟩
    exact isHomflyPolynomial_one a ha

/-- Two functions with `Homfly.IsHomflyPolynomial` for the same parameters agree on the trivial
links, by the curl relation alone. -/
theorem unlink_unique {a : Rˣ} {z : R}
    {P P' : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : IsHomflyPolynomial a z P) (h' : IsHomflyPolynomial a z P') (n : ℕ) :
    P n (unlink (n + 1)).toSphere = P' n (unlink (n + 1)).toSphere := by
  have hz : ∀ x : R, z * x = 0 → x = 0 := fun x hx => h.2.2.2 (hx.trans (mul_zero z).symm)
  have hzn : ∀ (k : ℕ) (x : R), z ^ k * x = 0 → x = 0 := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      refine ih x (hz _ ?_)
      rw [← hx]
      ring
  have h1 := unlink_value h n
  have h2 := unlink_value h' n
  have h3 : z ^ n * (P n (unlink (n + 1)).toSphere - P' n (unlink (n + 1)).toSphere) = 0 := by
    rw [mul_sub, h1, h2, sub_self]
  exact sub_eq_zero.1 (hzn n _ h3)

/-! ### Functions that are not HOMFLY polynomials -/

/-- No function has `Homfly.IsHomflyPolynomial` for `z = 0` unless `a = a⁻¹`: the curl gives
`(a - a⁻¹) P(unknot) = z P(O₂)`. -/
theorem not_isHomflyPolynomial_zero {a : Rˣ} (ha : (a : R) ≠ ((a⁻¹ : Rˣ) : R))
    (P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R) :
    ¬ IsHomflyPolynomial a 0 P := by
  intro h
  have h1 := unlink_value h 1
  rw [pow_one, pow_one, zero_mul] at h1
  exact ha (sub_eq_zero.1 h1.symm)

/-- The zero function does not have `Homfly.IsHomflyPolynomial` over a nontrivial ring, although
it is invariant and satisfies the skein relation: the value on the unknot is prescribed. -/
theorem not_isHomflyPolynomial_zero_fun [Nontrivial R] (a : Rˣ) (z : R) :
    ¬ IsHomflyPolynomial a z (fun _ _ => 0) := fun h => zero_ne_one h.2.1

/-- Over the rational numbers, with `a = 2` and `z = 1`, a function with
`Homfly.IsHomflyPolynomial` takes the value `3 / 2` on the trivial link with two components. -/
theorem unlink_two_rat (a : ℚˣ) (ha : (a : ℚ) = 2)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → ℚ}
    (h : IsHomflyPolynomial a 1 P) : P 1 (unlink 2).toSphere = 3 / 2 := by
  have h1 := unlink_value h 1
  have h2 : ((a⁻¹ : ℚˣ) : ℚ) = 1 / 2 := by
    rw [Units.val_inv_eq_inv_val, ha]
    norm_num
  rw [pow_one, pow_one, one_mul, ha, h2] at h1
  rw [h1]
  norm_num

/-! ### Closed instances over the rational numbers -/

/-- `Homfly.IsHomflyPolynomial` holds over the rational numbers for `a = 2`, `z = 3 / 2` and the
constant function `1`, since `2 - 1 / 2 = 3 / 2`. -/
theorem isHomflyPolynomial_one_rat :
    IsHomflyPolynomial (Units.mk0 (2 : ℚ) two_ne_zero) (3 / 2) (fun _ _ => 1) := by
  have h := isHomflyPolynomial_one (Units.mk0 (2 : ℚ) two_ne_zero)
    (IsRegular.of_ne_zero (by rw [Units.val_inv_eq_inv_val, Units.val_mk0]; norm_num)).left
  have e : ((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) -
      (((Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ : ℚˣ) : ℚ) = 3 / 2 := by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    norm_num
  rwa [e] at h

/-- `Homfly.IsHomflyPolynomial` fails over the rational numbers for `a = 2`, `z = 1` and the
constant function `1`, since `2 - 1 / 2 ≠ 1`. -/
theorem not_isHomflyPolynomial_one_rat :
    ¬ IsHomflyPolynomial (Units.mk0 (2 : ℚ) two_ne_zero) 1 (fun _ _ => 1) := by
  intro h
  have h1 := ((isHomflyPolynomial_one_iff _ _).1 h).1
  rw [Units.val_inv_eq_inv_val, Units.val_mk0] at h1
  norm_num at h1

/-- `Homfly.IsHomflyPolynomial` fails over the rational numbers for `a = 1`, `z = 1` and the
zero function: the value on the unknot is `1`. -/
theorem not_isHomflyPolynomial_zero_fun_rat :
    ¬ IsHomflyPolynomial (1 : ℚˣ) 1 (fun _ _ => (0 : ℚ)) :=
  not_isHomflyPolynomial_zero_fun 1 1

/-! ### Changes of the parameters and of the ring -/

/-- `Homfly.IsHomflyPolynomial` is unchanged when both parameters change sign. -/
theorem isHomflyPolynomial_neg_iff (a : Rˣ) (z : R)
    (P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R) :
    IsHomflyPolynomial (-a) (-z) P ↔ IsHomflyPolynomial a z P := by
  have key : ∀ x y w : R, ((-a : Rˣ) : R) * x - (((-a)⁻¹ : Rˣ) : R) * y = -z * w ↔
      (a : R) * x - ((a⁻¹ : Rˣ) : R) * y = z * w := by
    intro x y w
    rw [inv_neg, Units.val_neg, Units.val_neg]
    constructor <;> intro h <;> linear_combination -h
  have hreg : ∀ w : R, IsLeftRegular w → IsLeftRegular (-w) := fun w hw x y e =>
    hw (by simpa using congrArg Neg.neg e)
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun n m Kp Km K0 hK => (key _ _ _).1 (h3 n m Kp Km K0 hK),
      by simpa using hreg _ h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun n m Kp Km K0 hK => (key _ _ _).2 (h3 n m Kp Km K0 hK), hreg _ h4⟩

/-- `Homfly.IsHomflyPolynomial` is preserved by a homomorphism of the rings of values under which
the image of `z` is not a zero divisor. -/
theorem isHomflyPolynomial_map {S : Type*} [CommRing S] (f : R →+* S) {a : Rˣ} {z : R}
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : IsHomflyPolynomial a z P) (hz : IsLeftRegular (f z)) :
    IsHomflyPolynomial (Units.map (f : R →* S) a) (f z) (fun n K => f (P n K)) := by
  refine ⟨fun n K K' hK => congrArg f (h.1 n K K' hK), ?_, fun n m Kp Km K0 hK => ?_, hz⟩
  · show f (P 0 unknot.toSphere) = 1
    rw [h.2.1, map_one]
  · have h1 := congrArg f (h.2.2.1 n m Kp Km K0 hK)
    rw [map_sub, map_mul, map_mul, map_mul] at h1
    rw [← map_inv]
    exact h1

/-! ### The relations on diagrams; the values in the ring of Laurent polynomials -/

/-- A function on oriented diagrams with `LinkPoly.IsHomflyPT` that takes one value `P(L)` on all
the diagrams of each oriented link `L` gives a function `P` on links with
`Homfly.IsHomflyPolynomial`, for the same parameters, when `z` is not a zero divisor. -/
theorem isHomflyPolynomial_of_isHomflyPT {a : Rˣ} {z : R} (hz : IsLeftRegular z)
    {F : (Σ D : Diagram.PD, D.Orientation) → R} (hF : LinkPoly.IsHomflyPT a z F)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (hP : ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (D : Σ D : Diagram.PD, D.Orientation), D.1.IsDiagramOfSphere D.2 K → P n K = F D) :
    IsHomflyPolynomial a z P := by
  refine ⟨fun n K K' hK => ?_, ?_, fun n m Kp Km K0 hT => ?_, hz⟩
  · obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
    rw [hP n K ⟨D, o⟩ hD, hP n K' ⟨D, o⟩ (hD.of_equivalent hK)]
  · let D : Diagram.PD := ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
      fun d => d.1.elim0, fun c => c.elim0, 1⟩
    let o : D.Orientation := ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
      fun _ => true⟩
    have hD : D.IsDiagramOfSphere o (unlink 1).toSphere :=
      Diagram.PD.isDiagramOfSphere_unlink_of_numCrossings_eq_zero D o rfl
    rw [unlink_one] at hD
    rw [hP 0 _ ⟨D, o⟩ hD]
    exact hF.unknot ⟨D, o⟩ rfl rfl
  · obtain ⟨X, M, Z, hXMZ, h1, h2, h3⟩ := hT.isLinkSkeinTriple
    rw [hP n Kp X h1, hP n Km M h2, hP m K0 Z h3]
    exact hF.skein X M Z Fact.out hXMZ

open LaurentPolynomial in
/-- In the ring of Laurent polynomials in `a` and `z`, a function with
`Homfly.IsHomflyPolynomial` takes the value `((a - a⁻¹) z⁻¹) ^ n` on the trivial link with
`n + 1` components. -/
theorem unlink_value_laurent (a : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1))
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) →
      LaurentPolynomial (LaurentPolynomial ℤ)}
    (h : IsHomflyPolynomial a (T 1) P) (n : ℕ) :
    P n (unlink (n + 1)).toSphere = (C (T 1 - T (-1) : LaurentPolynomial ℤ) * T (-1)) ^ n := by
  have hinv : ((a⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
      LaurentPolynomial (LaurentPolynomial ℤ)) = C (T (-1)) := by
    have h2 : (a : LaurentPolynomial (LaurentPolynomial ℤ)) * C (T (-1)) = 1 := by
      rw [ha, ← map_mul, ← T_add]
      simp
    exact Units.inv_eq_of_mul_eq_one_right h2
  have h3 := unlink_value h n
  rw [ha, hinv, ← map_sub] at h3
  have h4 : (T (-1) : LaurentPolynomial (LaurentPolynomial ℤ)) ^ n * T 1 ^ n = 1 := by
    rw [← mul_pow, ← T_add]
    simp
  rw [mul_pow, ← h3, mul_comm (T 1 ^ n) _, mul_assoc, mul_comm (T 1 ^ n) _, h4, mul_one]

/-! ### Uniqueness; the trefoil -/

/-- Two functions with `Homfly.IsHomflyPolynomial` for the same parameters are equal: the
conditions determine the invariant. -/
theorem isHomflyPolynomial_unique {a : Rˣ} {z : R}
    {P P' : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : IsHomflyPolynomial a z P) (h' : IsHomflyPolynomial a z P') (n : ℕ)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) :
    P n K = P' n K :=
  congrFun (congrFun (IsHomflyPolynomial.ext h h') n) K

/-- For every function `F` on oriented diagrams with `LinkPoly.IsHomflyPT` there is a function on
links with `Homfly.IsHomflyPolynomial`, for the same parameters, whose value on a link is the
value of `F` on each diagram of the link, when `z` is not a zero divisor. -/
theorem exists_eq_of_isHomflyPT {a : Rˣ} {z : R} (hz : IsLeftRegular z)
    {F : (Σ D : Diagram.PD, D.Orientation) → R} (hF : LinkPoly.IsHomflyPT a z F) :
    ∃ P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R,
      IsHomflyPolynomial a z P ∧
      ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
        (D : Σ D : Diagram.PD, D.Orientation), D.1.IsDiagramOfSphere D.2 K → P n K = F D := by
  classical
  have hex : ∀ (n : ℕ)
      (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)),
      ∃ D : Σ D : Diagram.PD, D.Orientation, D.1.IsDiagramOfSphere D.2 K := fun n K => by
    obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
    exact ⟨⟨D, o⟩, hD⟩
  choose E hE using hex
  have hval : ∀ (n : ℕ)
      (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (D : Σ D : Diagram.PD, D.Orientation), D.1.IsDiagramOfSphere D.2 K → F (E n K) = F D := by
    intro n K D hD
    obtain ⟨L, hL, hPL⟩ := hE n K
    exact hF.eq_of_planarChain (hPL.planarChain (hD.isDiagramOf hL))
  exact ⟨fun n K => F (E n K), isHomflyPolynomial_of_isHomflyPT hz hF hval, hval⟩

/-- A function with `Homfly.IsHomflyPolynomial a z` exists over every commutative ring, for every
unit `a` and every `z` that is not a zero divisor and divides `a - a⁻¹`. -/
theorem exists_isHomflyPolynomial {a : Rˣ} {z δ : R} (hz : IsLeftRegular z)
    (hδ : z * δ = (a : R) - ((a⁻¹ : Rˣ) : R)) :
    ∃ P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R,
      IsHomflyPolynomial a z P := by
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT a z δ hδ
  obtain ⟨P, hP, -⟩ := exists_eq_of_isHomflyPT hz hF
  exact ⟨P, hP⟩

/-- A function with `Homfly.IsHomflyPolynomial` takes on a link the value, on each diagram of the
link, of every function on oriented diagrams with `LinkPoly.IsHomflyPT`. -/
theorem eq_of_isHomflyPT {a : Rˣ} {z : R}
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : IsHomflyPolynomial a z P)
    {F : (Σ D : Diagram.PD, D.Orientation) → R} (hF : LinkPoly.IsHomflyPT a z F) (n : ℕ)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
    (D : Σ D : Diagram.PD, D.Orientation) (hD : D.1.IsDiagramOfSphere D.2 K) : P n K = F D := by
  obtain ⟨P', hP', hval⟩ := exists_eq_of_isHomflyPT h.2.2.2 hF
  rw [isHomflyPolynomial_unique h hP' n K]
  exact hval n K D hD

open LaurentPolynomial in
/-- In `ℤ[a, a⁻¹, z, z⁻¹]`, with `a` and `z` the indeterminates, exactly one function has
`Homfly.IsHomflyPolynomial`: the HOMFLY polynomial of the sources.  In every other commutative
ring with two units `a'` and `z'` the functions with `Homfly.IsHomflyPolynomial a' z'` are
exactly its images under the substitution of `a'` for `a` and `z'` for `z`. -/
theorem existsUnique_laurent_and_image
    (a : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1)) :
    ∃ P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) →
        LaurentPolynomial (LaurentPolynomial ℤ),
      IsHomflyPolynomial a (T 1) P ∧ (∀ P', IsHomflyPolynomial a (T 1) P' → P' = P) ∧
      ∀ {S : Type} [CommRing S] (a' z' : Sˣ)
        (Q : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) →
          S),
        IsHomflyPolynomial a' (z' : S) Q ↔ Q = fun n K => Homfly.laurentHom a' z' (P n K) := by
  obtain ⟨u, hu⟩ := isUnit_T (R := LaurentPolynomial ℤ) 1
  obtain ⟨P, hP⟩ := exists_isHomflyPolynomial (a := a) (z := T 1)
    (δ := ((u⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
      LaurentPolynomial (LaurentPolynomial ℤ)) * ((a : LaurentPolynomial (LaurentPolynomial ℤ)) -
        ((a⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
          LaurentPolynomial (LaurentPolynomial ℤ))))
    (isUnit_T 1).isRegular.left (by rw [← hu, ← mul_assoc, Units.mul_inv, one_mul])
  exact ⟨P, hP, fun P' h' => h'.ext hP,
    fun a' z' Q => IsHomflyPolynomial.iff_eq_laurentHom ha hP a' z' Q⟩

/-! ### The Hopf link and its mirror image -/

/-- A function with `Homfly.IsHomflyPolynomial a z` takes the value `a² δ - a z` on the standard
Hopf link, whose linking number is `-1`, when `z δ = a - a⁻¹`. -/
theorem apply_hopfLink {a : Rˣ} {z δ : R} (hδ : z * δ = (a : R) - ((a⁻¹ : Rˣ) : R))
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : IsHomflyPolynomial a z P) :
    P 1 hopfLink.toSphere = (a : R) ^ 2 * δ - (a : R) * z :=
  Homfly.hopfLink_value hδ h

/-- A function with `Homfly.IsHomflyPolynomial a z` takes the value `a⁻¹ z + a⁻² δ` on the mirror
image of the standard Hopf link, whose linking number is `1`, when `z δ = a - a⁻¹`. -/
theorem apply_hopfLink_mirror {a : Rˣ} {z δ : R} (hδ : z * δ = (a : R) - ((a⁻¹ : Rˣ) : R))
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : IsHomflyPolynomial a z P) :
    P 1 hopfLink.mirror.toSphere = ((a⁻¹ : Rˣ) : R) * z + ((a⁻¹ : Rˣ) : R) ^ 2 * δ :=
  Homfly.hopfLink_mirror_value hδ h

/-- A function with `Homfly.IsHomflyPolynomial` for `a = 2` and `z = 1` in the rational numbers
tells the Hopf link from its mirror image: the values are `4` and `7 / 8`. -/
theorem apply_hopfLink_rat (a : ℚˣ) (ha : (a : ℚ) = 2)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → ℚ}
    (h : IsHomflyPolynomial a 1 P) :
    P 1 hopfLink.toSphere = 4 ∧ P 1 hopfLink.mirror.toSphere = 7 / 8 := by
  have hδ : (1 : ℚ) * (3 / 2) = (a : ℚ) - ((a⁻¹ : ℚˣ) : ℚ) := by
    rw [Units.val_inv_eq_inv_val, ha]
    norm_num
  rw [apply_hopfLink hδ h, apply_hopfLink_mirror hδ h,
    Units.val_inv_eq_inv_val, ha]
  norm_num

/-! ### Triples that are not skein triples -/

/-- Three knots equivalent to the unknot do not form a skein triple in a ball of the 3-sphere: a
function with `Homfly.IsHomflyPolynomial` for `a = 2` and `z = 1` in the rational numbers would
give `2 - 1 / 2 = 1`. -/
theorem not_isSkeinTriple_unknot
    {Kp Km K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hp : Kp.Equivalent unknot.toSphere) (hm : Km.Equivalent unknot.toSphere)
    (h0 : K0.Equivalent unknot.toSphere) :
    ¬ Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0 := by
  intro h
  obtain ⟨P, hP⟩ := exists_isHomflyPolynomial (a := Units.mk0 (2 : ℚ) two_ne_zero) (z := 1)
    (δ := 3 / 2) isRegular_one.left (by rw [Units.val_inv_eq_inv_val, Units.val_mk0]; norm_num)
  have e := hP.2.2.1 0 0 Kp Km K0 h
  rw [hP.1 0 _ _ hp, hP.1 0 _ _ hm, hP.1 0 _ _ h0, hP.2.1, Units.val_inv_eq_inv_val,
    Units.val_mk0] at e
  norm_num at e

/-! ### The table of knots: the right-handed trefoil and the figure-eight knot -/

/-- A function with `Homfly.IsHomflyPolynomial` takes the value `(2 a⁻² - a⁻⁴) + a⁻² z²` on the
right-handed trefoil, the value on the left-handed trefoil with `a⁻¹` in the place of `a`, when
`z` divides `a - a⁻¹`. -/
theorem rightTrefoil_value {a : Rˣ} {z δ : R} (hδ : z * δ = (a : R) - ((a⁻¹ : Rˣ) : R))
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : IsHomflyPolynomial a z P) :
    P 0 rightTrefoil.toSphere =
      2 * ((a⁻¹ : Rˣ) : R) ^ 2 - ((a⁻¹ : Rˣ) : R) ^ 4 + ((a⁻¹ : Rˣ) : R) ^ 2 * z ^ 2 := by
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT a z δ hδ
  rw [eq_of_isHomflyPT h hF 0 _ ⟨_, _⟩ Diagram.PD.PresentsSanity.isDiagramOfSphere_rightTrefoil]
  exact LinkPoly.HomflySanity.trefoilRight_value hF

/-! ### The Jones polynomial and the Conway polynomial as special cases -/

open LaurentPolynomial in
/-- The Jones polynomial is a special case of the HOMFLY polynomial.  In the ring of Laurent
polynomials in `T = t ^ (1 / 2)` over the integers, a function with `Homfly.IsHomflyPolynomial`
for `a = t⁻¹` and `z = t ^ (1 / 2) - t ^ (-1 / 2)` takes on every link of `ℝ³` with at least one
component, seen in the 3-sphere, the Jones polynomial of the link. -/
theorem eq_jonesPolynomial (a : (LaurentPolynomial ℤ)ˣ) (ha : (a : LaurentPolynomial ℤ) = T (-2))
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) →
      LaurentPolynomial ℤ}
    (h : IsHomflyPolynomial a (T 1 - T (-1)) P) {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) :
    P n L.toSphere = L.jonesPolynomial := by
  have hne : (T 1 - T (-1) : LaurentPolynomial ℤ) ≠ 0 := by
    intro h0
    have h2 := congrArg LaurentPolynomial.degree (sub_eq_zero.1 h0)
    rw [degree_T, degree_T] at h2
    exact absurd (WithBot.coe_injective h2) (by decide)
  exact eq_of_isHomflyPT h
    (LinkPoly.HomflySanity.isHomflyPT_jones a ha) n _ ⟨_, _⟩
    (Diagram.PD.exists_isDiagramOf_link L).choose_spec.choose_spec.toSphere

open LaurentPolynomial in
/-- With `a = t⁻¹` and `z = t ^ (1 / 2) - t ^ (-1 / 2)` a function with
`Homfly.IsHomflyPolynomial` takes the value `t⁻¹ + t⁻³ - t⁻⁴` on the left-handed trefoil, its
Jones polynomial; the variable `T` is `t ^ (1 / 2)`. -/
theorem leftTrefoil_value_jones (a : (LaurentPolynomial ℤ)ˣ)
    (ha : (a : LaurentPolynomial ℤ) = T (-2))
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) →
      LaurentPolynomial ℤ}
    (h : IsHomflyPolynomial a (T 1 - T (-1)) P) :
    P 0 leftTrefoil.toSphere = T (-2) + T (-6) - T (-8) := by
  have hne : (T 1 - T (-1) : LaurentPolynomial ℤ) ≠ 0 := by
    intro h0
    have h2 := congrArg LaurentPolynomial.degree (sub_eq_zero.1 h0)
    rw [degree_T, degree_T] at h2
    exact absurd (WithBot.coe_injective h2) (by decide)
  have hF := LinkPoly.HomflySanity.isHomflyPT_jones a ha
  rw [eq_of_isHomflyPT h hF 0 _ ⟨_, _⟩
    Diagram.PD.PresentsSanity.isDiagramOfSphere_leftTrefoil]
  exact LinkPoly.HomflySanity.trefoilLeft_value_jones a ha hF

/-- The Conway polynomial is a special case of the HOMFLY polynomial.  A function with
`Homfly.IsHomflyPolynomial` for `a = 1` and `z` the variable of the ring `ℤ[z]` of polynomials
takes on every link of `ℝ³` with at least one component, seen in the 3-sphere, the
Alexander–Conway polynomial of the link. -/
theorem eq_conwayPolynomial
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) →
      Polynomial ℤ}
    (h : IsHomflyPolynomial (1 : (Polynomial ℤ)ˣ) Polynomial.X P) {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) :
    P n L.toSphere = L.conwayPolynomial :=
  eq_of_isHomflyPT h LinkPoly.isHomflyPT_conway n _ ⟨_, _⟩
    (Diagram.PD.exists_isDiagramOf_link L).choose_spec.choose_spec.toSphere

/-! ### The opposite orientation of the sphere -/

/-- For the opposite orientation of the 3-sphere the links `L₊` and `L₋` exchange their roles: on
the skein triples `(L₊, L₋, L₀)` of the sphere with the opposite orientation a function with
`Homfly.IsHomflyPolynomial a z` satisfies `a P(L₋) - a⁻¹ P(L₊) = z P(L₀)`. -/
theorem skein_of_isSkeinTriple_neg {a : Rˣ} {z : R}
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : IsHomflyPolynomial a z P) {n m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    (hT : Knot.IsSkeinTriple (-Manifold.sphereOrientation 3) Kp Km K0) :
    (a : R) * P n Km - ((a⁻¹ : Rˣ) : R) * P n Kp = z * P m K0 :=
  h.2.2.1 n m Km Kp K0 (Knot.isSkeinTriple_neg_iff.1 hT)

/-! ### The powers of `a` and of `z`: links with an odd and with an even number of components -/

/-- The link `L₀` of a skein triple in a ball of the 3-sphere has one component more or one
component less than the links `L₊` and `L₋`: the smoothing splits a component or joins two. -/
theorem isSkeinTriple_numComponents {n m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0) : m = n + 1 ∨ n = m + 1 :=
  h.numComponents_smoothing

/-- Let `f` be an endomorphism of the ring of values under which the relation
`a x - a⁻¹ y = z w` becomes `a f(x) - a⁻¹ f(y) = -z f(w)`.  Then `f` multiplies the value of a
function with `Homfly.IsHomflyPolynomial a z` on a link with `n + 1` components by `(-1) ^ n`.
-/
theorem map_apply_of_skein_neg {a : Rˣ} {z : R}
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : IsHomflyPolynomial a z P) (f : R →+* R)
    (hf : ∀ x y w : R, (a : R) * x - ((a⁻¹ : Rˣ) : R) * y = z * w →
      (a : R) * f x - ((a⁻¹ : Rˣ) : R) * f y = -(z * f w))
    (n : ℕ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) :
    f (P n K) = (-1) ^ n * P n K := by
  have hQ : IsHomflyPolynomial a z (fun k L => (-1) ^ k * f (P k L)) := by
    refine ⟨fun k L L' hL => ?_, ?_, fun k m Kp Km K0 hT => ?_, h.2.2.2⟩
    · show (-1) ^ k * f (P k L) = (-1) ^ k * f (P k L')
      rw [h.1 k L L' hL]
    · show (-1) ^ 0 * f (P 0 unknot.toSphere) = 1
      rw [h.2.1, map_one, pow_zero, one_mul]
    · have e := hf _ _ _ (h.2.2.1 k m Kp Km K0 hT)
      have hkm : ((-1 : R)) ^ m = -(-1) ^ k := by
        rcases hT.numComponents_smoothing with hm | hm
        · have hm' : m = k + 1 := by omega
          rw [hm', pow_succ]
          ring
        · have hm' : k = m + 1 := by omega
          rw [hm', pow_succ]
          ring
      show (a : R) * ((-1) ^ k * f (P k Kp)) - ((a⁻¹ : Rˣ) : R) * ((-1) ^ k * f (P k Km)) =
        z * ((-1) ^ m * f (P m K0))
      rw [hkm]
      linear_combination (-1) ^ k * e
  have e := isHomflyPolynomial_unique hQ h n K
  have hsq : ((-1 : R)) ^ n * (-1) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  calc f (P n K) = (-1) ^ n * ((-1) ^ n * f (P n K)) := by rw [← mul_assoc, hsq, one_mul]
    _ = (-1) ^ n * P n K := by rw [e]

/-- Only even powers of `a` occur in the value on a knot, and only odd powers in the value on a
link with two components: an endomorphism `f` of the ring of values with `f(a) = -a` and
`f(z) = z` multiplies the value of a function with `Homfly.IsHomflyPolynomial a z` on a link with
`n + 1` components by `(-1) ^ n`. -/
theorem map_apply_of_map_unit_neg {a : Rˣ} {z : R}
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : IsHomflyPolynomial a z P) (f : R →+* R) (hfa : f (a : R) = -(a : R)) (hfz : f z = z)
    (n : ℕ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) :
    f (P n K) = (-1) ^ n * P n K := by
  have hinv : f (((a⁻¹ : Rˣ) : R)) = -((a⁻¹ : Rˣ) : R) := by
    have h1 : f (a : R) * f (((a⁻¹ : Rˣ) : R)) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h2 : ((a⁻¹ : Rˣ) : R) * (a : R) = 1 := Units.inv_mul a
    rw [hfa] at h1
    linear_combination (-((a⁻¹ : Rˣ) : R)) * h1 - f (((a⁻¹ : Rˣ) : R)) * h2
  refine map_apply_of_skein_neg h f (fun x y w e => ?_) n K
  have e' := congrArg f e
  rw [map_sub, map_mul, map_mul, map_mul, hfa, hinv, hfz] at e'
  linear_combination -e'

/-- Only even powers of `z` occur in the value on a knot, and only odd powers in the value on a
link with two components: an endomorphism `f` of the ring of values with `f(a) = a` and
`f(z) = -z` multiplies the value of a function with `Homfly.IsHomflyPolynomial a z` on a link
with `n + 1` components by `(-1) ^ n`. -/
theorem map_apply_of_map_neg {a : Rˣ} {z : R}
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : IsHomflyPolynomial a z P) (f : R →+* R) (hfa : f (a : R) = (a : R)) (hfz : f z = -z)
    (n : ℕ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) :
    f (P n K) = (-1) ^ n * P n K := by
  have hinv : f (((a⁻¹ : Rˣ) : R)) = ((a⁻¹ : Rˣ) : R) := by
    have h1 : f (a : R) * f (((a⁻¹ : Rˣ) : R)) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h2 : ((a⁻¹ : Rˣ) : R) * (a : R) = 1 := Units.inv_mul a
    rw [hfa] at h1
    linear_combination ((a⁻¹ : Rˣ) : R) * h1 - f (((a⁻¹ : Rˣ) : R)) * h2
  refine map_apply_of_skein_neg h f (fun x y w e => ?_) n K
  have e' := congrArg f e
  rw [map_sub, map_mul, map_mul, map_mul, hfa, hinv, hfz] at e'
  linear_combination e'

/-! ### The orientations of the components -/

/-- Reversing the second component of the standard Hopf link gives its mirror image: the first
component lies in the plane `z = 0` and the second is symmetric in that plane. -/
theorem hopfLink_reorient_eq_mirror : hopfLink.reorient ![false, true] = hopfLink.mirror := by
  refine Link.ext fun i t => ?_
  show hopfCurve i (Link.flip (![false, true] i) t) = mirrorMap (hopfCurve i t)
  fin_cases i <;> (ext j; fin_cases j <;> simp [hopfCurve, Link.flip, mirrorMap_apply])

/-- The value depends on the orientations of the components: for `a = 2` and `z = 1` in the
rational numbers it is `4` on the Hopf link and `7 / 8` on the Hopf link with one component
reversed, which is the same unoriented link. -/
theorem apply_hopfLink_reorient_ne (a : ℚˣ) (ha : (a : ℚ) = 2)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → ℚ}
    (h : IsHomflyPolynomial a 1 P) :
    P 1 (hopfLink.reorient ![false, true]).toSphere = 7 / 8 ∧
      P 1 (hopfLink.reorient ![false, true]).toSphere ≠ P 1 hopfLink.toSphere := by
  obtain ⟨h1, h2⟩ := apply_hopfLink_rat a ha h
  rw [hopfLink_reorient_eq_mirror, h1, h2]
  norm_num

/-! ### No negative powers of `z` beyond the number of components -/

/-- The most negative power of `z` in the value on a link with `n + 1` components is `z ^ (-n)`:
`zⁿ P(L)` lies in every subring of the values that contains `a`, `a⁻¹` and `z`.  In particular
the value on a knot is a polynomial in `z` with coefficients in `ℤ[a, a⁻¹]`. -/
theorem pow_mul_apply_mem_subring {a : Rˣ} {z : R}
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : IsHomflyPolynomial a z P) (S : Subring R) (ha : (a : R) ∈ S)
    (ha' : ((a⁻¹ : Rˣ) : R) ∈ S) (hz : z ∈ S) (n : ℕ)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) :
    z ^ n * P n K ∈ S := by
  refine Knot.skein_induction_ball_toSphere (Q := fun k L => z ^ k * P k L ∈ S) ?_ ?_ ?_ n K
  · intro k L L' hL
    show z ^ k * P k L ∈ S ↔ z ^ k * P k L' ∈ S
    rw [h.1 k L L' hL.equivalent]
  · intro k
    show z ^ k * P k (unlink (k + 1)).toSphere ∈ S
    rw [unlink_value h k]
    exact pow_mem (sub_mem ha ha') k
  · intro k m Kp Km K0 hT h0
    have e := h.2.2.1 k m Kp Km K0 hT
    have hw : z ^ k * (z * P m K0) ∈ S := by
      rcases hT.numComponents_smoothing with hm | hm
      · have hm' : m = k + 1 := by omega
        rw [← mul_assoc, ← pow_succ, ← hm']
        exact h0
      · have hm' : k = m + 1 := by omega
        rw [hm', pow_succ, show z ^ m * z * (z * P m K0) = z * z * (z ^ m * P m K0) by ring]
        exact mul_mem (mul_mem hz hz) h0
    constructor
    · intro hp
      have e1 : z ^ k * P k Km =
          (a : R) * ((a : R) * (z ^ k * P k Kp) - z ^ k * (z * P m K0)) := by
        rw [← e]
        linear_combination (-(z ^ k * P k Km)) * a.mul_inv
      show z ^ k * P k Km ∈ S
      rw [e1]
      exact mul_mem ha (sub_mem (mul_mem ha hp) hw)
    · intro hm
      have e1 : z ^ k * P k Kp =
          ((a⁻¹ : Rˣ) : R) * (((a⁻¹ : Rˣ) : R) * (z ^ k * P k Km) + z ^ k * (z * P m K0)) := by
        rw [← e]
        linear_combination (-(z ^ k * P k Kp)) * a.inv_mul
      show z ^ k * P k Kp ∈ S
      rw [e1]
      exact mul_mem ha' (add_mem (mul_mem ha' hm) hw)

open LaurentPolynomial in
/-- In the ring of Laurent polynomials in `a` and `z`, the value on a knot of a function with
`Homfly.IsHomflyPolynomial` is a polynomial in `z`: no negative power of `z` occurs. -/
theorem apply_knot_mem_range_toLaurent (a : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1))
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) →
      LaurentPolynomial (LaurentPolynomial ℤ)}
    (h : IsHomflyPolynomial a (T 1) P)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    P 0 K ∈ Set.range (Polynomial.toLaurent (R := LaurentPolynomial ℤ)) := by
  have hinv : ((a⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
      LaurentPolynomial (LaurentPolynomial ℤ)) = C (T (-1)) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [ha, ← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
  have hC : ∀ r, C r ∈ (Polynomial.toLaurent (R := LaurentPolynomial ℤ)).range := fun r =>
    ⟨Polynomial.C r, Polynomial.toLaurent_C r⟩
  have e := pow_mul_apply_mem_subring h _ (ha ▸ hC _) (hinv ▸ hC _)
    (RingHom.mem_range.2 ⟨Polynomial.X, Polynomial.toLaurent_X⟩) 0 K
  rwa [pow_zero, one_mul] at e

/-! ### Mirror images -/

/-- The mirror image of the trivial link is the trivial link, which lies in the plane `z = 0`. -/
theorem mirror_unlink (n : ℕ) : (unlink n).mirror = unlink n := by
  refine Link.ext fun i t => ?_
  show mirrorMap (unlinkCurve i t) = unlinkCurve i t
  exact mirrorMap_eq_self (by simp [unlinkCurve])

/-- The mirror images of the links of a skein triple of `ℝ³` form a skein triple with the two
crossings exchanged. -/
theorem isSkeinTriple_mirror {n m : ℕ}
    {Lp Lm : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L0 : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : Knot.IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp Lm L0) :
    Knot.IsSkeinTriple (Manifold.Orientation.euclidean 3) Lm.mirror Lp.mirror L0.mirror := by
  obtain ⟨φ, hφ, hpic⟩ := isSkeinTriple_iff_exists_isSkeinTripleIn.1 h
  refine Knot.isSkeinTriple_neg_iff.1 (isSkeinTriple_iff_exists_isSkeinTripleIn.2
    ⟨fun x => mirrorMap (φ x), ?_, hpic.comp (ψ := φ) (fun _ _ => rfl)
      mirrorMap.contDiff.contMDiff (V := Set.univ) mirrorMap.injective.injOn (Set.subset_univ _)
      (Set.subset_univ _) (Set.subset_univ _) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl⟩)
  exact hφ.comp_of_preservesAt (c := id) contDiff_id
    (fun x => Manifold.Orientation.preservesAt_id _ x) (fun _ _ => rfl)
    mirrorMap.contDiff.contMDiff (V := Set.univ) mirrorMap.injective.injOn
    (fun y _ => reverses_mirrorMap y) fun _ => Set.mem_univ _

/-- The mirror image: an endomorphism `f` of the ring of values with `f(a) = a⁻¹` and
`f(z) = -z` carries the value of a function with `Homfly.IsHomflyPolynomial a z` on a link of
`ℝ³` to its value on the mirror image of the link. -/
theorem map_apply_eq_mirror {a : Rˣ} {z : R}
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : IsHomflyPolynomial a z P) (f : R →+* R) (hfa : f (a : R) = ((a⁻¹ : Rˣ) : R))
    (hfa' : f ((a⁻¹ : Rˣ) : R) = (a : R)) (hfz : f z = -z) (n : ℕ)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) :
    f (P n L.toSphere) = P n L.mirror.toSphere := by
  refine Knot.skein_induction_ball (Q := fun k L => f (P k L.toSphere) = P k L.mirror.toSphere)
    ?_ ?_ ?_ n L
  · intro k L L' hL
    show f (P k L.toSphere) = P k L.mirror.toSphere ↔ f (P k L'.toSphere) = P k L'.mirror.toSphere
    rw [h.1 k _ _ (Link.isotopic_toSphere_iff.2 hL).equivalent,
      h.1 k _ _ (Link.isotopic_toSphere_iff.2 hL.mirror).equivalent]
  · intro k
    show f (P k (unlink (k + 1)).toSphere) = P k (unlink (k + 1)).mirror.toSphere
    rw [mirror_unlink]
    have e := unlink_value h k
    refine (h.2.2.2.pow k) ?_
    show z ^ k * f (P k (unlink (k + 1)).toSphere) = z ^ k * P k (unlink (k + 1)).toSphere
    have e' := congrArg f e
    rw [map_mul, map_pow, map_pow, map_sub, hfa, hfa', hfz, ← neg_sub (a : R), neg_pow z,
      neg_pow ((a : R) - ((a⁻¹ : Rˣ) : R)), mul_assoc] at e'
    rw [e]
    exact ((isUnit_neg_one (α := R)).pow k).mul_right_inj.1 e'
  · intro k m Lp Lm L0 hT h0
    have e := congrArg f (h.2.2.1 k m _ _ _ hT.toSphere)
    have e2 := h.2.2.1 k m _ _ _ (isSkeinTriple_mirror hT).toSphere
    rw [map_sub, map_mul, map_mul, map_mul, hfa, hfa', hfz] at e
    have h0' : f (P m L0.toSphere) = P m L0.mirror.toSphere := h0
    rw [h0'] at e
    show f (P k Lp.toSphere) = P k Lp.mirror.toSphere ↔
      f (P k Lm.toSphere) = P k Lm.mirror.toSphere
    constructor <;> intro hk <;> rw [hk] at e
    · refine (a.isUnit.mul_right_inj).1 ?_
      linear_combination -e - e2
    · refine ((a⁻¹).isUnit.mul_right_inj).1 ?_
      linear_combination e + e2

/-! ### The ring of values; the polynomial of the sources -/

/-- For an element `z` that is a zero divisor nothing is a HOMFLY polynomial: for instance `z = 2`
in the integers modulo `4`, where the skein relation would not determine the values. -/
theorem not_isHomflyPolynomial_zmod_four (a : (ZMod 4)ˣ)
    (P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) →
      ZMod 4) :
    ¬ IsHomflyPolynomial a 2 P := fun h =>
  absurd (h.2.2.2 (show (2 : ZMod 4) * 2 = 2 * 0 by decide)) (by decide)

open LaurentPolynomial in
/-- The notion of the sources in every ring of values.  Let `P₀` be the HOMFLY polynomial in
`ℤ[a, a⁻¹, z, z⁻¹]`, let `ι` embed `R` in a commutative ring `S` and let `φ` send the indeterminates
to `ι a` and `ι z`.  For `z` not a zero divisor a function `P` has `Homfly.IsHomflyPolynomial a z`
exactly when it is the specialisation `φ ∘ P₀`, read in `S`. -/
theorem isHomflyPolynomial_iff_eq_specialisation {S : Type*} [CommRing S] (ι : R →+* S)
    (hι : Function.Injective ι) (A : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
    (φ : LaurentPolynomial (LaurentPolynomial ℤ) →+* S) {a : Rˣ} {z : R}
    (hφa : φ (A : LaurentPolynomial (LaurentPolynomial ℤ)) = ι (a : R)) (hφz : φ (T 1) = ι z)
    {P₀ : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) →
      LaurentPolynomial (LaurentPolynomial ℤ)}
    (h₀ : IsHomflyPolynomial A (T 1) P₀)
    (P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R) :
    IsHomflyPolynomial a z P ↔
      IsLeftRegular z ∧ ∀ n K, ι (P n K) = φ (P₀ n K) := by
  have hu : IsUnit (ι z) := hφz ▸ (isUnit_T 1).map φ
  have h1 := isHomflyPolynomial_map φ h₀ (hφz.symm ▸ hu.isRegular.left)
  have ea : Units.map (φ : LaurentPolynomial (LaurentPolynomial ℤ) →* S) A =
      Units.map (ι : R →* S) a := Units.ext hφa
  rw [ea, hφz] at h1
  constructor
  · intro h
    exact ⟨h.2.2.2, fun n K =>
      isHomflyPolynomial_unique (isHomflyPolynomial_map ι h hu.isRegular.left) h1 n K⟩
  · rintro ⟨hz, hP⟩
    refine ⟨fun n K K' hK => hι ?_, hι ?_, fun n m Kp Km K0 hK => hι ?_, hz⟩
    · rw [hP, hP]
      exact h1.1 n K K' hK
    · rw [hP, map_one]
      exact h1.2.1
    · rw [map_sub, map_mul, map_mul, map_mul, hP, hP, hP]
      have e := h1.2.2.1 n m Kp Km K0 hK
      rw [← map_inv] at e
      exact e

end InvariantSanity

end Homfly
