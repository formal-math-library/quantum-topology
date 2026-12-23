/-
The complement of a torus knot in its torus.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Knot.TorusKnotCurve
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Instances.ZMultiples

/-!
# The Clifford torus minus a torus knot

The torus knot `T(p, q)` cuts the Clifford torus open along a simple closed curve that does not
bound a disc, so what is left of the torus is an open annulus.  In the coordinates
`(u, v) ↦ (u, v)/√2` of the torus, with `u` and `v` on the unit circle, the knot is the subgroup
`u ^ p = v ^ q`.  For integers `a`, `b` with `a p + b q = 1` the automorphism
`(u, v) ↦ (u ^ b v ^ a, u ^ p v ^ (-q))` of the torus carries the knot onto the circle
`S¹ × {1}`, whose complement is the product of a circle and an open arc.

## Main results

* `Knot.TorusAnnulus.nonempty_homeomorph_real_circle_diff_one`: the unit circle without the
  point `1` is homeomorphic to the real line.
* `Knot.TorusAnnulus.nonempty_homeomorph_cliffordTorus_diff_torusKnot`: the Clifford torus minus
  the torus knot `T(p, q)` is homeomorphic to `S¹ × ℝ`.
-/

namespace Knot

namespace TorusAnnulus

open Topology

/-- The unit circle without the point `1` is homeomorphic to the real line. -/
theorem nonempty_homeomorph_real_circle_diff_one :
    Nonempty (ℝ ≃ₜ {ζ : Circle // ζ ≠ 1}) := by
  have : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩
  have e₁ : Set.Ioo (-1 : ℝ) 1 ≃ₜ
      ({((-1 : ℝ) : AddCircle (2 : ℝ))}ᶜ : Set (AddCircle (2 : ℝ))) :=
    (Homeomorph.setCongr (by
      rw [AddCircle.openPartialHomeomorphCoe_source]; norm_num)).trans
      (AddCircle.openPartialHomeomorphCoe (2 : ℝ) (-1)).toHomeomorphSourceTarget
  have hc : AddCircle.homeomorphCircle two_ne_zero ((-1 : ℝ) : AddCircle (2 : ℝ)) = -1 := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    apply Circle.ext
    rw [Circle.coe_exp, Circle.coe_neg, Circle.coe_one]
    have h2 : ((2 * Real.pi / 2 * (-1) : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) := by
      push_cast
      ring
    rw [h2, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have e₂ : ({((-1 : ℝ) : AddCircle (2 : ℝ))}ᶜ : Set (AddCircle (2 : ℝ))) ≃ₜ
      {ζ : Circle // ζ ≠ -1} :=
    (AddCircle.homeomorphCircle two_ne_zero).subtype fun x => by
      show x ∈ ({((-1 : ℝ) : AddCircle (2 : ℝ))}ᶜ : Set (AddCircle (2 : ℝ))) ↔
        AddCircle.homeomorphCircle two_ne_zero x ≠ -1
      rw [← hc, (AddCircle.homeomorphCircle two_ne_zero).injective.ne_iff]
      rfl
  have e₃ : {ζ : Circle // ζ ≠ -1} ≃ₜ {ζ : Circle // ζ ≠ 1} :=
    (Homeomorph.neg Circle).subtype fun ζ => by
      show ζ ≠ -1 ↔ -ζ ≠ 1
      rw [Ne, Ne, neg_eq_iff_eq_neg]
  exact ⟨(((orderIsoIooNegOneOne ℝ).toHomeomorph.trans e₁).trans e₂).trans e₃⟩

/-! ### A change of coordinates on the torus -/

section Group

variable {G : Type*} [CommGroup G] {a b p q : ℤ}

/-- The first coordinate of the inverse of `(w, ζ) ↦ (ζ ^ a w ^ q, ζ ^ (-b) w ^ p)`. -/
theorem zpow_mul_zpow_eq_right (h : a * p + b * q = 1) (w ζ : G) :
    (ζ ^ a * w ^ q) ^ b * (ζ ^ (-b) * w ^ p) ^ a = w := by
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
    ← zpow_add, ← zpow_add, show a * b + -b * a = 0 by ring,
    show q * b + p * a = 1 by linarith, zpow_zero, zpow_one, one_mul]

/-- The second coordinate of the inverse of `(w, ζ) ↦ (ζ ^ a w ^ q, ζ ^ (-b) w ^ p)`. -/
theorem zpow_mul_zpow_eq_left (h : a * p + b * q = 1) (w ζ : G) :
    (ζ ^ a * w ^ q) ^ p * (ζ ^ (-b) * w ^ p) ^ (-q) = ζ := by
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
    ← zpow_add, ← zpow_add, show a * p + -b * -q = 1 by linarith,
    show q * p + p * -q = 0 by ring, zpow_zero, zpow_one, mul_one]

/-- The map `(w, ζ) ↦ (ζ ^ a w ^ q, ζ ^ (-b) w ^ p)` takes the value `u` in its first coordinate
at `w = u ^ b v ^ a`, `ζ = u ^ p v ^ (-q)`. -/
theorem zpow_mul_zpow_eq_fst (h : a * p + b * q = 1) (u v : G) :
    (u ^ p * v ^ (-q)) ^ a * (u ^ b * v ^ a) ^ q = u := by
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
    ← zpow_add, ← zpow_add, show p * a + b * q = 1 by linarith,
    show -q * a + a * q = 0 by ring, zpow_zero, zpow_one, mul_one]

/-- The map `(w, ζ) ↦ (ζ ^ a w ^ q, ζ ^ (-b) w ^ p)` takes the value `v` in its second coordinate
at `w = u ^ b v ^ a`, `ζ = u ^ p v ^ (-q)`. -/
theorem zpow_mul_zpow_eq_snd (h : a * p + b * q = 1) (u v : G) :
    (u ^ p * v ^ (-q)) ^ (-b) * (u ^ b * v ^ a) ^ p = v := by
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
    ← zpow_add, ← zpow_add, show p * -b + b * p = 0 by ring,
    show -q * -b + a * p = 1 by linarith, zpow_zero, zpow_one, one_mul]

end Group

/-- Coordinates on the Clifford torus adapted to the torus knot `T(p, q)`: the pair `(w, ζ)` of
unit complex numbers goes to the point `(ζ ^ a w ^ q, ζ ^ (-b) w ^ p)/√2`.  For `a p + b q = 1`
this is another parametrisation of the torus, in which the knot is the circle `ζ = 1`, run
through as `w ↦ (w ^ q, w ^ p)/√2`. -/
noncomputable def annulusMap (p q a b : ℤ) (x : Circle × Circle) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  cliffordMap (x.2 ^ a * x.1 ^ q) (x.2 ^ (-b) * x.1 ^ p)

/-- The adapted coordinates are continuous. -/
theorem continuous_annulusMap (p q a b : ℤ) : Continuous (annulusMap p q a b) :=
  continuous_cliffordMap.comp
    (((continuous_snd.zpow a).mul (continuous_fst.zpow q)).prodMk
      ((continuous_snd.zpow (-b)).mul (continuous_fst.zpow p)))

/-- The adapted coordinates are injective. -/
theorem annulusMap_injective {p q a b : ℤ} (h : a * p + b * q = 1) :
    Function.Injective (annulusMap p q a b) := by
  rintro ⟨w, ζ⟩ ⟨w', ζ'⟩ hx
  obtain ⟨hu, hv⟩ := cliffordMap_injective hx
  simp only at hu hv
  refine Prod.ext ?_ ?_
  · show w = w'
    rw [← zpow_mul_zpow_eq_right h w ζ, ← zpow_mul_zpow_eq_right h w' ζ', hu, hv]
  · show ζ = ζ'
    rw [← zpow_mul_zpow_eq_left h w ζ, ← zpow_mul_zpow_eq_left h w' ζ', hu, hv]

/-- The adapted coordinates are a topological embedding of the torus `S¹ × S¹` into the
3-sphere. -/
theorem isEmbedding_annulusMap {p q a b : ℤ} (h : a * p + b * q = 1) :
    IsEmbedding (annulusMap p q a b) :=
  ((continuous_annulusMap p q a b).isClosedEmbedding (annulusMap_injective h)).isEmbedding

/-- In the adapted coordinates the torus knot `T(p, q)` is the circle `ζ = 1`. -/
theorem annulusMap_mem_carrier_torusKnot_iff {p q a b : ℤ} (hpq : Int.gcd p q = 1)
    (h : a * p + b * q = 1) (x : Circle × Circle) :
    annulusMap p q a b x ∈ (torusKnot p q hpq).carrier ↔ x.2 = 1 := by
  obtain ⟨w, ζ⟩ := x
  rw [carrier_torusKnot_eq_range_cliffordCurve]
  show cliffordMap (ζ ^ a * w ^ q) (ζ ^ (-b) * w ^ p) ∈ _ ↔ ζ = 1
  rw [cliffordMap_mem_range_cliffordCurve_iff (Int.isCoprime_iff_gcd_eq_one.2 hpq)]
  have key := zpow_mul_zpow_eq_left h w ζ
  constructor
  · intro he
    rw [← key, he, ← zpow_add, add_neg_cancel, zpow_zero]
  · intro h1
    rw [h1, zpow_neg, mul_inv_eq_one] at key
    rw [h1]
    exact key

/-- The adapted coordinates cover the Clifford torus `|z₁| = |z₂| = 1/√2`. -/
theorem range_annulusMap {p q a b : ℤ} (h : a * p + b * q = 1) :
    Set.range (annulusMap p q a b) =
      {x | x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 2 ∧ x.1 2 ^ 2 + x.1 3 ^ 2 = 1 / 2} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨cliffordMap_sq_fst _ _, cliffordMap_sq_snd _ _⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨u, v, rfl⟩ := exists_cliffordMap_eq x (h1.trans h2.symm)
    refine ⟨(u ^ b * v ^ a, u ^ p * v ^ (-q)), ?_⟩
    show cliffordMap _ _ = _
    rw [zpow_mul_zpow_eq_fst h u v, zpow_mul_zpow_eq_snd h u v]

/-- The Clifford torus `|z₁| = |z₂| = 1/√2` minus the torus knot `T(p, q)` is an open annulus: it
is homeomorphic to the product of a circle and a line. -/
theorem nonempty_homeomorph_cliffordTorus_diff_torusKnot (p q : ℤ) (hpq : Int.gcd p q = 1) :
    Nonempty (↥({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 2 ∧ x.1 2 ^ 2 + x.1 3 ^ 2 = 1 / 2} \
          (torusKnot p q hpq).carrier) ≃ₜ Circle × ℝ) := by
  obtain ⟨a, b, h⟩ := Int.isCoprime_iff_gcd_eq_one.2 hpq
  obtain ⟨e⟩ := nonempty_homeomorph_real_circle_diff_one
  have hF : IsEmbedding fun x : Circle × {ζ : Circle // ζ ≠ 1} =>
      annulusMap p q a b (x.1, x.2.1) :=
    (isEmbedding_annulusMap h).comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  have hr : Set.range (fun x : Circle × {ζ : Circle // ζ ≠ 1} =>
      annulusMap p q a b (x.1, x.2.1)) =
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 2 ∧ x.1 2 ^ 2 + x.1 3 ^ 2 = 1 / 2} \
            (torusKnot p q hpq).carrier := by
    rw [← range_annulusMap h]
    ext x
    constructor
    · rintro ⟨⟨w, ζ⟩, rfl⟩
      exact ⟨⟨_, rfl⟩, fun hk =>
        ζ.2 ((annulusMap_mem_carrier_torusKnot_iff hpq h (w, ζ.1)).1 hk)⟩
    · rintro ⟨⟨⟨w, ζ⟩, rfl⟩, hk⟩
      exact ⟨(w, ⟨ζ, fun h1 =>
        hk ((annulusMap_mem_carrier_torusKnot_iff hpq h (w, ζ)).2 h1)⟩), rfl⟩
  exact ⟨((Homeomorph.setCongr hr).symm.trans hF.toHomeomorph.symm).trans
    ((Homeomorph.refl Circle).prodCongr e.symm)⟩

end TorusAnnulus

end Knot
