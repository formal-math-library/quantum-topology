/-
Torus links and torus knots in the 3-sphere.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.TorusLines

/-!
# Torus links

The torus link `T(p, q)` is realised in the unit sphere `S³` of `ℝ⁴ = ℂ²`, on the Clifford torus
`|z₁| = |z₂| = 1/√2`.  In the angle coordinates `(θ, ψ) ↦ (e^{iθ}, e^{iψ}) / √2` of this torus the
link is the union of the closed straight lines `p θ - q ψ ∈ 2πℤ`; there are `gcd(p, q)` of them and
each winds `q / gcd(p, q)` times in the first angle and `p / gcd(p, q)` times in the second.

## Main definitions

* `Knot.torusCurve p q k`: the `k`-th component of `T(p, q)`, as a curve in `ℝ⁴`.
* `Knot.torusLink p q`: the torus link `T(p, q)`, a link with `gcd(p, q)` components in `S³`.
* `Knot.torusKnot p q h`: the torus knot `T(p, q)` for coprime `p` and `q`.

The lemmas of this file are the facts about the curves that make `torusLink` a link.
-/

open Real
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The `k`-th component of the torus link `T(p, q)`, as a curve in `ℝ⁴ = ℂ²`.  With
`d = gcd(p, q)` it is the curve `t ↦ (e^{iθ}, e^{iψ}) / √2` on the Clifford torus whose angles at
time `t` are `θ = (q / d) t + 2π k p / (p² + q²)` and `ψ = (p / d) t - 2π k q / (p² + q²)`: a line
of direction `(q / d, p / d)` in the plane of the angles, the `k`-th of the equally spaced parallel
lines on which `p θ - q ψ` is a multiple of `2π`. -/
def torusCurve (p q : ℤ) (k : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  torusPoint (1 / √2) (1 / √2)
    (((q / (Int.gcd p q : ℤ) : ℤ) : ℝ) * t + 2 * π * k * p / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
    (((p / (Int.gcd p q : ℤ) : ℤ) : ℝ) * t - 2 * π * k * q / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))

/-- The components of a torus link are smooth curves in `ℝ⁴`. -/
theorem contDiff_torusCurve (p q : ℤ) (k : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (torusCurve p q k) :=
  torusPoint.contDiff contDiff_const contDiff_const (by fun_prop) (by fun_prop)

/-- The components of a torus link lie on the unit sphere. -/
theorem torusCurve_mem_sphere (p q : ℤ) (k : ℕ) (t : ℝ) :
    torusCurve p q k t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  torusPoint.mem_sphere _ _ (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num)

/-- The components of a torus link have period `2π`. -/
theorem torusCurve_periodic (p q : ℤ) (k : ℕ) : Function.Periodic (torusCurve p q k) (2 * π) :=
  torusPoint.periodic_affine _ _ _ _ _ _

/-- The velocity of a component of a torus link vanishes nowhere. -/
theorem deriv_torusCurve_ne_zero {p q : ℤ} {k : ℕ} (hk : k < Int.gcd p q) (t : ℝ) :
    deriv (torusCurve p q k) t ≠ 0 := by
  have hd : 0 < Int.gcd p q := lt_of_le_of_lt (Nat.zero_le _) hk
  have h2 : (1 / √2 : ℝ) ≠ 0 := by positivity
  refine torusPoint.deriv_affine_ne_zero h2 h2 ?_ _ _ t
  by_contra hcon
  rw [not_or, not_not, not_not, Int.cast_eq_zero, Int.cast_eq_zero] at hcon
  have hc := isCoprime_div_gcd hd
  rw [hcon.1, hcon.2, isCoprime_zero_left] at hc
  exact not_isUnit_zero hc

/-- Two parameters on components of a torus link have the same image only if the components
coincide and the parameters differ by a multiple of `2π`. -/
theorem torusCurve_injective {p q : ℤ} {j k : ℕ} (hj : j < Int.gcd p q) (hk : k < Int.gcd p q)
    {s t : ℝ} (h : torusCurve p q j s = torusCurve p q k t) :
    j = k ∧ ∃ i : ℤ, s - t = i * (2 * π) := by
  have hd : 0 < Int.gcd p q := lt_of_le_of_lt (Nat.zero_le _) hj
  have h2 : (1 / √2 : ℝ) ≠ 0 := by positivity
  obtain ⟨h₁, h₂⟩ := torusPoint.eq_iff.1 h
  obtain ⟨m, hm⟩ := h₁.resolve_left h2
  obtain ⟨n, hn⟩ := h₂.resolve_left h2
  exact torusLines_injective (isCoprime_div_gcd hd) isCoprime_one_left hj hk (div_gcd_mul_step hd)
    ⟨m, by rw [← hm]; ring⟩ ⟨n, by rw [← hn]; ring⟩

/-- The torus link `T(p, q)` in the 3-sphere, for integers `p` and `q`.  For `p`, `q` not both zero
it is the link on the Clifford torus `|z₁| = |z₂| = 1/√2` of `S³ ⊂ ℂ² = ℝ⁴` formed by the points
with `(√2 z₁)^p = (√2 z₂)^q`.  It has `gcd(p, q)` components; the `k`-th one is the closed curve
`torusCurve p q k`, which winds `q / gcd(p, q)` times in the angle of `z₁` and `p / gcd(p, q)`
times in the angle of `z₂`.  All components are oriented by increasing parameter, positive `p`, `q`
give the positive link of the singularity `z₁^p = z₂^q`, and `T(0, 0)` is the empty link. -/
def torusLink (p q : ℤ) :
    Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Int.gcd p q) :=
  Link.ofSphereCurve (fun k => torusCurve p q k) (fun k => contDiff_torusCurve p q k)
    (fun k => torusCurve_mem_sphere p q k) (fun k => torusCurve_periodic p q k)
    (fun k => deriv_torusCurve_ne_zero k.isLt)
    (fun i j _ _ h => ⟨Fin.ext (torusCurve_injective i.isLt j.isLt h).1,
      (torusCurve_injective i.isLt j.isLt h).2⟩)

/-- The torus knot `T(p, q)` in the 3-sphere, for coprime integers `p` and `q`: the only
component of the torus link `T(p, q)`, that is, the closed curve `t ↦ (e^{iqt}, e^{ipt}) / √2` on
the Clifford torus of `S³ ⊂ ℂ²`.

See more: purcell-hyperbolic-knot-theory p.164
Convention: drawn on the Clifford torus `|z₁| = |z₂| = 1/√2`; for `p, q ≠ 0` it meets the meridian `z₂ = 1/√2` of the solid torus `|z₁| ≤ 1/√2` in `|p|` points and the longitude `z₁ = 1/√2` in `|q|` points; positive `p`, `q` give the right-handed knot; unknots (`p` or `q` equal to `±1`) are allowed. -/
def torusKnot (p q : ℤ) (h : Int.gcd p q = 1) :
    Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  (torusLink p q).component ⟨0, h ▸ Nat.one_pos⟩

end Knot
