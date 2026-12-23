import Canon.Analysis.Complex.TopologicalRecursion.PrimeForm
import Mathlib.Topology.Compactification.OnePoint.Basic

open Complex Set
open scoped Real

noncomputable section

variable {g : ℕ}

/-- A symplectic basis of `H` for the pairing `ω`: the family `A_1, …, A_g, B_1, …, B_g` is a
`ℤ`-basis of `H` with `ω(A_i, A_j) = 0`, `ω(B_i, B_j) = 0` and `ω(A_i, B_j) = δ_ij`. For
`H = H₁(Σ; ℤ)` of a closed oriented genus-`g` surface and `ω` its intersection form this is a
canonical homology basis (a marking) of `Σ`. In genus zero the empty family is a symplectic basis
exactly when `H = 0`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §7.1, eq. (7.3), Figure 11.
See more: eynard-orantin-topological-recursion, §3.1.3, unnumbered, eq. (3-6).
Catalogue: qt-def-canonical-homology-basis-symplectic-basis-for-h-1-of-a-surfa. -/
structure IsSymplecticBasis {H : Type*} [AddCommGroup H] (ω : H →+ H →+ ℤ) (A B : Fin g → H) :
    Prop where
  /-- The `A_i` and `B_i` together are linearly independent over `ℤ`. -/
  linearIndependent : LinearIndependent ℤ (Sum.elim A B)
  /-- The `A_i` and `B_i` together span `H`. -/
  span_eq_top : Submodule.span ℤ (range (Sum.elim A B)) = ⊤
  /-- `A_i · A_j = 0`. -/
  pairing_A_A : ∀ i j, ω (A i) (A j) = 0
  /-- `B_i · B_j = 0`. -/
  pairing_B_B : ∀ i j, ω (B i) (B j) = 0
  /-- `A_i · B_j = δ_ij`. -/
  pairing_A_B : ∀ i j, ω (A i) (B j) = if i = j then 1 else 0

/-- The Jacobi theta function with characteristics `α, β ∈ ℝ`,
`ϑ[α; β](z | τ) = Σ_{n ∈ ℤ + α} exp(iπ n² τ + 2πi n (z + β))`, the sum over the coset `ℤ + α`
written as `n + α` for `n ∈ ℤ`. For `α = β = 0` it is Mathlib's `jacobiTheta₂ z τ`; for
`α = b/2`, `β = a/2` with `a, b ∈ ℤ` it is `riemannThetaChar` in genus one. Off the upper half
plane the series may diverge and `tsum` returns `0`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (6.52), p. 103.
Catalogue: qt-def-jacobi-theta-function-with-characteristics. -/
def jacobiThetaChar (α β : ℝ) (z τ : ℂ) : ℂ :=
  ∑' n : ℤ, cexp (π * I * ((n : ℂ) + α) ^ 2 * τ + 2 * π * I * ((n : ℂ) + α) * (z + β))

namespace RiemannSurface

open TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The period matrix `τ = Π_B Π_A⁻¹` of the one-forms `ω_1, …, ω_g` on the cycles `A_i, B_i`,
where `(Π_A)_ij = ∮_{A_i} ω_j` and `(Π_B)_ij = ∮_{B_i} ω_j`. When `ω` is the basis of holomorphic
forms normalized by `∮_{A_i} ω_j = δ_ij` (so `Π_A = 1`) this is `τ_ij = ∮_{B_i} ω_j`; for any other
basis of holomorphic forms it is the period matrix of the normalized basis `ω Π_A⁻¹`. If `Π_A` is
singular (never the case for a basis of holomorphic forms and a canonical homology basis) `Π_A⁻¹`
is Mathlib's junk value `0`. In genus zero it is the empty matrix.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §7.1, eq. (7.4).
See more: eynard-orantin-topological-recursion, §3.1.3, unnumbered, eq. (3-8).
Catalogue: qt-def-period-matrix. -/
def periodMatrix (A B : Fin g → ℝ → X) (ω : Fin g → X → ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of (fun i j => integralAlong (ω j) (B i)) *
    (Matrix.of fun i j => integralAlong (ω j) (A i))⁻¹

variable {n : ℕ}

/-- The affine chart `{(z, w) ∈ ℂ² : w² = ∏_{i=1}^{2n} (z - z_i)}` of the hyperelliptic curve `Σ̃`
branched at `2n` distinct points `z_i` (the twist-field positions); `(z, w) ↦ z` exhibits it as a
double cover of `ℂ` branched exactly at the `z_i`. It is `Σ̃` (`CompactHyperellipticCurve`) with
its two points over `z = ∞` removed. The product is taken unsquared: squaring it gives a reducible, unbranched curve (see the module header).
For `n = 0` it is `w² = 1`, two disjoint copies of `ℂ`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.76), pp. 135-136.
Catalogue: qt-con-hyperelliptic-curve-branched-at-2n-points. -/
def hyperellipticCurve (zs : Fin (2 * n) ↪ ℂ) : Set (ℂ × ℂ) :=
  {p | p.2 ^ 2 = ∏ i, (p.1 - zs i)}

/-- The sheet involution `t(z, w) = (z, -w)` of the hyperelliptic curve `w² = ∏ (z - z_i)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.76), pp. 135-136.
Catalogue: qt-con-hyperelliptic-curve-branched-at-2n-points. -/
def hyperellipticInvolution (zs : Fin (2 * n) ↪ ℂ) (p : hyperellipticCurve zs) :
    hyperellipticCurve zs :=
  ⟨(p.1.1, -p.1.2), (neg_sq p.1.2).trans p.2⟩

/-- The chart at infinity `{(u, v) ∈ ℂ² : v² = ∏_{i=1}^{2n} (1 - z_i u)}` of the hyperelliptic
curve, with `u = 1/z` and `v = w/zⁿ`. Its points `(0, ±1)` are the two points of `Σ̃` over
`z = ∞`, which are not branch points since `2n` is even.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.76), pp. 135-136.
Catalogue: qt-con-hyperelliptic-curve-branched-at-2n-points. -/
def hyperellipticCurveAtInfinity (zs : Fin (2 * n) ↪ ℂ) : Set (ℂ × ℂ) :=
  {q | q.2 ^ 2 = ∏ i, (1 - zs i * q.1)}

/-- The gluing relation of the two charts of the hyperelliptic curve: a point `(z, w)` of the
affine chart is identified with the point `(u, v)` of the chart at infinity when `z u = 1` and
`v = w uⁿ`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.76), pp. 135-136.
Catalogue: qt-con-hyperelliptic-curve-branched-at-2n-points. -/
def HyperellipticGlue (zs : Fin (2 * n) ↪ ℂ) :
    hyperellipticCurve zs ⊕ hyperellipticCurveAtInfinity zs →
      hyperellipticCurve zs ⊕ hyperellipticCurveAtInfinity zs → Prop
  | .inl p, .inr q => p.1.1 * q.1.1 = 1 ∧ q.1.2 = p.1.2 * q.1.1 ^ n
  | _, _ => False

/-- The hyperelliptic curve `Σ̃` branched at `2n` distinct points `z_i`, as its underlying compact
topological surface: the affine chart `w² = ∏ (z - z_i)` and the chart at infinity
`v² = ∏ (1 - z_i u)` glued along `z u = 1`, `v = w uⁿ`, as a quotient of their disjoint union with
the quotient topology. Its complex structure (which makes it the compact Riemann surface of the
source) is not yet declared: there is no `ChartedSpace ℂ` instance. For `n ≥ 1` it has genus
`n - 1`; for `n = 0` it is two disjoint spheres. The projection `compactHyperellipticProjection`
to `z ∈ ℂ ∪ {∞}` is a double cover of the sphere branched exactly at the `z_i`; for `n = 1` `Σ̃`
is itself a sphere.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.76), pp. 135-136.
Catalogue: qt-con-hyperelliptic-curve-branched-at-2n-points. -/
def CompactHyperellipticCurve (zs : Fin (2 * n) ↪ ℂ) : Type :=
  Quot (HyperellipticGlue zs)

/-- The quotient topology on the hyperelliptic curve `Σ̃`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.76), pp. 135-136.
Catalogue: qt-con-hyperelliptic-curve-branched-at-2n-points. -/
instance (zs : Fin (2 * n) ↪ ℂ) : TopologicalSpace (CompactHyperellipticCurve zs) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- A point of the affine chart as a point of the hyperelliptic curve `Σ̃`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.76), pp. 135-136.
Catalogue: qt-con-hyperelliptic-curve-branched-at-2n-points. -/
def CompactHyperellipticCurve.ofAffine (zs : Fin (2 * n) ↪ ℂ) (p : hyperellipticCurve zs) :
    CompactHyperellipticCurve zs :=
  Quot.mk _ (.inl p)

/-- A point of the chart at infinity as a point of the hyperelliptic curve `Σ̃`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.76), pp. 135-136.
Catalogue: qt-con-hyperelliptic-curve-branched-at-2n-points. -/
def CompactHyperellipticCurve.ofInfinity (zs : Fin (2 * n) ↪ ℂ)
    (q : hyperellipticCurveAtInfinity zs) : CompactHyperellipticCurve zs :=
  Quot.mk _ (.inr q)

open Classical in
/-- The sheet involution `t` of the hyperelliptic curve `Σ̃`: `(z, w) ↦ (z, -w)` on the affine
chart (`hyperellipticInvolution`) and `(u, v) ↦ (u, -v)` at the two points `u = 0` over `z = ∞`,
which it exchanges. A point `(u, v)` of the chart at infinity glued to a point `(z, w)` of the
affine chart (that is, `u ≠ 0`) is sent to the image of `(z, w)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.76), pp. 135-136.
Catalogue: qt-con-hyperelliptic-curve-branched-at-2n-points. -/
def compactHyperellipticInvolution (zs : Fin (2 * n) ↪ ℂ) :
    CompactHyperellipticCurve zs → CompactHyperellipticCurve zs :=
  Quot.lift
    (Sum.elim (fun p => .ofAffine zs (hyperellipticInvolution zs p)) fun q =>
      if h : ∃ p, HyperellipticGlue zs (.inl p) (.inr q) then
        .ofAffine zs (hyperellipticInvolution zs h.choose)
      else .ofInfinity zs ⟨(q.1.1, -q.1.2), (neg_sq q.1.2).trans q.2⟩)
    (by
      rintro (p | q) (p' | q') h
      · exact h.elim
      · have hex : ∃ p, HyperellipticGlue zs (.inl p) (.inr q') := ⟨p, h⟩
        obtain ⟨h1, h2⟩ : hex.choose.1.1 * q'.1.1 = 1 ∧ q'.1.2 = hex.choose.1.2 * q'.1.1 ^ n :=
          hex.choose_spec
        obtain ⟨h1', h2'⟩ : p.1.1 * q'.1.1 = 1 ∧ q'.1.2 = p.1.2 * q'.1.1 ^ n := h
        have hu : q'.1.1 ≠ 0 := right_ne_zero_of_mul_eq_one h1'
        have hp : hex.choose = p := Subtype.ext (Prod.ext
          ((eq_inv_of_mul_eq_one_left h1).trans (eq_inv_of_mul_eq_one_left h1').symm)
          (mul_right_cancel₀ (pow_ne_zero n hu) (h2.symm.trans h2')))
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [dif_pos hex, hp]
      · exact h.elim
      · exact h.elim)

open Classical in
/-- The double-cover projection `Σ̃ → ℂ ∪ {∞}` of the hyperelliptic curve onto the Riemann sphere
`OnePoint ℂ`: `(z, w) ↦ z` on the affine chart, and on the chart at infinity `(u, v) ↦ u⁻¹` for
`u ≠ 0` and `(0, v) ↦ ∞`. It is invariant under the sheet involution and branched exactly over the
`z_i`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.76), pp. 135-136.
Catalogue: qt-con-hyperelliptic-curve-branched-at-2n-points. -/
def compactHyperellipticProjection (zs : Fin (2 * n) ↪ ℂ) :
    CompactHyperellipticCurve zs → OnePoint ℂ :=
  Quot.lift
    (Sum.elim (fun p => (p.1.1 : OnePoint ℂ)) fun q =>
      if q.1.1 = 0 then OnePoint.infty else ((q.1.1⁻¹ : ℂ) : OnePoint ℂ))
    (by
      rintro (p | q) (p' | q') h
      · exact h.elim
      · obtain ⟨h1, -⟩ : p.1.1 * q'.1.1 = 1 ∧ q'.1.2 = p.1.2 * q'.1.1 ^ n := h
        have hu : q'.1.1 ≠ 0 := right_ne_zero_of_mul_eq_one h1
        simp only [Sum.elim_inl, Sum.elim_inr, if_neg hu]
        rw [eq_inv_of_mul_eq_one_left h1]
      · exact h.elim
      · exact h.elim)

/-- The period `∫_γ z^j dz / w = ∫_0^1 z(γ t)^j w(γ t)⁻¹ (z ∘ γ)'(t) dt` of the monomial
differential `z^j dz / w` along a path `γ` on the hyperelliptic curve (read on `[0, 1]`). At a
branch point `w = 0` the integrand takes the junk value `0`; cycles avoiding the branch points
are unaffected.
Declared for every `j : ℕ` and every function `γ`. The source's (7.80) has the forms
`z^{j-1} dz / y` for `j = 1, …, n - 1` only (Lean `j ≤ n - 2`): the forms holomorphic on the
compact curve. For larger `j` the body is the same integral, of a form with poles over
`z = ∞`, outside the sum of (7.80). For a `γ` that is not differentiable, or whose
integrand is not integrable, the body takes the junk values of `deriv` and of the interval
integral.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.80), p. 136.
Catalogue: qt-def-matrix-m-relating-canonical-one-forms-to-the-monomial-basis. -/
def hyperellipticMonomialPeriod (zs : Fin (2 * n) ↪ ℂ) (j : ℕ) (γ : ℝ → hyperellipticCurve zs) :
    ℂ :=
  ∫ t in (0 : ℝ)..1, (γ t).1.1 ^ j / (γ t).1.2 * deriv (fun s => (γ s).1.1) t

/-- The matrix `M` with `ω_i = Σ_{j=1}^{n-1} M_ij z^{j-1} dz / y` for the basis `ω_i` of holomorphic
forms on the genus-`(n-1)` hyperelliptic curve normalized on the `A`-cycles `A_1, …, A_{n-1}`:
`M = (P⁻¹)ᵀ` with `P_kj = ∮_{A_k} z^{j-1} dz / y` (indices from `0` here, so `z^j`), since
`∮_{A_k} ω_i = (P Mᵀ)_ki = δ_ki`. If `P` is singular (never for the monomial basis on a canonical
homology basis) `P⁻¹` is Mathlib's junk value `0`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.80), p. 136.
Catalogue: qt-def-matrix-m-relating-canonical-one-forms-to-the-monomial-basis. -/
def hyperellipticNormalizingMatrix (zs : Fin (2 * n) ↪ ℂ)
    (A : Fin (n - 1) → ℝ → hyperellipticCurve zs) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ :=
  Matrix.transpose (Matrix.of fun k j : Fin (n - 1) => hyperellipticMonomialPeriod zs j (A k))⁻¹

end RiemannSurface
