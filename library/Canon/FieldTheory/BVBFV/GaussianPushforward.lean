/-
The fibre BV integral of a half-density over a Lagrangian subspace, for a quadratic exponent.
-/
import Canon.FieldTheory.BVBFV.OddSymplectic
import Canon.LinearAlgebra.Matrix.Inertia
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Fibre BV integrals with a quadratic exponent

Let `(V, b)` be odd symplectic, `Φ : V₀ → V` a map preserving the forms, and `L` a Lagrangian
subspace of the orthogonal of the image.  A half-density on `V` restricts to `V₀` times `L` as a
half-density on `V₀` times a density on `L`, and is then integrated over `L`.  When the function
is `exp (i Q / ħ) g` with `Q` a nondegenerate quadratic form on `L` the integral is Gaussian, and
it is defined by Wick's rule.

For a basis `e` of `L` let `q r s` be the coefficient of `Q` at `(e r, e s)`.  The two-point value
of the coordinates is `iħ q⁻¹`, and the integral of `exp (i Q / ħ)` in these coordinates is, up to
sign, `(2πħ) ^ (m/2) e ^ (πiσ/4) / |det q₀| ^ (1/2)` times `(i/ħ) ^ (r/2) |det q₁| ^ (1/2)`, for
the blocks `q₀`, of size `m` and signature `σ`, and `q₁`, of size `r`, of even and of odd degree.

## Main definitions

* `BVBFV.gaussianNormalisation deg q ħ`: the Gaussian integral over a graded space.
* `BVBFV.gaussianExpectation deg q ħ g`: the value of Wick's rule.
* `BVBFV.IsLagrangianIn b L W`: `L` is a Lagrangian subspace of `W`.
* `BVBFV.IsPushforward b Φ L Q ħ Ψ Ψ₀`: the half-density `Ψ₀` is the fibre integral of `Ψ`.
-/

open Module
open scoped Matrix

universe u

noncomputable section

namespace BVBFV

/-- The Gaussian integral `∫ exp (i/ħ · ½ ∑ q r s t_r t_s)` over the graded space with
coordinates `t r` of degrees `deg r`: `(2πħ) ^ (m/2) e ^ (πiσ/4) / |det q₀| ^ (1/2)` for the block
`q₀` of even coordinates, `m` in number and of signature `σ`, times
`(i/ħ) ^ (r/2) |det q₁| ^ (1/2)` for the block `q₁` of the `r` odd ones.

For the exponent `∑ Λ i j · x i · y j` in conjugate pairs there is no phase, and the value is
`(2πħ) ^ (m/2) (i/ħ) ^ (r/2)` over the Berezinian of `Λ`.  This factor is the source's
`Ξ = ξ_M / (ξ_M₁ ξ_M₂)`; the source also writes it with `2πi` for `2πħ`, which is not that quotient.

See more: cmr-perturbative-quantum-gauge p.45
See more: cmr-perturbative-quantum-gauge p.38
See more: roberts-classical-6j-symbols p.12
See more: standard textbooks
Convention: `2πħ` as in the source's `ξ` (p. 38), not the `2πi` printed in `Ξ` (p. 45), with the phase of the signature; the whole integral, `Ξ` over the Berezinian; up to sign, of the Pfaffian the absolute value; meant for `ħ ≠ 0` and graded symmetric `q` with nondegenerate blocks, the odd one of even size. In full: the source differs with itself: it prints `Ξ` with `2πi` (p. 45), and as a quotient of its `ξ` (p. 38), which have `2πħ`; taken is `2πħ`, the value of the integral, with the phase of the signature; the whole integral, `Ξ` over the Berezinian; up to sign, as the source's partition functions and Berezin integrals of unoriented spaces are: of the Pfaffian the absolute value; meant for `ħ ≠ 0` and graded symmetric forms with nondegenerate blocks, the odd one then of even size. -/
def gaussianNormalisation {m : ℕ} (deg : Fin m → ℤ) (q : Matrix (Fin m) (Fin m) ℝ) (ħ : ℝ) : ℂ :=
  ((2 * Real.pi * ħ : ℝ) : ℂ) ^ ((Fintype.card {r // Even (deg r)} : ℂ) / 2) *
    Complex.exp (Complex.I * Real.pi / 4 *
      (Matrix.signature (q.submatrix (fun r : {r // Even (deg r)} => r.1) (fun r => r.1)) : ℂ)) *
    ((Real.sqrt |(q.submatrix (fun r : {r // Even (deg r)} => r.1) (fun r => r.1)).det|)⁻¹ : ℝ) *
    (Complex.I / ħ) ^ (Fintype.card {r // Odd (deg r)} / 2) *
    (Real.sqrt |(q.submatrix (fun r : {r // Odd (deg r)} => r.1) (fun r => r.1)).det| : ℝ)

/-- The space of lines with the given degrees. -/
def lineSpace {ι : Type} (deg : ι → ℤ) : GradedSpace.{0} where
  Index := ι
  space _ := ℝ
  degree := deg

/-- The quadratic function with coefficients `c * q r s` on the lines. -/
def lineQuadratic {m : ℕ} (deg : Fin m → ℤ) (q : Matrix (Fin m) (Fin m) ℝ) (c : ℂ)
    (W : GradedSpace.{0}) : List (W.prod (lineSpace deg)).Point → ℂ
  | [⟨Sum.inr r, x⟩, ⟨Sum.inr s, y⟩] => c * ((show ℝ from x) * (show ℝ from y) * q r s : ℝ)
  | _ => 0

/-- One Wick contraction: `∑ q⁻¹ r s g (e r :: e s :: l)`. -/
def contraction {m : ℕ} (deg : Fin m → ℤ) (q : Matrix (Fin m) (Fin m) ℝ) (W : GradedSpace.{0})
    (g : List (W.prod (lineSpace deg)).Point → ℂ) :
    List (W.prod (lineSpace deg)).Point → ℂ :=
  fun l => ∑ r, ∑ s, (q⁻¹ r s : ℂ) *
    g (⟨Sum.inr r, (1 : ℝ)⟩ :: ⟨Sum.inr s, (1 : ℝ)⟩ :: l)

/-- The term of order `k` in Wick's rule, on a list of parameters: `(iħ/2) ^ k / k! Cᵏ g`, for `C`
one contraction with `q⁻¹`. -/
def wickTerm {m : ℕ} (deg : Fin m → ℤ) (q : Matrix (Fin m) (Fin m) ℝ) (ħ : ℝ) (W : GradedSpace.{0})
    (g : List (W.prod (lineSpace deg)).Point → ℂ) (l : List W.Point) (k : ℕ) : ℂ :=
  (Complex.I * ħ / 2) ^ k / (k.factorial : ℂ) *
    (contraction deg q W)^[k] g (l.map fun x => ⟨Sum.inl x.1, x.2⟩)

/-- The Gaussian average of a formal function `g` of coordinates `t` on lines and of parameters:
`∑ₙ (iħ/2) ^ n / n! Cⁿ g` on lists of parameters, `C` one contraction with `q⁻¹`; the two-point
value is `iħ q⁻¹`.

See more: cmr-perturbative-quantum-gauge p.20
See more: standard textbooks
Convention: for the weight `exp (i q (t, t) / 2ħ)`; meant for graded symmetric, invertible `q`: the inverse of a singular one counts as zero, and the value is that of `g` at the origin; the value of the series for a number `ħ`, meant where it converges; it is zero otherwise. In full: for the weight `exp (i q (t, t) / 2ħ)`; the value of the series for a number `ħ`, meant where it converges; it is zero otherwise, by the rule for infinite sums; meant for invertible `q`: the inverse of a singular one counts as zero, and the value is that of `g` at the origin of the lines. -/
def gaussianExpectation {m : ℕ} (deg : Fin m → ℤ) (q : Matrix (Fin m) (Fin m) ℝ) (ħ : ℝ)
    (W : GradedSpace.{0}) (g : List (W.prod (lineSpace deg)).Point → ℂ) : List W.Point → ℂ :=
  fun l => ∑' k, wickTerm deg q ħ W g l k

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {V₀ : ℤ → Type} [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]

/-- The orthogonal of a graded subspace `W` for the form `b`: in degree `g` the vectors that pair
to zero with every `W h`.

See more: cmr-perturbative-quantum-gauge p.15
See more: standard textbooks
Convention: as `b` is symmetric, left and right orthogonals agree. -/
def orthogonal (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (W : ∀ g, Submodule ℝ (V g)) (g : ℤ) :
    Submodule ℝ (V g) :=
  ⨅ h, ⨅ w ∈ W h, LinearMap.ker ((b g h).flip w)

/-- The graded subspace `L` is **Lagrangian** in the graded subspace `W`: it lies in `W` and is
its own orthogonal there.

See more: cmr-perturbative-quantum-gauge p.15
See more: standard textbooks
Convention: linear subspaces with constant coefficients; meant for a symplectic `W`, on a degenerate one it gives the maximal isotropic subspaces. -/
def IsLagrangianIn (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (L W : ∀ g, Submodule ℝ (V g)) : Prop :=
  ∀ g, L g ≤ W g ∧ orthogonal b L g ⊓ W g = L g

/-- The linear map from a line to the multiples of a vector. -/
def fromLine {ι : Type} (deg : ι → ℤ) (r : (lineSpace deg).Index) {X : Type} [AddCommGroup X]
    [Module ℝ X] (x : X) : (lineSpace deg).space r →ₗ[ℝ] X :=
  LinearMap.toSpanSingleton ℝ X x

/-- The map `V₀ × B × lines → V × B` given by `Φ`, the identity and the vectors `e r`. -/
def fibreInclusion {B : GradedSpace.{0}} (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) {m : ℕ}
    (e : Fin m → Σ g, V g) :
    GradedMap (((GradedSpace.ofDegrees V₀).prod B).prod (lineSpace fun r => (e r).1))
      ((GradedSpace.ofDegrees V).prod B) 0 where
  components
    | Sum.inl (Sum.inl g) => [⟨Sum.inl g, Φ g.down⟩]
    | Sum.inl (Sum.inr i) => [⟨Sum.inr i, LinearMap.id (R := ℝ) (M := B.space i)⟩]
    | Sum.inr r => [⟨Sum.inl ⟨(e r).1⟩, fromLine (X := V (e r).1) (fun r => (e r).1) r (e r).2⟩]
  degree_eq i c hc := by
    rcases i with (_ | _) | _ <;> obtain rfl := List.mem_singleton.1 hc <;> exact (add_zero _).symm

/-- The function `Q` of two vectors is a graded symmetric bilinear form of even degree. -/
def IsEvenForm (Q : ∀ g h, V g → V h → ℝ) : Prop :=
  ∃ q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ, (∀ g h x y, Q g h x y = q g h x y) ∧
    ∀ g h x y, q g h x y = koszulSign ℝ g h * q h g y x ∧ (q g h x y ≠ 0 → Even (g + h))

/-- The half-density `Ψ₀` on `V₀` with values in functions of parameters `B` is the **fibre BV
integral** of the half-density `Ψ` on `V` over the Lagrangian `L`, for the quadratic exponent `Q`.
Here `b` makes `V` odd symplectic, `Φ` embeds `V₀` as a symplectic subspace, `L` is a Lagrangian
subspace of the orthogonal of the image, and `Q` is a graded symmetric form of even degree.  For
every graded basis `u` of `V₀` there are

* a basis `e` of `L` with `q r s = Q (e r, e s)` invertible, vectors `f` orthogonal to the image
  with `b (e r, f s) = δ`, and a graded basis `v` of `V` with members the `Φ u`, the `e` and the
  `f`;
* a formal function `g` with the restriction of `Ψ v` to `V₀ × B × L` equal to
  `exp (i Q / ħ) g`, for which the series of Wick's rule converges on each list of parameters,

such that `Ψ₀ u` is the Gaussian normalisation times the Gaussian average of `g`.  The value does
not depend on these choices, so there is at most one `Ψ₀`.  A linear term in the exponent, that is
a critical point of the action away from the origin, is allowed, as a part of `g`.

See more: cmr-perturbative-quantum-gauge p.18
See more: cmr-perturbative-quantum-gauge p.45
Convention: linear fibre, quadratic exponent, the integral defined by Wick's rule and taken up to sign; functions of `B` for half-densities; meant for `ħ ≠ 0`, as in the source: for `ħ = 0` the quotient `i / ħ` counts as zero; `Ψ (Φ u, e, f)` is the value of the density on `L` times the half-density on `V₀`. -/
def IsPushforward {B : GradedSpace.{0}} (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ)
    (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) (L : ∀ g, Submodule ℝ (V g))
    (Q : ∀ g h, V g → V h → ℝ) (ħ : ℝ)
    (Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → ℂ)
    (Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ) : Prop :=
  IsOddSymplectic b ∧ IsOddSymplectic (fun g h => (b g h).compl₁₂ (Φ g) (Φ h)) ∧
  IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k)) ∧
  IsEvenForm Q ∧ IsHalfDensity Ψ ∧ (∀ v, Ψ v ∈ formalFunctions _ ℂ) ∧
  ∀ u : GradedBasis V₀, ∃ (m : ℕ) (e f : Fin m → Σ g, V g) (v : GradedBasis V)
    (g : List (((GradedSpace.ofDegrees V₀).prod B).prod
      (lineSpace fun r => (e r).1)).Point → ℂ),
    let q : Matrix (Fin m) (Fin m) ℝ := fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2
    (∀ r, (e r).2 ∈ L (e r).1) ∧
    (∀ k, Submodule.span ℝ {x : V k | ∃ r, e r = ⟨k, x⟩} = L k) ∧
    (∀ r, (f r).2 ∈ orthogonal b (fun k => LinearMap.range (Φ k)) (f r).1) ∧
    (∀ r s, b (e r).1 (f s).1 (e r).2 (f s).2 = if r = s then 1 else 0) ∧
    (∀ k x, x ∈ Set.range (v k) ↔
      (∃ i, x = Φ k (u k i)) ∨ (∃ r, e r = ⟨k, x⟩) ∨ ∃ r, f r = ⟨k, x⟩) ∧
    q.det ≠ 0 ∧
    g ∈ formalFunctions (((GradedSpace.ofDegrees V₀).prod B).prod
      (lineSpace fun r => (e r).1)) ℂ ∧
    comap (fibreInclusion Φ e) (Ψ v) =
      mul (exp (lineQuadratic (fun r => (e r).1) q (Complex.I / ħ) _)) g ∧
    (∀ l, Summable (wickTerm (fun r => (e r).1) q ħ _ g l)) ∧
    Ψ₀ u = gaussianNormalisation (fun r => (e r).1) q ħ •
      gaussianExpectation (fun r => (e r).1) q ħ _ g

end BVBFV
