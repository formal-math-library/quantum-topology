import Canon.Geometry.Manifold.Teichmuller.Basic
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Sheaves.LocalPredicate

open MeasureTheory Polynomial UpperHalfPlane LieAlgebra.SpecialLinear
open scoped MatrixGroups ComplexConjugate

noncomputable section

namespace LieAlgebra.SpecialLinear

/-- `sl(2, ℂ)` as quadratic vector fields on `ℂP¹`: `A = (a b; c d)` is the field
`ρ(A) = (c z² + (d - a) z - b) ∂/∂z`, the derivative at `t = 0` of `f ↦ f ∘ exp(-tA)` for the Möbius
action, so that `ρ` is a Lie algebra homomorphism for `[p ∂, q ∂] = (p q' - p' q) ∂`; the field is
recorded by its coefficient polynomial in the affine chart. `ρ` maps `sl(2, ℝ)` onto the real fields
`(a z² + b z + c) ∂/∂z`, and `sl(2, ℂ)` isomorphically onto the fields of degree `≤ 2`.
See more: goldman-symplectic-nature, §2.3, unnumbered.
Catalogue: qt-con-sl-2-represented-by-quadratic-vector-fields-on-the-line-riem. -/
def quadraticVectorField : sl (Fin 2) ℂ →ₗ[ℂ] ℂ[X] where
  toFun A := C ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * X ^ 2 +
    C ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 - (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * X -
    C ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
  map_add' A B := by simp; ring
  map_smul' c A := by simp [smul_eq_C_mul]; ring

/-- The sheaf `𝒫(𝔤^ℂ)` of germs of quadratic vector fields, on the affine chart `ℂ ⊆ ℂP¹`: over
an open `U`, the coefficient functions `f : U → ℂ` of fields `f ∂/∂z` that near every point agree
with one `ρ(A)`, `A ∈ sl(2, ℂ)` (the sheafification of the presheaf of fields that are a single
`ρ(A)` on all of `U`).
See more: Goldman, §2.3, unnumbered.
Catalogue: qt-def-sheaf-of-germs-of-quadratic-vector-fields. -/
def quadraticVectorFieldSheaf : TopCat.Sheaf (Type) (TopCat.of ℂ) :=
  TopCat.subsheafToTypes (TopCat.PrelocalPredicate.sheafify (X := TopCat.of ℂ) (T := fun _ => ℂ)
    { pred := fun {U} f => ∃ A : sl (Fin 2) ℂ, ∀ x : U, f x = (quadraticVectorField A).eval x.1
      res := fun _ _ ⟨A, h⟩ => ⟨A, fun _ => h _⟩ })

/-- The tautological section `Z` of `(𝔤^ℂ_{Ad})* ⊗ 𝒳⁻¹` at `z`: `A ↦` the value at `z` of the field
`ρ(A)`, i.e. the canonical sheaf map `𝒫(𝔤^ℂ) → 𝒪(𝒳⁻¹)` sending a germ to its value as a tangent
vector. In the basis dual to `{z² ∂, z ∂, ∂}` it is the column `(z², z, 1)`.
See more: goldman-symplectic-nature, §2.3, unnumbered.
Catalogue: qt-con-canonical-sheaf-homomorphism-tautological-section-z. -/
def tautologicalSection (z : ℂ) : Module.Dual ℂ (sl (Fin 2) ℂ) :=
  Polynomial.leval z ∘ₗ quadraticVectorField

end LieAlgebra.SpecialLinear

namespace Matrix.GeneralLinearGroup

/-- The adjoint action `X ↦ g X g⁻¹` of `GL(2, ℝ)` on `sl(2, ℂ)` (through `GL(2, ℝ) → GL(2, ℂ)`):
along `π → Γ ≤ GL(2, ℝ)` it is the `π`-module `𝔤^ℂ_{Ad}`, whose dual `(𝔤^ℂ)*` carries the period
cocycles.
See more: goldman-symplectic-nature, §2.3, unnumbered.
Catalogue: qt-con-sl-2-represented-by-quadratic-vector-fields-on-the-line-riem. -/
def complexAdSl2 : Representation ℂ (GL (Fin 2) ℝ) (sl (Fin 2) ℂ) where
  toFun g :=
    { toFun := fun X => ⟨(map Complex.ofRealHom g : Matrix (Fin 2) (Fin 2) ℂ) * X *
          ((map Complex.ofRealHom g)⁻¹ : GL (Fin 2) ℂ),
        show Matrix.traceLinearMap (Fin 2) ℂ ℂ _ = 0 by
          rw [Matrix.traceLinearMap_apply, Matrix.trace_units_conj]; exact X.2⟩
      map_add' := fun X Y => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c X => Subtype.ext (by simp) }
  map_one' := LinearMap.ext fun X => Subtype.ext (by simp)
  map_mul' g h := LinearMap.ext fun X => Subtype.ext (by simp [Matrix.mul_assoc])

end Matrix.GeneralLinearGroup

namespace UpperHalfPlane

/-- The `(𝔤^ℂ)*`-valued `(1, 0)`-form `Z · Ξ = ξ(z) (z², z, 1) dz` on `ℍ` attached to the lift
`ξ(z) dz²` of a quadratic differential `Ξ` (its coefficient of `dz` at `z`); it is `Γ`-invariant for
the coadjoint action when `ξ` has weight 4, while `(z², z, 1) dz` alone is not.
See more: goldman-symplectic-nature, §2.4, unnumbered.
Catalogue: qt-con-the-1-0-form-z-xi-attached-to-a-quadratic-differential. -/
def eichlerForm (ξ : ℍ → ℂ) (z : ℍ) : Module.Dual ℂ (sl (Fin 2) ℂ) :=
  ξ z • tautologicalSection z

/-- The primitive `l(z) = ∫_{z₀}^{z} Z · Ξ` of the form `Z · Ξ`, along the segment `[z₀, z] ⊆ ℍ`:
componentwise `(∫ ξ(w) w² dw, ∫ ξ(w) w dw, ∫ ξ(w) dw)` in the basis dual to `{z² ∂, z ∂, ∂}`.
See more: goldman-symplectic-nature, §2.4, unnumbered.
Catalogue: qt-con-period-map-period-cocycle-associated-to-an-automorphic-form. -/
def eichlerIntegral (ξ : ℍ → ℂ) (z₀ z : ℍ) : Module.Dual ℂ (sl (Fin 2) ℂ) :=
  ∑ k : Fin 3, (∫ᶜ w in Path.segment (z₀ : ℂ) (z : ℂ),
    (ξ (ofComplex w) * w ^ (k : ℕ)) • ContinuousLinearMap.id ℂ ℂ) •
      (Polynomial.lcoeff ℂ k ∘ₗ quadraticVectorField)

/-- The period cocycle `u_Ξ(γ) = l(γ z) - γ · l(z)` of `Ξ`, `γ` acting on `(𝔤^ℂ)*` coadjointly, at
`z = z₀` as in the source.
See more: goldman-symplectic-nature, §2.4, unnumbered.
Catalogue: qt-con-period-map-period-cocycle-associated-to-an-automorphic-form. -/
def periodCocycle (ξ : ℍ → ℂ) (z₀ : ℍ) (γ : GL (Fin 2) ℝ) : Module.Dual ℂ (sl (Fin 2) ℂ) :=
  eichlerIntegral ξ z₀ (γ • z₀) -
    Matrix.GeneralLinearGroup.complexAdSl2.dual γ (eichlerIntegral ξ z₀ z₀)

end UpperHalfPlane

namespace CuspForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)}

/-- The Weil–Petersson Hermitian product `⟨Ξ, Ψ⟩ = ∫_X ξ(z) ψ̄(z) y² dx dy` of two (integrable)
holomorphic quadratic differentials on `ℍ/Γ`, over a fundamental domain `X` of the image of `Γ`
in `PGL(2, ℝ)` (the group acting effectively on `ℍ`, so `-1 ∈ Γ` is allowed): the integral of
Mathlib's Petersson integrand `ψ̄ ξ y⁴` (conjugate-linear in its first slot, the source in its
second) against the invariant measure `dx dy / y²` of `ℍ`.
See more: goldman-symplectic-nature, §2.2, unnumbered.
Catalogue: qt-def-weil-petersson-metric-petersson-inner-product-on-holomorphic. -/
def weilPeterssonProduct [Γ.HasDetOne] (X : {X : Set ℍ // IsFundamentalDomain
      (Γ.map (Matrix.ProjGenLinGroup.mk : GL (Fin 2) ℝ →* PGL(2, ℝ))) X})
    (ξ ψ : CuspForm Γ 4) : ℂ :=
  ∫ τ in X.1, petersson 4 ψ ξ τ

/-- The harmonic Beltrami differential `μ_Ξ` dual to `Ξ` under the Weil–Petersson pairing: for every
quadratic differential `Ψ` the integral of the contraction `Ψ · μ_Ξ` over `ℍ/Γ` is `⟨Ψ, Ξ⟩`.  It is
`μ_Ξ = -¼ Ξ̄ · (dA)⁻¹`, given by its coefficient `(i/2) ξ̄(z) y²` of `dz̄ ⊗ ∂/∂z`, with
`y² = (dA)⁻¹(dx, dy)` the Poincaré bivector.  It is a `(-1, 1)`-form on `ℍ/Γ`:
`μ(γz) γ̄'(z) / γ'(z) = μ(z)`.
See more: goldman-symplectic-nature, §2.2, unnumbered.
Catalogue: qt-def-harmonic-beltrami-differential.
Convention: the text of the source at hand has the factors -4 and 2i in place of -¼ and i/2; they contradict each other and the duality that the source states, which fixes the factor. -/
def harmonicBeltrami [Γ.HasDetOne] (ξ : CuspForm Γ 4) (z : ℍ) : ℂ :=
  Complex.I / 2 * conj (ξ z) * (poincareBivector z Complex.reLm Complex.imLm : ℝ)

end CuspForm
