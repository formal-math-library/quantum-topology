/-
Chern classes with complex coefficients.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford

/-!
# Chern classes

Grothendieck's definition of the Chern classes of a complex vector bundle `V` over `B`, for
cohomology with complex coefficients.  The definition also covers a vector bundle over an orbifold
with coarse space `B`: then the fibre of `V` over a point is the quotient of a vector space by a
finite group.

The lines in the fibres of `V ⊕ ℂ` form a space `P(V ⊕ ℂ)`, which contains `V` as the complement of
the divisor at infinity.  The class `ζ` of this divisor is the Chern class of `𝒪(1)`, and the Chern
classes of `V` are the coefficients of the relation `∑ c_j ζ^{r + 1 - j} = 0`.

## Main definitions

* `ProjectiveCompletion V`: the space `P(V ⊕ ℂ)`.
* `ProjectiveCompletion.IsInfinityClass`: the class of the divisor at infinity.
* `IsOrbibundleChart`: charts of complex vector bundles over spaces and orbifolds.
* `IsComplexOrbibundle`: complex vector bundles over spaces and orbifolds.
* `IsChernClasses`: the Chern classes of a complex vector bundle.
-/

universe u

open AlgebraicTopology ModuliIntersectionData

noncomputable section

variable {V B : Type u} [MulAction ℂ V]

variable (V) in
/-- The lines in the fibres of `V ⊕ ℂ`, for a complex vector bundle with total space `V`: the pairs
of a vector and a number, not both zero, up to a common factor.  A vector `x` is zero when
`0 • x = x`. -/
def ProjectiveCompletion : Type u :=
  Quot fun p q : {p : V × ℂ // (0 : ℂ) • p.1 ≠ p.1 ∨ p.2 ≠ 0} =>
    ∃ a : ℂ, a ≠ 0 ∧ a • p.1.1 = q.1.1 ∧ a * p.1.2 = q.1.2

namespace ProjectiveCompletion

/-- The line through a vector and a number, not both zero. -/
def mk (x : V) (t : ℂ) (h : (0 : ℂ) • x ≠ x ∨ t ≠ 0) : ProjectiveCompletion V :=
  Quot.mk _ ⟨(x, t), h⟩

variable (V) in
/-- The vectors `x` as the lines through `(x, 1)`: the complement of the divisor at infinity. -/
def finitePart : Set (ProjectiveCompletion V) :=
  Set.range fun x : V => mk x 1 (Or.inr one_ne_zero)

variable [TopologicalSpace V]

instance : TopologicalSpace (ProjectiveCompletion V) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The class `ζ` of degree two is the **class of the divisor at infinity**: it is given by a
cocycle that vanishes on the simplices of the finite part, and whose value is one on the small
positive simplices around `0` in each disc of lines through `(x, t)`, `|t| < 1`, for a vector
`x ≠ 0`. -/
def IsInfinityClass (ζ : ComplexCohomology (ProjectiveCompletion V)) : Prop :=
  ∃ u : singularCocyclesB ℂ (ProjectiveCompletion V) ℂ (2 * 1),
    ComplexCohomology.of _ (Submodule.Quotient.mk u) = ζ ∧
    u.1 ∈ relativeCochains ℂ (ProjectiveCompletion V) ℂ (finitePart V) (2 * 1) ∧
    ∀ (x : V) (hx : (0 : ℂ) • x ≠ x) (p) (s), IsPositiveSimplexAtZero p →
      IsAffineSimplex (fun t => mk x (t.1 0) (Or.inl hx)) p s → u.1 s = 1

end ProjectiveCompletion

variable [TopologicalSpace V] [TopologicalSpace B]

/-- The maps `φ : U → B` and `ψ : U × ℂ^r → V` are a **chart** of `p : V → B`: they cover an open
part of `V → B`, which is the quotient of the trivial bundle `U × ℂ^r → U` by a finite group that
acts on `U` and linearly on `ℂ^r`. -/
def IsOrbibundleChart (p : C(V, B)) {U : Type} [TopologicalSpace U] {r : ℕ} (φ : C(U, B))
    (ψ : C(U × (Fin r → ℂ), V)) : Prop :=
  IsOpenMap φ ∧ IsOpenMap ψ ∧ Set.range ψ = p ⁻¹' Set.range φ ∧
    (∀ u y, p (ψ (u, y)) = φ u) ∧ (∀ (a : ℂ) u y, ψ (u, a • y) = a • ψ (u, y)) ∧
      ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : MulAction G U) (_ : ContinuousConstSMul G U)
        (ρ : G →* Module.End ℂ (Fin r → ℂ)), (∀ u v, φ u = φ v ↔ ∃ g : G, g • u = v) ∧
          ∀ u v y z, ψ (u, y) = ψ (v, z) ↔ ∃ g : G, g • u = v ∧ ρ g y = z

/-- The map `p : V → B` is a **complex vector bundle** of rank `r` over `B`, or over an orbifold
with coarse space `B`: each point of `B` lies in a chart over a Hausdorff space, and the coordinates
of a fibre in two charts differ by a linear map. -/
def IsComplexOrbibundle (p : C(V, B)) (r : ℕ) : Prop :=
  ∃ (U : B → Type) (_ : ∀ b, TopologicalSpace (U b)) (φ : ∀ b, C(U b, B))
    (ψ : ∀ b, C(U b × (Fin r → ℂ), V)),
    (∀ b, T2Space (U b) ∧ b ∈ Set.range (φ b) ∧ IsOrbibundleChart p (φ b) (ψ b)) ∧
      ∀ b b' u u', φ b u = φ b' u' →
        ∃ A : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ), ∀ y, ψ b (u, y) = ψ b' (u', A y)

/-- The classes `c j`, of degrees `2j`, are the **Chern classes** of the complex vector bundle
`p : V → B` of rank `r`: `c 0 = 1`, `c j = 0` for `j > r`, and `∑ c_j ζ^{r + 1 - j} = 0` on the
projective bundle `P(V ⊕ ℂ)`, where `ζ` is the class of the divisor at infinity.  Classes
that satisfy Hirzebruch's axioms are these (`FurtherNotions.ChernClass.IsChernTheory.isChernClasses`),
and over a compact manifold of even dimension so are the images of the integral Chern classes, which
are defined by Euler classes (`Supplements.ChernClass.isChernClasses_iff_isChernClass`).

See more: standard textbooks
Convention: Grothendieck's definition, with `V ⊕ ℂ`, which has the Chern classes of `V`; complex coefficients; `V` may be a bundle over an orbifold with coarse space `B`. -/
def IsChernClasses (p : C(V, B)) (r : ℕ) (c : ℕ → ComplexCohomology B) : Prop :=
  IsComplexOrbibundle p r ∧ c 0 = 1 ∧ (∀ j, r < j → c j = 0) ∧
    (∀ j, ∃ a, c j = ComplexCohomology.of (2 * j) a) ∧
    ∃ (π : C(ProjectiveCompletion V, B)) (ζ : ComplexCohomology (ProjectiveCompletion V)),
      (∀ x t h, π (.mk x t h) = p x) ∧ ProjectiveCompletion.IsInfinityClass ζ ∧
        ∑ j ∈ Finset.range (r + 1), ComplexCohomology.pullback π (c j) * ζ ^ (r + 1 - j) = 0

end
