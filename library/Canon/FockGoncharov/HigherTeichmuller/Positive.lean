/-
Positive configurations of flags and positive representations of surface groups.
-/
import Canon.FockGoncharov.HigherTeichmuller.Flag
import Canon.FockGoncharov.HigherTeichmuller.Hitchin
import Canon.Skein.Teichmuller.FockGoncharov.TotalPositivity
import Canon.Teichmuller.FiniteArea
import Canon.TopManifold.Boundary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.LinearAlgebra.Projectivization.Action

/-!
# Positive representations

The space of complete flags of `ℝ^m` is the quotient of `GL_m(ℝ)` by its upper triangular
matrices.  A tuple of flags is positive when some element of the group moves it to the standard
flag, the opposite flag, and the translates of the opposite flag by products of totally positive
unitriangular matrices.

A hyperbolic structure of a surface `S`, with or without boundary, gives a set `G_∞(S)` of points
of the absolute, the projective line: the cusps and the endpoints of the lifts of the closed
geodesics.  The fundamental group of `S` acts on it by the deck transformations.  A representation
of this group is positive when some equivariant map from `G_∞(S)` to the flags sends the tuples of
points in cyclic order to positive tuples.

## Main definitions

* `FockGoncharov.RealFlag m`: the complete flags of `ℝ^m`.
* `FockGoncharov.IsPositiveTuple F`: the tuple `F` of flags is positive.
* `FockGoncharov.geodesicEndpoints ρ₀`: the endpoints of the lifts of the closed geodesics, for the
  hyperbolic structure of holonomy `ρ₀`.
* `FurtherNotions.fareySet ρ₀`: its cusps.
* `FockGoncharov.IsCyclicallyOrdered x`: the order of `x` is compatible with an orientation of
  the projective line.
* `FockGoncharov.IsPositiveEquivariantMap ρ₀ ρ Ψ`: `Ψ` is a positive `ρ`-equivariant map from
  `G_∞(S)` to the flags.
* `FockGoncharov.IsPositiveRep ρ`: `ρ` is a positive representation.
-/

open scoped MatrixGroups LinearAlgebra.Projectivization UpperHalfPlane
open Matrix

namespace FockGoncharov

/-- The **real flag variety** of `PGL_m`: the complete flags of `ℝ^m`, the case `K = ℝ` of
`FockGoncharov.Flag`.  For `m = 2` it is the circle of lines in the plane.

See more: fock-goncharov-moduli-local-systems p.14
Convention: the real points of the flag variety as a set with the action of `GL_m(ℝ)`, a flag being the class of a matrix whose leading columns span its members; scalars act trivially. -/
abbrev RealFlag (m : ℕ) : Type :=
  Flag ℝ m

/-- The standard flag `E⁺`, spanned successively by `e₁, …, e_m`. -/
noncomputable def plusFlag (m : ℕ) : RealFlag m :=
  QuotientGroup.mk 1

/-- The opposite flag `E⁻`, spanned successively by `e_m, …, e₁`. -/
noncomputable def minusFlag (m : ℕ) : RealFlag m :=
  QuotientGroup.mk
    { val := (1 : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev id
      inv := (1 : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev id
      val_inv := by
        ext i j
        rw [Matrix.mul_apply, Finset.sum_eq_single i.rev (fun k _ hk => ?_) (by simp)]
        · simp [Matrix.one_apply]
        · simp [Matrix.one_apply, Ne.symm hk]
      inv_val := by
        ext i j
        rw [Matrix.mul_apply, Finset.sum_eq_single i.rev (fun k _ hk => ?_) (by simp)]
        · simp [Matrix.one_apply]
        · simp [Matrix.one_apply, Ne.symm hk] }

/-- An invertible real matrix is **totally positive unitriangular** when it is upper triangular
with ones on the diagonal and all of its minors that do not vanish on every upper triangular
matrix are positive.

See more: fock-goncharov-moduli-local-systems p.13 -/
def IsTotallyPositiveUnipotent {m : ℕ} (u : GL (Fin m) ℝ) : Prop :=
  (∀ i, (u : Matrix (Fin m) (Fin m) ℝ) i i = 1) ∧
    (u : Matrix (Fin m) (Fin m) ℝ).IsTotallyPositiveUpperTriangular

/-- A tuple `F` of flags is **positive** when some `g ∈ GL_m(ℝ)` and totally positive
unitriangular `u₁, u₂, …` carry it to `E⁺, E⁻, u₁ E⁻, u₁ u₂ E⁻, …`, that is `g F₁ = E⁺`,
`g F₂ = E⁻` and `g F_(k+2) = u₁ ⋯ u_k E⁻`.

See more: fock-goncharov-moduli-local-systems p.13
Convention: tuples are indexed from 0; the printed u₁u₂·U⁺ is read as u₁u₂·B⁻; configurations with fewer than 3 flags follow the same formula. -/
def IsPositiveTuple {m n : ℕ} (F : Fin n → RealFlag m) : Prop :=
  ∃ (g : GL (Fin m) ℝ) (u : ℕ → GL (Fin m) ℝ), (∀ k, IsTotallyPositiveUnipotent (u k)) ∧
    ∀ k : Fin n, g • F k =
      if (k : ℕ) = 0 then plusFlag m else ((List.range (k - 1)).map u).prod • minusFlag m

variable {Γ : Type*} [Group Γ]

/-- The set **`G_∞(S)`** of a closed surface `S` with the hyperbolic structure of holonomy `ρ₀`:
the endpoints on the absolute, the projective line, of the lifts of the closed geodesics.  These
are the attracting fixed points of the deck transformations `ρ₀ γ`, `γ ≠ 1`: lines of eigenvectors
of a lift to `SL₂(ℝ)` for an eigenvalue of absolute value greater than `1`.

See more: fock-goncharov-moduli-local-systems p.22
Convention: S is closed, so its Farey set is empty and G∞(S) is G'∞(S); the axis of ρ₀γ is the lift of a closed geodesic, its ends the attracting points of γ and γ⁻¹; any group Γ and homomorphism ρ₀ are allowed. -/
def geodesicEndpoints (ρ₀ : Γ →* PSL(2, ℝ)) : Set (ℙ ℝ (Fin 2 → ℝ)) :=
  {x | ∃ γ, γ ≠ 1 ∧ ∃ (M : SL(2, ℝ)) (lam : ℝ) (v : Fin 2 → ℝ) (hv : v ≠ 0),
    (M : PSL(2, ℝ)) = ρ₀ γ ∧ 1 < |lam| ∧ (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v ∧
      Projectivization.mk ℝ v hv = x}

/-- The point of the projective line at the angle `θ`, the line of `(sin θ, cos θ)`.  Its affine
coordinate `tan θ` increases with `θ`. -/
noncomputable def circlePoint (θ : ℝ) : ℙ ℝ (Fin 2 → ℝ) :=
  Projectivization.mk ℝ ![Real.sin θ, Real.cos θ] fun h => by
    have h0 : Real.sin θ = 0 := congrFun h 0
    have h1 : Real.cos θ = 0 := congrFun h 1
    simpa [h0, h1] using Real.sin_sq_add_cos_sq θ

/-- The points of `x` are distinct and are met in the order of their indices, starting from the
first, in less than one full turn in the sense in which the affine coordinate `x₀/x₁` increases,
that of the boundary of the upper half plane. -/
def IsInPositiveOrder {n : ℕ} (x : Fin n → ℙ ℝ (Fin 2 → ℝ)) : Prop :=
  ∃ θ : Fin n → ℝ, StrictMono θ ∧ (∀ i j, θ j < θ i + Real.pi) ∧ ∀ i, x i = circlePoint (θ i)

/-- A tuple of points of the projective line is **cyclically ordered** when its order is
compatible with one of the two orientations of the line: the points are distinct, and running
once round the line, in one sense or in the other, meets them in the order of their indices.  A
tuple and its reversal are cyclically ordered together, and every three distinct points are.

See more: fock-goncharov-moduli-local-systems p.128
See more: fock-goncharov-moduli-local-systems p.9
Convention: the line is the absolute of the upper half plane, its cyclic structure on p.9 that of the boundary orientation, with x₀/x₁ increasing; as on p.128 the opposite sense is allowed too. -/
def IsCyclicallyOrdered {n : ℕ} (x : Fin n → ℙ ℝ (Fin 2 → ℝ)) : Prop :=
  IsInPositiveOrder x ∨ IsInPositiveOrder (x ∘ Fin.rev)

end FockGoncharov

namespace FurtherNotions

variable {Γ : Type*} [Group Γ]

/-- The **Farey set** `F_∞(S)` of a surface `S` whose holes are shrunk to punctures, for the
complete hyperbolic structure of holonomy `ρ₀`: the cusps, that is, the points of the absolute fixed
by a parabolic deck transformation.  It is empty for a closed surface. -/
def fareySet (ρ₀ : Γ →* PSL(2, ℝ)) : Set (ℙ ℝ (Fin 2 → ℝ)) :=
  {x | ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧
    (M : Matrix (Fin 2) (Fin 2) ℝ).IsParabolic ∧ M • x = x}

variable {S : Type*} [TopologicalSpace S] {x₀ : S}

/-- The homomorphism `ρ₀ : π₁(S, x₀) → PSL₂(ℝ)` is the **holonomy of a hyperbolic structure** of
the surface `S`, its holes shrunk to punctures: a complete hyperbolic metric of finite area on the
interior of `S`, with universal covering `p`.  A loop `l` at the point `p z₀`, which a path `a`
joins to the base point, acts by the deck transformation `M` for which it lifts to a path from
`M z₀` to `z₀`. -/
def IsHyperbolicHolonomy (ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)) : Prop :=
  ∃ (p : C(ℍ, ↥(TopManifold.boundary 2 S)ᶜ)) (z₀ : ℍ) (a : Path x₀ (p z₀ : S)),
    Teichmuller.IsFiniteAreaUniformization p ∧
      ∀ (M : SL(2, ℝ)) (c : Path (M • z₀) z₀) (l : Path (p z₀ : S) (p z₀)),
        (∀ z, p (M • z) = p z) → (∀ t, l t = p (c t)) →
          ρ₀ (FundamentalGroup.fromPath (.mk ((a.trans l).trans a.symm))) = M

end FurtherNotions

namespace FockGoncharov

variable {Γ : Type*} [Group Γ]

/-- A map `Ψ` from the cyclic set `G_∞(S)` to the flags of `ℝ^m` is a **positive `ρ`-equivariant
map**, for a homomorphism `ρ` to `PGL_m(ℝ)`, when `Ψ(γ x) = ρ(γ) Ψ(x)` and every finite set of
points of `G_∞(S)`, taken in cyclic order, goes to a positive tuple of flags.  Here the oriented
surface `S`, its holes shrunk to punctures, has a complete hyperbolic structure of holonomy `ρ₀`.
The set `G_∞(S)` is the union of the Farey set, that of the cusps, with the endpoints of the lifts
of the closed geodesics, in the cyclic order of the boundary of the upper half plane, and `γ` moves
its points by `ρ₀ γ`.

See more: fock-goncharov-moduli-local-systems p.22
Convention: the map of Definition 1.10 for G = PGL_m; holes are shrunk to punctures, as on p.9 (i), so ρ₀ is the holonomy of a complete structure and the Farey set is its set of cusps; the cyclic order is that with x₀/x₁ increasing; any Γ and ρ₀ are allowed; Ψ is constrained only on G∞. -/
def IsPositiveEquivariantMap {m : ℕ} (ρ₀ : Γ →* PSL(2, ℝ)) (ρ : Γ →* RealPGL m)
    (Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m) : Prop :=
  (∀ (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ → (A : RealPGL m) = ρ γ →
    ∀ x ∈ FurtherNotions.fareySet ρ₀ ∪ geodesicEndpoints ρ₀, Ψ (M • x) = A • Ψ x) ∧
  ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)),
    (∀ i, x i ∈ FurtherNotions.fareySet ρ₀ ∪ geodesicEndpoints ρ₀) →
      IsInPositiveOrder x → IsPositiveTuple (Ψ ∘ x)

variable {S : Type*} [TopologicalSpace S] {x₀ : S}

/-- A homomorphism `ρ : π₁(S) → PGL_m(ℝ)` of the group of a compact surface `S`, with or without
boundary, is a **positive representation** when some map `Ψ` from the cyclic set `G_∞(S)` to the
flags is `ρ`-equivariant and positive: every finite set of points of `G_∞(S)`, taken in cyclic
order, goes to a positive tuple of flags.  The set `G_∞(S)` is the union of the Farey set of `S`
with the endpoints of the lifts of the closed geodesics, for a hyperbolic structure of `S`; all
hyperbolic structures give the same positive representations.

See more: fock-goncharov-moduli-local-systems p.22
See more: fock-goncharov-moduli-local-systems p.15
Convention: G is PGL_m; holes are shrunk to punctures, as on p.9 (i), so the structure is complete of finite area and the Farey set is its set of cusps; Ψ is constrained only on G∞; equivariance is via all lifts to SL₂ and GL_m; any space S is allowed, and no ρ is positive by default without such a structure. -/
protected def IsPositiveRep {m : ℕ} (ρ : FundamentalGroup S x₀ →* RealPGL m) : Prop :=
  ∃ ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ), FurtherNotions.IsHyperbolicHolonomy ρ₀ ∧
    ∃ Ψ, IsPositiveEquivariantMap ρ₀ ρ Ψ

end FockGoncharov
