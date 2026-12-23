/-
Goldman's Poisson bracket of invariant functions at a representation of a surface group in SL₂(ℂ).
-/
import Canon.CharacterVariety.GoldmanBracket.Adjoint
import Canon.CharacterVariety.GoldmanBracket.TangentSpace
import Canon.CharacterVariety.InvariantRing
import Canon.Goldman.AbsolutelyIrreducible
import Canon.Goldman.CupPairing
import Canon.LinearAlgebra.BilinearForm.PoissonBracket
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Goldman's Poisson bracket at a representation

Let `π` be the fundamental group of a closed oriented surface and `ρ` a representation of `π` in
`SL₂(ℂ)`.  A tangent vector at `ρ` to the space of representations has a first variation, a
1-cocycle of `π` in `sl₂(ℂ)` twisted by `Ad ∘ ρ`, and a vector along the conjugation orbit has a
coboundary.  At an irreducible `ρ` the first cohomology is the tangent space of the space of
classes.  The cup product and an orthogonal structure on `sl₂(ℂ)` give a symplectic form on it, and
with it a Poisson bracket of the invariant functions at `ρ`.

## Main definitions

* `firstVariation ρ`: from tangent vectors at `ρ` to 1-cocycles.
* `IsGoldmanForm o x B Ω`: the form `Ω` on the first cohomology is Goldman's.
* `IsDifferential ρ f L`: the functional `L` on the first cohomology is the differential of `f`.
* `IsBracketAt o x c ρ f h b`: Goldman's Poisson bracket of `f` and `h` at `ρ` is `b`.
-/

open CharacterVariety Matrix LieAlgebra.SpecialLinear groupCohomology
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

section Variation

variable {π : Type} [Group π] {ρ : π →* SpecialLinearGroup (Fin 2) ℂ}

/-- The regular function `σ ↦ σ(γ)ᵢⱼ` on the space of representations. -/
def entry (γ : π) (i j : Fin 2) : coordinateRing π :=
  ⟨fun σ => (σ γ).1 i j, Algebra.subset_adjoin ⟨(γ, i, j), rfl⟩⟩

/-- The derivative of the matrix `σ(γ)`, entry by entry, as `σ` leaves `ρ` in the direction of the
tangent vector `D`. -/
def velocity (D : tangentSpace (coordinateRing π) Set.univ ρ) (γ : π) : Matrix (Fin 2) (Fin 2) ℂ :=
  of fun i j => D.1 (entry γ i j)

/-- The product rule: the matrices `σ(γδ)` and `σ(γ) σ(δ)` have the same derivative at `ρ`. -/
theorem velocity_mul (D : tangentSpace (coordinateRing π) Set.univ ρ) (γ δ : π) :
    velocity D (γ * δ) = velocity D γ * (ρ δ).1 + (ρ γ).1 * velocity D δ := by
  ext i j
  have h : entry (γ * δ) i j = ∑ l, entry γ i l * entry δ l j :=
    Subtype.ext (funext fun σ => by simp [entry, mul_apply])
  simp only [velocity, of_apply, Matrix.add_apply, mul_apply, Fin.sum_univ_two, h, map_add, D.2.1]
  simp only [entry]
  ring

/-- The derivative of `σ(γ)`, carried to the identity by `ρ(γ)⁻¹`, is traceless, since `σ(γ)` keeps
determinant `1`. -/
theorem trace_velocity_mul_inv (D : tangentSpace (coordinateRing π) Set.univ ρ) (γ : π) :
    Matrix.trace (velocity D γ * (ρ γ)⁻¹.1) = 0 := by
  have h1 : D.1 1 = 0 := by simpa using D.2.1 1 1
  have hdet : entry γ 0 0 * entry γ 1 1 = entry γ 0 1 * entry γ 1 0 + 1 :=
    Subtype.ext (funext fun σ => by
      have := (σ γ).2
      rw [det_fin_two] at this
      show (σ γ).1 0 0 * (σ γ).1 1 1 = (σ γ).1 0 1 * (σ γ).1 1 0 + 1
      linear_combination this)
  have h := congrArg D.1 hdet
  rw [map_add, D.2.1, D.2.1, h1] at h
  change (ρ γ).1 0 0 * D.1 (entry γ 1 1) + (ρ γ).1 1 1 * D.1 (entry γ 0 0) =
    (ρ γ).1 0 1 * D.1 (entry γ 1 0) + (ρ γ).1 1 0 * D.1 (entry γ 0 1) + 0 at h
  rw [SpecialLinearGroup.coe_inv, adjugate_fin_two, trace_fin_two]
  simp only [velocity, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one]
  linear_combination h

variable (ρ) in
/-- The **first variation** of the representations of `π` in `SL₂(ℂ)` in the direction of a tangent
vector `D` at `ρ`: the 1-cocycle `γ ↦ D(σ(γ)) ρ(γ)⁻¹` of `π` in `sl₂(ℂ)` twisted by `Ad ∘ ρ`.  For
the velocity of a path `ρ_t` it is the `u` with `ρ_t(γ) = exp (t u(γ) + O(t²)) ρ(γ)`.

See more: goldman-invariant-functions p.15 -/
def firstVariation :
    tangentSpace (coordinateRing π) Set.univ ρ →ₗ[ℂ] cocycles₁ (Rep.of (adjoint.comp ρ)) where
  toFun D := ⟨fun γ => ⟨velocity D γ * (ρ γ)⁻¹.1, trace_velocity_mul_inv D γ⟩,
    (mem_cocycles₁_iff _).2 fun γ δ => Subtype.ext (by
      show velocity D (γ * δ) * (ρ (γ * δ))⁻¹.1 =
        (ρ γ).1 * (velocity D δ * (ρ δ)⁻¹.1) * (ρ γ)⁻¹.1 + velocity D γ * (ρ γ)⁻¹.1
      have h : (ρ δ).1 * (ρ δ)⁻¹.1 = 1 := by
        rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
      rw [velocity_mul, map_mul, _root_.mul_inv_rev, SpecialLinearGroup.coe_mul, add_mul, add_comm]
      simp only [mul_assoc]
      rw [← mul_assoc (ρ δ).1, h, one_mul])⟩
  map_add' D E := Subtype.ext (funext fun γ => Subtype.ext (add_mul (velocity D γ) _ _))
  map_smul' r D := Subtype.ext (funext fun γ => Subtype.ext (smul_mul_assoc r (velocity D γ) _))

/-- The linear form `L` on the first cohomology of `π` in `sl₂(ℂ)` twisted by `Ad ∘ ρ` is the
**differential** at `ρ` of the invariant regular function `f`: the derivative of `f` in the
direction of a tangent vector is the value of `L` on the class of the first variation.

See more: goldman-invariant-functions p.17
Convention: this fixes `L` on the classes of first variations, which at an irreducible representation of the group of a closed surface are all classes. -/
def IsDifferential (ρ : π →* SpecialLinearGroup (Fin 2) ℂ) (f : invariantRing π)
    (L : H1 (Rep.of (adjoint.comp ρ)) →ₗ[ℂ] ℂ) : Prop :=
  ∀ D : tangentSpace (coordinateRing π) Set.univ ρ,
    L (H1π _ (firstVariation ρ D)) = D.1 ⟨f.1, f.2.1⟩

end Variation

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- The bilinear form `Ω` on the first cohomology of the fundamental group of a closed oriented
surface, with coefficients in `A`, is **Goldman's form** for the orthogonal structure `B` on `A`, an
invariant, symmetric and nondegenerate bilinear form: its value on two classes is their cup product,
paired by `B` and evaluated on the fundamental class of the surface.  On a surface that is not
closed there is none.

See more: goldman-invariant-functions p.15
Convention: `(u ∪ v)(γ, δ) = u(γ) ⊗ γ v(δ)`; the fundamental cycle is written for loops multiplied first loop first and Mathlib multiplies second loop first, so it is carried over by inversion, the isomorphism of the two groups; for an invariant `B` the choice of the cycle does not matter. -/
def IsGoldmanForm {k : Type} [CommRing k] (o : Manifold.Orientation (𝓡 2) S) (x : S)
    {A : Rep k (FundamentalGroup S x)} (B : LinearMap.BilinForm k A)
    (Ω : LinearMap.BilinForm k (H1 A)) : Prop :=
  (∀ γ X Y, B (A.ρ γ X) (A.ρ γ Y) = B X Y) ∧ B.IsSymm ∧ B.Nondegenerate ∧
    ∃ z, Goldman.IsFundamentalGroupCycle o x z ∧ ∀ u v : cocycles₁ A, Ω (H1π A u) (H1π A v) =
      z.sum fun ab n => n • B (u ab.1.unop⁻¹) (A.ρ ab.1.unop⁻¹ (v ab.2.unop⁻¹))

/-- **Goldman's Poisson bracket** of two invariant regular functions `f` and `h` has the value `b`
at the irreducible representation `ρ` of the fundamental group of a closed oriented surface: it is
the Poisson bracket of their differentials for Goldman's form, with `(X, Y) ↦ c tr (X Y)` as the
orthogonal structure on `sl₂(ℂ)`.

See more: goldman-invariant-functions p.16
Convention: forms and functions are complex; the value is `Ω (H_f, H_h)` with `Ω (H_f, ·) = df`; `ρ` is irreducible, as there the space of classes is a manifold with the first cohomology as tangent space; for `c ≠ 0` there is then exactly one value, and a reducible `ρ` has none. -/
def IsBracketAt (o : Manifold.Orientation (𝓡 2) S) (x : S) (c : ℂ)
    (ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ)
    (f h : invariantRing (FundamentalGroup S x)) (b : ℂ) : Prop :=
  Goldman.IsAbsolutelyIrreducible (SpecialLinearGroup.toGL.comp ρ) ∧
    ∃ Ω df dh, IsGoldmanForm o x (A := Rep.of (adjoint.comp ρ))
        (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)) Ω ∧
      IsDifferential ρ f df ∧ IsDifferential ρ h dh ∧ Ω.IsPoissonBracket df dh b

end ComparisonTheorems.GoldmanBracket
