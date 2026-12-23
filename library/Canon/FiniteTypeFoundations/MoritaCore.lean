/-
The crossed homomorphism, the cocycle and the core of the Casson invariant of a surface.
-/
import Canon.GroupTheory.LowerCentralQuotient
import Canon.LinearAlgebra.TripleContraction
import Canon.Surface.Basic
import Canon.Surface.JohnsonFiltration
import Canon.Surface.JohnsonHomomorphism
import Canon.Surface.MeyerCocycle
import Canon.Surface.PositiveDehnTwist
import Canon.Surface.SeparatingCurveType
import Canon.Surface.SeparatingTwist
import Canon.Surface.ToHomeoMod
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# The core of the Casson invariant over the rationals

A crossed homomorphism of the mapping class group with values in `Λ³H_ℚ` that extends the Johnson
homomorphism gives, through the contraction to `H_ℚ`, a rational two-cocycle.  Corrected by Meyer's
signature cocycle it is the coboundary of a rational function, Morita's function `d`, whose
restriction to the Johnson kernel of a surface with one boundary circle is the core of the Casson
invariant.  On a closed surface the core is the homomorphism known by its values at the separating
twists.

## Main definitions

* `FiniteTypeFoundations.IsExtendedJohnsonHomomorphism o x₀ hx₀ k`: `k` restricts to `τ₁`.
* `FiniteTypeFoundations.contractionCocycle o Q k`: the function `(φ, ψ) ↦ k(φ⁻¹) · k(ψ)`.
* `FurtherTheory.rationalCoreCocycle o hQ hb k`: the function `c + 3 τ_g`.
* `FiniteTypeFoundations.IsMoritaCore o x₀ hx₀ k D`: the function `D` on the mapping class group of
  a surface with one boundary circle is Morita's function `d` for the extension `k` of `τ₁`.
* `FiniteTypeFoundations.IsCassonCore o d`: the homomorphism `d` on the Johnson kernel of a closed
  surface is the core.
* `FiniteTypeFoundations.IsSecondJohnsonHomomorphism o x₀ hx₀ τ`: `τ` is `τ₂` on the Johnson
  kernel.
* `FiniteTypeFoundations.IsBoundaryOrientedEmbedding o oM H₁ e`: `e` embeds the surface,
  keeping orientation, in the oriented boundary of `H₁`.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory AlgebraicTopology Module Filter Topology

noncomputable section

namespace FiniteTypeFoundations

/-- The map from `Λⁿ M` to `Λⁿ (ℚ ⊗ M)` that takes `m₁ ∧ ⋯ ∧ mₙ` to the wedge of the
`1 ⊗ mᵢ`. -/
def toRationalExterior (n : ℕ) (M : Type*) [AddCommGroup M] [Module ℤ M] :
    ⋀[ℤ]^n M →ₗ[ℤ] ⋀[ℚ]^n (ℚ ⊗[ℤ] M) :=
  exteriorPower.alternatingMapLinearEquiv
    { (exteriorPower.ιMulti ℚ n).toMultilinearMap.restrictScalars ℤ |>.compLinearMap
        fun _ => TensorProduct.mk ℤ ℚ M 1 with
      map_eq_zero_of_eq' := fun _ _ _ h hij =>
        (exteriorPower.ιMulti ℚ n).map_eq_zero_of_eq _
          (congrArg (TensorProduct.mk ℤ ℚ M 1) h) hij }

/-- The rational function `K` of the elements of a group restricts on the subgroup `T` to the
integral function `τ`: `K φ` is `τ φ` read in `⋀³ (ℚ ⊗ A)`. -/
def RestrictsTo {G A : Type*} [Group G] [AddCommGroup A] [Module ℤ A] (T : Subgroup G)
    (K : G → ⋀[ℚ]^3 (ℚ ⊗[ℤ] A)) (τ : T → ⋀[ℤ]^3 A) : Prop :=
  ∀ φ : T, K φ = toRationalExterior 3 A (τ φ)

section Homology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- The module `Λ³H_ℚ` over the mapping class group, `H_ℚ = ℚ ⊗ H₁(S; ℤ)`: a mapping class acts on
each factor of a wedge by its action on the homology.

See more: mss-torelli-group-johnson p.15
See more: Morita, Structure of the mapping class groups of surfaces: a survey and a prospect,
arXiv:math/9911258, §2 (after Morita, 1993)
Convention: for any oriented manifold, with H_ℚ the tensor product of ℚ with integral homology. -/
abbrev rationalTripleModule : Rep ℚ (Surface.Mod o (∅ : Set S)) :=
  Rep.of
    (X := ⋀[ℚ]^3 (ℚ ⊗[ℤ] (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))))
    { toFun := fun φ => exteriorPower.map 3
        ((Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ)).baseChange ℚ)
      map_one' := by
        simp [Module.End.one_eq_id]
      map_mul' := fun φ ψ => by
        simp [Module.End.mul_eq_comp, LinearMap.baseChange_comp, exteriorPower.map_comp] }

/-- The crossed homomorphism `k : Mod → Λ³H_ℚ`, `k(φψ) = k(φ) + φ · k(ψ)`, **extends the Johnson
homomorphism**: its restriction to the Torelli group is `τ₁`, read in `Λ³H_ℚ`.

See more: Morita, Structure of the mapping class groups of surfaces: a survey and a prospect,
arXiv:math/9911258, §2 (after Morita, 1993)
See more: mss-torelli-group-johnson p.15
Convention: any crossed homomorphism with this restriction, Morita's having values in ½Λ³H; the sign of τ₁ is that of `Surface.IsJohnsonHomomorphism`. -/
def IsExtendedJohnsonHomomorphism (x₀ : S) (hx₀ : x₀ ∈ I.boundary S)
    (k : groupCohomology.cocycles₁ (rationalTripleModule o)) : Prop :=
  ∃ τ, Surface.IsJohnsonHomomorphism o x₀ hx₀ τ ∧
    RestrictsTo (Surface.torelliGroup o) k fun φ => Multiplicative.toAdd (τ φ)

/-- The function `c(φ, ψ) = k(φ⁻¹) · k(ψ)` of a crossed homomorphism with values in `Λ³H_ℚ`,
where `u · v = ω(C u, C v)`, `ω` is the rational intersection form of `Q` and `C` the contraction
`a ∧ b ∧ c ↦ 2(ω(a,b) c + ω(b,c) a + ω(c,a) b)`.

See more: mss-torelli-group-johnson p.2
See more: Morita, Casson's invariant for homology 3-spheres and characteristic classes of surface bundles I (1989)
Convention: defined for any bilinear form Q and any crossed homomorphism; Q is the intersection form in the theorems. -/
def contractionCocycle
    (Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))
    (k : groupCohomology.cocycles₁ (rationalTripleModule o))
    (p : Surface.Mod o (∅ : Set S) × Surface.Mod o (∅ : Set S)) : ℚ :=
  Q.baseChange ℚ (exteriorPower.tripleContraction (Q.baseChange ℚ) (k p.1⁻¹))
    (exteriorPower.tripleContraction (Q.baseChange ℚ) (k p.2))

end Homology

end FiniteTypeFoundations

namespace FurtherTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) {g : ℕ}
  {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
  {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}

/-- The rational function `c + 3 τ_g` of two mapping classes: `c(φ, ψ)` is the product
`k(φ⁻¹) · k(ψ)` of a crossed homomorphism `k` with values in `Λ³H_ℚ` and `τ_g(φ, ψ)` is Meyer's
signature of the actions on the homology in the symplectic basis `b`.  It is the rational form of
`Surface.coreCocycle`, for values in `Λ³H_ℚ` in place of `H`.

See more: Morita, Casson's invariant for homology 3-spheres and characteristic classes of surface bundles I (1989)
Convention: τ_g is Meyer's formula with ω(a_i,b_i) = 1, the sign in which c + 3τ_g is a coboundary; defined for any crossed homomorphism k, extending τ₁ being asked where the core is defined; hQ and hb say only which Q and b are meant. -/
def rationalCoreCocycle (_hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    (_hb : Surface.IsSymplecticBasis o b)
    (k : groupCohomology.cocycles₁ (FiniteTypeFoundations.rationalTripleModule o))
    (p : Surface.Mod o (∅ : Set S) × Surface.Mod o (∅ : Set S)) : ℚ :=
  FiniteTypeFoundations.contractionCocycle o Q k p +
    3 * (Surface.HomeoMod.homologySignature o b
      (Surface.Mod.toHomeoMod o ∅ p.1, Surface.Mod.toHomeoMod o ∅ p.2) : ℚ)

end FurtherTheory

namespace FiniteTypeFoundations

section Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- The rational function `D` on the mapping class group of a surface with one boundary circle is
**Morita's function `d`** for the crossed homomorphism `k`, whose restriction to the Johnson kernel
is the core of the Casson invariant: `k` extends the Johnson homomorphism and the coboundary of `D`
is `c + 3 τ_g`, that is, `D(φ) + D(ψ) - D(φψ) = c(φ, ψ) + 3 τ_g(φ, ψ)` for all `φ`, `ψ`, with `c`
the contraction cocycle of `k` and `τ_g` Meyer's signature in a symplectic basis.

See more: Morita, Casson's invariant for homology 3-spheres and characteristic classes of surface bundles I (1989)
Convention: τ_g is Meyer's formula with ω(a_i,b_i) = 1, so c + 3τ_g is a coboundary; k is any given extension of τ₁, one symplectic basis is asked; on Σ_{g,1}, not the closed Σ_g, whose d₁ has other values; D is unique only from genus two on. -/
def IsMoritaCore (x₀ : S) (hx₀ : x₀ ∈ I.boundary S)
    (k : groupCohomology.cocycles₁ (rationalTripleModule o))
    (D : Surface.Mod o (∅ : Set S) → ℚ) : Prop :=
  IsExtendedJohnsonHomomorphism o x₀ hx₀ k ∧ ∃ g : ℕ, Surface.IsOfType S g 1 0 ∧
    ∃ (Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))
      (b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))
      (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) (hb : Surface.IsSymplecticBasis o b),
      ∀ φ ψ, D φ + D ψ - D (φ * ψ) = FurtherTheory.rationalCoreCocycle o hQ hb k (φ, ψ)

/-- The integral homomorphism `d` on the Johnson kernel of a closed surface, the subgroup generated
by the separating twists, is **the core of the Casson invariant** `d₁`: its value at the twist about
a curve of type `(h, h')` is `h h'` up to a non-zero constant, the same for all curves.

See more: mss-torelli-group-johnson p.2
See more: mss-torelli-group-johnson p.15
See more: Morita, Casson's invariant for homology 3-spheres and characteristic classes of surface bundles I (1989)
Convention: on closed Σ_g d is p.2's d₁ up to its constant (not integral with p.15's 1/24); Morita 1989's d on K_{g,1}, whose values differ, is `IsMoritaCore`. -/
def IsCassonCore [T2Space S] (d : Surface.separatingTwistSubgroup o →* Multiplicative ℤ) : Prop :=
  ∃ g : ℕ, Surface.IsOfType S g 0 0 ∧ ∃ C : ℚ, C ≠ 0 ∧
    ∀ (h h' : ℕ) (c : Set S) (a : Surface.separatingTwistSubgroup o),
      Surface.IsSeparatingCurveOfType c h h' → Surface.IsPositiveDehnTwist o ∅ c a →
        ((Multiplicative.toAdd (d a) : ℤ) : ℚ) = C * (h * h')

end Core

section Johnson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- The function `t` on `A` describes the displacement of the self-map `θ` of the group `G` in
`Γ₃ G / Γ₄ G`: it is additive and its value at `h x` is the class of `θ x * x⁻¹`. -/
def IsSecondJohnsonValue {G A : Type*} [Group G] [Add A] (h : G → A) (θ : G → G)
    (t : A → Group.lowerCentralPiece G 2) : Prop :=
  (∀ a b, t (a + b) = t a * t b) ∧
    ∀ x, (t (h x)).1 = QuotientGroup.mk (θ x * x⁻¹)

/-- The homomorphism `τ` on the Johnson kernel `M(2)` is **the second Johnson homomorphism**: its
value at `φ` is the additive map `H → Γ₃ π / Γ₄ π` that takes the class of a loop `γ` to the class
of `f_*(γ) γ⁻¹`, `f` a representative of `φ`.

See more: mss-torelli-group-johnson p.15
See more: garoufalidis-levine-tree-level-invariants p.6
Convention: Hom(H, Γ₃/Γ₄) lies in the group of all functions, the values being required additive; π has Mathlib's product, f_*(γ) γ⁻¹ and γ⁻¹ f_*(γ) being equal modulo Γ₄ on M(2). -/
def IsSecondJohnsonHomomorphism (x₀ : S) (hx₀ : x₀ ∈ I.boundary S)
    (τ : Surface.johnsonFiltration o x₀ hx₀ 2 →*
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) →
        Group.lowerCentralPiece (FundamentalGroup S x₀) 2)) : Prop :=
  ∀ (φ : Surface.johnsonFiltration o x₀ hx₀ 2) (f : Surface.diffeoGroup o (∅ : Set S)),
    (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = φ →
      IsSecondJohnsonValue
        (fun x : FundamentalGroup S x₀ =>
          Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ (Additive.ofMul x))
        (fun x => FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) x)
        (τ φ)

end Johnson

section Embedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The map `e` is an **orientation preserving embedding of the surface in `∂H₁`**: a smooth
embedding into the frontier of `H₁` such that at the image of each interior point `H₁` is a
smooth manifold with boundary, near it the side `f ≤ 0` of a function `f` with non-zero
differential, and a vector `v` pointing out of it, `df v > 0`, followed by the image of a positive
basis of the surface is a positive basis of `M`.

See more: standard textbooks
Convention: the boundary of an oriented manifold is oriented outward normal first, here for a surface in a 3-manifold, so no sign rule at end points of arcs; only along the image of the interior of the surface is `∂H₁` asked to be smooth, so that the pieces of a topological splitting qualify. -/
def IsBoundaryOrientedEmbedding (o : Manifold.Orientation I S)
    (oM : Manifold.Orientation (𝓡 3) M) (H₁ : Set M) (e : S → M) : Prop :=
  ContMDiff I (𝓡 3) ∞ e ∧ Topology.IsEmbedding e ∧ Set.range e ⊆ frontier H₁ ∧
    (∀ x, Function.Injective (mfderiv I (𝓡 3) e x)) ∧
    ∃ h : finrank ℝ E + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 3)),
      ∀ x ∉ I.boundary S, ∃ (f : M → ℝ) (v : TangentSpace (𝓡 3) (e x)),
        ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ f (e x) ∧ f (e x) = 0 ∧
        (∀ᶠ y in 𝓝 (e x), y ∈ H₁ ↔ f y ≤ 0) ∧
        (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ) f (e x) v ∧
          ∀ (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x))
            (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
              (TangentSpace (𝓡 3) (e x))),
            c (Fin.cast h 0) = v →
              (∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = mfderiv I (𝓡 3) e x (b i)) →
                (b.orientation = o.toFun x ↔ c.orientation = oM.toFun (e x))

end Embedding

end FiniteTypeFoundations

end
