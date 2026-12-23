/-
The fusion product of doubles and conjugacy classes.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian

/-!
# Doubles, conjugacy classes and their fusion products

The double `D(G) = G × G` is the quasi-Hamiltonian `G × G`-space with moment map
`(a b, a⁻¹ b⁻¹)`; fusing its two factors gives the fused double, with moment map
`a b a⁻¹ b⁻¹`. Fusing fused doubles and conjugacy classes one after the other gives the space
whose reduction is the moduli space of flat connections on a surface.

## Main definitions

* `LieGroup.OrthogonalStructure.doubleForm`: the two-form of the double.
* `LieGroup.OrthogonalStructure.fusedDoubleForm`: the two-form of the fused double.
* `LieGroup.OrthogonalStructure.IsConjugacyClassForm`: the two-form of a conjugacy class, pulled
  back by a map into that class.
* `LieGroup.OrthogonalStructure.fusionProductForm`: the two-form of an iterated fusion.
-/

open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace LieGroup

namespace OrthogonalStructure

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] (m : OrthogonalStructure I G)
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  (J : ModelWithCorners ℝ F K) [TopologicalSpace M] [ChartedSpace K M]

/-- The two-form `(1/2) (a^*θ, b^*θ̄) + (1/2) (a^*θ̄, b^*θ)` of the double `D(G) = G × G`, where
`a` and `b` are the two projections.

See more: amm-lie-group-valued p.6
Convention: for one-forms `(α, β) (u, v) = (α u, β v) - (α v, β u)`; `(·, ·)` is any nondegenerate invariant symmetric form. -/
def doubleForm : (p : G × G) → TangentSpace (I.prod I) p [⋀^Fin 2]→L[ℝ] ℝ :=
  (1 / 2 : ℝ) •
    (Manifold.wedgeOne (I.prod I) m.formCLM
        (Manifold.pullback (I.prod I) I Prod.fst (leftMaurerCartan I))
        (Manifold.pullback (I.prod I) I Prod.snd (rightMaurerCartan I)) +
      Manifold.wedgeOne (I.prod I) m.formCLM
        (Manifold.pullback (I.prod I) I Prod.fst (rightMaurerCartan I))
        (Manifold.pullback (I.prod I) I Prod.snd (leftMaurerCartan I)))

/-- The two-form of the **fused double**: the form of the double `D(G)` fused along the two
factors of its moment map `(a b, a⁻¹ b⁻¹)`. With it `G × G` is a quasi-Hamiltonian `G`-space for
simultaneous conjugation, with moment map `a b a⁻¹ b⁻¹`.

See more: amm-lie-group-valued p.14
Convention: as for the double; the moment map `a b a⁻¹ b⁻¹` is the commutator. -/
def fusedDoubleForm : (p : G × G) → TangentSpace (I.prod I) p [⋀^Fin 2]→L[ℝ] ℝ :=
  m.fusionForm (I.prod I) m.doubleForm (fun p => p.1 * p.2) fun p => p.1⁻¹ * p.2⁻¹

/-- The two-form `τ` on `M` is the form of a conjugacy class pulled back by `f : M → G`: whenever
`df v` and `df w` are the velocities at `0` of `exp (t ξ) y exp (-t ξ)` and
`exp (t η) y exp (-t η)`, `y = f x`, it has the value
`τ_x (v, w) = (1/2) ((Ad y ξ, η) - (Ad y η, ξ))` of Alekseev, Malkin and Meinrenken. For the
inclusion of a conjugacy class of a compact group with invariant inner product exactly one
two-form has this property, and with it the class is a quasi-Hamiltonian space with the inclusion
as moment map.

See more: amm-lie-group-valued p.5
Convention: the form named in the proposition is given by its value; its existence, uniqueness and quasi-Hamiltonian axioms on a class of a compact group are theorems, not clauses; `(·, ·)` is any invariant nondegenerate form, and nothing is asked where a velocity of `f` is tangent to no class. -/
def IsConjugacyClassForm (f : M → G) (τ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ (x : M) (v w : TangentSpace J x) (ξ η : GroupLieAlgebra I G),
    mfderiv J I f x v = mfderiv I I (fun h : G => h * f x * h⁻¹) 1 ξ →
    mfderiv J I f x w = mfderiv I I (fun h : G => h * f x * h⁻¹) 1 η →
    τ x ![v, w] =
      1 / 2 * (m.form (adjointRep I (f x) ξ) η - m.form (adjointRep I (f x) η) ξ)

variable [IsManifold J ∞ M]

/-- The two-form of the **fusion product** `M₁ ⊛ ⋯ ⊛ Mₙ` of spaces given by their two-forms and
moment maps, all read on `M`: the first is fused with the fusion product of the others, whose
moment map is the product of theirs.

See more: amm-lie-group-valued p.12
Convention: bracketed from the right, fusion being associative; the empty product is the zero form; the pieces are any two-forms and maps on one manifold, to be pulled back from the factors of a product. -/
def fusionProductForm :
    List (((x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ) × (M → G)) →
      (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ
  | [] => 0
  | q :: T => m.fusionForm J (q.1 + fusionProductForm T) q.2 (T.map Prod.snd).prod

end OrthogonalStructure

end LieGroup
