import Canon.AlgebraicTopology.DeltaComplex.Cohomology
import Canon.AlgebraicTopology.Operad.Monad
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.Subfunctor.Basic

universe u v

open CategoryTheory Opposite Simplicial

namespace CategoryTheory.SemiSimplicialObject

variable (X : SemiSimplicialObject (Type u)) (G : Type v) [AddCommGroup G]

/-- The relative simplicial cochain complex `(Δⁿ(X, A; G), δ)` of a Δ-complex `X` and a subcomplex
`A ⊆ X` (a subfunctor, closed under faces): `Δⁿ(X, A; G) = Hom(Δₙ(X, A), G)` is the group of
functions on `n`-simplices vanishing on the simplices of `A`, a subcomplex of `Δ*(X; G)` because
the faces of a simplex of `A` lie in `A`. The coboundary is `δφ(β) = ∑ⱼ (-1)ʲ φ(dⱼ β)`.
See more: Friedl, Algebraic topology I-VI, Chapter 67 (Simplicial cohomology).
Catalogue: ht-def-simplicial-cohomology-group. -/
noncomputable def relativeCochainComplex (A : Subfunctor X) :
    CochainComplex (ModuleCat.{max u v} ℤ) ℕ :=
  CochainComplex.of
    (fun n ↦ ModuleCat.of ℤ
      ↥(⨅ α ∈ A.obj (op ⦋n⦌ₛ), LinearMap.ker (LinearMap.proj (R := ℤ) (φ := fun _ ↦ G) α)))
    (fun n ↦ ModuleCat.ofHom <| (coboundary X G n).hom.restrict fun φ hφ ↦ by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply] at hφ ⊢
      intro β hβ
      simp only [coboundary, ConcreteCategory.hom_ofHom, LinearMap.coe_sum, LinearMap.coe_smul,
        Finset.sum_apply, Pi.smul_apply, LinearMap.funLeft_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [hφ (X.δ j β) (A.map (@SemiSimplexCategory.homOfMono ⦋n⦌ₛ ⦋n + 1⦌ₛ
          (SimplexCategory.δ j) (inferInstanceAs (Mono (SimplexCategory.δ j)))).op hβ), smul_zero])
    fun n ↦ by
      have h := (cochainComplex X G).d_comp_d n (n + 1) (n + 1 + 1)
      simp only [cochainComplex, CochainComplex.of_d] at h
      refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ Subtype.ext ?_)
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) φ.1

/-- The simplicial cohomology group `H^n_Δ(X, A; G)` of a Δ-complex `X` relative to a subcomplex
`A`, with coefficients in an abelian group `G`: the `n`-th cohomology of the dual cochain complex
`Δⁿ(X, A; G) = Hom(Δₙ(X, A), G)`. For `A = ⊥` it is the absolute group `H^n_Δ(X; G)`.
See more: Friedl, Algebraic topology I-VI, Chapter 67 (Simplicial cohomology).
Catalogue: ht-def-simplicial-cohomology-group. -/
noncomputable def simplicialCohomology (A : Subfunctor X) (n : ℕ) : ModuleCat.{max u v} ℤ :=
  (relativeCochainComplex X G A).homology n

end CategoryTheory.SemiSimplicialObject

namespace TopCat

/-- The combinatorial data of the singular complex `S(X)` of a space `X`: the semi-simplicial set
with one `n`-simplex for each singular `n`-simplex `σ : Δⁿ → X`, the face of `σ` opposite vertex
`i` being `σ ∘ δᵢ`, the restriction of `σ` to the face of `Δⁿ` opposite vertex `i`. It is
Mathlib's singular simplicial set `TopCat.toSSet.obj X` with its degeneracies forgotten.
See more: Ranicki and Weiss, On the algebraic L-theory of Δ-sets, arXiv:math/0701833, Example 2.9,
with Definition 2.2; Schwede, Global homotopy theory, arXiv:1802.09382; May, A Concise Course in
Algebraic Topology.
Catalogue: ht-con-singular-complex-of-a-space. -/
noncomputable def singularSemiSSet (X : TopCat.{u}) : SemiSimplicialObject (Type u) :=
  (SemiSimplicialObject.restriction (Type u)).obj (TopCat.toSSet.obj X)

/-- The singular complex `S(X)` of a space `X`: the Δ-complex with one simplex `Δⁿ_σ` for each
singular `n`-simplex `σ : Δⁿ → X`, the face of `Δⁿ_σ` opposite vertex `i` attached to the simplex
`Δⁿ⁻¹_{σ ∘ δᵢ}`; the realization of `singularSemiSSet X`, with the quotient topology.
See more: Ranicki and Weiss, On the algebraic L-theory of Δ-sets, arXiv:math/0701833, Example 2.9,
with Definition 2.2; Schwede, Global homotopy theory, arXiv:1802.09382; May, A Concise Course in
Algebraic Topology.
Catalogue: ht-con-singular-complex-of-a-space. -/
abbrev SingularDeltaComplex (X : TopCat.{u}) : Type u :=
  SemiSimplicialObject.realization (singularSemiSSet X)

/-- Milnor's functorial CW approximation `Y ↦ |Sing Y|`: the geometric realization of the
singular simplicial set of `Y`, a CW complex whose cells come from the nondegenerate singular
simplices of `Y` (degenerate simplices are collapsed), as a functor on spaces.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §7.9.
See more: May, A Concise Course in Algebraic Topology, Chapter 16, §2; Cohen, Bundles, Manifolds, and
Homotopy, Theorem 5.25; Cohen, Bundles, Homotopy, and Manifolds, Theorem 4.23.
Catalogue: ht-con-milnor-s-functorial-cw-approximation. -/
noncomputable def milnorCWApproximation : TopCat.{u} ⥤ TopCat.{u} :=
  TopCat.toSSet ⋙ SSet.toTop

end TopCat
