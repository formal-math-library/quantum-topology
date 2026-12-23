import Canon.AlgebraicTopology.RelativeCohomology
import Canon.Lemmas.RelativeCohomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The relative singular cochain complex

The cochain complex of the relative singular cochains of a pair of spaces with coefficients in a
module.
-/

universe u v w

open CategoryTheory

namespace AlgebraicTopology

/-- The relative singular cochain complex `S^*(X, S; M)` of a topological space `X` modulo a
subset `S`, with coefficients in a module `M` over a commutative ring `R`. In degree `q` it is
the `R`-module of relative `q`-cochains: the singular `q`-cochains of `X` with values in `M` that
vanish on every singular simplex lying in `S`; these are the `R`-linear maps from the relative
chains `S_q(X; R) / S_q(S; R)` to `M`. The coboundary `δ` is the dual of the boundary of chains,
`δ φ = φ ∘ ∂`: on a singular `(q + 1)`-simplex `σ` it is `∑ i, (-1) ^ i • φ (d_i σ)`.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.29.
See more: Friedl, Algebraic topology I-VI, §73.4, Definition; Anschütz, Lecture notes on étale
cohomology, Definition 2.14
Convention: the degree `q` is a natural number; the usual groups in negative degrees are zero. -/
noncomputable def relativeCochainComplex (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (M : Type v) [AddCommGroup M] [Module R M] (S : Set X) :
    CochainComplex (ModuleCat.{max u v} R) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of R (relativeCochains R X M S q))
    (fun q => ModuleCat.ofHom ((singularCoboundary R X M q).restrict
      fun _ hφ => singularCoboundary_mem_relativeCochains_of_mem hφ))
    (fun q => by
      ext φ σ
      exact congrFun (singularCoboundary_sq_apply R X M q φ.1) σ)

/-- The inclusion of the relative cochains of degree `q` in the singular cochains of `X`: the
singular cochain underlying a cochain of the relative complex. -/
noncomputable def relativeCochainComplex.toCochain (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (M : Type v) [AddCommGroup M] [Module R M] (S : Set X) (q : ℕ) :
    (relativeCochainComplex R X M S).X q →ₗ[R] singularCochain X M q where
  toFun φ := φ.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end AlgebraicTopology
