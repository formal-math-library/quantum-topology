import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Abelian.Ext

/-!
# Ext groups from a projective resolution

For modules `M` and `N` over a ring `R` and a projective resolution `⋯ → P₁ → P₀ → M → 0` of
`M`, the group `Ext^n_R(M, N)` is the `n`-th cohomology group of the cochain complex
`Hom_R(P_M, N)` obtained by applying `Hom_R(-, N)` to the deleted resolution
`P_M = (⋯ → P₁ → P₀ → 0)`.

## Main definition

* `CategoryTheory.ProjectiveResolution.extGroup P N n`: the group `H^n(Hom_R(P_M, N))`, for a
  projective resolution `P` of `M`.
-/

universe v u

namespace CategoryTheory.ProjectiveResolution

variable {R : Type u} [Ring R] {M : ModuleCat.{v} R}

/-- The group `Ext^n_R(M, N)` of two modules `M` and `N` over a ring `R`, computed from a
projective resolution `P` of `M`: the `n`-th cohomology group `H^n(Hom_R(P_M, N))` of the cochain
complex `Hom_R(P_M, N)`. Here `P_M = P.complex` is the deleted resolution `⋯ → P₁ → P₀ → 0`, and
`Hom_R(P_M, N)` (`ChainComplex.linearYonedaObj`) has the group `Hom_R(P_n, N)` in degree `n`,
its coboundary maps being precomposition with the differentials of `P_M`.

See more: Sharifi, Abstract Algebra, Definition 12.8.18 and Proposition 12.8.20; Cohen, Bundles,
Manifolds, and Homotopy; Lentner–Mierach–Schweigert–Sommerhäuser, Hochschild Cohomology, Modular
Tensor Categories, and Mapping Class Groups I, arXiv:2003.06527, 3.1
See more: egno-tensor-categories p.24
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.55.
See more: Sharifi, Abstract Algebra, Definition 12.8.18 and Proposition 12.8.20; Cohen, Bundles,
Manifolds, and Homotopy; Lentner–Mierach–Schweigert–Sommerhäuser, Hochschild Cohomology, Modular
Tensor Categories, and Mapping Class Groups I, arXiv:2003.06527, 3.1
Convention: `R` is any ring and modules are left modules. The groups `Hom_R(P_n, N)` and the cohomology are abelian groups, written as `ℤ`-modules. A projective resolution of `M` is Mathlib's `ProjectiveResolution`: a complex `P.complex` of projective modules in degrees `n ≥ 0` with a quasi-isomorphism `P.π` onto `M` placed in degree zero, that is, an exact sequence `⋯ → P₁ → P₀ → M → 0`. -/
noncomputable def extGroup (P : ProjectiveResolution M) (N : ModuleCat.{v} R) (n : ℕ) :
    ModuleCat.{v} ℤ :=
  (P.complex.linearYonedaObj ℤ N).homology n

end CategoryTheory.ProjectiveResolution
