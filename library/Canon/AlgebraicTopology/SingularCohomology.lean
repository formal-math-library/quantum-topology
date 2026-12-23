import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Singular cohomology of a topological space

For a commutative ring `R`, an `R`-module `A` and a topological space `X`, the singular
`n`-cochains of `X` with coefficients in `A` are the functions from the singular `n`-simplices of
`X` to `A`; this is `Hom_R (S_n(X; R), A)`, since `S_n(X; R)` is free on the singular
`n`-simplices.  The singular simplices and their faces are those of Mathlib's singular simplicial
set `TopCat.toSSet`.

## Main definitions

* `AlgebraicTopology.singularCochain X A n`: the singular `n`-cochains.
* `AlgebraicTopology.singularCoboundary R X A n`: the coboundary `δ` from `n`-cochains to
  `(n + 1)`-cochains, dual to the boundary of singular chains.
* `AlgebraicTopology.singularCocyclesB R X A n`, `AlgebraicTopology.singularCoboundariesB R X A n`:
  the submodules of cocycles and of coboundaries.
* `AlgebraicTopology.singularCohomologyB R X A n`: the `R`-module `H^n(X; A)`.
* `AlgebraicTopology.singularCochainMap R A n f`, `AlgebraicTopology.singularCocycleMap R A n f`,
  `AlgebraicTopology.singularCohomologyB.map R A n f`: the pull-back `f^*` along a continuous
  map `f`, on cochains, on cocycles and on cohomology.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- The singular `n`-cochains of `X` with coefficients in `A`: the `A`-valued functions on the
singular `n`-simplices of `X`, which are the `n`-simplices of Mathlib's singular simplicial set
of `X`, that is, the continuous maps from the standard `n`-simplex to `X`. -/
abbrev singularCochain (n : ℕ) : Type (max u v) :=
  (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → A

/-- The coboundary `δ` of singular cochains of `X` with coefficients in `A`, from `n`-cochains to
`(n + 1)`-cochains: `(δ φ) σ = ∑ i, (-1) ^ i • φ (d_i σ)`, the sum over the `n + 2` faces `d_i σ`
of the singular `(n + 1)`-simplex `σ`. -/
noncomputable def singularCoboundary (n : ℕ) :
    singularCochain X A n →ₗ[R] singularCochain X A (n + 1) where
  toFun φ σ :=
    ∑ i : Fin (n + 2),
      ((-1) ^ (i : ℕ) : ℤ) • φ ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)
  map_add' φ ψ := by
    funext σ
    simp [Finset.sum_add_distrib]
  map_smul' r φ := by
    funext σ
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- The singular `n`-cocycles of `X` with coefficients in `A`: the cochains killed by the
coboundary. -/
noncomputable def singularCocyclesB (n : ℕ) : Submodule R (singularCochain X A n) :=
  LinearMap.ker (singularCoboundary R X A n)

/-- The singular `n`-coboundaries of `X` with coefficients in `A`: the image of the coboundary
from `(n - 1)`-cochains; in degree `0`, where there are no cochains of lower degree, only the
zero cochain. -/
noncomputable def singularCoboundariesB (n : ℕ) : Submodule R (singularCochain X A n) :=
  match n with
  | 0 => ⊥
  | m + 1 => LinearMap.range (singularCoboundary R X A m)

/-- The `n`-th **singular cohomology** `H^n(X; A)` of a topological space `X` with coefficients
in a module `A` over a commutative ring `R`: the quotient of the `R`-module of singular
`n`-cocycles by the submodule of singular `n`-coboundaries.  It is an `R`-module, with the
structure of the quotient: the instances `singularCohomologyB.instAddCommGroup` and
`singularCohomologyB.instModule` that follow.  The `n`-cochains are the `A`-valued functions on
the singular `n`-simplices of `X`; as the module `S_n(X; R)` of singular chains is free on these
simplices, this is `Hom_R (S_n(X; R), A)`, and the coboundary is dual to the boundary of singular
chains.  Integral cohomology `H^n(X)` is `singularCohomologyB ℤ X ℤ n`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.26.
See more: Miller, Lectures on Algebraic Topology, Notation 26.4, Definition 26.5 -/
noncomputable def singularCohomologyB (n : ℕ) : Type (max u v) :=
  singularCocyclesB R X A n ⧸
    (singularCoboundariesB R X A n).submoduleOf (singularCocyclesB R X A n)

/-- The addition of singular cohomology classes: that of the quotient of the cocycles by the
coboundaries. -/
noncomputable instance singularCohomologyB.instAddCommGroup (n : ℕ) :
    AddCommGroup (singularCohomologyB R X A n) :=
  Submodule.Quotient.addCommGroup _

/-- The `R`-module structure of singular cohomology: that of the quotient of the cocycles by the
coboundaries. -/
noncomputable instance (priority := high) singularCohomologyB.instModule (n : ℕ) :
    Module R (singularCohomologyB R X A n) :=
  Submodule.Quotient.module _

variable {X} {Y : Type u} [TopologicalSpace Y]

/-- The pull-back of singular cochains along a continuous map `f : X → Y`: a cochain `φ` of `Y`
goes to the cochain `σ ↦ φ (f ∘ σ)` of `X`. -/
noncomputable def singularCochainMap (n : ℕ) (f : C(X, Y)) :
    singularCochain Y A n →ₗ[R] singularCochain X A n :=
  LinearMap.funLeft R A ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌))

/-- The pull-back of singular cochains commutes with the coboundary. -/
theorem singularCochainMap_singularCoboundary (n : ℕ) (f : C(X, Y))
    (φ : singularCochain Y A n) :
    singularCochainMap R A (n + 1) f (singularCoboundary R Y A n φ) =
      singularCoboundary R X A n (singularCochainMap R A n f φ) := by
  funext σ
  simp only [singularCochainMap, singularCoboundary, LinearMap.funLeft_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact Finset.sum_congr rfl fun i _ => by rw [SSet.δ_naturality_apply]

/-- The pull-back of singular cocycles along a continuous map `f : X → Y`: the restriction of
the pull-back of cochains, which sends cocycles to cocycles. -/
noncomputable def singularCocycleMap (n : ℕ) (f : C(X, Y)) :
    singularCocyclesB R Y A n →ₗ[R] singularCocyclesB R X A n :=
  (singularCochainMap R A n f).restrict fun φ hφ => by
    rw [singularCocyclesB, LinearMap.mem_ker] at hφ ⊢
    rw [← singularCochainMap_singularCoboundary, hφ, map_zero]

/-- The pull-back of singular cocycles sends coboundaries to coboundaries. -/
theorem singularCoboundaries_le_comap_singularCocycleMap (n : ℕ) (f : C(X, Y)) :
    (singularCoboundariesB R Y A n).submoduleOf (singularCocyclesB R Y A n) ≤
      ((singularCoboundariesB R X A n).submoduleOf (singularCocyclesB R X A n)).comap
        (singularCocycleMap R A n f) := by
  rintro ⟨φ, hφ⟩ hb
  simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
    singularCocycleMap, LinearMap.coe_restrict_apply] at hb ⊢
  cases n with
  | zero =>
    simp only [singularCoboundariesB] at hb ⊢
    simp_all
  | succ m =>
    simp only [singularCoboundariesB, LinearMap.mem_range] at hb ⊢
    obtain ⟨ψ, rfl⟩ := hb
    exact ⟨singularCochainMap R A m f ψ, (singularCochainMap_singularCoboundary R A m f ψ).symm⟩

/-- The homomorphism `f^* : H^n(Y; A) → H^n(X; A)` induced on singular cohomology by a
continuous map `f : X → Y`: the class of a cocycle `φ` goes to the class of `σ ↦ φ (f ∘ σ)`.
It is the action on morphisms of the contravariant functor `H^n(-; A)` of Theorem 1.21.

Convention: the map on cohomology that the cochain pull-back `f^*` induces, which is the functor of Theorem 1.21 on morphisms; `f^*` on cochains itself is `singularCochainMap`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.28.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §73.5, Definition before Lemma 73.13; Lemma
73.13(1); Rognes, Lecture Notes on Algebraic Topology II -/
noncomputable def singularCohomologyB.map (n : ℕ) (f : C(X, Y)) :
    singularCohomologyB R Y A n →ₗ[R] singularCohomologyB R X A n :=
  Submodule.mapQ _ _ (singularCocycleMap R A n f)
    (singularCoboundaries_le_comap_singularCocycleMap R A n f)

end AlgebraicTopology
