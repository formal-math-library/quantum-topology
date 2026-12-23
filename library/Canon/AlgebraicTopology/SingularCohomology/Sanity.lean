import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularCohomology.Torsion
import Canon.Lemmas.SingularHomology.SphereHomology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Instances.RatLemmas

/-!
# Tests for singular cohomology

Values: `H^0` is the module of functions on the set of path components; the cohomology of a
point is the coefficient module in degree `0` and vanishes above; `H^0(ℚ; ℤ)` is the module of
all functions `ℚ → ℤ` and is not isomorphic to `H_0(ℚ; ℤ)`; `H^1` of a path-connected space is
the module of homomorphisms from its fundamental group to the coefficients, so that `H^1` of the
circle is the coefficient module, `H^1` of the torus is free of rank two and `H^1` of a simply
connected space such as the `2`-sphere vanishes; over a field the cohomology of the `d`-sphere is
the coefficient space in degree `d`; for a path-connected space whose fundamental
group has two elements, such as the real projective plane, `H^1(X; ℤ) = 0`, `H^1(X; ℤ/2)` has
two elements and `H^2(X; ℤ)` has a non-zero class of order two; the cohomology of a contractible
space, such as Euclidean space, vanishes in positive degrees.

The facts behind the definition: the coboundary of a function on a path is the value at the end
minus the value at the start; `δ ∘ δ = 0`; singular cohomology is the cohomology of the dual of
Mathlib's singular chain complex, pairs with Mathlib's singular homology by evaluation, and is
the dual of homology for coefficients in a field.

The pull-back: its functoriality, its values in degree `0`, on constant maps and on the power
maps of the circle, its description in degree `1` as composition with the map of fundamental
groups, and its homotopy invariance.
-/

namespace AlgebraicTopology

universe u v w

open CategoryTheory Simplicial Opposite

section Cochains

/-- Property: the coboundary of a coboundary vanishes. -/
theorem singularCoboundary_singularCoboundary_eq_zero (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ)
    (φ : singularCochain X A n) :
    singularCoboundary R X A (n + 1) (singularCoboundary R X A n φ) = 0 :=
  singularCoboundary_sq_apply R X A n φ

/-- Value: the coboundary of a `0`-cochain `φ`, evaluated on the singular `1`-simplex of a path
from `x` to `y`, is the value of `φ` at `y` minus its value at `x`. -/
theorem singularCoboundary_zero_ofPath_eq_sub (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] (φ : singularCochain X A 0)
    {x y : X} (p : Path x y) :
    singularCoboundary R X A 0 φ (SingularSimplex.ofPath p) =
      φ (SingularSimplex.vertexAt y) - φ (SingularSimplex.vertexAt x) :=
  singularCoboundary_zero_ofPath φ p

/-- Property: every coboundary is a cocycle. -/
theorem singularCoboundaries_le_cocycles (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ) :
    singularCoboundariesB R X A n ≤ singularCocyclesB R X A n :=
  fun _ h => mem_singularCocycles_of_mem_singularCoboundaries R X A n h

/-- Value: a `0`-cochain is a cocycle exactly when it takes the same value at any two points
joined by a path. -/
theorem mem_singularCocycles_zero_iff_joined (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] (φ : singularCochain X A 0) :
    φ ∈ singularCocyclesB R X A 0 ↔
      ∀ x y : X, Joined x y →
        φ (SingularSimplex.vertexAt x) =
          φ (SingularSimplex.vertexAt y) :=
  mem_singularCocycles_zero_iff

/-- Property: the singular cochain complex is the dual of the singular chain complex.  The
`n`-cochains with coefficients in `A` are identified with the `R`-linear maps from the module of
singular `n`-chains with coefficients in `R` (the chains of Mathlib's singular chain complex) to
`A`, a cochain `φ` going to the linear map with value `φ σ` on the chain `1 · σ` of each simplex
`σ`; under this identification the coboundary is composition with the boundary of chains. -/
theorem singularCochain_equiv_hom_chains (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] :
    ∃ e : ∀ n : ℕ, singularCochain X A n ≃ₗ[R]
        ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X n →ₗ[R] A),
      (∀ (n : ℕ) (φ : singularCochain X A n) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌),
        e n φ (singularSimplexChain R σ) = φ σ) ∧
      ∀ (n : ℕ) (φ : singularCochain X A n)
        (c : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X (n + 1)),
        e (n + 1) (singularCoboundary R X A n φ) c =
          e n φ (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
            (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom c) :=
  ⟨fun n => singularChainEvalEquiv R n,
    fun _ φ σ => singularChainEval_singularSimplexChain R φ σ,
    fun _ φ c => (singularChainEval_d R φ c).symm⟩

/-- Property: singular cohomology is the cohomology of the dual of the singular chain complex.
With `S_*(X; R)` Mathlib's singular chain complex with coefficients in `R` and `δ` composition
with its boundary, `H^n(X; A)` is the kernel of `δ : Hom_R (S_n, A) → Hom_R (S_{n+1}, A)` modulo
the image of `δ : Hom_R (S_{n-1}, A) → Hom_R (S_n, A)`, the latter being for `n = 0` composition
with the zero map `S_0 → S_0` of the complex; the class of a cocycle `φ` corresponds to the
class of the linear map with value `φ σ` on the chain `1 · σ` of each singular simplex `σ`. -/
theorem singularCohomology_equiv_ker_mod_range (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ) :
    ∃ e : singularCohomologyB R X A n ≃ₗ[R]
        (LinearMap.ker (LinearMap.lcomp R A
            ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
              (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom) ⧸
          (LinearMap.range (LinearMap.lcomp R A
            ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
              (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d n (n - 1)).hom)).submoduleOf
            (LinearMap.ker (LinearMap.lcomp R A
              ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
                (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom))),
      ∀ (φ : singularCocyclesB R X A n)
        (L : LinearMap.ker (LinearMap.lcomp R A
          ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
            (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom)),
        (∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌,
          (L : _ →ₗ[R] A) (singularSimplexChain R σ) = (φ : singularCochain X A n) σ) →
          e (Submodule.Quotient.mk φ) = Submodule.Quotient.mk L :=
  ⟨singularCohomologyEquivDual R X A n, singularCohomologyEquivDual_mk R n⟩

/-- Property: a cocycle vanishes on boundaries and a coboundary vanishes on cycles, so that
evaluation is a pairing between cohomology and homology.  There is an `R`-linear map from
`H^n(X; A)` to the linear maps `H_n(X; R) → A`, with `H_n(X; R)` Mathlib's singular homology,
sending the class of a cocycle `φ` to the map whose value on the class of a cycle `z` is the
value on `z` of the linear extension of `φ` to chains. -/
theorem singularCohomologyB.exists_pairing_singularHomology (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ) :
    ∃ p : singularCohomologyB R X A n →ₗ[R]
        ((((singularHomologyFunctor (ModuleCat.{max u w} R) n).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) →ₗ[R] A),
      ∀ (φ : singularCocyclesB R X A n)
        (L : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X n →ₗ[R] A),
        (∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌,
          L (singularSimplexChain R σ) = (φ : singularCochain X A n) σ) →
        ∀ z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
            (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles n,
          p (Submodule.Quotient.mk φ)
              (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
                (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homologyπ n).hom z) =
            L (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
              (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles n).hom z) :=
  ⟨singularCohomologyB.kronecker R X A n, fun φ L hL z => by
    rw [singularCohomologyB.kronecker_mk_homologyπ,
      singularChain_linearMap_ext R (f := L)
        (g := singularChainEval R n (φ : singularCochain X A n)) fun σ => by
          rw [hL, singularChainEval_singularSimplexChain]]⟩

/-- Property: with coefficients in a field `k`, cohomology is the dual of homology: `H^n(X; k)`
is isomorphic to the space of linear maps `H_n(X; k) → k`, where `H_n(X; k)` is Mathlib's
singular homology, and more generally `H^n(X; A)` is isomorphic to the space of linear maps
`H_n(X; k) → A` for every `k`-vector space `A`. -/
theorem nonempty_singularCohomology_equiv_dual_singularHomology_of_field (k : Type w) [Field k]
    (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module k A] (n : ℕ) :
    Nonempty (singularCohomologyB k X A n ≃ₗ[k]
      ((((singularHomologyFunctor (ModuleCat.{max u w} k) n).obj
        (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)) →ₗ[k] A)) :=
  ⟨LinearEquiv.ofBijective _ (singularCohomologyB.kronecker_bijective_of_field k X A n)⟩

end Cochains

section Values

/-- Value: `H^0(X; A)` is the module of `A`-valued functions on the set of path components of
`X`; the class of a `0`-cocycle `φ` is the function sending the path component of a point `x`
to the value of `φ` at `x`. -/
theorem singularCohomology_zero_equiv_functions (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] :
    ∃ e : singularCohomologyB R X A 0 ≃ₗ[R] (ZerothHomotopy X → A),
      ∀ (φ : singularCocyclesB R X A 0) (x : X),
        e (Submodule.Quotient.mk φ) (ZerothHomotopy.mk x) =
          (φ : singularCochain X A 0) (SingularSimplex.vertexAt x) :=
  ⟨singularCohomologyZeroEquiv R X A, fun _ _ => rfl⟩

/-- Value: the zeroth cohomology of a path-connected space is the coefficient module. -/
theorem nonempty_singularCohomology_zero_equiv_of_pathConnected (R : Type w) [CommRing R]
    (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A]
    [PathConnectedSpace X] :
    Nonempty (singularCohomologyB R X A 0 ≃ₗ[R] A) :=
  ⟨singularCohomologyZeroEquivOfPathConnected R X A⟩

/-- Example: the cohomology of a one-point space vanishes in every positive degree. -/
theorem subsingleton_singularCohomology_punit (R : Type w) [CommRing R] (A : Type v)
    [AddCommGroup A] [Module R A] (n : ℕ) (hn : n ≠ 0) :
    Subsingleton (singularCohomologyB R PUnit.{u + 1} A n) :=
  subsingleton_singularCohomology_of_subsingleton R PUnit A hn

/-- Example: the integral cohomology of a one-point space in degree `0` is `ℤ`. -/
theorem nonempty_singularCohomology_zero_punit_int :
    Nonempty (singularCohomologyB ℤ PUnit.{u + 1} ℤ 0 ≃ₗ[ℤ] ℤ) :=
  ⟨singularCohomologyZeroEquivOfPathConnected ℤ PUnit ℤ⟩

/-- Example: `H^0(ℚ; ℤ)` is the module of all integer-valued functions on `ℚ`, the class of a
cocycle `φ` being the function whose value at a rational point is the value of `φ` there; this is
an uncountable product of copies of `ℤ`, unlike `H_0(ℚ; ℤ)`. -/
theorem singularCohomology_zero_rat :
    ∃ e : singularCohomologyB ℤ ℚ ℤ 0 ≃ₗ[ℤ] (ℚ → ℤ),
      ∀ (φ : singularCocyclesB ℤ ℚ ℤ 0) (x : ℚ),
        e (Submodule.Quotient.mk φ) x =
          (φ : singularCochain ℚ ℤ 0) (SingularSimplex.vertexAt x) :=
  ⟨singularCohomologyZeroEquivFun ℤ ℚ ℤ eq_of_joined_of_totallyDisconnectedSpace,
    fun _ _ => rfl⟩

/-- Example: the zeroth integral homology and cohomology of `ℚ` are not isomorphic; there is not
even a bijection between them, `H_0(ℚ; ℤ)`, Mathlib's singular homology, being countable and
`H^0(ℚ; ℤ)` uncountable. -/
theorem isEmpty_singularHomology_zero_rat_addEquiv_singularCohomology :
    IsEmpty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ℚ)) ≃+ singularCohomologyB ℤ ℚ ℤ 0) :=
  ⟨fun e => isEmpty_singularHomology_zero_rat_equiv_singularCohomology.false e.toEquiv⟩

/-- Value: the first cohomology of a path-connected space `X` is the module of homomorphisms
from the fundamental group of `X` to the coefficient module; the class of a `1`-cocycle `φ` is
the homomorphism whose value on the class of a loop `γ` is `φ` of the singular simplex of `γ`. -/
theorem singularCohomology_one_equiv_hom (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] [PathConnectedSpace X]
    (x : X) :
    ∃ e : singularCohomologyB R X A 1 ≃ₗ[R] (Additive (FundamentalGroup X x) →+ A),
      ∀ (φ : singularCocyclesB R X A 1) (γ : Path x x),
        e (Submodule.Quotient.mk φ)
            (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
          (φ : singularCochain X A 1) (SingularSimplex.ofPath γ) :=
  ⟨singularCohomologyOneEquivHom R X A x, fun _ _ => rfl⟩

/-- Example: the first cohomology of the circle is the coefficient module, the class of a
`1`-cocycle `φ` being its value on the loop that runs once counterclockwise around the circle. -/
theorem singularCohomology_one_circle (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A]
    [Module R A] :
    ∃ e : singularCohomologyB R Circle A 1 ≃ₗ[R] A,
      ∀ φ : singularCocyclesB R Circle A 1,
        e (Submodule.Quotient.mk φ) =
          (φ : singularCochain Circle A 1) (SingularSimplex.ofPath (Circle.loop 0 1)) :=
  ⟨singularCohomologyOneCircle R A, singularCohomologyOneCircle_mk⟩

/-- Example: the first integral cohomology of the circle is not zero. -/
theorem nontrivial_singularCohomology_one_circle :
    Nontrivial (singularCohomologyB ℤ Circle ℤ 1) :=
  (singularCohomologyOneCircle ℤ ℤ).toEquiv.nontrivial

/-- Value: the first cohomology of a simply connected space vanishes. -/
theorem subsingleton_singularCohomology_one_of_simplyConnected (R : Type w) [CommRing R]
    (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A]
    [SimplyConnectedSpace X] :
    Subsingleton (singularCohomologyB R X A 1) :=
  subsingleton_singularCohomology_one R X A

/-- Example: the first cohomology of the `2`-sphere vanishes. -/
theorem subsingleton_singularCohomology_one_sphere_two (R : Type w) [CommRing R] (A : Type v)
    [AddCommGroup A] [Module R A] :
    Subsingleton (singularCohomologyB R (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) A 1) :=
  subsingleton_singularCohomology_one_sphere R A le_rfl

/-- Value: with coefficients in a vector space `A` over a field, the cohomology of the sphere of
dimension `d ≥ 1` is `A` in degree `d` and vanishes in all other positive degrees. -/
theorem singularCohomology_sphere_of_field (k : Type w) [Field k] (A : Type v) [AddCommGroup A]
    [Module k A] (d : ℕ) (hd : d ≠ 0) :
    Nonempty (singularCohomologyB k (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) A d
        ≃ₗ[k] A) ∧
      ∀ n ≠ 0, n ≠ d → Subsingleton
        (singularCohomologyB k (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) A n) := by
  have h := fun n => LinearEquiv.ofBijective _ (singularCohomologyB.kronecker_bijective_of_field k
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) A n)
  constructor
  · obtain ⟨e⟩ := nonempty_singularHomology_sphere_linearEquiv (ModuleCat.of k (ULift.{0} k)) hd
    exact ⟨(h d).trans (((e.trans ULift.moduleEquiv).congrLeft A k).trans
      (LinearMap.ringLmapEquivSelf k k A))⟩
  · intro n hn hnd
    have := subsingleton_singularHomology_sphere (M := ModuleCat.of k (ULift.{0} k)) hn hnd
    exact (h n).injective.subsingleton

/-- Example: the first integral cohomology of the torus is free abelian of rank two. -/
theorem nonempty_singularCohomology_one_torus_equiv :
    Nonempty (singularCohomologyB ℤ (Circle × Circle) ℤ 1 ≃ₗ[ℤ] ℤ × ℤ) :=
  ⟨singularCohomologyOneTorusEquiv ℤ ℤ⟩

/-- Property: the first cohomology of a product of two path-connected spaces is the product of
their first cohomologies, through the pull-backs along the two projections. -/
theorem singularCohomology_one_prod_bijective (R : Type w) [CommRing R] (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] (A : Type v) [AddCommGroup A] [Module R A]
    [PathConnectedSpace X] [PathConnectedSpace Y] :
    Function.Bijective fun p : singularCohomologyB R X A 1 × singularCohomologyB R Y A 1 =>
      singularCohomologyB.map R A 1 (ContinuousMap.fst : C(X × Y, X)) p.1 +
        singularCohomologyB.map R A 1 (ContinuousMap.snd : C(X × Y, Y)) p.2 :=
  singularCohomologyOneProdMap_bijective R A

/-- Value (torsion, as in the example of the real projective plane): for a path-connected space
whose fundamental group has two elements, such as a real projective space of dimension at least
two, `H^1(X; ℤ)` vanishes, `H^1(X; ℤ/2)` has two elements, and `H^2(X; ℤ)` has a non-zero class
`c` with `2 c = 0`. -/
theorem singularCohomology_of_card_fundamentalGroup_eq_two (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) (hX : Nat.card (FundamentalGroup X x) = 2) :
    Subsingleton (singularCohomologyB ℤ X ℤ 1) ∧
      Nat.card (singularCohomologyB ℤ X (ZMod 2) 1) = 2 ∧
      ∃ c : singularCohomologyB ℤ X ℤ 2, c ≠ 0 ∧ (2 : ℤ) • c = 0 :=
  ⟨subsingleton_singularCohomology_one_int_of_card_eq_two x hX,
    card_singularCohomology_one_zmod_two_of_card_eq_two x hX,
    exists_singularCohomology_two_ne_zero_of_card_eq_two x hX⟩

/-- Value (torsion): for a path-connected space whose fundamental group is cyclic of order
`m ≥ 2`, such as a lens space, `H^1(X; ℤ)` vanishes, `H^1(X; ℤ/m)` does not, and `H^2(X; ℤ)` has a
non-zero class `c` with `m c = 0`. -/
theorem singularCohomology_of_fundamentalGroup_mulEquiv_zmod (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) (m : ℕ) (hm : 2 ≤ m)
    (e : FundamentalGroup X x ≃* Multiplicative (ZMod m)) :
    Subsingleton (singularCohomologyB ℤ X ℤ 1) ∧
      Nontrivial (singularCohomologyB ℤ X (ZMod m) 1) ∧
      ∃ c : singularCohomologyB ℤ X ℤ 2, c ≠ 0 ∧ (m : ℤ) • c = 0 := by
  have : NeZero m := ⟨by omega⟩
  have : Finite (FundamentalGroup X x) := Finite.of_equiv _ e.symm.toEquiv
  exact ⟨subsingleton_singularCohomology_one_int_of_finite x,
    nontrivial_singularCohomology_one_zmod_of_mulEquiv_zmod x hm e,
    exists_singularCohomology_two_ne_zero_of_mulEquiv_zmod x hm e⟩

/-- Example (the real projective plane): a real projective plane is the image `P` of the unit
sphere of `ℝ³` under a quotient map whose fibres are the pairs of antipodal points.  There is
one, and for each of them `H^0(P; ℤ) ≅ ℤ`, `H^1(P; ℤ) = 0`, `H^1(P; ℤ/2)` has two elements, and
`H^2(P; ℤ)` has a non-zero class `c` with `2 c = 0`. -/
theorem singularCohomology_projectivePlane :
    (∃ (P : Type) (_ : TopologicalSpace P)
        (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → P),
        Topology.IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w) ∧
      ∀ (P : Type) [TopologicalSpace P]
        (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → P),
        Topology.IsQuotientMap q → (∀ v w, q v = q w ↔ v = w ∨ v = -w) →
          Nonempty (singularCohomologyB ℤ P ℤ 0 ≃ₗ[ℤ] ℤ) ∧
            Subsingleton (singularCohomologyB ℤ P ℤ 1) ∧
            Nat.card (singularCohomologyB ℤ P (ZMod 2) 1) = 2 ∧
            ∃ c : singularCohomologyB ℤ P ℤ 2, c ≠ 0 ∧ (2 : ℤ) • c = 0 := by
  refine ⟨exists_antipodal_quotient (EuclideanSpace ℝ (Fin 3)), fun P _ q hq hfib => ?_⟩
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have := pathConnectedSpace_of_antipodal hq
  obtain ⟨x⟩ : Nonempty P := inferInstance
  have hX := card_fundamentalGroup_of_antipodal hq hfib x
  exact ⟨⟨singularCohomologyZeroEquivOfPathConnected ℤ P ℤ⟩,
    subsingleton_singularCohomology_one_int_of_card_eq_two x hX,
    card_singularCohomology_one_zmod_two_of_card_eq_two x hX,
    exists_singularCohomology_two_ne_zero_of_card_eq_two x hX⟩

end Values

section Functoriality

/-- Property: the pull-back along the identity map is the identity. -/
theorem singularCohomologyB.map_id_eq_id (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ) :
    singularCohomologyB.map R A n (ContinuousMap.id X) = LinearMap.id :=
  singularCohomologyB.map_id R A n

/-- Property: the pull-back is contravariantly functorial, `(g ∘ f)^* = f^* ∘ g^*`. -/
theorem singularCohomologyB.map_comp_eq_comp (R : Type w) [CommRing R] (X Y Z : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (A : Type v) [AddCommGroup A]
    [Module R A] (n : ℕ) (g : C(Y, Z)) (f : C(X, Y)) :
    singularCohomologyB.map R A n (g.comp f) =
      (singularCohomologyB.map R A n f).comp (singularCohomologyB.map R A n g) :=
  singularCohomologyB.map_comp R A n g f

/-- Property: the pull-back is dual to the push-forward of singular chains.  The class of a
cocycle `φ` of `Y` pulls back to the class of the cocycle whose value on every chain `c` of `X`
is the value of `φ` on the chain `f_* c` of Mathlib's singular chain functor. -/
theorem singularCohomologyB.map_mk_eq_dual_chainMap (R : Type w) [CommRing R] (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ)
    (f : C(X, Y)) (φ : singularCocyclesB R Y A n) :
    ∃ ψ : singularCocyclesB R X A n,
      singularCohomologyB.map R A n f (Submodule.Quotient.mk φ) = Submodule.Quotient.mk ψ ∧
      ∀ c : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X n,
        singularChainEval R n (ψ : singularCochain X A n) c =
          singularChainEval R n (φ : singularCochain Y A n)
            (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
              (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f)).f n).hom c) :=
  ⟨singularCocycleMap R A n f φ, singularCohomologyB.map_mk R A n f φ, fun c =>
    singularChainEval_singularCochainMap R f (φ : singularCochain Y A n) c⟩

/-- Value: in degree `0`, the pull-back along `f` of the class of a cocycle `φ` of `Y` is the
class of a cocycle of `X` whose value at a point `x` is the value of `φ` at `f x`. -/
theorem singularCohomologyB.map_zero_mk_eq (R : Type w) [CommRing R] (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] (A : Type v) [AddCommGroup A] [Module R A]
    (f : C(X, Y)) (φ : singularCocyclesB R Y A 0) :
    ∃ ψ : singularCocyclesB R X A 0,
      singularCohomologyB.map R A 0 f (Submodule.Quotient.mk φ) = Submodule.Quotient.mk ψ ∧
        ∀ x : X, (ψ : singularCochain X A 0) (SingularSimplex.vertexAt x) =
          (φ : singularCochain Y A 0) (SingularSimplex.vertexAt (f x)) :=
  ⟨singularCocycleMap R A 0 f φ, rfl, fun _ => rfl⟩

/-- Value: the pull-back along a constant map vanishes in every positive degree. -/
theorem singularCohomologyB.map_const_eq_zero (R : Type w) [CommRing R] (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ)
    (hn : n ≠ 0) (y : Y) :
    singularCohomologyB.map R A n (ContinuousMap.const X y) = 0 :=
  singularCohomologyB.map_const R A hn y

/-- Value: the pull-back along the power map `z ↦ z ^ k` of the circle is multiplication by `k`
on the first cohomology of the circle, identified with the coefficient module by evaluation on
the loop that runs once counterclockwise around the circle. -/
theorem singularCohomologyB.map_zpow_circle (R : Type w) [CommRing R] (A : Type v)
    [AddCommGroup A] [Module R A] (k : ℤ) :
    ∃ e : singularCohomologyB R Circle A 1 ≃ₗ[R] A,
      (∀ φ : singularCocyclesB R Circle A 1,
        e (Submodule.Quotient.mk φ) =
          (φ : singularCochain Circle A 1) (SingularSimplex.ofPath (Circle.loop 0 1))) ∧
      ∀ c : singularCohomologyB R Circle A 1,
        e (singularCohomologyB.map R A 1 ⟨fun z : Circle => z ^ k, continuous_zpow k⟩ c) =
          k • e c :=
  ⟨singularCohomologyOneCircle R A, singularCohomologyOneCircle_mk,
    singularCohomologyOneCircle_map_zpow R A k⟩

/-- Value: in degree `1` the pull-back is composition with the map of fundamental groups.  For
path-connected spaces, with first cohomology identified with the homomorphisms from the
fundamental group to the coefficient module by evaluating cocycles on loops, the homomorphism of
the class `f^* c` takes on the class of a loop `γ` of `X` the value of the homomorphism of `c`
on the class of the image loop `f ∘ γ`. -/
theorem singularCohomologyB.map_one_eq_comp_fundamentalGroup (R : Type w) [CommRing R]
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (A : Type v) [AddCommGroup A]
    [Module R A] [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X, Y)) (x : X) :
    ∃ (eX : singularCohomologyB R X A 1 ≃ₗ[R] (Additive (FundamentalGroup X x) →+ A))
      (eY : singularCohomologyB R Y A 1 ≃ₗ[R] (Additive (FundamentalGroup Y (f x)) →+ A)),
      (∀ (φ : singularCocyclesB R X A 1) (γ : Path x x),
        eX (Submodule.Quotient.mk φ)
            (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
          (φ : singularCochain X A 1) (SingularSimplex.ofPath γ)) ∧
      (∀ (φ : singularCocyclesB R Y A 1) (γ : Path (f x) (f x)),
        eY (Submodule.Quotient.mk φ)
            (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
          (φ : singularCochain Y A 1) (SingularSimplex.ofPath γ)) ∧
      ∀ (c : singularCohomologyB R Y A 1) (γ : Path x x),
        eX (singularCohomologyB.map R A 1 f c)
            (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
          eY c (Additive.ofMul (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (γ.map f.continuous)))) :=
  ⟨singularCohomologyOneEquivHom R X A x, singularCohomologyOneEquivHom R Y A (f x),
    fun _ _ => rfl, fun _ _ => rfl, fun c γ => by
      obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
      change singularCochainMap R A 1 f (φ : singularCochain Y A 1) (SingularSimplex.ofPath γ) =
        (φ : singularCochain Y A 1) (SingularSimplex.ofPath (γ.map f.continuous))
      rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath]⟩

end Functoriality

section HomotopyInvariance

/-- Property (homotopy invariance): homotopic maps induce the same homomorphism on
cohomology. -/
theorem singularCohomologyB.map_eq_map_of_homotopic (R : Type w) [CommRing R] (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ)
    (f g : C(X, Y)) (h : f.Homotopic g) :
    singularCohomologyB.map R A n f = singularCohomologyB.map R A n g :=
  singularCohomologyB.map_eq_of_homotopic R A n h

/-- Property: the pull-back along a homotopy equivalence is an isomorphism on cohomology. -/
theorem singularCohomologyB.map_bijective_of_homotopyEquiv (R : Type w) [CommRing R]
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (A : Type v) [AddCommGroup A]
    [Module R A] (n : ℕ) (e : ContinuousMap.HomotopyEquiv X Y) :
    Function.Bijective (singularCohomologyB.map R A n e.toFun) :=
  (singularCohomologyB.equivOfHomotopyEquiv R A n e).bijective

/-- Value: the cohomology of a contractible space vanishes in every positive degree. -/
theorem subsingleton_singularCohomology_of_contractible (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] [ContractibleSpace X] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ)
    (hn : n ≠ 0) :
    Subsingleton (singularCohomologyB R X A n) :=
  subsingleton_singularCohomology_of_contractibleSpace R X A hn

/-- Example: the integral cohomology of Euclidean space vanishes in every positive degree. -/
theorem subsingleton_singularCohomology_euclideanSpace (k n : ℕ) (hn : n ≠ 0) :
    Subsingleton (singularCohomologyB ℤ (EuclideanSpace ℝ (Fin k)) ℤ n) :=
  subsingleton_singularCohomology_of_contractibleSpace ℤ _ ℤ hn

end HomotopyInvariance

end AlgebraicTopology
