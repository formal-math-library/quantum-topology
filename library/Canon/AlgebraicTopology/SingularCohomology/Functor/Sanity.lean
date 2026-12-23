/-
Tests for singular cohomology as a functor.
-/
import Canon.AlgebraicTopology.SingularCohomology.Functor
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularCohomology.Torsion
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Instances.RatLemmas

/-!
# Tests for `AlgebraicTopology.singularCohomologyB.functor`

The functor gives back the modules `H^n(X; A)` and the pull-backs of
`Canon.AlgebraicTopology.SingularCohomology`.  Its value on a space is the kernel of the
coboundary modulo its image in the dual of Mathlib's singular chain complex, the form in which
the sources define it.  Values: a point, path-connected spaces in degree `0`, the circle and the
torus in degree `1`, the real projective plane with its class of order two in `H^2`, contractible
spaces; `H^0(ℚ; ℤ)` is not `H_0(ℚ; ℤ)`.  On maps: constant maps induce zero in positive degrees,
the power maps of the circle act by multiplication on `H^1`, homotopic maps induce the same
map, and homotopy equivalences induce isomorphisms.
-/

namespace AlgebraicTopology

universe u v w

open CategoryTheory Simplicial Opposite

/-- The functor sends a space to the module `H^n(X; A)` of
`AlgebraicTopology.singularCohomologyB`. -/
theorem singularCohomologyB.functor_obj (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A]
    [Module R A] (n : ℕ) (X : Type u) [TopologicalSpace X] :
    (singularCohomologyB.functor R A n).obj (op (TopCat.of X)) =
      ModuleCat.of R (singularCohomologyB R X A n) :=
  rfl

/-- The functor sends a continuous map to its pull-back
`AlgebraicTopology.singularCohomologyB.map`. -/
theorem singularCohomologyB.functor_map (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A]
    [Module R A] (n : ℕ) {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    (singularCohomologyB.functor R A n).map (TopCat.ofHom f).op =
      ModuleCat.ofHom (singularCohomologyB.map R A n f) :=
  rfl

/-- The definition in the form of the sources: with `S_*(X; R)` Mathlib's singular chain complex
with coefficients in `R` and `δ` composition with its boundary, the value of the functor on `X`
is the kernel of `δ : Hom_R (S_n, A) → Hom_R (S_{n+1}, A)` modulo the image of
`δ : Hom_R (S_{n-1}, A) → Hom_R (S_n, A)`. -/
theorem singularCohomologyB.functor_obj_equiv_ker_mod_range (R : Type w) [CommRing R]
    (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ) (X : Type u) [TopologicalSpace X] :
    Nonempty ((singularCohomologyB.functor R A n).obj (op (TopCat.of X)) ≃ₗ[R]
      (LinearMap.ker (LinearMap.lcomp R A
          ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
            (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom) ⧸
        (LinearMap.range (LinearMap.lcomp R A
          ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
            (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d n (n - 1)).hom)).submoduleOf
          (LinearMap.ker (LinearMap.lcomp R A
            ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
              (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom)))) :=
  ⟨singularCohomologyEquivDual R X A n⟩

/-- Value: in degree `0` a path-connected space has the coefficient module as cohomology. -/
theorem singularCohomologyB.functor_zero_obj_of_pathConnected (R : Type w) [CommRing R]
    (A : Type v) [AddCommGroup A] [Module R A] (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] :
    Nonempty ((singularCohomologyB.functor R A 0).obj (op (TopCat.of X)) ≃ₗ[R] A) :=
  ⟨singularCohomologyZeroEquivOfPathConnected R X A⟩

/-- Example: the cohomology of a one-point space vanishes in every positive degree. -/
theorem singularCohomologyB.functor_obj_punit (R : Type w) [CommRing R] (A : Type v)
    [AddCommGroup A] [Module R A] (n : ℕ) (hn : n ≠ 0) :
    Subsingleton ((singularCohomologyB.functor R A n).obj (op (TopCat.of PUnit.{u + 1}))) :=
  subsingleton_singularCohomology_of_subsingleton R PUnit A hn

/-- Example: the integral cohomology of a one-point space in degree `0` is `ℤ`. -/
theorem singularCohomologyB.functor_zero_obj_punit_int :
    Nonempty ((singularCohomologyB.functor ℤ ℤ 0).obj (op (TopCat.of PUnit.{u + 1})) ≃ₗ[ℤ] ℤ) :=
  ⟨singularCohomologyZeroEquivOfPathConnected ℤ PUnit ℤ⟩

/-- Example: the first cohomology of the circle is the coefficient module. -/
theorem singularCohomologyB.functor_one_obj_circle (R : Type w) [CommRing R] (A : Type v)
    [AddCommGroup A] [Module R A] :
    Nonempty ((singularCohomologyB.functor R A 1).obj (op (TopCat.of Circle)) ≃ₗ[R] A) :=
  ⟨singularCohomologyOneCircle R A⟩

/-- Example: the first integral cohomology of the torus is free abelian of rank two. -/
theorem singularCohomologyB.functor_one_obj_torus :
    Nonempty ((singularCohomologyB.functor ℤ ℤ 1).obj (op (TopCat.of (Circle × Circle)))
      ≃ₗ[ℤ] ℤ × ℤ) :=
  ⟨singularCohomologyOneTorusEquiv ℤ ℤ⟩

/-- Example: the first cohomology of the `2`-sphere vanishes. -/
theorem singularCohomologyB.functor_one_obj_sphere_two (R : Type w) [CommRing R] (A : Type v)
    [AddCommGroup A] [Module R A] :
    Subsingleton ((singularCohomologyB.functor R A 1).obj
      (op (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))) :=
  subsingleton_singularCohomology_one_sphere R A le_rfl

/-- Example (the real projective plane): for every quotient `P` of the unit sphere of `ℝ³` whose
fibres are the pairs of antipodal points, `H^0(P; ℤ) ≅ ℤ`, `H^1(P; ℤ) = 0`, `H^1(P; ℤ/2)` has two
elements, and `H^2(P; ℤ)` has a non-zero class `c` with `2 c = 0`. -/
theorem singularCohomologyB.functor_obj_projectivePlane (P : Type) [TopologicalSpace P]
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → P) (hq : Topology.IsQuotientMap q)
    (hfib : ∀ v w, q v = q w ↔ v = w ∨ v = -w) :
    Nonempty ((singularCohomologyB.functor ℤ ℤ 0).obj (op (TopCat.of P)) ≃ₗ[ℤ] ℤ) ∧
      Subsingleton ((singularCohomologyB.functor ℤ ℤ 1).obj (op (TopCat.of P))) ∧
      Nat.card ((singularCohomologyB.functor ℤ (ZMod 2) 1).obj (op (TopCat.of P))) = 2 ∧
      ∃ c : (singularCohomologyB.functor ℤ ℤ 2).obj (op (TopCat.of P)),
        c ≠ 0 ∧ (2 : ℤ) • c = 0 := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have := pathConnectedSpace_of_antipodal hq
  obtain ⟨x⟩ : Nonempty P := inferInstance
  have hX := card_fundamentalGroup_of_antipodal hq hfib x
  exact ⟨⟨singularCohomologyZeroEquivOfPathConnected ℤ P ℤ⟩,
    subsingleton_singularCohomology_one_int_of_card_eq_two x hX,
    card_singularCohomology_one_zmod_two_of_card_eq_two x hX,
    exists_singularCohomology_two_ne_zero_of_card_eq_two x hX⟩

/-- Value: the cohomology of a contractible space, such as Euclidean space, vanishes in every
positive degree. -/
theorem singularCohomologyB.functor_obj_of_contractible (R : Type w) [CommRing R] (A : Type v)
    [AddCommGroup A] [Module R A] (n : ℕ) (hn : n ≠ 0) (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] :
    Subsingleton ((singularCohomologyB.functor R A n).obj (op (TopCat.of X))) :=
  subsingleton_singularCohomology_of_contractibleSpace R X A hn

/-- Cohomology is not homology: there is no bijection between Mathlib's singular homology
`H_0(ℚ; ℤ)`, which is countable, and `H^0(ℚ; ℤ)`, the module of all functions `ℚ → ℤ`. -/
theorem singularCohomologyB.isEmpty_singularHomology_zero_rat_equiv_functor_obj :
    IsEmpty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ℚ)) ≃ (singularCohomologyB.functor ℤ ℤ 0).obj (op (TopCat.of ℚ))) :=
  isEmpty_singularHomology_zero_rat_equiv_singularCohomology

/-- Value: a constant map induces the zero map in every positive degree. -/
theorem singularCohomologyB.functor_map_const (R : Type w) [CommRing R] (A : Type v)
    [AddCommGroup A] [Module R A] (n : ℕ) (hn : n ≠ 0) (X Y : Type u) [TopologicalSpace X]
    [TopologicalSpace Y] (y : Y) :
    (singularCohomologyB.functor R A n).map (TopCat.ofHom (ContinuousMap.const X y)).op = 0 := by
  ext c
  exact LinearMap.congr_fun (singularCohomologyB.map_const R A hn y) c

/-- Value: the power map `z ↦ z ^ k` of the circle induces multiplication by `k` on the first
cohomology of the circle, under an identification of it with the coefficient module. -/
theorem singularCohomologyB.functor_map_zpow_circle (R : Type w) [CommRing R] (A : Type v)
    [AddCommGroup A] [Module R A] (k : ℤ) :
    ∃ e : (singularCohomologyB.functor R A 1).obj (op (TopCat.of Circle)) ≃ₗ[R] A,
      ∀ c, e ((singularCohomologyB.functor R A 1).map
        (TopCat.ofHom ⟨fun z : Circle => z ^ k, continuous_zpow k⟩).op c) = k • e c :=
  ⟨singularCohomologyOneCircle R A, singularCohomologyOneCircle_map_zpow R A k⟩

/-- Homotopy invariance: homotopic maps induce the same map on cohomology. -/
theorem singularCohomologyB.functor_map_eq_of_homotopic (R : Type w) [CommRing R] (A : Type v)
    [AddCommGroup A] [Module R A] (n : ℕ) {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f g : C(X, Y)) (h : f.Homotopic g) :
    (singularCohomologyB.functor R A n).map (TopCat.ofHom f).op =
      (singularCohomologyB.functor R A n).map (TopCat.ofHom g).op :=
  congrArg ModuleCat.ofHom (singularCohomologyB.map_eq_of_homotopic R A n h)

/-- A homotopy equivalence induces a bijection on cohomology. -/
theorem singularCohomologyB.functor_map_bijective_of_homotopyEquiv (R : Type w) [CommRing R]
    (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ) {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    Function.Bijective ((singularCohomologyB.functor R A n).map (TopCat.ofHom e.toFun).op) :=
  (singularCohomologyB.equivOfHomotopyEquiv R A n e).bijective

end AlgebraicTopology
