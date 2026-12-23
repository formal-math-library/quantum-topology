import Canon.AlgebraicTopology.SingularCohomologyModule
import Canon.AlgebraicTopology.SingularCohomology.Sanity

namespace AlgebraicTopology.SingularCohomologyModuleSanity

universe u v w

open CategoryTheory Simplicial Opposite

section Definition

/-- The notion is the singular cohomology of the theorem library, as an `R`-module: the identity
map is an `R`-linear isomorphism between the two. -/
theorem singularCohomologyModule_eq (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]
    (M : Type v) [AddCommGroup M] [Module R M] (q : ℕ) :
    singularCohomologyModule R X M q = singularCohomologyB R X M q ∧
      ∃ e : singularCohomologyModule R X M q ≃ₗ[R] singularCohomologyB R X M q, ∀ c, e c = c :=
  ⟨rfl, LinearEquiv.refl R _, fun _ => rfl⟩

/-- The form of the source: with `S_*(X; R)` Mathlib's singular chain complex and `δ` composition
with its boundary, `H^q(X; M)` is the kernel of `δ : Hom_R (S_q, M) → Hom_R (S_{q+1}, M)` modulo
the image of `δ : Hom_R (S_{q-1}, M) → Hom_R (S_q, M)`; for `q = 0` the latter map is composition
with the zero map of the complex. -/
theorem singularCohomologyModule_equiv_ker_mod_range (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (M : Type v) [AddCommGroup M] [Module R M] (q : ℕ) :
    Nonempty (singularCohomologyModule R X M q ≃ₗ[R]
        (LinearMap.ker (LinearMap.lcomp R M
            ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
              (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (q + 1) q).hom) ⧸
          (LinearMap.range (LinearMap.lcomp R M
            ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
              (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d q (q - 1)).hom)).submoduleOf
            (LinearMap.ker (LinearMap.lcomp R M
              ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
                (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (q + 1) q).hom)))) :=
  ⟨singularCohomologyEquivDual R X M q⟩

end Definition

section Values

/-- `H^0(X; M)` is the module of `M`-valued functions on the set of path components of `X`. -/
theorem singularCohomologyModule_zero (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (M : Type v) [AddCommGroup M] [Module R M] :
    Nonempty (singularCohomologyModule R X M 0 ≃ₗ[R] (ZerothHomotopy X → M)) :=
  ⟨singularCohomologyZeroEquiv R X M⟩

/-- The cohomology of a one-point space vanishes in every positive degree. -/
theorem subsingleton_singularCohomologyModule_punit (R : Type w) [CommRing R] (M : Type v)
    [AddCommGroup M] [Module R M] (q : ℕ) (hq : q ≠ 0) :
    Subsingleton (singularCohomologyModule R PUnit.{u + 1} M q) :=
  subsingleton_singularCohomology_of_subsingleton R PUnit M hq

/-- The integral cohomology of a one-point space in degree `0` is `ℤ`. -/
theorem singularCohomologyModule_zero_punit :
    Nonempty (singularCohomologyModule ℤ PUnit.{u + 1} ℤ 0 ≃ₗ[ℤ] ℤ) :=
  ⟨singularCohomologyZeroEquivOfPathConnected ℤ PUnit ℤ⟩

/-- The integral cohomology of a one-point space in degree `0` is not zero. -/
theorem nontrivial_singularCohomologyModule_zero_punit :
    Nontrivial (singularCohomologyModule ℤ PUnit.{u + 1} ℤ 0) :=
  (singularCohomologyZeroEquivOfPathConnected ℤ PUnit ℤ).toEquiv.nontrivial

/-- The first cohomology of the circle is the coefficient module, so `H^1(S¹; ℤ)` is not zero,
while the first cohomology of the `2`-sphere vanishes. -/
theorem singularCohomologyModule_one_circle_sphere (R : Type w) [CommRing R] (M : Type v)
    [AddCommGroup M] [Module R M] :
    Nonempty (singularCohomologyModule R Circle M 1 ≃ₗ[R] M) ∧
      Nontrivial (singularCohomologyModule ℤ Circle ℤ 1) ∧
      Subsingleton
        (singularCohomologyModule R (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) M 1) :=
  ⟨⟨singularCohomologyOneCircle R M⟩, nontrivial_singularCohomology_one_circle,
    subsingleton_singularCohomology_one_sphere R M le_rfl⟩

/-- The first integral cohomology of the torus is free abelian of rank two. -/
theorem singularCohomologyModule_one_torus :
    Nonempty (singularCohomologyModule ℤ (Circle × Circle) ℤ 1 ≃ₗ[ℤ] ℤ × ℤ) :=
  ⟨singularCohomologyOneTorusEquiv ℤ ℤ⟩

/-- Torsion: for a real projective plane `P`, the quotient of the unit sphere of `ℝ³` by the
antipodal map, `H^1(P; ℤ) = 0`, `H^1(P; ℤ/2)` has two elements and `H^2(P; ℤ)` has a non-zero
class `c` with `2 c = 0`. So the coefficient module matters. -/
theorem singularCohomologyModule_projectivePlane (P : Type) [TopologicalSpace P]
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → P) (hp : Topology.IsQuotientMap p)
    (hfib : ∀ v w, p v = p w ↔ v = w ∨ v = -w) :
    Subsingleton (singularCohomologyModule ℤ P ℤ 1) ∧
      Nat.card (singularCohomologyModule ℤ P (ZMod 2) 1) = 2 ∧
      ∃ c : singularCohomologyModule ℤ P ℤ 2, c ≠ 0 ∧ (2 : ℤ) • c = 0 :=
  (singularCohomology_projectivePlane.2 P p hp hfib).2

/-- The cohomology of a contractible space, such as Euclidean space, vanishes in every positive
degree. -/
theorem subsingleton_singularCohomologyModule_of_contractible (R : Type w) [CommRing R]
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X] (M : Type v) [AddCommGroup M]
    [Module R M] (q : ℕ) (hq : q ≠ 0) :
    Subsingleton (singularCohomologyModule R X M q) :=
  subsingleton_singularCohomology_of_contractibleSpace R X M hq

end Values

section Pullback

/-- The pull-back `f^*` of the source, induced by `c ↦ c ∘ f_*` on cochains, is contravariantly
functorial on the cohomology modules: `id^* = id` and `(g ∘ f)^* = f^* ∘ g^*`. -/
theorem singularCohomologyModule_map (R : Type w) [CommRing R] (X Y Z : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (M : Type v) [AddCommGroup M]
    [Module R M] (q : ℕ) (g : C(Y, Z)) (f : C(X, Y)) :
    (singularCohomologyB.map R M q (ContinuousMap.id X) :
        singularCohomologyModule R X M q →ₗ[R] singularCohomologyModule R X M q) =
        LinearMap.id ∧
      (singularCohomologyB.map R M q (g.comp f) :
        singularCohomologyModule R Z M q →ₗ[R] singularCohomologyModule R X M q) =
        (singularCohomologyB.map R M q f).comp (singularCohomologyB.map R M q g) :=
  ⟨singularCohomologyB.map_id R M q, singularCohomologyB.map_comp R M q g f⟩

/-- Homotopy invariance: a homotopy equivalence induces a bijection of cohomology modules. -/
theorem singularCohomologyModule_map_bijective (R : Type w) [CommRing R] (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] (M : Type v) [AddCommGroup M] [Module R M] (q : ℕ)
    (e : ContinuousMap.HomotopyEquiv X Y) :
    Function.Bijective (singularCohomologyB.map R M q e.toFun :
      singularCohomologyModule R Y M q → singularCohomologyModule R X M q) :=
  (singularCohomologyB.equivOfHomotopyEquiv R M q e).bijective

/-- The pull-back in the terms of the notion: on the classes of `H^q(-; M)`, `id^* c = c` and
`(g ∘ f)^* c = f^* (g^* c)`, so `f^*` is contravariantly functorial. -/
theorem singularCohomologyModule_map_apply (R : Type w) [CommRing R] (X Y Z : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (M : Type v) [AddCommGroup M]
    [Module R M] (q : ℕ) (g : C(Y, Z)) (f : C(X, Y)) :
    (∀ c : singularCohomologyModule R X M q,
        singularCohomologyB.map R M q (ContinuousMap.id X) c = c) ∧
      ∀ c : singularCohomologyModule R Z M q, singularCohomologyB.map R M q (g.comp f) c =
        singularCohomologyB.map R M q f (singularCohomologyB.map R M q g c) :=
  ⟨fun c => LinearMap.congr_fun (singularCohomologyB.map_id R M q) c,
    fun c => LinearMap.congr_fun (singularCohomologyB.map_comp R M q g f) c⟩

/-- The pull-back of the source on cochains: the pull-back `φ ↦ (σ ↦ φ (f ∘ σ))` of cochains
commutes with the coboundary, so it is a cochain map, and `f^*` sends the class of a cocycle `φ`
of `Y` to the class of the pulled-back cocycle of `X`. -/
theorem singularCohomologyModule_map_mk (R : Type w) [CommRing R] (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] (M : Type v) [AddCommGroup M] [Module R M] (q : ℕ)
    (f : C(X, Y)) :
    (∀ φ : singularCochain Y M q,
        singularCochainMap R M (q + 1) f (singularCoboundary R Y M q φ) =
          singularCoboundary R X M q (singularCochainMap R M q f φ)) ∧
      (∀ (φ : singularCochain Y M q) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌),
        singularCochainMap R M q f φ σ =
          φ ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋q⦌) σ)) ∧
      ∀ (φ : singularCocyclesB R Y M q) (c : singularCohomologyModule R Y M q),
        c = Submodule.Quotient.mk φ →
          ∃ ψ : singularCocyclesB R X M q,
            (ψ : singularCochain X M q) = singularCochainMap R M q f φ ∧
              singularCohomologyB.map R M q f c = Submodule.Quotient.mk ψ :=
  ⟨singularCochainMap_singularCoboundary R M q f, fun _ _ => rfl, by
    rintro φ c rfl
    exact ⟨singularCocycleMap R M q f φ, rfl, rfl⟩⟩

/-- Homotopy invariance in the terms of the notion: the pull-back along a homotopy equivalence
is a bijection from the classes of `H^q(Y; M)` to those of `H^q(X; M)`. -/
theorem singularCohomologyModule_map_bijective_apply (R : Type w) [CommRing R] (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] (M : Type v) [AddCommGroup M] [Module R M] (q : ℕ)
    (e : ContinuousMap.HomotopyEquiv X Y) :
    Function.Bijective fun c : singularCohomologyModule R Y M q =>
      (singularCohomologyB.map R M q e.toFun c : singularCohomologyModule R X M q) :=
  (singularCohomologyB.equivOfHomotopyEquiv R M q e).bijective

end Pullback

end AlgebraicTopology.SingularCohomologyModuleSanity
