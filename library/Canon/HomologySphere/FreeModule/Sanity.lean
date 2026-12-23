/-
Tests for the free module on the set of integral homology 3-spheres.
-/
import Canon.HomologySphere.FreeModule
import Canon.HomologySphere.FiniteType
import Canon.HomologySphere.HomeoClass.Sanity
import Canon.Manifold3.FiniteType.Sanity
import Canon.Lemmas.Manifold3.FiniteTypeAugmentation

/-!
# Tests for the free module on the set of integral homology spheres

* The classes of homology spheres form a basis: the basis elements are linearly independent and
  span the module, every element is a finite linear combination of basis elements in exactly one
  way, and a linear map out of the module is the same as a function on the set of classes.
* Examples: the basis elements of the 3-sphere and of the Poincaré homology sphere are distinct,
  and their difference is a non-zero element on which the augmentation, the sum of the
  coefficients, vanishes; over the zero ring the module is zero.
* Links: the filtrations of finite type theory are submodules of this module and start with the
  whole module; the module maps onto the free module on the set of classes of homology spheres
  under orientation-preserving homeomorphism (`HomologySphere.HomeoClass`), basis elements going
  to basis elements.
-/

namespace HomologySphere.FreeModuleSanity

open scoped Manifold ContDiff

open Manifold3

variable (R : Type*) [CommRing R]

/-! ### The basis -/

/-- The classes of integral homology spheres are a basis of the module: there is a basis indexed
by the set of classes whose member at a class is the basis element of that class. -/
theorem exists_basis :
    ∃ b : Module.Basis HomologySphereClass R (FreeModule R), ∀ c, b c = FreeModule.of R c := by
  let e : (HomologySphereClass →₀ R) ≃ₗ[R] FreeModule R :=
    LinearEquiv.refl R (HomologySphereClass →₀ R)
  refine ⟨Finsupp.basisSingleOne.map e, fun c => ?_⟩
  rw [Module.Basis.map_apply, Finsupp.coe_basisSingleOne]
  rfl

/-- The basis elements are linearly independent. -/
theorem linearIndependent_of : LinearIndependent R (FreeModule.of R) := by
  obtain ⟨b, hb⟩ := exists_basis R
  have h := b.linearIndependent
  rwa [show (b : HomologySphereClass → FreeModule R) = FreeModule.of R from funext hb] at h

/-- The basis elements span the module. -/
theorem span_range_of : Submodule.span R (Set.range (FreeModule.of R)) = ⊤ := by
  obtain ⟨b, hb⟩ := exists_basis R
  have h := b.span_eq
  rwa [show (b : HomologySphereClass → FreeModule R) = FreeModule.of R from funext hb] at h

/-- Every element of the module is a finite linear combination of basis elements in exactly one
way: there is exactly one family of coefficients with finite support whose combination it is. -/
theorem existsUnique_sum_smul_of (x : FreeModule R) :
    ∃! f : HomologySphereClass →₀ R, (f.sum fun c r => r • FreeModule.of R c) = x := by
  obtain ⟨b, hb⟩ := exists_basis R
  have key : ∀ f : HomologySphereClass →₀ R,
      (f.sum fun c r => r • FreeModule.of R c) = b.repr.symm f := by
    intro f
    rw [b.repr_symm_apply, Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun c _ => by rw [hb]
  refine ⟨b.repr x, (key _).trans (LinearEquiv.symm_apply_apply _ _), fun f hf => ?_⟩
  rw [← hf, key, LinearEquiv.apply_symm_apply]

/-- The module is free on the set of classes: every function from the set of classes of
homology spheres to an `R`-module extends to exactly one linear map. -/
theorem existsUnique_linearMap {N : Type*} [AddCommGroup N] [Module R N]
    (φ : HomologySphereClass → N) :
    ∃! Φ : FreeModule R →ₗ[R] N, ∀ c, Φ (FreeModule.of R c) = φ c := by
  obtain ⟨b, hb⟩ := exists_basis R
  refine ⟨b.constr R φ, fun c => by rw [← hb, b.constr_basis], fun Φ hΦ => ?_⟩
  refine b.ext fun c => ?_
  rw [b.constr_basis, hb, hΦ]

/-- The coefficient at a class: exactly one linear form on the module takes the value `1` at the
basis element of the class `c` and `0` at the basis element of every other class. -/
theorem existsUnique_coefficient (c : HomologySphereClass) :
    ∃! δ : FreeModule R →ₗ[R] R,
      δ (FreeModule.of R c) = 1 ∧ ∀ c', c' ≠ c → δ (FreeModule.of R c') = 0 := by
  classical
  obtain ⟨δ, hδ, huniq⟩ := existsUnique_linearMap R fun c' => if c' = c then (1 : R) else 0
  refine ⟨δ, ⟨by rw [hδ, if_pos rfl], fun c' hc' => by rw [hδ, if_neg hc']⟩, fun δ' hδ' => ?_⟩
  refine huniq δ' fun c' => ?_
  by_cases hc' : c' = c
  · rw [if_pos hc', hc', hδ'.1]
  · rw [if_neg hc', hδ'.2 c' hc']

/-- Over a ring with `0 ≠ 1`, distinct classes of homology spheres give distinct basis
elements. -/
theorem of_injective [Nontrivial R] : Function.Injective (FreeModule.of R) :=
  (linearIndependent_of R).injective

/-! ### Examples -/

/-- Example. Over a ring with `0 ≠ 1`, the basis elements of the 3-sphere and of the Poincaré
homology sphere, with any orientation, are distinct: their difference is not zero.  It is a
non-zero element of the module on which the sum of the coefficients vanishes. -/
theorem of_sphere_sub_of_poincareSphere [Nontrivial R]
    (o : Manifold.Orientation (𝓡 3) PoincareSphere) :
    FreeModule.of R (HomologySphereClass.mk FiniteTypeSanity.sphere
          FiniteTypeSanity.isIntegralHomologySphere_sphere) -
        FreeModule.of R (HomologySphereClass.mk { carrier := PoincareSphere, orientation := o }
          isIntegralHomologySphere_poincareSphere) ≠ 0 := by
  intro h
  exact (FiniteTypeSanity.mk_poincareSphere_ne_mk_sphere.2 o)
    (of_injective R (sub_eq_zero.1 h)).symm

/-- The augmentation: exactly one linear form on the module takes the value `1` at every basis
element; it is the sum of the coefficients, so its value at `2 a + 3 b - c` is `4` for basis
elements `a`, `b`, `c`, and it vanishes at the difference of two basis elements. -/
theorem existsUnique_augmentation :
    ∃! ε : FreeModule R →ₗ[R] R, ∀ c, ε (FreeModule.of R c) = 1 := by
  exact existsUnique_linearMap R fun _ => (1 : R)

/-- The value of the sum of the coefficients at `2 a + 3 b - c`. -/
theorem augmentation_value (ε : FreeModule R →ₗ[R] R) (hε : ∀ c, ε (FreeModule.of R c) = 1)
    (a b c : HomologySphereClass) :
    ε ((2 : R) • FreeModule.of R a + (3 : R) • FreeModule.of R b - FreeModule.of R c) = 4 ∧
      ε (FreeModule.of R a - FreeModule.of R b) = 0 := by
  constructor
  · rw [map_sub, map_add, map_smul, map_smul, hε, hε, hε]
    simp only [smul_eq_mul, mul_one]
    norm_num
  · rw [map_sub, hε, hε, sub_self]

/-- Over the zero ring the module is zero. -/
theorem subsingleton_of_subsingleton [Subsingleton R] : Subsingleton (FreeModule R) :=
  ⟨fun x y => by
    obtain ⟨b, -⟩ := exists_basis R
    exact b.repr.injective (Finsupp.ext fun _ => Subsingleton.elim _ _)⟩

/-- Over a ring with `0 ≠ 1` the module is not zero, and it is not generated by one basis
element: it contains two linearly independent elements. -/
theorem exists_linearIndependent_pair [Nontrivial R] :
    ∃ x y : FreeModule R, LinearIndependent R ![x, y] := by
  obtain ⟨o⟩ := FiniteTypeSanity.mk_poincareSphere_ne_mk_sphere.1
  have hne := FiniteTypeSanity.mk_poincareSphere_ne_mk_sphere.2 o
  refine ⟨FreeModule.of R (HomologySphereClass.mk { carrier := PoincareSphere, orientation := o }
    isIntegralHomologySphere_poincareSphere),
    FreeModule.of R (HomologySphereClass.mk FiniteTypeSanity.sphere
      FiniteTypeSanity.isIntegralHomologySphere_sphere), ?_⟩
  have h := (linearIndependent_of R).comp
    (![HomologySphereClass.mk { carrier := PoincareSphere, orientation := o }
      isIntegralHomologySphere_poincareSphere,
      HomologySphereClass.mk FiniteTypeSanity.sphere
        FiniteTypeSanity.isIntegralHomologySphere_sphere] : Fin 2 → HomologySphereClass)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all)
  convert h using 1
  ext i : 1
  fin_cases i <;> rfl

/-! ### Links -/

/-- Link with the filtrations of finite type theory: they are families of submodules of the free
module on the set of homology spheres, and each starts with the whole module. -/
theorem filtrations_zero :
    (algebraicallySplitFiltration R 0 : Submodule R (FreeModule R)) = ⊤ ∧
      (boundaryLinkFiltration R 0 : Submodule R (FreeModule R)) = ⊤ ∧
      (yGraphFiltration R 0 : Submodule R (FreeModule R)) = ⊤ :=
  ⟨asFiltration_zero_eq_top R, boundaryFiltration_zero_eq_top R, yFiltration_zero_eq_top R⟩

/-- Link with the set of classes under orientation-preserving homeomorphism: exactly one linear
map from the module to the free module on `HomologySphere.HomeoClass` carries the basis element
of the class of each homology sphere to the basis element of the element which that homology
sphere gives, and this map is onto. -/
theorem existsUnique_map_homeoClass :
    ∃! Φ : FreeModule R →ₗ[R] (HomeoClass →₀ R),
      (∀ M h, Φ (FreeModule.of R (HomologySphereClass.mk M h)) =
        Finsupp.single (HomeoClass.mk M h) 1) ∧ Function.Surjective Φ := by
  obtain ⟨G, ⟨hG, hGs⟩, -⟩ := HomeoClassSanity.existsUnique_map_homologySphereClass
  obtain ⟨b, hb⟩ := exists_basis R
  have hΦ : ∀ c, b.constr R (fun c => Finsupp.single (G c) (1 : R)) (FreeModule.of R c) =
      Finsupp.single (G c) 1 := fun c => by rw [← hb, b.constr_basis]
  refine ⟨b.constr R fun c => Finsupp.single (G c) (1 : R), ⟨fun M h => ?_, fun y => ?_⟩,
    fun Φ hΦ' => ?_⟩
  · rw [hΦ, hG]
  · induction y using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add y z hy hz =>
      obtain ⟨y', rfl⟩ := hy
      obtain ⟨z', rfl⟩ := hz
      exact ⟨y' + z', map_add _ _ _⟩
    | single x r =>
      obtain ⟨c, rfl⟩ := hGs x
      refine ⟨r • FreeModule.of R c, ?_⟩
      rw [map_smul, hΦ, Finsupp.smul_single, smul_eq_mul, mul_one]
  · refine b.ext fun c => ?_
    obtain ⟨M, h, rfl⟩ := FiniteTypeSanity.exists_mk_eq c
    rw [hb, hΦ'.1, hΦ, hG]

end HomologySphere.FreeModuleSanity
