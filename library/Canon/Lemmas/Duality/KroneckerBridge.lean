/-
Transfer between rational homology and rational cohomology of a space with a self-map.
-/
import Canon.Lemmas.Duality.KroneckerDual
import Canon.Lemmas.LinearAlgebra.CharpolyDual
import Canon.Lemmas.SingularCohomology.Zero

/-!
# Rational homology and cohomology of a space with a self-map

For a space `X` in `Type` and a continuous map `f : X → X`, the universal coefficient isomorphism
`singularCohomologyRatEquivDual` turns the pull-back `f^*` on `H^k(X; ℚ)`
(`singularCohomologyB.map ℚ ℚ k f`) into the transpose of the push-forward `f_*` on Mathlib's
`H_k(X; ℚ)`.  This file transfers finiteness, vanishing, invertibility of `f_* - 1` and the
characteristic polynomial across this isomorphism.

* `AlgebraicTopology.finite_singularCohomologyB_rat`: `H^k` is finite dimensional if `H_k` is.
* `AlgebraicTopology.subsingleton_singularHomology_rat`: `H_k` vanishes when `H^k` does.
* `AlgebraicTopology.singularCohomologyB_map_eq_conj_dualMap`: `f^*` is conjugate to the
  transpose of `f_*`.
* `AlgebraicTopology.bijective_singularCohomologyB_map_sub_one`: `f^* - 1` is bijective when
  `f_* - 1` is (also `injective_…` from surjectivity and `surjective_…` from injectivity).
* `AlgebraicTopology.charpoly_singularCohomologyB_map`: `f^*` and `f_*` have the same
  characteristic polynomial.
* `AlgebraicTopology.singularCohomologyB.map_zero_apply_of_pathConnected`: `f^*` is the identity
  on `H^0` of a path connected space.
* `AlgebraicTopology.associated_toLaurent_charpoly_singularHomology_map`: a bilinear form on
  `H^q × H^q'` that is non-degenerate on both sides and invariant under `f^*` forces the
  characteristic polynomial of `f_*` on `H_q'` to be that of `f_*` on `H_q` with the variable
  inverted, up to a unit of `ℚ[T;T⁻¹]`.
-/

open CategoryTheory Polynomial LaurentPolynomial

noncomputable section

namespace SingularSimplex

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The image of the simplex at a point under a continuous map is the simplex at the image
point. -/
theorem toSSet_map_vertexAt (f : C(X, Y)) (a : X) :
    (TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op (SimplexCategory.mk 0)) (vertexAt a) =
      vertexAt (f a) := by
  refine ext_toMap fun z => ?_
  change f (toMap (vertexAt a) z) = _
  rw [vertexAt, toMap_ofMap, vertexAt, toMap_ofMap]
  rfl

end SingularSimplex

namespace AlgebraicTopology

section Zero

universe u v w

variable (R : Type w) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- For path connected spaces `X` and `Y`, the pull-back `H^0(Y; A) → H^0(X; A)` along any
continuous map is the identity of the coefficient module `A`. -/
theorem singularCohomologyZeroEquivOfPathConnected_map [PathConnectedSpace X]
    [PathConnectedSpace Y] (f : C(X, Y)) (c : singularCohomologyB R Y A 0) :
    singularCohomologyZeroEquivOfPathConnected R X A (singularCohomologyB.map R A 0 f c) =
      singularCohomologyZeroEquivOfPathConnected R Y A c := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  have x : X := Classical.arbitrary X
  rw [singularCohomologyB.map_mk, singularCohomologyZeroEquivOfPathConnected_mk _ x,
    singularCohomologyZeroEquivOfPathConnected_mk φ (f x), coe_singularCocycleMap,
    singularCochainMap_apply, SingularSimplex.toSSet_map_vertexAt]

/-- A continuous self-map of a path connected space acts as the identity on the zeroth
cohomology. -/
theorem singularCohomologyB.map_zero_apply_of_pathConnected [PathConnectedSpace X] (f : C(X, X))
    (c : singularCohomologyB R X A 0) : singularCohomologyB.map R A 0 f c = c :=
  (singularCohomologyZeroEquivOfPathConnected R X A).injective
    (singularCohomologyZeroEquivOfPathConnected_map R A f c)

end Zero

variable {X : Type} [TopologicalSpace X] (k : ℕ)

/-- If the rational homology of `X` in degree `k` is finite dimensional, so is the rational
cohomology. -/
instance finite_singularCohomologyB_rat
    [Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))] :
    Module.Finite ℚ (singularCohomologyB ℚ X ℚ k) :=
  Module.Finite.equiv (singularCohomologyRatEquivDual X k).symm

/-- If the rational cohomology of `X` in degree `k` vanishes, so does the rational homology. -/
theorem subsingleton_singularHomology_rat [Subsingleton (singularCohomologyB ℚ X ℚ k)] :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) := by
  have : Subsingleton (Module.Dual ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))) :=
    (singularCohomologyRatEquivDual X k).symm.injective.subsingleton
  refine ⟨fun a b => ?_⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro φ
  rw [Subsingleton.elim φ 0, LinearMap.zero_apply]

/-- The pull-back along `f` on rational cohomology is conjugate, by the universal coefficient
isomorphism, to the transpose of the push-forward along `f` on rational homology. -/
theorem singularCohomologyB_map_eq_conj_dualMap (f : C(X, X)) :
    singularCohomologyB.map ℚ ℚ k f = (singularCohomologyRatEquivDual X k).symm.conj
      ((((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).map
        (TopCat.ofHom f)).hom).dualMap := by
  ext a
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.eq_symm_apply]
  exact LinearMap.congr_fun (singularCohomologyRatEquivDual_comp_map k f) a

/-- The universal coefficient isomorphism carries `f^* - 1` on cohomology to the transpose of
`f_* - 1` on homology. -/
theorem singularCohomologyRatEquivDual_comp_map_sub_one (f : C(X, X)) :
    (singularCohomologyRatEquivDual X k).toLinearMap ∘ₗ (singularCohomologyB.map ℚ ℚ k f - 1) =
      ((((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).map
        (TopCat.ofHom f)).hom - 1).dualMap ∘ₗ (singularCohomologyRatEquivDual X k).toLinearMap := by
  ext a h
  have := singularCohomologyRatEquivDual_map k f a h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sub_apply, Module.End.one_apply,
    map_sub, LinearMap.dualMap_apply, this]

/-- If `f_* - 1` is surjective on the rational homology in degree `k`, then `f^* - 1` is
injective on the rational cohomology in degree `k`. -/
theorem injective_singularCohomologyB_map_sub_one (f : C(X, X))
    (hf : Function.Surjective ⇑((((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom f)).hom - 1)) :
    Function.Injective ⇑(singularCohomologyB.map ℚ ℚ k f - 1) := by
  have h := congrArg (fun g : _ →ₗ[ℚ] _ => (g : _ → _))
    (singularCohomologyRatEquivDual_comp_map_sub_one k f)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe] at h
  have h2 : Function.Injective (⇑(singularCohomologyRatEquivDual X k) ∘
      ⇑(singularCohomologyB.map ℚ ℚ k f - 1)) := by
    rw [h]
    exact (LinearMap.dualMap_injective_of_surjective hf).comp
      (singularCohomologyRatEquivDual X k).injective
  exact h2.of_comp

/-- If `f_* - 1` is injective on the rational homology in degree `k`, then `f^* - 1` is
surjective on the rational cohomology in degree `k`. -/
theorem surjective_singularCohomologyB_map_sub_one (f : C(X, X))
    (hf : Function.Injective ⇑((((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom f)).hom - 1)) :
    Function.Surjective ⇑(singularCohomologyB.map ℚ ℚ k f - 1) := by
  have h := congrArg (fun g : _ →ₗ[ℚ] _ => (g : _ → _))
    (singularCohomologyRatEquivDual_comp_map_sub_one k f)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe] at h
  have h2 : Function.Surjective (⇑(singularCohomologyRatEquivDual X k) ∘
      ⇑(singularCohomologyB.map ℚ ℚ k f - 1)) := by
    rw [h]
    exact (LinearMap.dualMap_surjective_of_injective hf).comp
      (singularCohomologyRatEquivDual X k).surjective
  intro b
  obtain ⟨a, ha⟩ := h2 (singularCohomologyRatEquivDual X k b)
  exact ⟨a, (singularCohomologyRatEquivDual X k).injective ha⟩

/-- If `f_* - 1` is bijective on the rational homology in degree `k`, then `f^* - 1` is bijective
on the rational cohomology in degree `k`. -/
theorem bijective_singularCohomologyB_map_sub_one (f : C(X, X))
    (hf : Function.Bijective ⇑((((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom f)).hom - 1)) :
    Function.Bijective ⇑(singularCohomologyB.map ℚ ℚ k f - 1) :=
  ⟨injective_singularCohomologyB_map_sub_one k f hf.2,
    surjective_singularCohomologyB_map_sub_one k f hf.1⟩

/-- When the rational homology in degree `k` is finite dimensional, the pull-back along `f` on
cohomology and the push-forward along `f` on homology have the same characteristic polynomial. -/
theorem charpoly_singularCohomologyB_map (f : C(X, X))
    [Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))] :
    (singularCohomologyB.map ℚ ℚ k f).charpoly =
      ((((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).map
        (TopCat.ofHom f)).hom).charpoly := by
  rw [singularCohomologyB_map_eq_conj_dualMap, LinearEquiv.charpoly_conj,
    LinearMap.charpoly_dualMap]

/-- **From an invariant pairing on cohomology to characteristic polynomials on homology.**
Let `f` be a continuous self-map of `X` whose rational homology in degrees `q` and `q'` is
finite dimensional, and let `β` be a bilinear form on `H^q(X; ℚ) × H^q'(X; ℚ)` that is
non-degenerate on both sides and invariant under the pull-back along `f`.  Then the
characteristic polynomial of `f_*` on `H_q'(X; ℚ)` is, up to a unit of `ℚ[T;T⁻¹]`, that of `f_*`
on `H_q(X; ℚ)` with the variable inverted. -/
theorem associated_toLaurent_charpoly_singularHomology_map (f : C(X, X)) (q q' : ℕ)
    [Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))]
    [Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) q').obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))]
    (β : singularCohomologyB ℚ X ℚ q →ₗ[ℚ] singularCohomologyB ℚ X ℚ q' →ₗ[ℚ] ℚ)
    (hβ : Function.Injective β) (hβ' : Function.Injective β.flip)
    (h : ∀ x y, β (singularCohomologyB.map ℚ ℚ q f x) (singularCohomologyB.map ℚ ℚ q' f y) =
      β x y) :
    Associated
      (toLaurent ((((singularHomologyFunctor (ModuleCat.{0} ℚ) q').obj (ModuleCat.of ℚ ℚ)).map
        (TopCat.ofHom f)).hom).charpoly)
      (invert (toLaurent ((((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj
        (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom f)).hom).charpoly)) := by
  rw [← charpoly_singularCohomologyB_map q f, ← charpoly_singularCohomologyB_map q' f]
  exact LinearMap.associated_toLaurent_charpoly_of_forall_apply_eq β hβ hβ' _ _ h

end AlgebraicTopology
