import Canon.AlgebraicTopology.SingularCohomology.Functor
import Canon.AlgebraicTopology.SingularCohomology.HomComplex
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Tests for singular cohomology as the cohomology of `Hom_R (S_*(X; R), M)`

* The classes: two cocycles have the same class when they differ by `ψ ∘ ∂`, and in degree `0`
  only when they are equal.
* The link with `AlgebraicTopology.singularCohomologyB`, the cohomology of functions on singular
  simplices: evaluation of cochains on chains is an isomorphism between the two, compatible with
  pull-backs.
* Values: a point, path-connected spaces in degree `0`, the rationals in degree `0`, the circle
  and the 3-torus in degree `1`, simply connected and contractible spaces.
* The pull-back `f^* = Hom_R (f_*, M)` along a continuous map: it is functorial and depends only
  on the homotopy class of the map.
-/

namespace AlgebraicTopology.singularHomCohomologyTests

universe u v w

open CategoryTheory

variable (R : Type w) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
  (X : Type u) [TopologicalSpace X] {Y : Type u} [TopologicalSpace Y] {Z : Type u}
  [TopologicalSpace Z]

section Classes

variable {R M X}

/-- A cochain `φ` on `q`-chains is a cocycle exactly when `φ ∘ ∂ = 0` on `(q + 1)`-chains. -/
theorem mem_singularHomCocycles_iff {q : ℕ} (φ : (singularChainsOver R X).X q →ₗ[R] M) :
    φ ∈ singularHomCocycles R M X q ↔ φ ∘ₗ ((singularChainsOver R X).d (q + 1) q).hom = 0 :=
  LinearMap.mem_ker

/-- In degree `q + 1`, two cocycles define the same class in `singularHomCohomology` exactly when
their difference is `ψ ∘ ∂` for a cochain `ψ` on `q`-chains. -/
theorem mk_eq_mk_iff_succ {q : ℕ} (φ φ' : singularHomCocycles R M X (q + 1)) :
    (Submodule.Quotient.mk φ : singularHomCohomology R M X (q + 1)) = Submodule.Quotient.mk φ' ↔
      ∃ ψ : (singularChainsOver R X).X q →ₗ[R] M,
        ψ ∘ₗ ((singularChainsOver R X).d (q + 1) q).hom = φ.1 - φ'.1 := by
  rw [Submodule.Quotient.eq]
  exact Iff.rfl

/-- In degree `0`, where no coboundary arrives, two cocycles define the same class in
`singularHomCohomology` only when they are equal. -/
theorem mk_eq_mk_iff_zero (φ φ' : singularHomCocycles R M X 0) :
    (Submodule.Quotient.mk φ : singularHomCohomology R M X 0) = Submodule.Quotient.mk φ' ↔
      φ = φ' := by
  rw [Submodule.Quotient.eq]
  constructor
  · rintro ⟨ψ, hψ⟩
    have h0 : φ.1 - φ'.1 = 0 := by
      change _ = φ.1 - φ'.1 at hψ
      rw [← hψ]
      ext c
      simp [singularHomCoboundary]
    exact Subtype.ext (sub_eq_zero.1 h0)
  · rintro rfl
    rw [sub_self]
    exact Submodule.zero_mem _

end Classes

section Link

/-- Evaluation of cochains on chains identifies `singularCohomologyB`, the cohomology of the
`M`-valued functions on singular simplices, with `singularHomCohomology`: there is a linear
equivalence sending the class of a cocycle `φ` to the class of any linear map `L` on chains whose
value on the chain `1 · σ` of every singular simplex `σ` is `φ σ`. -/
theorem exists_linearEquiv_singularCohomologyB (q : ℕ) :
    ∃ e : singularCohomologyB R X M q ≃ₗ[R] singularHomCohomology R M X q,
      ∀ (φ : singularCocyclesB R X M q) (L : singularHomCocycles R M X q),
        (∀ σ, (L : _ →ₗ[R] M) (singularSimplexChain R σ) = (φ : singularCochain X M q) σ) →
          e (Submodule.Quotient.mk φ) = Submodule.Quotient.mk L :=
  ⟨singularCohomologyEquivDual R X M q, fun φ L hL => singularCohomologyEquivDual_mk R q φ L hL⟩

/-- The value at a space `X` of the functor `singularCohomologyB.functor`, singular cohomology as
a contravariant functor of the space, is linearly equivalent to `singularHomCohomology`. -/
theorem nonempty_linearEquiv_functor_obj (q : ℕ) :
    Nonempty (((singularCohomologyB.functor R M q).obj (Opposite.op (TopCat.of X))) ≃ₗ[R]
      singularHomCohomology R M X q) :=
  ⟨singularCohomologyEquivDual R X M q⟩

end Link

section Values

/-- The cohomology of a point in degree `0` is the coefficient module. -/
theorem nonempty_linearEquiv_point_zero :
    Nonempty (singularHomCohomology R M PUnit.{u + 1} 0 ≃ₗ[R] M) :=
  ⟨(singularCohomologyEquivDual R PUnit.{u + 1} M 0).symm.trans
    (singularCohomologyZeroEquivOfPathConnected R PUnit.{u + 1} M)⟩

/-- The cohomology of a point vanishes in positive degrees. -/
theorem subsingleton_point {q : ℕ} (hq : q ≠ 0) :
    Subsingleton (singularHomCohomology R M PUnit.{u + 1} q) :=
  have := subsingleton_singularCohomology_of_subsingleton R PUnit.{u + 1} M hq
  (singularCohomologyEquivDual R PUnit.{u + 1} M q).symm.toEquiv.subsingleton

/-- The cohomology of a path-connected space in degree `0` is the coefficient module. -/
theorem nonempty_linearEquiv_zero_of_pathConnected [PathConnectedSpace X] :
    Nonempty (singularHomCohomology R M X 0 ≃ₗ[R] M) :=
  ⟨(singularCohomologyEquivDual R X M 0).symm.trans
    (singularCohomologyZeroEquivOfPathConnected R X M)⟩

/-- The cohomology of a totally disconnected space in degree `0` is the module of all functions
from the space to the coefficient module. -/
theorem nonempty_linearEquiv_zero_of_totallyDisconnected [TotallyDisconnectedSpace X] :
    Nonempty (singularHomCohomology R M X 0 ≃ₗ[R] (X → M)) :=
  ⟨(singularCohomologyEquivDual R X M 0).symm.trans
    (singularCohomologyZeroEquivFun R X M eq_of_joined_of_totallyDisconnectedSpace)⟩

/-- The integral cohomology of the rationals in degree `0` is uncountable: it is the group of all
integer-valued functions on `ℚ`, not the free abelian group on `ℚ`. -/
theorem uncountable_zero_rat : Uncountable (singularHomCohomology ℤ ℤ ℚ 0) :=
  have := uncountable_singularCohomology_zero_rat
  (singularCohomologyEquivDual ℤ ℚ ℤ 0).toEquiv.uncountable_iff.1 inferInstance

/-- The cohomology of the circle in degree `1` is the coefficient module. -/
theorem nonempty_linearEquiv_circle_one :
    Nonempty (singularHomCohomology R M Circle 1 ≃ₗ[R] M) :=
  ⟨(singularCohomologyEquivDual R Circle M 1).symm.trans (singularCohomologyOneCircle R M)⟩

/-- The integral cohomology of the circle in degree `1` is not zero. -/
theorem nontrivial_circle_one : Nontrivial (singularHomCohomology ℤ ℤ Circle 1) :=
  ((singularCohomologyEquivDual ℤ Circle ℤ 1).symm.trans
    (singularCohomologyOneCircle ℤ ℤ)).toEquiv.nontrivial

/-- The integral cohomology of the 3-torus in degree `1` is free of rank three. -/
theorem finrank_torusThree_one :
    Module.finrank ℤ (singularHomCohomology ℤ ℤ ((Circle × Circle) × Circle) 1) = 3 :=
  (singularCohomologyEquivDual ℤ ((Circle × Circle) × Circle) ℤ 1).finrank_eq.symm.trans
    finrank_singularCohomology_one_torusThree

/-- The cohomology of a simply connected space vanishes in degree `1`. -/
theorem subsingleton_one_of_simplyConnected [SimplyConnectedSpace X] :
    Subsingleton (singularHomCohomology R M X 1) :=
  have := subsingleton_singularCohomology_one R X M
  (singularCohomologyEquivDual R X M 1).symm.toEquiv.subsingleton

/-- The cohomology of a contractible space vanishes in positive degrees. -/
theorem subsingleton_of_contractibleSpace [ContractibleSpace X] {q : ℕ} (hq : q ≠ 0) :
    Subsingleton (singularHomCohomology R M X q) :=
  have := subsingleton_singularCohomology_of_contractibleSpace R X M hq
  (singularCohomologyEquivDual R X M q).symm.toEquiv.subsingleton

end Values

section Pullback

variable {X}

/-- The chain map `f_* : S_*(X; R) → S_*(Y; R)` induced by a continuous map `f : X → Y`. -/
noncomputable def chainMap (f : C(X, Y)) : singularChainsOver R X ⟶ singularChainsOver R Y :=
  ((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj (ModuleCat.of R (ULift.{u} R))).map
    (TopCat.ofHom f)

/-- Composition with `f_*` commutes with the coboundary. -/
theorem lcomp_chainMap_singularHomCoboundary (f : C(X, Y)) (p q : ℕ)
    (φ : (singularChainsOver R Y).X p →ₗ[R] M) :
    LinearMap.lcomp R M ((chainMap R f).f q).hom (singularHomCoboundary R M Y p q φ) =
      singularHomCoboundary R M X p q (LinearMap.lcomp R M ((chainMap R f).f p).hom φ) := by
  have h := congrArg ModuleCat.Hom.hom ((chainMap R f).comm q p)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at h
  change (φ ∘ₗ ((singularChainsOver R Y).d q p).hom) ∘ₗ ((chainMap R f).f q).hom =
    (φ ∘ₗ ((chainMap R f).f p).hom) ∘ₗ ((singularChainsOver R X).d q p).hom
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, h]

/-- The pull-back `f^* = Hom_R (f_*, M)` on `singularHomCohomology`, for a continuous map
`f : X → Y`: the class of a cocycle `φ` goes to the class of `φ ∘ f_*`. -/
noncomputable def pull (f : C(X, Y)) (q : ℕ) :
    singularHomCohomology R M Y q →ₗ[R] singularHomCohomology R M X q :=
  Submodule.mapQ _ _
    ((LinearMap.lcomp R M ((chainMap R f).f q).hom).restrict
      (p := singularHomCocycles R M Y q) (q := singularHomCocycles R M X q) fun φ hφ => by
        rw [singularHomCocycles, LinearMap.mem_ker] at hφ ⊢
        rw [← lcomp_chainMap_singularHomCoboundary, hφ, map_zero])
    (by
      rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩
      exact ⟨LinearMap.lcomp R M ((chainMap R f).f (q - 1)).hom ψ, by
        rw [← lcomp_chainMap_singularHomCoboundary, hψ]
        rfl⟩)

/-- The pull-back of the class of a cocycle `φ` is the class of `φ ∘ f_*`. -/
theorem pull_mk (f : C(X, Y)) (q : ℕ) (φ : singularHomCocycles R M Y q)
    (φ' : singularHomCocycles R M X q) (h : φ'.1 = φ.1 ∘ₗ ((chainMap R f).f q).hom) :
    pull R M f q (Submodule.Quotient.mk φ) =
      (Submodule.Quotient.mk φ' : singularHomCohomology R M X q) :=
  congrArg Submodule.Quotient.mk (Subtype.ext h.symm)

/-- The pull-back along the identity is the identity of `singularHomCohomology`. -/
theorem pull_id (q : ℕ) : pull R M (ContinuousMap.id X) q = LinearMap.id := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine pull_mk R M _ q φ φ ?_
  have h : chainMap R (ContinuousMap.id X) = 𝟙 _ :=
    (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R)))).map_id (TopCat.of X)
  rw [h]
  rfl

/-- The pull-back along a composite is the composite of the pull-backs, in the opposite order:
`singularHomCohomology` is contravariant in the space. -/
theorem pull_comp (g : C(Y, Z)) (f : C(X, Y)) (q : ℕ) :
    pull R M (g.comp f) q = (pull R M f q).comp (pull R M g q) := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine pull_mk R M _ q φ _ ?_
  have h : chainMap R (g.comp f) = chainMap R f ≫ chainMap R g :=
    (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R)))).map_comp (TopCat.ofHom f) (TopCat.ofHom g)
  rw [h]
  rfl

/-- The evaluation on chains of a cocycle of functions on singular simplices is a cocycle of
`Hom_R (S_*(X; R), M)`. -/
theorem singularChainEval_mem_singularHomCocycles (X : Type u) [TopologicalSpace X] (q : ℕ)
    (φ : singularCocyclesB R X M q) :
    singularChainEval R q (φ : singularCochain X M q) ∈ singularHomCocycles R M X q := by
  rw [singularHomCocycles, LinearMap.mem_ker]
  change LinearMap.lcomp R M _ _ = 0
  rw [lcomp_d_singularChainEval, mem_singularCocycles_iff.1 φ.2, map_zero]

/-- The identification of `singularCohomologyB` with `singularHomCohomology` sends the class of
a cocycle `φ` to the class of its evaluation on chains. -/
theorem singularCohomologyEquivDual_mk_eval (X : Type u) [TopologicalSpace X] (q : ℕ)
    (φ : singularCocyclesB R X M q) :
    singularCohomologyEquivDual R X M q (Submodule.Quotient.mk φ) =
      (Submodule.Quotient.mk ⟨_, singularChainEval_mem_singularHomCocycles R M X q φ⟩ :
        singularHomCohomology R M X q) :=
  singularCohomologyEquivDual_mk R q φ ⟨_, singularChainEval_mem_singularHomCocycles R M X q φ⟩
    fun σ => singularChainEval_singularSimplexChain R _ σ

/-- Under the identification with `singularCohomologyB`, the pull-back of
`singularHomCohomology` is the pull-back `σ ↦ φ (f ∘ σ)` of functions on singular simplices. -/
theorem singularCohomologyEquivDual_map (f : C(X, Y)) (q : ℕ) (c : singularCohomologyB R Y M q) :
    singularCohomologyEquivDual R X M q (singularCohomologyB.map R M q f c) =
      pull R M f q (singularCohomologyEquivDual R Y M q c) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  have h : (singularChainEval R q (singularCochainMap R M q f φ) : _ →ₗ[R] M) =
      (singularChainEval R q (φ : singularCochain Y M q)) ∘ₗ ((chainMap R f).f q).hom := by
    refine LinearMap.ext fun c => ?_
    rw [LinearMap.comp_apply, singularChainEval_singularCochainMap]
    rfl
  rw [singularCohomologyB.map_mk,
    singularCohomologyEquivDual_mk_eval R M X q (singularCocycleMap R M q f φ),
    singularCohomologyEquivDual_mk_eval R M Y q φ,
    pull_mk R M f q ⟨_, singularChainEval_mem_singularHomCocycles R M Y q φ⟩
      ⟨_, singularChainEval_mem_singularHomCocycles R M X q (singularCocycleMap R M q f φ)⟩ h]

/-- Homotopic maps induce the same pull-back on `singularHomCohomology`. -/
theorem pull_eq_of_homotopic {f g : C(X, Y)} (H : f.Homotopic g) (q : ℕ) :
    pull R M f q = pull R M g q := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨b, rfl⟩ := (singularCohomologyEquivDual R Y M q).surjective c
  rw [← singularCohomologyEquivDual_map, ← singularCohomologyEquivDual_map,
    singularCohomologyB.map_eq_of_homotopic R M q H]

/-- A homotopy equivalence induces an isomorphism on `singularHomCohomology`: its pull-back is
bijective. -/
theorem pull_bijective_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) (q : ℕ) :
    Function.Bijective (pull R M e.toFun q) := by
  have h1 : (pull R M e.toFun q).comp (pull R M e.invFun q) = LinearMap.id := by
    rw [← pull_comp, pull_eq_of_homotopic R M e.left_inv, pull_id]
  have h2 : (pull R M e.invFun q).comp (pull R M e.toFun q) = LinearMap.id := by
    rw [← pull_comp, pull_eq_of_homotopic R M e.right_inv, pull_id]
  exact ⟨Function.LeftInverse.injective fun c => congrArg (fun k => k c) h2,
    Function.RightInverse.surjective fun c => congrArg (fun k => k c) h1⟩

end Pullback

end AlgebraicTopology.singularHomCohomologyTests
