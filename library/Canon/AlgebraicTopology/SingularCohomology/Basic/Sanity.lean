import Canon.AlgebraicTopology.SingularCohomology.Basic
import Canon.AlgebraicTopology.SingularHomology.Cohomology
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.Compare
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularCohomology.Zero

/-!
# Tests for singular cohomology with coefficients in an abelian group

The coboundary: its value on a path, `δ ∘ δ = 0`, duality with the boundary of singular chains,
and agreement with the coboundaries of the two other descriptions of singular cochains.  Cocycles,
coboundaries and cohomology: a point, path-connected and contractible spaces, the circle, the
torus, and the isomorphisms with the cohomology modules over `ℤ`.  The pullback of cochains: its
functoriality, its values on points and paths, and its compatibility with the coboundary.
-/

namespace TopCat

open CategoryTheory Simplicial Opposite AlgebraicTopology

universe u v

section Coboundary

/-- Value: on the simplex of a path from `x` to `y` the coboundary of a `0`-cochain `c` is its
value at `y` minus its value at `x`. -/
theorem singularCoboundary_ofPath_eq_sub (X : Type u) [TopologicalSpace X] (F : Type v)
    [AddCommGroup F] (c : (TopCat.of X).SimplexCochain F 0) {x y : X} (p : Path x y) :
    (TopCat.of X).singularCoboundary F 0 c (SingularSimplex.ofPath p) =
      c (SingularSimplex.vertexAt y) - c (SingularSimplex.vertexAt x) :=
  singularCoboundary_zero_ofPath (R := ℤ) c p

/-- Value: on a singular triangle the coboundary of a `1`-cochain `c` is the alternating sum
`c (d₀ s) - c (d₁ s) + c (d₂ s)` over its three sides. -/
theorem singularCoboundary_triangle (X : Type u) [TopologicalSpace X] (F : Type v)
    [AddCommGroup F] (c : (TopCat.of X).SimplexCochain F 1)
    (s : (toSSet.obj (TopCat.of X)) _⦋2⦌) :
    (TopCat.of X).singularCoboundary F 1 c s =
      c ((toSSet.obj (TopCat.of X)).δ 0 s) - c ((toSSet.obj (TopCat.of X)).δ 1 s) +
        c ((toSSet.obj (TopCat.of X)).δ 2 s) :=
  singularCoboundary_one_apply ℤ X F c s

/-- Property: the coboundary of a coboundary vanishes. -/
theorem singularCoboundary_singularCoboundary_apply (X : Type u) [TopologicalSpace X]
    (F : Type v) [AddCommGroup F] (n : ℕ) (c : (TopCat.of X).SimplexCochain F n) :
    (TopCat.of X).singularCoboundary F (n + 1) ((TopCat.of X).singularCoboundary F n c) = 0 :=
  singularCoboundary_sq_apply ℤ X F n c

/-- Property: the cochains are the homomorphisms from the group of singular chains, Mathlib's
singular chain complex over `ℤ`, a cochain going to the map with the same value on each simplex,
and the coboundary is then composition with the boundary: `(δ c)(z) = c (∂ z)`. -/
theorem singularCochain_addEquiv_hom_chains (X : Type u) [TopologicalSpace X] (F : Type v)
    [AddCommGroup F] :
    ∃ e : ∀ n : ℕ, (TopCat.of X).SimplexCochain F n ≃+
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X n →ₗ[ℤ] F),
      (∀ (n : ℕ) (c : (TopCat.of X).SimplexCochain F n)
        (σ : (toSSet.obj (TopCat.of X)) _⦋n⦌), e n c (singularSimplexChain ℤ σ) = c σ) ∧
      ∀ (n : ℕ) (c : (TopCat.of X).SimplexCochain F n)
        (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X (n + 1)),
        e (n + 1) ((TopCat.of X).singularCoboundary F n c) z =
          e n c (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom z) :=
  ⟨fun n => (singularChainEvalEquiv ℤ n).toAddEquiv,
    fun _ c σ => singularChainEval_singularSimplexChain ℤ c σ,
    fun _ c z => (singularChainEval_d ℤ c z).symm⟩

/-- Property: for a module `F` over a commutative ring `R`, the coboundary is that of cochains
with coefficients in the module; in particular it commutes with the scalars. -/
theorem singularCoboundary_eq_singularCoboundary (R : Type*) [CommRing R] (X : Type u)
    [TopologicalSpace X] (F : Type v) [AddCommGroup F] [Module R F] (n : ℕ)
    (c : (TopCat.of X).SimplexCochain F n) (r : R) :
    (TopCat.of X).singularCoboundary F n c = AlgebraicTopology.singularCoboundary R X F n c ∧
      (TopCat.of X).singularCoboundary F n (r • c) =
        r • (TopCat.of X).singularCoboundary F n c :=
  ⟨rfl, (AlgebraicTopology.singularCoboundary R X F n).map_smul r c⟩

/-- Property: the coboundary of the cochain complex `AlgebraicTopology.singularCochainComplex`
differs from this one by the sign `(-1)ⁿ` in degree `n`. -/
theorem singularCoboundary_eq_neg_one_pow_smul (X : TopCat.{0}) (M : Type) [AddCommGroup M]
    (n : ℕ) (c : X.SimplexCochain M n) :
    X.singularCoboundary M n c = (-1 : ℤ) ^ n • singularCochainCoboundary ℤ M X n c := by
  simp only [singularCochainCoboundary, LinearMap.smul_apply, smul_smul, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_smul]
  funext σ
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    LinearMap.funLeft_apply]
  rfl

end Coboundary

section Cohomology

/-- Property: every coboundary is a cocycle. -/
theorem singularCoboundaries_le_singularCocycles (X : Type u) [TopologicalSpace X] (F : Type v)
    [AddCommGroup F] (n : ℕ) :
    (TopCat.of X).singularCoboundaries F n ≤ (TopCat.of X).singularCocycles F n := by
  intro c hc
  cases n with
  | zero =>
    rw [AddSubgroup.mem_bot.1 hc]
    exact zero_mem _
  | succ m =>
    obtain ⟨b, rfl⟩ := hc
    exact singularCoboundary_sq_apply ℤ X F m b

/-- Value: a `0`-cochain is a cocycle exactly when it takes the same value at any two points
joined by a path. -/
theorem mem_singularCocycles_zero_iff_forall_joined (X : Type u) [TopologicalSpace X] (F : Type v)
    [AddCommGroup F] (c : (TopCat.of X).SimplexCochain F 0) :
    c ∈ (TopCat.of X).singularCocycles F 0 ↔ ∀ x y : X, Joined x y →
      c (SingularSimplex.vertexAt x) = c (SingularSimplex.vertexAt y) :=
  mem_singularCocycles_zero_iff (R := ℤ)

/-- Non-example: a `0`-cochain on the real line with value `x` at each point `x` is not a
cocycle. -/
theorem not_mem_singularCocycles_real (c : (TopCat.of ℝ).SimplexCochain ℝ 0)
    (hc : ∀ x : ℝ, c (SingularSimplex.vertexAt x) = x) :
    c ∉ (TopCat.of ℝ).singularCocycles ℝ 0 := fun h =>
  zero_ne_one <| (hc 0).symm.trans <|
    ((mem_singularCocycles_zero_iff_forall_joined ℝ ℝ c).1 h 0 1
      (PathConnectedSpace.joined 0 1)).trans (hc 1)

/-- Non-example: on a point the cochain with value `1` is a cocycle of degree `0` and is not a
coboundary. -/
theorem one_mem_singularCocycles_punit :
    (fun _ => 1 : (TopCat.of PUnit.{1}).SimplexCochain ℤ 0) ∈
        (TopCat.of PUnit.{1}).singularCocycles ℤ 0 ∧
      (fun _ => 1 : (TopCat.of PUnit.{1}).SimplexCochain ℤ 0) ∉
        (TopCat.of PUnit.{1}).singularCoboundaries ℤ 0 :=
  ⟨(mem_singularCocycles_zero_iff_forall_joined PUnit ℤ _).2 fun _ _ _ => rfl, fun h =>
    one_ne_zero (congrFun (AddSubgroup.mem_bot.1 h) (SingularSimplex.vertexAt PUnit.unit))⟩

/-- Property: singular cohomology with coefficients in an abelian group is singular cohomology
over the ring `ℤ`, the class of a cocycle going to the class of the same cochain. -/
theorem singularCohomology_addEquiv_singularCohomologyB (X : Type u) [TopologicalSpace X]
    (F : Type v) [AddCommGroup F] (n : ℕ) :
    ∃ e : (TopCat.of X).singularCohomology F n ≃+ singularCohomologyB ℤ X F n,
      ∀ c : (TopCat.of X).singularCocycles F n,
        e (QuotientAddGroup.mk c) = Submodule.Quotient.mk ⟨c.1, c.2⟩ :=
  ⟨singularCohomologyAddEquiv X F n, fun _ => rfl⟩

/-- Property: the cocycles and the coboundaries are those of the cochain complex
`AlgebraicTopology.singularCochainComplex` over `ℤ`, whose coboundary differs by a sign. -/
theorem singularCocycles_eq_and_singularCoboundaries_eq (X : TopCat.{0}) (M : Type)
    [AddCommGroup M] (n : ℕ) :
    X.singularCocycles M n = (AlgebraicTopology.singularCocycles ℤ M X n).toAddSubgroup ∧
      X.singularCoboundaries M n =
        (AlgebraicTopology.singularCoboundaries ℤ M X n).toAddSubgroup := by
  have hs : ∀ m : ℕ, IsUnit ((-1 : ℤ) ^ m) := fun m => isUnit_one.neg.pow m
  refine ⟨?_, ?_⟩
  · ext c
    refine AddMonoidHom.mem_ker.trans ?_
    rw [singularCoboundary_eq_neg_one_pow_smul X M n c, (hs n).smul_eq_zero]
    rfl
  · cases n with
    | zero => rfl
    | succ m =>
      ext c
      refine AddMonoidHom.mem_range.trans (Iff.trans ?_ LinearMap.mem_range.symm)
      constructor <;> rintro ⟨b, rfl⟩ <;> refine ⟨(-1 : ℤ) ^ m • b, ?_⟩
      · rw [map_smul, ← singularCoboundary_eq_neg_one_pow_smul]
      · rw [singularCoboundary_eq_neg_one_pow_smul, map_smul, smul_smul, ← mul_pow, neg_one_mul,
          neg_neg, one_pow, one_smul]

/-- Example: the zeroth cohomology of a path-connected space, for instance of a point, is the
coefficient group, a class going to the value of its cocycle at any point. -/
theorem singularCohomology_zero_of_pathConnected (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] (F : Type v) [AddCommGroup F] :
    ∃ e : (TopCat.of X).singularCohomology F 0 ≃+ F,
      ∀ (c : (TopCat.of X).singularCocycles F 0) (x : X),
        e (QuotientAddGroup.mk c) = c.1 (SingularSimplex.vertexAt x) :=
  ⟨(singularCohomologyAddEquiv X F 0).trans
      (singularCohomologyZeroEquivOfPathConnected ℤ X F).toAddEquiv,
    fun c x => singularCohomologyZeroEquivOfPathConnected_mk (R := ℤ) ⟨c.1, c.2⟩ x⟩

/-- Example: the cohomology of a point vanishes in every positive degree. -/
theorem subsingleton_singularCohomology_punit (F : Type v) [AddCommGroup F] (n : ℕ) (hn : n ≠ 0) :
    Subsingleton ((TopCat.of PUnit.{u + 1}).singularCohomology F n) :=
  haveI := subsingleton_singularCohomology_of_subsingleton ℤ PUnit.{u + 1} F hn
  (singularCohomologyAddEquiv PUnit.{u + 1} F n).toEquiv.subsingleton

/-- Example: the cohomology of a contractible space, such as the real line, vanishes in every
positive degree. -/
theorem subsingleton_singularCohomology_contractible (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] (F : Type v) [AddCommGroup F] (n : ℕ) (hn : n ≠ 0) :
    Subsingleton ((TopCat.of X).singularCohomology F n) :=
  haveI := subsingleton_singularCohomology_of_contractibleSpace ℤ X F hn
  (singularCohomologyAddEquiv X F n).toEquiv.subsingleton

/-- Example: the first cohomology of the circle is the coefficient group, a class going to the
value of its cocycle on the loop that runs once around the circle. -/
theorem singularCohomology_one_circle (F : Type v) [AddCommGroup F] :
    ∃ e : (TopCat.of Circle).singularCohomology F 1 ≃+ F,
      ∀ c : (TopCat.of Circle).singularCocycles F 1,
        e (QuotientAddGroup.mk c) = c.1 (SingularSimplex.ofPath (Circle.loop 0 1)) :=
  ⟨(singularCohomologyAddEquiv Circle F 1).trans (singularCohomologyOneCircle ℤ F).toAddEquiv,
    fun c => singularCohomologyOneCircle_mk (R := ℤ) ⟨c.1, c.2⟩⟩

/-- Non-example to the vanishing in positive degrees: `H¹(S¹; ℤ)` is not zero. -/
theorem not_subsingleton_singularCohomology_one_circle :
    ¬ Subsingleton ((TopCat.of Circle).singularCohomology ℤ 1) := by
  intro h
  obtain ⟨e, -⟩ := singularCohomology_one_circle ℤ
  exact zero_ne_one (e.symm.injective (Subsingleton.elim (e.symm 0) (e.symm 1)))

/-- Value: the integral cohomology of the torus has rank `1`, `2`, `1` in degrees `0`, `1`,
`2`. -/
theorem finrank_singularCohomology_torus :
    Module.finrank ℤ
        ((TopCat.of (UnitAddCircle × UnitAddCircle)).singularCohomology ℤ 0) = 1 ∧
      Module.finrank ℤ
        ((TopCat.of (UnitAddCircle × UnitAddCircle)).singularCohomology ℤ 1) = 2 ∧
      Module.finrank ℤ
        ((TopCat.of (UnitAddCircle × UnitAddCircle)).singularCohomology ℤ 2) = 1 :=
  ⟨finrank_singularCohomology_zero _, finrank_singularCohomology_one_torus,
    finrank_singularCohomology_two_torus⟩

end Cohomology

section Pullback

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {F : Type v}

/-- Property: the pullback along the identity is the identity. -/
theorem pullCochain_id (n : ℕ) (c : (TopCat.of X).SimplexCochain F n) :
    pullCochain F (𝟙 (TopCat.of X)) n c = c := by
  funext σ
  simp [pullCochain]

/-- Property: the pullback along a composite is the composite of the pullbacks in the opposite
order. -/
theorem pullCochain_comp_apply (f : TopCat.of X ⟶ TopCat.of Y) (g : TopCat.of Y ⟶ TopCat.of Z)
    (n : ℕ) (c : (TopCat.of Z).SimplexCochain F n) :
    pullCochain F (f ≫ g) n c = pullCochain F f n (pullCochain F g n c) := by
  funext σ
  simp [pullCochain]

/-- Property: the pullback commutes with the coboundary, so it sends cocycles to cocycles. -/
theorem singularCoboundary_pullCochain [AddCommGroup F] (f : C(X, Y)) (n : ℕ)
    (c : (TopCat.of Y).SimplexCochain F n) :
    (TopCat.of X).singularCoboundary F n (pullCochain F (TopCat.ofHom f) n c) =
      pullCochain F (TopCat.ofHom f) (n + 1) ((TopCat.of Y).singularCoboundary F n c) :=
  (singularCochainMap_singularCoboundary ℤ F n f c).symm

/-- Value: at a point `x` the pullback of a `0`-cochain along `f` has the value of the cochain
at `f x`. -/
theorem pullCochain_vertexAt (f : C(X, Y)) (c : (TopCat.of Y).SimplexCochain F 0) (x : X) :
    pullCochain F (TopCat.ofHom f) 0 c (SingularSimplex.vertexAt x) =
      c (SingularSimplex.vertexAt (f x)) :=
  rfl

/-- Value: on a path `p` the pullback of a `1`-cochain along `f` has the value of the cochain on
the image path `f ∘ p`. -/
theorem pullCochain_ofPath (f : C(X, Y)) (c : (TopCat.of Y).SimplexCochain F 1) {x y : X}
    (p : Path x y) :
    pullCochain F (TopCat.ofHom f) 1 c (SingularSimplex.ofPath p) =
      c (SingularSimplex.ofPath (p.map f.continuous)) :=
  congrArg c (SingularSimplex.toSSet_map_ofPath f p)

/-- Property: for a module `F` over a commutative ring `R` the pullback is `R`-linear, and, with
cochains identified with `Hom_R (S_n (·; R), F)` by their values on simplices, it is precomposition
with the chain map that `f` induces. -/
theorem pullCochain_linear_and_eq_precomp_chainMap {R : Type u} [CommRing R] [AddCommGroup F]
    [Module R F] (f : C(X, Y)) (n : ℕ) :
    (∀ (r : R) (c d : (TopCat.of Y).SimplexCochain F n),
      pullCochain F (TopCat.ofHom f) n (r • c + d) =
        r • pullCochain F (TopCat.ofHom f) n c + pullCochain F (TopCat.ofHom f) n d) ∧
    ∃ (eX : (TopCat.of X).SimplexCochain F n ≃ₗ[R]
        ((((singularChainComplexFunctor (ModuleCat.{u} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X n →ₗ[R] F))
      (eY : (TopCat.of Y).SimplexCochain F n ≃ₗ[R]
        ((((singularChainComplexFunctor (ModuleCat.{u} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of Y)).X n →ₗ[R] F)),
      (∀ c σ, eX c (singularSimplexChain R σ) = c σ) ∧
      (∀ c σ, eY c (singularSimplexChain R σ) = c σ) ∧
      ∀ c, eX (pullCochain F (TopCat.ofHom f) n c) = (eY c).comp
        ((((singularChainComplexFunctor (ModuleCat.{u} R)).obj
          (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f)).f n).hom :=
  ⟨fun _ _ _ => rfl, singularChainEvalEquiv R n, singularChainEvalEquiv R n,
    fun c σ => singularChainEval_singularSimplexChain R c σ,
    fun c σ => singularChainEval_singularSimplexChain R c σ,
    fun c => LinearMap.ext fun z => singularChainEval_singularCochainMap R f c z⟩

end Pullback

end TopCat
