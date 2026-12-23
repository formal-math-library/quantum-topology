/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.Cohomological

/-!
# The primitive cohomological theory of the zero cocycle

The module of the primitive cohomological theory of a cocycle `θ` is spanned by any one of its
generators `⟨a⟩`, which an X-homeomorphism sends to `⟨f_* a⟩`.  For `θ = 0` all generators agree,
the module is free of rank one, and every cobordism sends the generator to the generator.

## Main results

* `ComplementaryLemmas.primitiveGen_eq_smul`: the relations between the generators.
* `ComplementaryLemmas.primitiveGen_zero_bijective`: for `θ = 0` the module is free on the generator.
* `ComplementaryLemmas.primitive_τ_of_trivial`: for `θ = 0` cobordisms keep the generator.
-/

open CategoryTheory TopCat HQFT
open scoped Manifold

universe u

noncomputable section

namespace ComplementaryLemmas

variable {n : ℕ} {X : Type u} [TopologicalSpace X] {x : X} (K : Type u) [CommRing K]
  (Φ : FundamentalClasses.{u} n)

/-- The value of a cochain on a chain is additive in the chain. -/
theorem evalUnits_eq {Y : TopCat.{u}} {k : ℕ} (θ : Y.SimplexCochain (Additive Kˣ) k)
    (c : Y.SingularChain k) :
    Y.evalUnits θ c = Additive.toMul (Finsupp.linearCombination ℤ θ c) := by
  rw [TopCat.evalUnits, Finsupp.linearCombination_apply]

/-- The zero cocycle has the value `1` on every chain. -/
theorem evalUnits_zero_cocycle {Y : TopCat.{u}} {k : ℕ} (c : Y.SingularChain k) :
    Y.evalUnits (0 : Y.singularCocycles (Additive Kˣ) k).1 c = 1 := by
  rw [evalUnits_eq, ZeroMemClass.coe_zero, Finsupp.linearCombination_zero, LinearMap.zero_apply,
    toMul_zero]

/-- If `∂c = a - b`, then `⟨a⟩ = g*(θ)(c) ⟨b⟩`. -/
theorem primitiveGen_eq_smul (θ : (TopCat.of X).singularCocycles (Additive Kˣ) (n + 1))
    {M : XManifold.{u} X x n} (a b : Φ.cycles M.toPointedClosedManifold)
    (c : (TopCat.of M.M).SingularChain (n + 1))
    (hc : (TopCat.of M.M).singularBoundary n c = a.1 - b.1) :
    primitiveGen K Φ θ a =
      ((TopCat.of X).evalUnits θ.1 (pushChain (ofHom M.charMap) _ c) : K) •
        primitiveGen K Φ θ b := by
  have key : (Submodule.Quotient.mk (Finsupp.single a 1) :
      (Φ.cycles M.toPointedClosedManifold →₀ K) ⧸ primitiveRel K Φ θ M) =
      Submodule.Quotient.mk (((TopCat.of X).evalUnits θ.1 (pushChain (ofHom M.charMap) _ c) : K) •
        Finsupp.single b 1) :=
    (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨a, b, c, hc, rfl⟩)
  exact key.trans (Submodule.Quotient.mk_smul _ _ _)

/-- For `θ = 0` all generators agree. -/
theorem primitiveGen_eq_of_trivial (M : XManifold.{u} X x n)
    (a b : Φ.cycles M.toPointedClosedManifold) :
    primitiveGen K Φ 0 a = primitiveGen K Φ 0 b := by
  obtain ⟨c, hc⟩ := (Φ.mem_cycles_iff _ a.1 a.2 b.1).mp b.2
  rw [primitiveGen_eq_smul K Φ 0 a b c hc, evalUnits_zero_cocycle, Units.val_one, one_smul]

/-- For `θ = 0` the module is free on the generator. -/
theorem primitiveGen_zero_bijective (M : XManifold.{u} X x n)
    (a : Φ.cycles M.toPointedClosedManifold) :
    Function.Bijective fun k : K => k • primitiveGen K Φ 0 a := by
  let aug : (Φ.cycles M.toPointedClosedManifold →₀ K) →ₗ[K] K :=
    Finsupp.linearCombination K fun _ => 1
  have hrel : primitiveRel K Φ 0 M ≤ LinearMap.ker aug := by
    rw [primitiveRel, Submodule.span_le]
    rintro _ ⟨b, b', c, -, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, evalUnits_zero_cocycle, Units.val_one, one_smul,
      map_sub, sub_eq_zero]
    simp only [aug, Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  let L : primitiveSpace K Φ 0 M →ₗ[K] K := (primitiveRel K Φ 0 M).liftQ aug hrel
  have haug : ∀ k : K, L (k • primitiveGen K Φ 0 a) = k := fun k => by
    rw [map_smul]
    show k • aug (Finsupp.single a 1) = k
    simp only [aug, Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  refine ⟨fun k₁ k₂ h => (haug k₁).symm.trans ((congrArg _ h).trans (haug k₂)), fun v => ?_⟩
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine ⟨aug f, ?_⟩
  induction f using Finsupp.induction_linear with
  | zero =>
    exact (congrArg (· • primitiveGen K Φ 0 a) (map_zero aug)).trans
      ((zero_smul K _).trans (Submodule.Quotient.mk_zero _).symm)
  | add f g hf hg =>
    exact (congrArg (· • primitiveGen K Φ 0 a) (map_add aug f g)).trans ((add_smul _ _ _).trans
      ((congrArg₂ (· + ·) hf hg).trans (Submodule.Quotient.mk_add _).symm))
  | single b k =>
    simp only [aug, Finsupp.linearCombination_single, smul_eq_mul, mul_one]
    rw [primitiveGen_eq_of_trivial K Φ M a b, primitiveGen]
    exact (Submodule.Quotient.mk_smul _ k _).symm.trans
      (congrArg _ (Finsupp.smul_single_one b k))

/-- An X-homeomorphism sends the generator `⟨a⟩` to `⟨f_* a⟩`. -/
theorem primitive_act_primitiveGen (θ : (TopCat.of X).singularCocycles (Additive Kˣ) (n + 1))
    {M N : XManifold.{u} X x n} (f : M.XHomeomorph N) (a : Φ.cycles M.toPointedClosedManifold)
    (ha : pushChain (ofHom ⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩) n a.1 ∈
      Φ.cycles N.toPointedClosedManifold) :
    (primitiveCohomological K Φ θ).act f (primitiveGen K Φ θ a) =
      primitiveGen K Φ θ (M := N) ⟨_, ha⟩ := by
  dsimp only [primitiveCohomological, primitiveGen]
  exact congrArg Submodule.Quotient.mk (Finsupp.domLCongr_single _ _ _)

/-- For `θ = 0` a cobordism sends the generator to the generator. -/
theorem primitive_τ_of_trivial (W : XCobordism.{u} X x n) (b₀ : Φ.cycles W.base₀)
    (b₁ : Φ.cycles W.base₁) (B : (TopCat.of W.W).SingularChain (n + 1))
    (hB : B ∈ Φ.chains W.toCobordism)
    (hbd : (TopCat.of W.W).singularBoundary n B =
      -pushChain (ofHom ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) n b₀ +
        pushChain (ofHom ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) n b₁) :
    (primitiveCohomological K Φ 0).τ W (primitiveGen K Φ 0 (M := W.xBase₀) b₀) =
      primitiveGen K Φ 0 (M := W.xBase₁) b₁ := by
  classical
  let T₀ : (Φ.cycles W.xBase₀.toPointedClosedManifold →₀ K) →ₗ[K] primitiveSpace K Φ 0 W.xBase₁ :=
    Finsupp.linearCombination K fun _ => primitiveGen K Φ 0 (M := W.xBase₁) b₁
  have hT₀ : primitiveRel K Φ 0 W.xBase₀ ≤ LinearMap.ker T₀ := by
    rw [primitiveRel, Submodule.span_le]
    rintro _ ⟨a, b, c, -, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, evalUnits_zero_cocycle, Units.val_one, one_smul,
      map_sub, sub_eq_zero]
    simp only [T₀, Finsupp.linearCombination_single, one_smul]
  have hex : ∃ T : primitiveSpace K Φ 0 W.xBase₀ →ₗ[K] primitiveSpace K Φ 0 W.xBase₁,
      ∀ (b₀ : Φ.cycles W.base₀) (b₁ : Φ.cycles W.base₁), ∀ B ∈ Φ.chains W.toCobordism,
        (TopCat.of W.W).singularBoundary n B =
          -pushChain (ofHom ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) n b₀ +
            pushChain (ofHom ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) n b₁ →
        T (primitiveGen K Φ 0 (M := W.xBase₀) b₀) =
          (((TopCat.of X).evalUnits (0 : (TopCat.of X).singularCocycles (Additive Kˣ) (n + 1)).1
            (pushChain (ofHom W.charMap) _ B))⁻¹ : Kˣ) • primitiveGen K Φ 0 (M := W.xBase₁) b₁ :=
    ⟨(primitiveRel K Φ 0 W.xBase₀).liftQ T₀ hT₀, fun b₀' b₁' B' _ _ => by
      have h1 : (primitiveRel K Φ 0 W.xBase₀).liftQ T₀ hT₀ (primitiveGen K Φ 0 b₀') =
          primitiveGen K Φ 0 (M := W.xBase₁) b₁ := by
        show T₀ (Finsupp.single b₀' 1) = _
        exact (Finsupp.linearCombination_single K _ _).trans (one_smul K _)
      refine h1.trans ((primitiveGen_eq_of_trivial K Φ W.xBase₁ b₁ b₁').trans ?_)
      rw [evalUnits_zero_cocycle, inv_one]
      exact (one_smul Kˣ _).symm⟩
  dsimp only [primitiveCohomological]
  split
  · next h =>
    refine (h.choose_spec b₀ b₁ B hB hbd).trans ?_
    rw [evalUnits_zero_cocycle, inv_one]
    exact one_smul Kˣ _
  · next h => exact absurd hex h

end ComplementaryLemmas

end
