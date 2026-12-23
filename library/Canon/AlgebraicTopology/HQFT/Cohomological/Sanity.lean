import Canon.AlgebraicTopology.HQFT.Cohomological
import Canon.AlgebraicTopology.SingularHomology.Chains.Sanity
import Canon.Lemmas.ComplementaryLemmas.HQFT.PrimitiveTheory
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section

open CategoryTheory TopCat Simplicial
open scoped DirectSum Manifold

universe u

namespace HQFT

variable {n : ℕ} {X : Type u} [TopologicalSpace X] {x : X} (K : Type u) [CommRing K]
  (Φ : FundamentalClasses.{u} n)

/-- Chains on an empty space vanish. -/
private theorem chain_eq_zero_of_isEmpty {Y : Type u} [TopologicalSpace Y] [IsEmpty Y] {k : ℕ}
    (c : (TopCat.of Y).SingularChain k) : c = 0 := by
  have : IsEmpty ((toSSet.obj (TopCat.of Y)) _⦋k⦌) := ⟨fun σ =>
    isEmptyElim (((TopCat.of Y).toSSetObjEquiv _ σ) ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩)⟩
  exact Finsupp.ext fun σ => isEmptyElim σ

private theorem evalUnits_zero_chain {Y : TopCat.{u}} {k : ℕ}
    (θ : Y.SimplexCochain (Additive Kˣ) k) : Y.evalUnits θ 0 = 1 := by
  rw [ComplementaryLemmas.evalUnits_eq, map_zero, toMul_zero]

private theorem evalUnits_zero_cochain {Y : TopCat.{u}} {k : ℕ} (c : Y.SingularChain k) :
    Y.evalUnits (0 : Y.SimplexCochain (Additive Kˣ) k) c = 1 := by
  rw [ComplementaryLemmas.evalUnits_eq, Finsupp.linearCombination_zero, LinearMap.zero_apply, toMul_zero]

private theorem evalUnits_add {Y : TopCat.{u}} {k : ℕ} (θ : Y.SimplexCochain (Additive Kˣ) k)
    (c d : Y.SingularChain k) : Y.evalUnits θ (c + d) = Y.evalUnits θ c * Y.evalUnits θ d := by
  rw [ComplementaryLemmas.evalUnits_eq, ComplementaryLemmas.evalUnits_eq, ComplementaryLemmas.evalUnits_eq, map_add,
    toMul_add]

/-- Stokes for the pairing of cochains and chains: `θ(∂c) = (δθ)(c)`, so `∂` and `δ` are dual
with the same sign convention.
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
theorem evalUnits_singularBoundary (Y : TopCat.{u}) {k : ℕ}
    (θ : Y.SimplexCochain (Additive Kˣ) k) (c : Y.SingularChain (k + 1)) :
    Y.evalUnits θ (Y.singularBoundary k c) =
      Y.evalUnits (Y.singularCoboundary (Additive Kˣ) k θ) c := by
  rw [ComplementaryLemmas.evalUnits_eq, ComplementaryLemmas.evalUnits_eq, ← LinearMap.comp_apply]
  congr 2
  refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, singularBoundary,
    Finsupp.linearCombination_single, one_smul, map_sum, map_zsmul, singularCoboundary,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk]

/-- The fundamental cycles of a nonempty closed manifold are never zero (the carrier cannot put
the zero class on `M`).
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
theorem FundamentalClasses.zero_notMem_cycles (M : PointedClosedManifold.{u} n) [Nonempty M.M] :
    (0 : (TopCat.of M.M).SingularChain n) ∉ Φ.cycles M := fun h =>
  Φ.cycles_local_ne_zero M 0 h (Classical.arbitrary _) 1 one_ne_zero
    (by rw [one_smul]; exact zero_mem _)

/-- The relative fundamental chains of a nonempty closed cobordism are never zero, so
`τ^θ(W) = 1` is not forced on closed `W`.
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
theorem FundamentalClasses.zero_notMem_chains (W : Cobordism.{u} n) [Nonempty W.W]
    (h₀ : IsEmpty W.base₀.M) (h₁ : IsEmpty W.base₁.M) :
    (0 : (TopCat.of W.W).SingularChain (n + 1)) ∉ Φ.chains W := fun h => by
  obtain ⟨w⟩ := ‹Nonempty W.W›
  refine Φ.chains_local_ne_zero W 0 h w ?_ 1 one_ne_zero (by rw [one_smul]; exact zero_mem _)
  rw [← W.range_union, Set.range_eq_empty, Set.range_eq_empty, Set.union_empty]
  exact Set.notMem_empty w

/-- The sign of the class is pinned: where an oriented chart exists, `a` and `-a` are not both
fundamental (the negated carrier `Φ ↦ -Φ` is not lawful).
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
theorem FundamentalClasses.neg_notMem_cycles (M : PointedClosedManifold.{u} n)
    {a : (TopCat.of M.M).SingularChain n} (ha : a ∈ Φ.cycles M) (ε : ℤˣ)
    (ψ : C(EuclideanSpace ℝ (Fin n), M.M)) (hψ : IsOrientedChart (𝓡 n) M.orientation ε ψ) :
    -a ∉ Φ.cycles M := fun h => by
  refine Φ.cycles_local_ne_zero M a ha (ψ 0) 2 two_ne_zero ?_
  have := sub_mem (Φ.cycles_localDegree M a ha ε ψ hψ) (Φ.cycles_localDegree M (-a) h ε ψ hψ)
  rwa [sub_sub_sub_cancel_right, sub_neg_eq_add, ← two_smul ℤ] at this

/-- The defining relation with Turaev's sign: if `∂c = a - b` then `⟨a⟩ = g*(θ)(c) ⟨b⟩` (not
`g*(θ)(c)⁻¹ ⟨b⟩`).
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
theorem primitiveGen_eq_smul (θ : (TopCat.of X).singularCocycles (Additive Kˣ) (n + 1))
    {M : XManifold.{u} X x n} (a b : Φ.cycles M.toPointedClosedManifold)
    (c : (TopCat.of M.M).SingularChain (n + 1))
    (hc : (TopCat.of M.M).singularBoundary n c = a.1 - b.1) :
    primitiveGen K Φ θ a =
      ((TopCat.of X).evalUnits θ.1 (pushChain (ofHom M.charMap) _ c) : K) •
        primitiveGen K Φ θ b :=
  ComplementaryLemmas.primitiveGen_eq_smul K Φ θ a b c hc

/-- Test (`θ = 0`): all generators `⟨a⟩` of `A^0_M` coincide, so `A^0_M = K ⟨a⟩`.
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
theorem primitiveGen_eq_of_trivial (M : XManifold.{u} X x n)
    (a b : Φ.cycles M.toPointedClosedManifold) :
    primitiveGen K Φ 0 a = primitiveGen K Φ 0 b :=
  ComplementaryLemmas.primitiveGen_eq_of_trivial K Φ M a b

/-- Test (`θ = 0`), in full: `A^0_M = K`, i.e. `k ↦ k ⟨a⟩` is bijective (the generator is free,
not only spanning).
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
theorem primitiveGen_zero_bijective (M : XManifold.{u} X x n)
    (a : Φ.cycles M.toPointedClosedManifold) :
    Function.Bijective fun k : K => k • primitiveGen K Φ 0 a :=
  ComplementaryLemmas.primitiveGen_zero_bijective K Φ M a

/-- `f_# ⟨a⟩ = ⟨f_* a⟩`: an X-homeomorphism acts on generators by pushing the fundamental cycle
forward.
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
theorem primitive_act_primitiveGen (θ : (TopCat.of X).singularCocycles (Additive Kˣ) (n + 1))
    {M N : XManifold.{u} X x n} (f : M.XHomeomorph N) (a : Φ.cycles M.toPointedClosedManifold)
    (ha : pushChain (ofHom ⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩) n a.1 ∈
      Φ.cycles N.toPointedClosedManifold) :
    (primitiveCohomological K Φ θ).act f (primitiveGen K Φ θ a) =
      primitiveGen K Φ θ (M := N) ⟨_, ha⟩ :=
  ComplementaryLemmas.primitive_act_primitiveGen K Φ θ f a ha

/-- Test (`θ = 0`): `τ(W) ⟨b₀⟩ = ⟨b₁⟩` for fundamental cycles bounding a relative fundamental
chain, i.e. `τ^0(W)` is the identity of `K` under `A^0 = K`.
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
theorem primitive_τ_of_trivial (W : XCobordism.{u} X x n) (b₀ : Φ.cycles W.base₀)
    (b₁ : Φ.cycles W.base₁) (B : (TopCat.of W.W).SingularChain (n + 1))
    (hB : B ∈ Φ.chains W.toCobordism)
    (hbd : (TopCat.of W.W).singularBoundary n B =
      -pushChain (ofHom ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) n b₀ +
        pushChain (ofHom ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) n b₁) :
    (primitiveCohomological K Φ 0).τ W (primitiveGen K Φ 0 (M := W.xBase₀) b₀) =
      primitiveGen K Φ 0 (M := W.xBase₁) b₁ :=
  ComplementaryLemmas.primitive_τ_of_trivial K Φ W b₀ b₁ B hB hbd

/-- Characterisation on closed cobordisms: `τ^θ(W) ⟨b₀⟩ = g*(θ)(B)⁻¹ ⟨b₁⟩` for any relative
fundamental chain `B` of `W` (sign: inverse), the invariant `g*(θ)([W])⁻¹ ∈ K` of a closed
X-manifold.
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
theorem primitive_τ_of_closed (θ : (TopCat.of X).singularCocycles (Additive Kˣ) (n + 1))
    (W : XCobordism.{u} X x n) (h₀ : IsEmpty W.base₀.M) (h₁ : IsEmpty W.base₁.M)
    (b₀ : Φ.cycles W.base₀) (b₁ : Φ.cycles W.base₁) (B : (TopCat.of W.W).SingularChain (n + 1))
    (hB : B ∈ Φ.chains W.toCobordism) :
    (primitiveCohomological K Φ θ).τ W (primitiveGen K Φ θ (M := W.xBase₀) b₀) =
      (((TopCat.of X).evalUnits θ.1 (pushChain (ofHom W.charMap) _ B))⁻¹ : Kˣ) •
        primitiveGen K Φ θ (M := W.xBase₁) b₁ := by
  have hz₀ : ∀ k (e : (TopCat.of W.base₀.M).SingularChain k),
      pushChain (ofHom ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) k e = 0 :=
    fun k e => by rw [chain_eq_zero_of_isEmpty e, map_zero]
  have hz₁ : ∀ k (e : (TopCat.of W.base₁.M).SingularChain k),
      pushChain (ofHom ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) k e = 0 :=
    fun k e => by rw [chain_eq_zero_of_isEmpty e, map_zero]
  have hθ : ∀ B' ∈ Φ.chains W.toCobordism,
      (TopCat.of X).evalUnits θ.1 (pushChain (ofHom W.charMap) _ B') =
        (TopCat.of X).evalUnits θ.1 (pushChain (ofHom W.charMap) _ B) := fun B' hB' => by
    have : IsEmpty W.base₀.M := h₀
    have : IsEmpty W.base₁.M := h₁
    obtain ⟨-, c, e₀, e₁, he⟩ := (Φ.mem_chains_iff _ B' hB' B).mp hB
    rw [hz₀, hz₁, add_zero, add_zero] at he
    rw [sub_eq_iff_eq_add'.mp he, map_add, ← singularBoundary_pushChain, evalUnits_add,
      evalUnits_singularBoundary, (AddMonoidHom.mem_ker).mp θ.2, evalUnits_zero_cochain, mul_one]
  have : IsEmpty W.xBase₀.M := h₀
  have : IsEmpty W.xBase₁.M := h₁
  have hb₁ : ∀ b b' : Φ.cycles W.base₁, b = b' := fun b b' =>
    Subtype.ext ((chain_eq_zero_of_isEmpty b.1).trans (chain_eq_zero_of_isEmpty b'.1).symm)
  let r : K := (((TopCat.of X).evalUnits θ.1 (pushChain (ofHom W.charMap) _ B))⁻¹ : Kˣ)
  let T₀ : (Φ.cycles W.xBase₀.toPointedClosedManifold →₀ K) →ₗ[K] primitiveSpace K Φ θ W.xBase₁ :=
    Finsupp.linearCombination K fun _ => r • primitiveGen K Φ θ (M := W.xBase₁) b₁
  have hT₀ : primitiveRel K Φ θ W.xBase₀ ≤ LinearMap.ker T₀ := by
    rw [primitiveRel, Submodule.span_le]
    rintro _ ⟨a, b, c, -, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, chain_eq_zero_of_isEmpty c, map_zero,
      evalUnits_zero_chain, Units.val_one, one_smul, map_sub, sub_eq_zero]
    simp only [T₀, Finsupp.linearCombination_single, one_smul]
  have hbd : (TopCat.of W.W).singularBoundary n B =
      -pushChain (ofHom ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) n b₀ +
        pushChain (ofHom ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) n b₁ := by
    obtain ⟨⟨b₀', -, b₁', -, h⟩, -⟩ := (Φ.mem_chains_iff _ B hB B).mp hB
    rw [h, hz₀, hz₀, hz₁, hz₁]
  have hex : ∃ T : primitiveSpace K Φ θ W.xBase₀ →ₗ[K] primitiveSpace K Φ θ W.xBase₁,
      ∀ (b₀ : Φ.cycles W.base₀) (b₁ : Φ.cycles W.base₁), ∀ B ∈ Φ.chains W.toCobordism,
        (TopCat.of W.W).singularBoundary n B =
          -pushChain (ofHom ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) n b₀ +
            pushChain (ofHom ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) n b₁ →
        T (primitiveGen K Φ θ (M := W.xBase₀) b₀) =
          (((TopCat.of X).evalUnits θ.1 (pushChain (ofHom W.charMap) _ B))⁻¹ : Kˣ) •
            primitiveGen K Φ θ (M := W.xBase₁) b₁ :=
    ⟨(primitiveRel K Φ θ W.xBase₀).liftQ T₀ hT₀, fun b₀' b₁' B' hB' _ => by
      obtain rfl : b₁ = b₁' := hb₁ b₁ b₁'
      show T₀ (Finsupp.single b₀' 1) = _
      refine (Finsupp.linearCombination_single K _ _).trans ?_
      rw [one_smul, hθ B' hB']
      exact (Units.smul_def _ _).symm⟩
  dsimp only [primitiveCohomological]
  split
  · next h => exact h.choose_spec b₀ b₁ B hB hbd
  · next h => exact absurd hex h

section Transfer

variable {E : Type u} [TopologicalSpace E]

/-- Along an injective (one-sheeted) covering every map has at most one lift.
Catalogue: qt-con-transfer. -/
theorem FiniteCovering.lifts_subsingleton (T : FiniteCovering X x E) (hp : Function.Injective T.p)
    {Z : Type*} [TopologicalSpace Z] (g : C(Z, X)) : Subsingleton (T.Lifts g) :=
  ⟨fun a b => Subtype.ext (ContinuousMap.ext fun z =>
    hp ((DFunLike.congr_fun a.2 z).trans (DFunLike.congr_fun b.2 z).symm))⟩

/-- Degenerate case: the characteristic map of the empty X-manifold has exactly one lift, so
`Ã_∅` has a single summand `A_∅` (not one per sheet).
Catalogue: qt-con-transfer. -/
theorem FiniteCovering.lifts_unique_of_isEmpty (T : FiniteCovering X x E)
    (M : XManifold.{u} X x n) [IsEmpty M.M] :
    Nonempty (T.Lifts M.charMap) ∧ Subsingleton (T.Lifts M.charMap) :=
  ⟨⟨⟨⟨isEmptyElim, ⟨fun _ _ => by
      rw [Set.eq_empty_of_isEmpty (isEmptyElim ⁻¹' _)]; exact isOpen_empty⟩⟩,
    ContinuousMap.ext fun m => isEmptyElim m⟩⟩,
    ⟨fun a b => Subtype.ext (ContinuousMap.ext fun m => isEmptyElim m)⟩⟩

open scoped Classical in
/-- `τ̃` on summands along a one-sheeted covering: the `G|∂₁W` component of `τ̃(W) v` is
`τ(W, q G)` applied to the `G|∂₀W` component of `v` (the sum over lifts has one term, and it
restricts to `G|∂₀W`, not another summand).
Catalogue: qt-con-transfer. -/
theorem FiniteCovering.component_transfer_τ (T : FiniteCovering X x E)
    (hp : Function.Injective T.p) (H : Data.{u} E T.e n K) (W : XCobordism.{u} X x n)
    (G : T.Lifts W.charMap) (v : (T.transfer K H).space W.xBase₀) :
    DirectSum.component K _ (fun g => H.space (T.liftManifold W.xBase₁ g)) (T.restrict₁ G)
        ((T.transfer K H).τ W v) =
      H.τ (T.liftCobordism W G)
        (DirectSum.component K _ (fun g => H.space (T.liftManifold W.xBase₀ g))
          (T.restrict₀ G) v) := by
  have := T.lifts_subsingleton hp W.charMap
  have : Unique (T.Lifts W.charMap) := uniqueOfSubsingleton G
  dsimp only [FiniteCovering.transfer]
  rw [finsum_unique, Subsingleton.elim (default : T.Lifts W.charMap) G]
  exact DirectSum.component.lof_self K (T.restrict₁ G) _

open scoped Classical in
/-- The summand formula for `τ̃` on an injective covering:
`component_{G|∂₁W} (τ̃ W (lof_{G|∂₀W} v)) = τ(W, q G) v`.
Catalogue: qt-con-transfer. -/
theorem FiniteCovering.component_transfer_τ_lof (T : FiniteCovering X x E)
    (hp : Function.Injective T.p) (H : Data.{u} E T.e n K) (W : XCobordism.{u} X x n)
    (G : T.Lifts W.charMap) (v : H.space (T.liftManifold W.xBase₀ (T.restrict₀ G))) :
    DirectSum.component K _ (fun g => H.space (T.liftManifold W.xBase₁ g)) (T.restrict₁ G)
        ((T.transfer K H).τ W
          (DirectSum.lof K _ (fun g => H.space (T.liftManifold W.xBase₀ g)) (T.restrict₀ G) v)) =
      H.τ (T.liftCobordism W G) v := by
  exact (T.component_transfer_τ K hp H W G _).trans (congrArg (H.τ (T.liftCobordism W G))
    (DirectSum.component.lof_self K (M := fun g => H.space (T.liftManifold W.xBase₀ g))
      (T.restrict₀ G) v))

open scoped Classical in
/-- The matrix entries of `τ̃` over an arbitrary finite covering: the `(g₀, g₁)` entry of `τ̃(W)`
is the sum of `τ(W, q G)` over all lifts `G` of `W` with `G|∂₀W = g₀` and `G|∂₁W = g₁` (a sum
over lifts, neither a direct sum nor one chosen lift). For a closed X-manifold `W` (one lift of
`∅` on each side) it is the source's `τ̃(W, g) = Σ_{g̃} τ(W, q g̃)`.
Catalogue: qt-con-transfer. -/
theorem FiniteCovering.component_transfer_τ_lof_eq_finsum (T : FiniteCovering X x E)
    (H : Data.{u} E T.e n K) (W : XCobordism.{u} X x n) [Finite (T.Lifts W.charMap)]
    (g₀ : T.Lifts W.xBase₀.charMap) (g₁ : T.Lifts W.xBase₁.charMap)
    (v : H.space (T.liftManifold W.xBase₀ g₀)) :
    DirectSum.component K _ (fun g => H.space (T.liftManifold W.xBase₁ g)) g₁
        ((T.transfer K H).τ W (DirectSum.lof K _ (fun g => H.space (T.liftManifold W.xBase₀ g))
          g₀ v)) =
      ∑ᶠ (G : T.Lifts W.charMap) (h : T.restrict₀ G = g₀ ∧ T.restrict₁ G = g₁),
        cast (congrArg (fun g => (H.space (T.liftManifold W.xBase₁ g) : Type u)) h.2)
          (show H.space (T.liftManifold W.xBase₁ (T.restrict₁ G)) from
            H.τ (T.liftCobordism W G)
              (cast (congrArg (fun g => (H.space (T.liftManifold W.xBase₀ g) : Type u)) h.1.symm)
                v)) := by
  have := Fintype.ofFinite (T.Lifts W.charMap)
  dsimp only [FiniteCovering.transfer]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  erw [LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [finsum_eq_dif]
  by_cases h : T.restrict₀ G = g₀ ∧ T.restrict₁ G = g₁
  · rw [dif_pos h]
    obtain ⟨rfl, rfl⟩ := h
    exact (DirectSum.component.lof_self K (M := fun g => H.space (T.liftManifold W.xBase₁ g))
      _ _).trans (congrArg (H.τ (T.liftCobordism W G)) (DirectSum.component.lof_self K
        (M := fun g => H.space (T.liftManifold W.xBase₀ g)) _ v))
  · rw [dif_neg h]
    by_cases h₀ : T.restrict₀ G = g₀
    · subst h₀
      have h₁ : T.restrict₁ G ≠ g₁ := fun h₁ => h ⟨rfl, h₁⟩
      exact (DirectSum.component.of K (M := fun g => H.space (T.liftManifold W.xBase₁ g))
        _ _ _).trans (dif_neg h₁)
    · have hz : DirectSum.component K _ (fun g => H.space (T.liftManifold W.xBase₀ g))
          (T.restrict₀ G) (DirectSum.lof K _ _ g₀ v) = 0 :=
        (DirectSum.component.of K _ _ _).trans (dif_neg (Ne.symm h₀))
      show DirectSum.component K _ (fun g => H.space (T.liftManifold W.xBase₁ g)) g₁
        (DirectSum.lof K _ (fun g => H.space (T.liftManifold W.xBase₁ g)) (T.restrict₁ G)
          (H.τ (T.liftCobordism W G) (DirectSum.component K _
            (fun g => H.space (T.liftManifold W.xBase₀ g)) (T.restrict₀ G)
              (DirectSum.lof K _ _ g₀ v)))) = 0
      rw [hz]
      exact (congrArg _ (congrArg _ (LinearMap.map_zero (H.τ (T.liftCobordism W G))))).trans
        ((congrArg _ (map_zero _)).trans (map_zero _))

/-- `f_#` of the transfer on summands: the `g̃` summand of `f_# v` is `f_#` of `A` applied to the
`g̃ ∘ f` summand of `v`. This holds by unfolding `transfer` (`rfl`), so it records the shape of
`f_#`.
Catalogue: qt-con-transfer. -/
theorem FiniteCovering.component_transfer_act (T : FiniteCovering X x E) (H : Data.{u} E T.e n K)
    {M N : XManifold.{u} X x n} (f : M.XHomeomorph N) (g : T.Lifts N.charMap)
    (v : (T.transfer K H).space M) :
    DirectSum.component K _ (fun g => H.space (T.liftManifold N g)) g ((T.transfer K H).act f v) =
      H.act (M := T.liftManifold M ((T.liftsEquiv f).symm g)) (N := T.liftManifold N g)
        { f with charMap_comp := fun _ => rfl }
        (DirectSum.component K _ (fun g => H.space (T.liftManifold M g))
          ((T.liftsEquiv f).symm g) v) :=
  rfl

/-- A direct sum over a subsingleton index set containing `g` is its `g`-summand. -/
private def singleSummandEquiv {ι : Type*} [Subsingleton ι] (β : ι → Type u)
    [∀ i, AddCommGroup (β i)] [∀ i, Module K (β i)] (g : ι) : (⨁ i, β i) ≃ₗ[K] β g := by
  classical
  exact LinearEquiv.ofLinearMap (DirectSum.component K ι β g) (DirectSum.lof K ι β g)
    (LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, DirectSum.component.lof_self, LinearMap.id_apply])
    (DirectSum.linearMap_ext K fun i => by
      obtain rfl := Subsingleton.elim i g
      exact LinearMap.ext fun v => by
        simp only [LinearMap.comp_apply, DirectSum.component.lof_self, LinearMap.id_apply])

variable {π : Type*} [Group π] {G : Subgroup π}

/-- Test (`G = π`): along a one-sheeted covering the cohomological HQFT module of `M` is the
primitive cohomological module of the lifted E-manifold.
Catalogue: qt-con-cohomological-hqft-associated-with-a-subgroup-and-a-cohomolo. -/
theorem cohomological_space_equiv_of_injective (T : SubgroupCovering X x π G E)
    (θ : (TopCat.of E).singularCocycles (Additive Kˣ) (n + 1)) (hp : Function.Injective T.p)
    (M : XManifold.{u} X x n) (g : T.Lifts M.charMap) :
    Nonempty ((cohomological K Φ T θ).space M ≃ₗ[K]
      (primitiveCohomological K Φ θ).space (T.liftManifold M g)) :=
  have := T.toFiniteCovering.lifts_subsingleton hp M.charMap
  ⟨singleSummandEquiv K (fun g' => (primitiveCohomological K Φ θ).space (T.liftManifold M g')) g⟩

open scoped Classical in
/-- Test (`G = π`) for `τ`: along a one-sheeted covering, under the single-summand
identifications, `τ^{π,G,θ}(W)` is `τ^θ` of the lifted E-cobordism.
Catalogue: qt-con-cohomological-hqft-associated-with-a-subgroup-and-a-cohomolo. -/
theorem cohomological_τ_of_injective (T : SubgroupCovering X x π G E)
    (θ : (TopCat.of E).singularCocycles (Additive Kˣ) (n + 1)) (hp : Function.Injective T.p)
    (W : XCobordism.{u} X x n) (G' : T.Lifts W.charMap)
    (v : (cohomological K Φ T θ).space W.xBase₀) :
    DirectSum.component K _
        (fun g => (primitiveCohomological K Φ θ).space (T.liftManifold W.xBase₁ g))
        (T.restrict₁ G') ((cohomological K Φ T θ).τ W v) =
      (primitiveCohomological K Φ θ).τ (T.liftCobordism W G')
        (DirectSum.component K _
          (fun g => (primitiveCohomological K Φ θ).space (T.liftManifold W.xBase₀ g))
          (T.restrict₀ G') v) :=
  T.toFiniteCovering.component_transfer_τ K hp (primitiveCohomological K Φ θ) W G' v

/-- Degenerate case: on the empty X-manifold the cohomological HQFT module is the primitive one
(one summand), whatever the index of `G`.
Catalogue: qt-con-cohomological-hqft-associated-with-a-subgroup-and-a-cohomolo. -/
theorem cohomological_space_equiv_of_isEmpty (T : SubgroupCovering X x π G E)
    (θ : (TopCat.of E).singularCocycles (Additive Kˣ) (n + 1)) (M : XManifold.{u} X x n)
    [IsEmpty M.M] : ∃ g : T.Lifts M.charMap, Nonempty ((cohomological K Φ T θ).space M ≃ₗ[K]
      (primitiveCohomological K Φ θ).space (T.liftManifold M g)) := by
  obtain ⟨⟨g⟩, h⟩ := T.toFiniteCovering.lifts_unique_of_isEmpty M
  exact ⟨g, ⟨singleSummandEquiv K
    (fun g' => (primitiveCohomological K Φ θ).space (T.liftManifold M g')) g⟩⟩

end Transfer

section Semi

/-- The one-summand splitting: every `(1+1)`-dimensional HQFT splits as the direct sum of itself
alone (all `τ` conditions hold, the mixed pants condition vacuously).
Catalogue: qt-def-semi-cohomological-1-1-dimensional-hqft. -/
theorem directSumSplitting_self (H : HQFT.{u} X x 1 K) :
    Nonempty (DirectSumSplitting H fun _ : Fin 1 => H) := by
  let e : ∀ M : XManifold.{u} X x 1, H.space M ≃ₗ[K] ⨁ _ : Fin 1, H.space M := fun M =>
    (singleSummandEquiv K (fun _ : Fin 1 => H.space M) 0).symm
  have he : ∀ M (i : Fin 1) (v : H.space M),
      DirectSum.component K (Fin 1) (fun _ => H.space M) i (e M v) = v :=
    fun M i v => by
      obtain rfl := Subsingleton.elim i 0
      exact DirectSum.component.lof_self K (M := fun _ : Fin 1 => H.space M) 0 v
  have he' : ∀ M (i : Fin 1) (v : H.space M),
      (e M).symm (DirectSum.lof K (Fin 1) (fun _ => H.space M) i v) = v :=
    fun M i v => by
      obtain rfl := Subsingleton.elim i 0
      exact DirectSum.component.lof_self K (M := fun _ : Fin 1 => H.space M) 0 v
  refine ⟨⟨fun M _ => e M, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro M N _ _ f i v
    rw [he, he]
  · intro W _ _ _ i v
    rw [he, he]
  · intro W _ _ _ i
    rw [he]
  · intro W _ _ _ v
    rw [Fin.sum_univ_one, he]
  · intro W _ M N D _ _ i j hij
    exact absurd (Subsingleton.elim i j) hij
  · intro W _ M N D _ _ _ i a b
    rw [he', he']
    refine DirectSum.ext_component K fun j => (he _ j _).trans ?_
    obtain rfl := Subsingleton.elim i j
    exact (DirectSum.component.lof_self K (M := fun _ : Fin 1 => H.space W.xBase₁) i _).symm

variable {K}

/-- An empty splitting forces `H_M = 0` on every connected X-manifold.
Catalogue: qt-def-semi-cohomological-1-1-dimensional-hqft. -/
theorem DirectSumSplitting.subsingleton_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι]
    [IsEmpty ι] {H : HQFT.{u} X x 1 K} {Hs : ι → HQFT.{u} X x 1 K} (S : DirectSumSplitting H Hs)
    (M : XManifold.{u} X x 1) (hM : ConnectedSpace M.M) : Subsingleton (H.space M) := by
  have : Subsingleton (⨁ i, (Hs i).space M) := ⟨fun a b => DFinsupp.ext fun i => isEmptyElim i⟩
  exact (S.iso M hM).toEquiv.subsingleton

/-- `τ` of a cap on a summand: through a splitting, the cap's `τ` on the `i`-th summand is
`τᵢ` of the cap (the other summands contribute nothing).
Catalogue: qt-def-semi-cohomological-1-1-dimensional-hqft. -/
theorem DirectSumSplitting.unitIso_τ_cap_lof {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : HQFT.{u} X x 1 K} {Hs : ι → HQFT.{u} X x 1 K} (S : DirectSumSplitting H Hs)
    (W : XCobordism.{u} X x 1) (hW : ConnectedSpace W.W) (h₀ : ConnectedSpace W.xBase₀.M)
    (h₁ : IsEmpty W.xBase₁.M) (i : ι) (a : (Hs i).space W.xBase₀) :
    H.unitIso _ h₁ (H.τ W ((S.iso _ h₀).symm (DirectSum.lof K ι _ i a))) =
      (Hs i).unitIso _ h₁ ((Hs i).τ W a) := by
  rw [S.τ_cap W hW h₀ h₁, LinearEquiv.apply_symm_apply, Finset.sum_eq_single i,
    DirectSum.component.lof_self]
  · intro j _ hj
    rw [DirectSum.component.of, dif_neg (Ne.symm hj), map_zero, map_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end Semi

section Inhabitants

namespace CohomologicalSanity

/-- `π₁` of the point is trivial (`Unit` is contractible, hence simply connected). -/
def fundamentalGroupUnitMulEquiv (u : Unit) : FundamentalGroup Unit u ≃* Unit := by
  have := uniqueOfSubsingleton (1 : FundamentalGroup Unit u)
  exact MulEquiv.ofUnique

/-- The point is a `K(1, 1)` (as in `Canon.AlgebraicTopology.EilenbergMacLane.KG1.Sanity`). -/
theorem isEilenbergMacLaneOne_unit : IsEilenbergMacLaneOne Unit Unit where
  pathConnectedSpace := inferInstance
  nonempty_mulEquiv x := ⟨fundamentalGroupUnitMulEquiv x⟩
  exists_contractible_cover :=
    ⟨Unit, inferInstance, id, .of_discreteTopology id, inferInstance⟩

/-- Degenerate witness: the identity covering of the point `Unit = K(1, 1)` for the trivial group
`π = Unit` and its only subgroup `G = ⊤` (one sheet, `q = id`). -/
def unitSubgroupCovering : SubgroupCovering Unit () Unit (⊤ : Subgroup Unit) Unit where
  p := ContinuousMap.id Unit
  isCoveringMap := .of_discreteTopology _
  finite_fiber _ := Set.toFinite _
  connectedSpace := inferInstance
  e := ()
  p_e := rfl
  q := ContinuousMap.id Unit
  homotopic_q := ContinuousMap.Homotopic.refl _
  q_fiber _ _ := Subsingleton.elim _ _
  isEilenbergMacLaneOne := isEilenbergMacLaneOne_unit
  iso := fundamentalGroupUnitMulEquiv _
  map_range := @Subsingleton.elim _ (Subgroup.subsingleton_iff.mpr inferInstance) _ _

variable (Y : Type) [TopologicalSpace Y] (y : Y) (m : ℕ) (R : Type) [CommRing R]

/-- The trivial HQFT: `A_M = R`, all `f_#` and `τ(W)` the identity. -/
def trivialHQFT : HQFT.{0} Y y m R where
  space _ := ModuleCat.of R R
  act _ := LinearEquiv.refl R R
  τ _ := LinearMap.id
  projective _ := inferInstanceAs (Module.Projective R R)
  finite _ := inferInstanceAs (Module.Finite R R)
  act_comp _ _ _ _ := rfl
  act_isotopic _ _ _ := rfl
  tensorIso _ := (TensorProduct.lid R R).symm
  tensorIso_natural _ _ _ _ _ _ _ := by
    ext
    simp only [LinearEquiv.refl_toLinearMap, LinearMap.comp_id, LinearEquiv.coe_coe,
      TensorProduct.lid_symm_apply, TensorProduct.map_id, LinearMap.id_comp]
  tensorIso_swap _ _ _ _ := by ext; simp
  tensorIso_assoc _ _ _ _ _ _ _ := by ext; simp
  unitIso _ _ := LinearEquiv.refl R R
  tensorIso_unit_right _ _ _ _ := by
    ext
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      TensorProduct.lid_symm_apply, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
      LinearMap.id_apply, TensorProduct.rid_tmul, one_smul, LinearEquiv.refl_symm]
  tensorIso_unit_left _ _ _ _ := by
    ext
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      TensorProduct.lid_symm_apply, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
      LinearMap.id_apply, TensorProduct.lid_tmul, smul_eq_mul, mul_one, LinearEquiv.refl_symm]
  τ_natural _ := rfl
  τ_disjointUnion _ := by
    ext
    simp only [LinearMap.comp_id, LinearEquiv.coe_coe, TensorProduct.lid_symm_apply,
      TensorProduct.map_id, LinearMap.id_comp]
  τ_gluing _ _ := rfl
  τ_cylinder _ := rfl
  τ_homotopy _ _ _ _ _ _ _ _ _ := rfl

/-- Degenerate witness: the one-summand splitting of the trivial HQFT over the point (indexed by
`Fin 1`, through `directSumSplitting_self`). -/
theorem trivialHQFT_directSumSplitting_self :
    Nonempty (DirectSumSplitting (trivialHQFT Unit () 1 ℚ)
      fun _ : Fin 1 => trivialHQFT Unit () 1 ℚ) :=
  directSumSplitting_self ℚ _

end CohomologicalSanity

end Inhabitants

end HQFT

end

