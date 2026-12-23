/-
Locally finite singular chains.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Manifold.SphereFundamentalCycle.Core
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Locally finite singular chains

A locally finite singular chain of a space `X` is a sum of singular simplices with integral
coefficients, perhaps infinite, of which every compact set meets only finitely many.  Its support is
closed but need not be compact.  These chains have boundaries, and images under proper maps.  More
generally every homomorphism of finite chains which is proper, in the sense that the simplices whose
images meet a given compact set all meet one compact set, extends to the locally finite chains, and
an identity between such homomorphisms extends too.

## Main definitions

* `AlgebraicTopology.locallyFiniteChains X k`: the locally finite singular chains of degree `k`.
* `AlgebraicTopology.extendChainMap`: the extension of a proper homomorphism of chains.
* `AlgebraicTopology.locallyFiniteBoundary`: the boundary.
* `AlgebraicTopology.locallyFinitePush`: the image under a proper map.
* `AlgebraicTopology.locallyFiniteOfChain`: finite chains are locally finite.

## Main results

* `AlgebraicTopology.locallyFiniteBoundary_ofChain`, `AlgebraicTopology.locallyFinitePush_ofChain`:
  on finite chains the boundary and the image are the usual ones.
-/

open CategoryTheory Simplicial Opposite Set

universe u

noncomputable section

namespace AlgebraicTopology

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {k l m : ℕ}

/-- The singular simplex `s` **meets** the set `K`. -/
def SimplexMeets (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) (K : Set X) : Prop :=
  ∃ t, SingularSimplex.toMap s t ∈ K

variable (X) in
/-- The **locally finite singular chains** of `X` of degree `k`, with integral coefficients: the
integral functions on the singular simplices such that every compact set meets only finitely many
simplices with a coefficient that is not zero.

See more: ekholm-shende-skeins-branes p.19
See more: ekholm-shende-skeins-branes p.22 -/
def locallyFiniteChains (k : ℕ) : AddSubgroup ((TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌ → ℤ) where
  carrier := {c | ∀ K : Set X, IsCompact K → {s | c s ≠ 0 ∧ SimplexMeets s K}.Finite}
  zero_mem' K _ := by simp
  add_mem' {c d} hc hd K hK := ((hc K hK).union (hd K hK)).subset fun s ⟨hs, hm⟩ => by
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_and_or, not_not, hm, not_true_eq_false,
      or_false] at h
    exact hs (by rw [Pi.add_apply, h.1, h.2, add_zero])
  neg_mem' {c} hc K hK := by simpa using hc K hK

/-- Every singular simplex meets its image. -/
theorem simplexMeets_range (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) :
    SimplexMeets s (range (SingularSimplex.toMap s)) :=
  ⟨stdSimplex.vertex 0, mem_range_self _⟩

theorem SimplexMeets.mono {s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌} {K K' : Set X}
    (h : SimplexMeets s K) (hK : K ⊆ K') : SimplexMeets s K' :=
  h.imp fun _ ht => hK ht

private theorem exists_ne_zero {ι : Type*} {f : ι → ℤ} (h : ∑ᶠ i, f i ≠ 0) : ∃ i, f i ≠ 0 := by
  by_contra! h'
  exact h (finsum_eq_zero_of_forall_eq_zero h')

/-- The homomorphism of chains `T` is **proper**: the simplices whose images under `T` meet a given
compact set all meet one compact set. -/
def IsProperChainMap (T : singularChain X k →ₗ[ℤ] singularChain Y l) : Prop :=
  ∀ K : Set Y, IsCompact K → ∃ K' : Set X, IsCompact K' ∧
    ∀ s t, T (Finsupp.single s 1) t ≠ 0 → SimplexMeets t K → SimplexMeets s K'

section Extend

variable {T : singularChain X k →ₗ[ℤ] singularChain Y l} (hT : IsProperChainMap T)

include hT in
private theorem finite_support (c : locallyFiniteChains X k)
    (t : (TopCat.toSSet.obj (TopCat.of Y)) _⦋l⦌) :
    (Function.support fun s => c.1 s * T (Finsupp.single s 1) t).Finite := by
  obtain ⟨K', hK', h⟩ := hT _ (isCompact_range (SingularSimplex.toMap t).continuous)
  refine (c.2 K' hK').subset fun s hs => ⟨left_ne_zero_of_mul hs, ?_⟩
  exact h s t (right_ne_zero_of_mul hs) (simplexMeets_range t)

/-- The **extension of a proper homomorphism** of finite chains to the locally finite chains. -/
def extendChainMap : locallyFiniteChains X k →+ locallyFiniteChains Y l where
  toFun c := ⟨fun t => ∑ᶠ s, c.1 s * T (Finsupp.single s 1) t, fun K hK => by
    obtain ⟨K', hK', h⟩ := hT K hK
    refine ((c.2 K' hK').biUnion fun s _ =>
      (T (Finsupp.single s 1)).support.finite_toSet).subset fun t ⟨ht, hm⟩ => ?_
    obtain ⟨s, hs⟩ := exists_ne_zero ht
    have hs' := right_ne_zero_of_mul hs
    exact mem_biUnion ⟨left_ne_zero_of_mul hs, h s t hs' hm⟩ (Finsupp.mem_support_iff.2 hs')⟩
  map_zero' := Subtype.ext (funext fun t => by simp)
  map_add' c d := Subtype.ext (funext fun t => by
    refine Eq.trans (finsum_congr fun s => ?_)
      (finsum_add_distrib (finite_support hT c t) (finite_support hT d t))
    exact add_mul (c.1 s) (d.1 s) _)

theorem extendChainMap_apply (c : locallyFiniteChains X k)
    (t : (TopCat.toSSet.obj (TopCat.of Y)) _⦋l⦌) :
    (extendChainMap hT c).1 t = ∑ᶠ s, c.1 s * T (Finsupp.single s 1) t :=
  rfl

/-- The value of a homomorphism of chains on a finite chain. -/
theorem chainMap_apply_eq_finsum (T : singularChain X k →ₗ[ℤ] singularChain Y l)
    (z : singularChain X k) (t : (TopCat.toSSet.obj (TopCat.of Y)) _⦋l⦌) :
    T z t = ∑ᶠ s, z s * T (Finsupp.single s 1) t := by
  conv_lhs => rw [← Finsupp.sum_single z, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  rw [finsum_eq_sum_of_support_subset (s := z.support)]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_one (z s), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_one]
  · exact fun s hs => Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hs)

/-- **The extension is local**: if a locally finite chain agrees with a finite one on the simplices
that meet `K'`, their images agree on the simplices that meet `K`. -/
theorem extendChainMap_apply_eq {K : Set Y} {K' : Set X}
    (h : ∀ s t, T (Finsupp.single s 1) t ≠ 0 → SimplexMeets t K → SimplexMeets s K')
    {c : locallyFiniteChains X k} {z : singularChain X k}
    (hz : ∀ s, SimplexMeets s K' → z s = c.1 s)
    {t : (TopCat.toSSet.obj (TopCat.of Y)) _⦋l⦌} (ht : SimplexMeets t K) :
    (extendChainMap hT c).1 t = T z t := by
  rw [extendChainMap_apply, chainMap_apply_eq_finsum]
  refine finsum_congr fun s => ?_
  by_cases hs : T (Finsupp.single s 1) t = 0
  · rw [hs, mul_zero, mul_zero]
  · rw [hz s (h s t hs ht)]

end Extend

/-- The part of a locally finite chain over a compact set: the finite chain of its simplices that
meet the set. -/
def partOver (c : locallyFiniteChains X k) {K : Set X} (hK : IsCompact K) : singularChain X k :=
  letI := Classical.propDecidable
  Finsupp.ofSupportFinite (fun s => if SimplexMeets s K then c.1 s else 0)
    ((c.2 K hK).subset fun s hs => by
      by_cases h : SimplexMeets s K
      · exact ⟨fun h0 => hs (by simp [h0]), h⟩
      · exact (hs (if_neg h)).elim)

theorem partOver_apply (c : locallyFiniteChains X k) {K : Set X} (hK : IsCompact K)
    {s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌} (hs : SimplexMeets s K) :
    partOver c hK s = c.1 s :=
  if_pos hs

/-- Compositions of proper homomorphisms are proper. -/
theorem IsProperChainMap.comp {T : singularChain X k →ₗ[ℤ] singularChain Y l}
    {S : singularChain Y l →ₗ[ℤ] singularChain Z m} (hS : IsProperChainMap S)
    (hT : IsProperChainMap T) : IsProperChainMap (S ∘ₗ T) := fun K hK => by
  obtain ⟨K₁, hK₁, h₁⟩ := hS K hK
  obtain ⟨K₂, hK₂, h₂⟩ := hT K₁ hK₁
  refine ⟨K₂, hK₂, fun s t hst ht => ?_⟩
  rw [LinearMap.comp_apply, chainMap_apply_eq_finsum] at hst
  obtain ⟨r, hr⟩ := exists_ne_zero hst
  exact h₂ s r (left_ne_zero_of_mul hr) (h₁ r t (right_ne_zero_of_mul hr) ht)

/-- The extension of a composition is the composition of the extensions. -/
theorem extendChainMap_comp {T : singularChain X k →ₗ[ℤ] singularChain Y l}
    {S : singularChain Y l →ₗ[ℤ] singularChain Z m} (hS : IsProperChainMap S)
    (hT : IsProperChainMap T) (c : locallyFiniteChains X k) :
    extendChainMap (hS.comp hT) c = extendChainMap hS (extendChainMap hT c) := by
  refine Subtype.ext (funext fun t => ?_)
  obtain ⟨K₁, hK₁, h₁⟩ := hS _ (isCompact_range (SingularSimplex.toMap t).continuous)
  obtain ⟨K₂, hK₂, h₂⟩ := hT K₁ hK₁
  have h₃ : ∀ s r, (S ∘ₗ T) (Finsupp.single s 1) r ≠ 0 →
      SimplexMeets r (range (SingularSimplex.toMap t)) → SimplexMeets s K₂ := fun s r hsr hr => by
    rw [LinearMap.comp_apply, chainMap_apply_eq_finsum] at hsr
    obtain ⟨q, hq⟩ := exists_ne_zero hsr
    exact h₂ s q (left_ne_zero_of_mul hq) (h₁ q r (right_ne_zero_of_mul hq) hr)
  rw [extendChainMap_apply_eq (hS.comp hT) h₃ (fun s hs => partOver_apply c hK₂ hs)
      (simplexMeets_range t),
    extendChainMap_apply_eq hS h₁ (fun r hr => (extendChainMap_apply_eq hT h₂
      (fun s hs => partOver_apply c hK₂ hs) hr).symm) (simplexMeets_range t)]
  rfl

/-- Sums of proper homomorphisms are proper. -/
theorem IsProperChainMap.add {T T' : singularChain X k →ₗ[ℤ] singularChain Y l}
    (hT : IsProperChainMap T) (hT' : IsProperChainMap T') : IsProperChainMap (T + T') :=
  fun K hK => by
  obtain ⟨K₁, hK₁, h₁⟩ := hT K hK
  obtain ⟨K₂, hK₂, h₂⟩ := hT' K hK
  refine ⟨K₁ ∪ K₂, hK₁.union hK₂, fun s t hst ht => ?_⟩
  by_cases h : T (Finsupp.single s 1) t = 0
  · refine (h₂ s t (fun h' => hst ?_) ht).mono subset_union_right
    rw [LinearMap.add_apply, Finsupp.add_apply, h, h', add_zero]
  · exact (h₁ s t h ht).mono subset_union_left

/-- The negative of a proper homomorphism is proper. -/
theorem IsProperChainMap.neg {T : singularChain X k →ₗ[ℤ] singularChain Y l}
    (hT : IsProperChainMap T) : IsProperChainMap (-T) := fun K hK => by
  obtain ⟨K', hK', h⟩ := hT K hK
  exact ⟨K', hK', fun s t hst => h s t fun h' => hst (by
    rw [LinearMap.neg_apply, Finsupp.neg_apply, h', neg_zero])⟩

/-- The extension of a sum is the sum of the extensions. -/
theorem extendChainMap_add {T T' : singularChain X k →ₗ[ℤ] singularChain Y l}
    (hT : IsProperChainMap T) (hT' : IsProperChainMap T') (c : locallyFiniteChains X k) :
    extendChainMap (hT.add hT') c = extendChainMap hT c + extendChainMap hT' c :=
  Subtype.ext (funext fun t => (finsum_congr fun s => by
    rw [LinearMap.add_apply, Finsupp.add_apply, mul_add]).trans
      (finsum_add_distrib (finite_support hT c t) (finite_support hT' c t)))

/-- The extension of the negative is the negative of the extension. -/
theorem extendChainMap_neg {T : singularChain X k →ₗ[ℤ] singularChain Y l}
    (hT : IsProperChainMap T) (c : locallyFiniteChains X k) :
    extendChainMap hT.neg c = -extendChainMap hT c :=
  Subtype.ext (funext fun t => (finsum_congr fun s => by
    rw [LinearMap.neg_apply, Finsupp.neg_apply, mul_neg]).trans (finsum_neg_distrib _))

/-- Equal homomorphisms have equal extensions. -/
theorem extendChainMap_congr {T T' : singularChain X k →ₗ[ℤ] singularChain Y l}
    (hT : IsProperChainMap T) (hT' : IsProperChainMap T') (h : T = T')
    (c : locallyFiniteChains X k) : extendChainMap hT c = extendChainMap hT' c := by
  subst h
  rfl

/-- A homomorphism of chains is proper when the image of each simplex `s` is carried by a set
`A s`, and the simplices whose sets meet a given compact set all meet one compact set. -/
theorem IsProperChainMap.of_carrier {T : singularChain X k →ₗ[ℤ] singularChain Y l}
    (A : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌ → Set Y)
    (hT : ∀ s, T (Finsupp.single s 1) ∈ singularChainsIn Y (A s) l)
    (hA : ∀ K : Set Y, IsCompact K → ∃ K' : Set X, IsCompact K' ∧
      ∀ s, (A s ∩ K).Nonempty → SimplexMeets s K') : IsProperChainMap T := fun K hK => by
  obtain ⟨K', hK', h⟩ := hA K hK
  exact ⟨K', hK', fun s t hst ⟨p, hp⟩ =>
    h s ⟨_, (mem_singularChainsIn_iff _).1 (hT s) t (Finsupp.mem_support_iff.2 hst) p, hp⟩⟩

/-! ### The boundary -/

variable (X) in
/-- The boundary from the finite chains of degree `k + 1` to those of degree `k`. -/
def succBoundary (k : ℕ) : singularChain X (k + 1) →ₗ[ℤ] singularChain X k :=
  singularChainBoundary X (k + 1)

theorem succBoundary_mem {S : Set X} {z : singularChain X (k + 1)}
    (hz : z ∈ singularChainsIn X S (k + 1)) : succBoundary X k z ∈ singularChainsIn X S k := by
  have h := singularChainBoundary_mem_singularChainsIn (n := k + 1) hz
  exact h

theorem isProperChainMap_succBoundary (X : Type u) [TopologicalSpace X] (k : ℕ) :
    IsProperChainMap (succBoundary X k) :=
  .of_carrier (fun s => range (SingularSimplex.toMap s))
    (fun s => succBoundary_mem
      (single_mem_singularChainsIn_of_forall_mem s (fun t => mem_range_self t) 1))
    fun K hK => ⟨K, hK, fun _ ⟨_, ⟨t, ht⟩, h⟩ => ⟨t, ht.symm ▸ h⟩⟩

/-- The **boundary** of a locally finite chain: the alternating sum of the faces of its simplices.
It extends the boundary of finite chains. -/
def locallyFiniteBoundary (k : ℕ) : locallyFiniteChains X (k + 1) →+ locallyFiniteChains X k :=
  extendChainMap (isProperChainMap_succBoundary X k)

/-- The boundary of the boundary vanishes. -/
theorem locallyFiniteBoundary_boundary (k : ℕ) (c : locallyFiniteChains X (k + 2)) :
    locallyFiniteBoundary k (locallyFiniteBoundary (k + 1) c) = 0 := by
  rw [locallyFiniteBoundary, locallyFiniteBoundary, ← extendChainMap_comp]
  refine Subtype.ext (funext fun t => finsum_eq_zero_of_forall_eq_zero fun s => ?_)
  have h := singularChainBoundary_singularChainBoundary k (Finsupp.single s (1 : ℤ))
  exact (congrArg (c.1 s * ·) (DFunLike.congr_fun h t)).trans (mul_zero _)

/-! ### The image under a proper map -/

theorem isProperChainMap_singularChainPush (k : ℕ) {f : C(X, Y)} (hf : IsProperMap f) :
    IsProperChainMap (singularChainPush k f) :=
  .of_carrier (fun s => f '' range (SingularSimplex.toMap s))
    (fun s => singularChainPush_mem_singularChainsIn k f (fun _ h => mem_image_of_mem f h)
      (single_mem_singularChainsIn_of_forall_mem s (fun t => mem_range_self t) 1))
    fun K hK => ⟨f ⁻¹' K, hf.isCompact_preimage hK, fun _ ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, h⟩ => ⟨t, h⟩⟩

/-- The **image** of a locally finite chain under a proper map `f`: the simplex `s` goes to
`f ∘ s`. -/
def locallyFinitePush (k : ℕ) {f : C(X, Y)} (hf : IsProperMap f) :
    locallyFiniteChains X k →+ locallyFiniteChains Y k :=
  extendChainMap (isProperChainMap_singularChainPush k hf)

/-- The boundary of the image is the image of the boundary. -/
theorem locallyFiniteBoundary_push (k : ℕ) {f : C(X, Y)} (hf : IsProperMap f)
    (c : locallyFiniteChains X (k + 1)) :
    locallyFiniteBoundary k (locallyFinitePush (k + 1) hf c) =
      locallyFinitePush k hf (locallyFiniteBoundary k c) := by
  rw [locallyFiniteBoundary, locallyFiniteBoundary, locallyFinitePush, locallyFinitePush,
    ← extendChainMap_comp, ← extendChainMap_comp]
  exact extendChainMap_congr _ _
    (LinearMap.ext fun z => singularChainBoundary_singularChainPush (k + 1) f z) c

/-- The image under a composition. -/
theorem locallyFinitePush_comp (k : ℕ) {f : C(X, Y)} (hf : IsProperMap f) {g : C(Y, Z)}
    (hg : IsProperMap g) {gf : C(X, Z)} (hgf : IsProperMap gf) (h : gf = g.comp f)
    (c : locallyFiniteChains X k) :
    locallyFinitePush k hgf c = locallyFinitePush k hg (locallyFinitePush k hf c) := by
  rw [locallyFinitePush, locallyFinitePush, locallyFinitePush, ← extendChainMap_comp]
  exact extendChainMap_congr _ _
    (LinearMap.ext fun z => h ▸ singularChainPush_comp k g f z) c

/-- The coefficient of `f ∘ s` in the image of a chain under an injective map `f`. -/
theorem locallyFinitePush_apply {f : C(X, Y)} (hf : IsProperMap f) (hf' : Function.Injective f)
    (c : locallyFiniteChains X k) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) :
    (locallyFinitePush k hf c).1 (singularSimplexMap k f s) = c.1 s := by
  refine (finsum_eq_single _ s fun t ht => ?_).trans ?_
  · rw [singularChainPush_single, Finsupp.single_eq_of_ne
      fun h => ht (singularSimplexMap_injective k hf' h.symm), mul_zero]
  · rw [singularChainPush_single, Finsupp.single_eq_same, mul_one]

/-- The image under an injective map determines the chain. -/
theorem locallyFinitePush_injective {f : C(X, Y)} (hf : IsProperMap f)
    (hf' : Function.Injective f) : Function.Injective (locallyFinitePush k hf) := fun c d h =>
  Subtype.ext (funext fun s => by
    rw [← locallyFinitePush_apply hf hf' c s, h, locallyFinitePush_apply hf hf' d s])

/-- The identity does not change a chain. -/
theorem locallyFinitePush_eq_self {f : C(X, X)} (hf : IsProperMap f) (h : ∀ x, f x = x)
    (c : locallyFiniteChains X k) : locallyFinitePush k hf c = c :=
  Subtype.ext (funext fun s => by
    rw [← locallyFinitePush_apply hf (fun x y hxy => by rwa [h, h] at hxy) c s]
    exact congrArg _ (SingularSimplex.ext_toMap fun t => (h _).symm))

/-! ### Proper homotopies -/

theorem isProperChainMap_prismOperator (k : ℕ) {H : C(unitInterval × X, Y)} (hH : IsProperMap H) :
    IsProperChainMap (prismOperator H k) :=
  .of_carrier (fun s => H '' (univ ×ˢ range (SingularSimplex.toMap s)))
    (fun s => prismOperator_mem_singularChainsIn H k
      (fun _ h t => mem_image_of_mem H (mk_mem_prod (mem_univ t) h))
      (single_mem_singularChainsIn_of_forall_mem s (fun t => mem_range_self t) 1))
    fun K hK => ⟨Prod.snd '' (H ⁻¹' K), (hH.isCompact_preimage hK).image continuous_snd,
      fun _ ⟨_, ⟨p, ⟨_, t, ht⟩, rfl⟩, h⟩ => ⟨t, p, h, ht.symm⟩⟩

/-- The **prism** over a locally finite chain along a proper homotopy. -/
def locallyFinitePrism (k : ℕ) {H : C(unitInterval × X, Y)} (hH : IsProperMap H) :
    locallyFiniteChains X k →+ locallyFiniteChains Y (k + 1) :=
  extendChainMap (isProperChainMap_prismOperator k hH)

/-- The ends of a proper homotopy are proper. -/
theorem isProperMap_homotopySlice {H : C(unitInterval × X, Y)} (hH : IsProperMap H)
    (t : unitInterval) : IsProperMap (homotopySlice H t) :=
  hH.comp (Topology.IsClosedEmbedding.isProperMap
    ⟨isEmbedding_prodMkRight t, by
      convert isClosed_singleton (x := t).prod (isClosed_univ (X := X))
      ext ⟨a, b⟩
      simp [eq_comm]⟩)

/-- **The prism identity** for locally finite chains of positive degree: `∂ P + P ∂ = H₁ - H₀`. -/
theorem locallyFiniteBoundary_prism (k : ℕ) {H : C(unitInterval × X, Y)} (hH : IsProperMap H)
    (c : locallyFiniteChains X (k + 1)) :
    locallyFiniteBoundary (k + 1) (locallyFinitePrism (k + 1) hH c) +
        locallyFinitePrism k hH (locallyFiniteBoundary k c) =
      locallyFinitePush (k + 1) (isProperMap_homotopySlice hH 1) c -
        locallyFinitePush (k + 1) (isProperMap_homotopySlice hH 0) c := by
  rw [locallyFiniteBoundary, locallyFiniteBoundary, locallyFinitePrism, locallyFinitePrism,
    locallyFinitePush, locallyFinitePush, ← extendChainMap_comp, ← extendChainMap_comp,
    ← extendChainMap_add, sub_eq_add_neg, ← extendChainMap_neg, ← extendChainMap_add]
  refine extendChainMap_congr _ _ (LinearMap.ext fun z => ?_) c
  have h : succBoundary Y (k + 1) (prismOperator H (k + 1) z) =
      singularChainPush (k + 1) (homotopySlice H 1) z -
        singularChainPush (k + 1) (homotopySlice H 0) z - prismOperator H k (succBoundary X k z) :=
    singularChainBoundary_prismOperator_succ H k z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply, h]
  abel

/-! ### Chains carried by a set -/

/-- The locally finite chains **carried by** the set `S`: all their simplices lie in `S`. -/
def locallyFiniteChainsIn (S : Set X) (k : ℕ) : AddSubgroup (locallyFiniteChains X k) where
  carrier := {c | ∀ s, c.1 s ≠ 0 → ∀ t, SingularSimplex.toMap s t ∈ S}
  zero_mem' _ h := (h rfl).elim
  add_mem' {c d} hc hd s hs t := by
    by_cases h : c.1 s = 0
    · exact hd s (fun h' => hs (congrArg₂ (· + ·) h h')) t
    · exact hc s h t
  neg_mem' {c} hc s hs := hc s fun h => hs (neg_eq_zero.2 h)

/-- A homomorphism which sends the simplices in `S` to chains carried by `S'` sends the locally
finite chains carried by `S` to those carried by `S'`. -/
theorem extendChainMap_mem {T : singularChain X k →ₗ[ℤ] singularChain Y l}
    (hT : IsProperChainMap T) {S : Set X} {S' : Set Y}
    (h : ∀ z ∈ singularChainsIn X S k, T z ∈ singularChainsIn Y S' l) {c : locallyFiniteChains X k}
    (hc : c ∈ locallyFiniteChainsIn S k) : extendChainMap hT c ∈ locallyFiniteChainsIn S' l :=
  fun t ht p => by
  obtain ⟨s, hs⟩ := exists_ne_zero ht
  exact (mem_singularChainsIn_iff _).1 (h _ (single_mem_singularChainsIn_of_forall_mem s
    (hc s (left_ne_zero_of_mul hs)) 1)) t (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hs)) p

/-- The boundary of a chain carried by `S` is carried by `S`. -/
theorem locallyFiniteBoundary_mem {S : Set X} {c : locallyFiniteChains X (k + 1)}
    (hc : c ∈ locallyFiniteChainsIn S (k + 1)) :
    locallyFiniteBoundary k c ∈ locallyFiniteChainsIn S k :=
  extendChainMap_mem _ (fun _ hz => succBoundary_mem hz) hc

/-- The image of a chain carried by `S` is carried by every set that contains the image of `S`. -/
theorem locallyFinitePush_mem {f : C(X, Y)} (hf : IsProperMap f) {S : Set X} {S' : Set Y}
    (h : MapsTo f S S') {c : locallyFiniteChains X k} (hc : c ∈ locallyFiniteChainsIn S k) :
    locallyFinitePush k hf c ∈ locallyFiniteChainsIn S' k :=
  extendChainMap_mem _ (fun _ hz => singularChainPush_mem_singularChainsIn k f h hz) hc

/-- The prism over a chain carried by `S` is carried by every set that contains the track of `S`. -/
theorem locallyFinitePrism_mem {H : C(unitInterval × X, Y)} (hH : IsProperMap H) {S : Set X}
    {S' : Set Y} (h : ∀ t, ∀ x ∈ S, H (t, x) ∈ S') {c : locallyFiniteChains X k}
    (hc : c ∈ locallyFiniteChainsIn S k) :
    locallyFinitePrism k hH c ∈ locallyFiniteChainsIn S' (k + 1) :=
  extendChainMap_mem _
    (fun _ hz => prismOperator_mem_singularChainsIn H k (fun x hx t => h t x hx) hz) hc

/-! ### Finite chains -/

/-- A finite chain as a locally finite chain. -/
def locallyFiniteOfChain (k : ℕ) : singularChain X k →+ locallyFiniteChains X k where
  toFun z := ⟨z, fun _ _ => z.support.finite_toSet.subset fun _ h => Finsupp.mem_support_iff.2 h.1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The extension of a proper homomorphism extends it. -/
theorem extendChainMap_ofChain {T : singularChain X k →ₗ[ℤ] singularChain Y l}
    (hT : IsProperChainMap T) (z : singularChain X k) :
    extendChainMap hT (locallyFiniteOfChain k z) = locallyFiniteOfChain l (T z) :=
  Subtype.ext (funext fun t => (chainMap_apply_eq_finsum T z t).symm)

/-- The boundary of a finite chain. -/
theorem locallyFiniteBoundary_ofChain (k : ℕ) (z : singularChain X (k + 1)) :
    locallyFiniteBoundary k (locallyFiniteOfChain (k + 1) z) =
      locallyFiniteOfChain k (singularChainBoundary X (k + 1) z) :=
  extendChainMap_ofChain _ z

/-- The image of a finite chain. -/
theorem locallyFinitePush_ofChain (k : ℕ) {f : C(X, Y)} (hf : IsProperMap f)
    (z : singularChain X k) :
    locallyFinitePush k hf (locallyFiniteOfChain k z) =
      locallyFiniteOfChain k (singularChainPush k f z) :=
  extendChainMap_ofChain _ z

end AlgebraicTopology
