import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Rings without zero divisors by leading terms

A criterion, free of any notion of skein theory, by which an algebra with a basis is shown to
have no zero divisors, after the argument of Przytycki and Sikora for the skein algebra of a
surface (Skein algebras of surfaces, section 6) in the form used by Frohman, Kania-Bartoszynska
and Lê in the unicity paper (Theorem 3.19 and section 4 there).

The basis carries a degree in a linearly ordered cancellative commutative monoid, subadditive on
products.  On a set `T` of indices with an injective key in another such monoid, the product of
two members of the basis is known by its leading term, whose key and degree are the sums.  The
powers of a member `b ω` of the basis carry a larger set `T'` of indices into `T`, and every
finite set of indices is carried into `T'` by an automorphism that permutes the basis up to
scalars.

* `Skein.GradedDomain.mul_ne_zero_of_top_mem_key`: two nonzero elements all of whose terms of
  top degree are indexed by `T` have a nonzero product.
* `Skein.GradedDomain.exists_forall_top_mem_of_leading_pow`: large powers of `b ω` carry a
  nonzero element with support in `T'` to a nonzero element whose terms of top degree are
  indexed by `T`.
* `Skein.GradedDomain.noZeroDivisors_of_leading_pow_of_exists_algEquiv`: the criterion.
-/

open Submodule

namespace Skein.GradedDomain

section Degree

variable {R A ι D Λ : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- A product of a combination of the `b i`, `i ∈ s`, and a combination of the `b j`, `j ∈ t`,
lies in a submodule that contains the products `b i * b j`. -/
theorem mul_mem_of_forall_mul_mem (b : ι → A) {s t : Set ι} {P : Submodule R A}
    (h : ∀ i ∈ s, ∀ j ∈ t, b i * b j ∈ P) {x y : A} (hx : x ∈ span R (b '' s))
    (hy : y ∈ span R (b '' t)) : x * y ∈ P := by
  refine Submodule.mul_le.1 ?_ x hx y hy
  rw [Submodule.span_mul_span, span_le]
  rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
  exact h i hi j hj

/-- The coefficient of `b k` in an element that is `a • b k` plus a combination of members of
the basis with indices in a set that does not contain `k`. -/
theorem repr_eq_of_sub_smul_mem_span (b : Module.Basis ι R A) {z : A} {a : R} {k : ι}
    {s : Set ι} (hk : k ∉ s) (h : z - a • b k ∈ span R (b '' s)) : b.repr z k = a := by
  classical
  by_contra hne
  refine hk (b.mem_span_image.1 h ?_)
  rw [Finset.mem_coe, Finsupp.mem_support_iff, map_sub, map_smul, b.repr_self, Finsupp.sub_apply,
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  exact sub_ne_zero.2 hne

/-- An element minus its term along one member of a basis is a combination of the other
members of its support. -/
theorem sub_repr_smul_mem_span (b : Module.Basis ι R A) (x : A) (i₀ : ι) :
    x - b.repr x i₀ • b i₀ ∈ span R (b '' (↑(b.repr x).support \ {i₀})) := by
  classical
  rw [b.mem_span_image]
  intro i hi
  have hi' := Finsupp.mem_support_iff.1 hi
  rw [map_sub, map_smul, b.repr_self, Finsupp.sub_apply, Finsupp.smul_apply] at hi'
  have hne : i ≠ i₀ := by
    rintro rfl
    simp at hi'
  rw [Finsupp.single_eq_of_ne hne, smul_zero, sub_zero] at hi'
  exact ⟨Finsupp.mem_support_iff.2 hi', hne⟩

/-- A linear map that carries every member of a basis to a multiple of a member of the basis
carries the support of an element into the image of its support. -/
theorem support_repr_map_subset (b : Module.Basis ι R A) (e : A →ₗ[R] A) (σ : ι → ι)
    (he : ∀ i, ∃ c : R, e (b i) = c • b (σ i)) (z : A) :
    (↑(b.repr (e z)).support : Set ι) ⊆ σ '' ↑(b.repr z).support := by
  classical
  refine b.mem_span_image.1 ?_
  have hle : span R (b '' (↑(b.repr z).support : Set ι)) ≤
      (span R (b '' (σ '' (↑(b.repr z).support : Set ι)))).comap e := by
    rw [span_le]
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨c, hc⟩ := he i
    have h1 : e (b i) ∈ span R (b '' (σ '' (↑(b.repr z).support : Set ι))) := by
      rw [hc]
      exact smul_mem _ _ (subset_span ⟨σ i, ⟨i, hi, rfl⟩, rfl⟩)
    exact h1
  exact hle (b.mem_span_repr_support z)

variable [NoZeroDivisors R] [AddCommMonoid D] [LinearOrder D] [IsOrderedCancelAddMonoid D]
  [LinearOrder Λ]

/-- **Leading terms on a set of indices.** Let `b` be a basis with a degree `d` in a linearly
ordered cancellative commutative monoid, and let `T` be a set of indices with an injective key
in another such monoid, such that for `i`, `j` in `T` the product `b i * b j` is a nonzero
multiple of a member whose key is the sum of the keys and whose degree is the sum of the
degrees, up to members of the same degree and smaller key and members of lower degree. Let `x`
and `y` be nonzero elements all of whose terms of top degree are indexed by `T`, such that the
products of their terms not both indexed by `T` do not exceed the sum of the degrees. Then
`x * y` is nonzero. -/
theorem mul_ne_zero_of_top_mem_key [AddCommMonoid Λ] [IsOrderedCancelAddMonoid Λ]
    (b : Module.Basis ι R A) (d : ι → D) (T : Set ι) (key : ι → Λ) (hkey : Set.InjOn key T)
    (hmul : ∀ i ∈ T, ∀ j ∈ T, ∃ k, key k = key i + key j ∧ d k = d i + d j ∧
      ∃ u : R, u ≠ 0 ∧ b i * b j - u • b k ∈
        span R (b '' ({l | d l = d k ∧ key l < key k} ∪ {l | d l < d k})))
    {x y : A} (hx : x ≠ 0) (hy : y ≠ 0)
    (hF : ∀ i ∈ (b.repr x).support, ∀ j ∈ (b.repr y).support, (i ∈ T → j ∉ T) →
      b i * b j ∈ span R (b '' {k | d k ≤ d i + d j}))
    (hxT : ∀ k ∈ (b.repr x).support, (∀ j ∈ (b.repr x).support, d j ≤ d k) → k ∈ T)
    (hyT : ∀ k ∈ (b.repr y).support, (∀ j ∈ (b.repr y).support, d j ≤ d k) → k ∈ T) :
    x * y ≠ 0 := by
  classical
  have hsx : (b.repr x).support.Nonempty :=
    Finsupp.support_nonempty_iff.2 fun e => hx (b.repr.map_eq_zero_iff.1 e)
  have hsy : (b.repr y).support.Nonempty :=
    Finsupp.support_nonempty_iff.2 fun e => hy (b.repr.map_eq_zero_iff.1 e)
  obtain ⟨ip, hip, hipmax⟩ := Finset.exists_max_image _ d hsx
  obtain ⟨jq, hjq, hjqmax⟩ := Finset.exists_max_image _ d hsy
  have hIx : ((b.repr x).support.filter fun i => d i = d ip).Nonempty :=
    ⟨ip, Finset.mem_filter.2 ⟨hip, rfl⟩⟩
  have hIy : ((b.repr y).support.filter fun j => d j = d jq).Nonempty :=
    ⟨jq, Finset.mem_filter.2 ⟨hjq, rfl⟩⟩
  obtain ⟨i₀, hi₀, hi₀max⟩ := Finset.exists_max_image _ key hIx
  obtain ⟨j₀, hj₀, hj₀max⟩ := Finset.exists_max_image _ key hIy
  rw [Finset.mem_filter] at hi₀ hj₀
  have htopx : ∀ i ∈ (b.repr x).support, d i = d ip → i ∈ T := fun i hi hw =>
    hxT i hi fun j hj => hw ▸ hipmax j hj
  have htopy : ∀ j ∈ (b.repr y).support, d j = d jq → j ∈ T := fun j hj hw =>
    hyT j hj fun j' hj' => hw ▸ hjqmax j' hj'
  have hi₀T : i₀ ∈ T := htopx i₀ hi₀.1 hi₀.2
  have hj₀T : j₀ ∈ T := htopy j₀ hj₀.1 hj₀.2
  obtain ⟨k₀, hk₀, hk₀d, u₀, hu₀, hk₀u⟩ := hmul i₀ hi₀T j₀ hj₀T
  have hdk₀ : d k₀ = d ip + d jq := by rw [hk₀d, hi₀.2, hj₀.2]
  have hpair : ∀ i ∈ (b.repr x).support, ∀ j ∈ (b.repr y).support, (i ≠ i₀ ∨ j ≠ j₀) →
      b i * b j ∈ span R (b '' {l | l ≠ k₀}) := by
    intro i hi j hj hne
    have hdi : d i ≤ d ip := hipmax i hi
    have hdj : d j ≤ d jq := hjqmax j hj
    have htop : ¬(d i = d ip ∧ d j = d jq) → d i + d j < d k₀ := by
      intro hw
      rw [hdk₀]
      rw [not_and_or] at hw
      rcases hw with hw | hw
      · exact add_lt_add_of_lt_of_le (lt_of_le_of_ne hdi hw) hdj
      · exact add_lt_add_of_le_of_lt hdi (lt_of_le_of_ne hdj hw)
    by_cases hT : i ∈ T ∧ j ∈ T
    · obtain ⟨k, hk, hkd, u, -, hku⟩ := hmul i hT.1 j hT.2
      have hkle : d k ≤ d k₀ := by
        rw [hkd, hdk₀]
        exact add_le_add hdi hdj
      have hkk : d k = d k₀ → key k < key k₀ := by
        intro e
        have hw : d i = d ip ∧ d j = d jq := by
          by_contra hw
          exact (htop hw).ne (hkd ▸ e)
        have hki : key i ≤ key i₀ := hi₀max i (Finset.mem_filter.2 ⟨hi, hw.1⟩)
        have hkj : key j ≤ key j₀ := hj₀max j (Finset.mem_filter.2 ⟨hj, hw.2⟩)
        rw [hk, hk₀]
        rcases hne with hne | hne
        · exact add_lt_add_of_lt_of_le
            (lt_of_le_of_ne hki fun e => hne (hkey hT.1 hi₀T e)) hkj
        · exact add_lt_add_of_le_of_lt hki
            (lt_of_le_of_ne hkj fun e => hne (hkey hT.2 hj₀T e))
      have hkne : k ≠ k₀ := by
        intro e
        have h1 := hkk (congrArg d e)
        rw [e] at h1
        exact lt_irrefl _ h1
      have h1 : b i * b j = (b i * b j - u • b k) + u • b k := by abel
      rw [h1]
      refine add_mem (span_mono (Set.image_mono ?_) hku)
        (smul_mem _ _ (subset_span ⟨k, hkne, rfl⟩))
      rintro l (⟨hld, hl⟩ | hl) e
      · rw [e] at hld hl
        exact lt_irrefl _ (hl.trans (hkk hld.symm))
      · have hl' : d l < d k := hl
        rw [e] at hl'
        exact lt_irrefl _ (hl'.trans_le hkle)
    · have hlt : d i + d j < d k₀ :=
        htop fun hw => hT ⟨htopx i hi hw.1, htopy j hj hw.2⟩
      refine span_mono (Set.image_mono ?_) (hF i hi j hj fun hiT hjT => hT ⟨hiT, hjT⟩)
      intro l hl e
      have hl' : d l ≤ d i + d j := hl
      rw [e] at hl'
      exact lt_irrefl _ (hl'.trans_lt hlt)
  have hx' := sub_repr_smul_mem_span b x i₀
  have hy' := sub_repr_smul_mem_span b y j₀
  have key' : x * y - (b.repr x i₀ * b.repr y j₀ * u₀) • b k₀ ∈ span R (b '' {l | l ≠ k₀}) := by
    have e : x * y - (b.repr x i₀ * b.repr y j₀ * u₀) • b k₀ =
        (x - b.repr x i₀ • b i₀) * y + b.repr x i₀ • (b i₀ * (y - b.repr y j₀ • b j₀)) +
          (b.repr x i₀ * b.repr y j₀) • (b i₀ * b j₀ - u₀ • b k₀) := by
      simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
      abel
    rw [e]
    refine add_mem (add_mem ?_ (smul_mem _ _ ?_)) (smul_mem _ _ ?_)
    · exact mul_mem_of_forall_mul_mem b
        (fun i hi j hj => hpair i hi.1 j hj (Or.inl hi.2)) hx' (b.mem_span_repr_support y)
    · refine mul_mem_of_forall_mul_mem b (s := {i₀}) (fun i hi j hj => ?_)
        (subset_span ⟨i₀, rfl, rfl⟩) hy'
      rw [Set.mem_singleton_iff.1 hi]
      exact hpair i₀ hi₀.1 j hj.1 (Or.inr hj.2)
    · refine span_mono (Set.image_mono ?_) hk₀u
      rintro l (⟨-, hl⟩ | hl) e
      · rw [e] at hl
        exact lt_irrefl _ hl
      · have hl' : d l < d k₀ := hl
        rw [e] at hl'
        exact lt_irrefl _ hl'
  intro h0
  have h1 := repr_eq_of_sub_smul_mem_span b (fun h : k₀ ∈ {l | l ≠ k₀} => h rfl) key'
  rw [h0, map_zero, Finsupp.zero_apply] at h1
  exact mul_ne_zero (mul_ne_zero (Finsupp.mem_support_iff.1 hi₀.1)
    (Finsupp.mem_support_iff.1 hj₀.1)) hu₀ h1.symm

omit [AddCommMonoid D] [IsOrderedCancelAddMonoid D] in
/-- **Reaching the distinguished indices.** Let `r N` be linear maps such that, for every `i`
in a set `T'` and every `N` from `N₀ i` on, the element `r N (b i)` is a nonzero multiple of a
member `b (φ N i)` with index in `T`, up to members indexed by `T` of the same degree and
smaller key and members of lower degree. If `φ N` does not identify indices `i`, `j` of `T'`
when `N` is at least `N₀ i` and `N₀ j`, then for a nonzero `x` with support in `T'` and every
large `N` the element `r N x` is nonzero and all its terms of top degree are indexed by `T`. -/
theorem exists_forall_top_mem_of_leading_pow (b : Module.Basis ι R A) (d : ι → D)
    (T T' : Set ι) (key : ι → Λ) (r : ℕ → A →ₗ[R] A) (φ : ℕ → ι → ι) (N₀ : ι → ℕ)
    (hφ : ∀ i ∈ T', ∀ N, N₀ i ≤ N → φ N i ∈ T ∧
      ∃ v : R, v ≠ 0 ∧ r N (b i) - v • b (φ N i) ∈ span R
        (b '' ({l | l ∈ T ∧ d l = d (φ N i) ∧ key l < key (φ N i)} ∪ {l | d l < d (φ N i)})))
    (hφinj : ∀ N, ∀ i ∈ T', ∀ j ∈ T', N₀ i ≤ N → N₀ j ≤ N → φ N i = φ N j → i = j)
    {x : A} (hx : x ≠ 0) (hxT' : (↑(b.repr x).support : Set ι) ⊆ T') :
    ∃ N₁, ∀ N, N₁ ≤ N → r N x ≠ 0 ∧ ∀ k ∈ (b.repr (r N x)).support,
      (∀ j ∈ (b.repr (r N x)).support, d j ≤ d k) → k ∈ T := by
  classical
  have hsx : (b.repr x).support.Nonempty :=
    Finsupp.support_nonempty_iff.2 fun e => hx (b.repr.map_eq_zero_iff.1 e)
  refine ⟨(b.repr x).support.sup N₀, fun N hN => ?_⟩
  have hN' : ∀ i ∈ (b.repr x).support, N₀ i ≤ N := fun i hi => (Finset.le_sup hi).trans hN
  -- the top degree of the leading terms, and the greatest key in that degree
  obtain ⟨ip, hip, hipmax⟩ := Finset.exists_max_image _ (fun i => d (φ N i)) hsx
  have hIx : ((b.repr x).support.filter fun i => d (φ N i) = d (φ N ip)).Nonempty :=
    ⟨ip, Finset.mem_filter.2 ⟨hip, rfl⟩⟩
  obtain ⟨i₀, hi₀, hi₀max⟩ := Finset.exists_max_image _ (fun i => key (φ N i)) hIx
  rw [Finset.mem_filter] at hi₀
  have hi₀T' : i₀ ∈ T' := hxT' hi₀.1
  obtain ⟨hk₀T, v₀, hv₀, hk₀⟩ := hφ i₀ hi₀T' N (hN' i₀ hi₀.1)
  have hlow : ∀ i ∈ (b.repr x).support, i ≠ i₀ → r N (b i) ∈ span R
      (b '' ({l | l ∈ T ∧ l ≠ φ N i₀} ∪ {l | d l < d (φ N ip)})) := by
    intro i hi hne
    have hiT' : i ∈ T' := hxT' hi
    obtain ⟨hkT, v, -, hk⟩ := hφ i hiT' N (hN' i hi)
    have hdi : d (φ N i) ≤ d (φ N ip) := hipmax i hi
    have hne' : φ N i ≠ φ N i₀ := fun e =>
      hne (hφinj N i hiT' i₀ hi₀T' (hN' i hi) (hN' i₀ hi₀.1) e)
    have h1 : r N (b i) = (r N (b i) - v • b (φ N i)) + v • b (φ N i) := by abel
    rw [h1]
    refine add_mem (span_mono (Set.image_mono ?_) hk)
      (smul_mem _ _ (subset_span ⟨φ N i, Or.inl ⟨hkT, hne'⟩, rfl⟩))
    rintro l (⟨hlT, hld, hl⟩ | hl)
    · by_cases hw : d (φ N i) = d (φ N ip)
      · refine Or.inl ⟨hlT, fun e => ?_⟩
        have hle : key (φ N i) ≤ key (φ N i₀) := hi₀max i (Finset.mem_filter.2 ⟨hi, hw⟩)
        rw [e] at hl
        exact lt_irrefl _ (hl.trans_le hle)
      · exact Or.inr (show d l < d (φ N ip) from hld ▸ lt_of_le_of_ne hdi hw)
    · exact Or.inr (show d l < d (φ N ip) from lt_of_lt_of_le hl hdi)
  have hmain : r N x - (b.repr x i₀ * v₀) • b (φ N i₀) ∈ span R
      (b '' ({l | l ∈ T ∧ l ≠ φ N i₀} ∪ {l | d l < d (φ N ip)})) := by
    have e : r N x - (b.repr x i₀ * v₀) • b (φ N i₀) =
        r N (x - b.repr x i₀ • b i₀) + b.repr x i₀ • (r N (b i₀) - v₀ • b (φ N i₀)) := by
      simp only [map_sub, map_smul, smul_sub, smul_smul]
      abel
    rw [e]
    refine add_mem ?_ (smul_mem _ _ (span_mono (Set.image_mono ?_) hk₀))
    · have hle : span R (b '' (↑(b.repr x).support \ {i₀})) ≤ (span R
          (b '' ({l | l ∈ T ∧ l ≠ φ N i₀} ∪ {l | d l < d (φ N ip)}))).comap (r N) := by
        rw [span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact hlow i hi.1 hi.2
      exact hle (sub_repr_smul_mem_span b x i₀)
    · rintro l (⟨hlT, -, hl⟩ | hl)
      · refine Or.inl ⟨hlT, fun e => ?_⟩
        rw [e] at hl
        exact lt_irrefl _ hl
      · exact Or.inr (show d l < d (φ N ip) from hi₀.2 ▸ hl)
  have hk₀Q : φ N i₀ ∉ ({l | l ∈ T ∧ l ≠ φ N i₀} ∪ {l | d l < d (φ N ip)} : Set ι) := by
    rintro (⟨-, h⟩ | h)
    · exact h rfl
    · have h' : d (φ N i₀) < d (φ N ip) := h
      rw [hi₀.2] at h'
      exact lt_irrefl _ h'
  have hcoef : b.repr (r N x) (φ N i₀) = b.repr x i₀ * v₀ :=
    repr_eq_of_sub_smul_mem_span b hk₀Q hmain
  have hcne : b.repr x i₀ * v₀ ≠ 0 := mul_ne_zero (Finsupp.mem_support_iff.1 hi₀.1) hv₀
  refine ⟨fun h0 => hcne (by rw [← hcoef, h0, map_zero, Finsupp.zero_apply]),
    fun k hk hkmax => ?_⟩
  have hk₀s : φ N i₀ ∈ (b.repr (r N x)).support :=
    Finsupp.mem_support_iff.2 (hcoef ▸ hcne)
  have hmem : r N x ∈ span R
      (b '' (({l | l ∈ T ∧ l ≠ φ N i₀} ∪ {l | d l < d (φ N ip)}) ∪ {φ N i₀})) := by
    have h1 : r N x = (r N x - (b.repr x i₀ * v₀) • b (φ N i₀)) +
        (b.repr x i₀ * v₀) • b (φ N i₀) := by abel
    rw [h1]
    exact add_mem (span_mono (Set.image_mono Set.subset_union_left) hmain)
      (smul_mem _ _ (subset_span ⟨_, Or.inr rfl, rfl⟩))
  rcases b.mem_span_image.1 hmem hk with (⟨hkT, -⟩ | hlt) | rfl
  · exact hkT
  · have h1 : d (φ N i₀) ≤ d k := hkmax _ hk₀s
    have h2 : d k < d (φ N ip) := hlt
    rw [hi₀.2] at h1
    exact absurd (h1.trans_lt h2) (lt_irrefl _)
  · exact hk₀T

/-- **The algebra of the unicity theorem, with the distinguished indices reached by
automorphisms and powers.** Let `A` be an algebra over a domain `R` with a basis `b` and a
degree `d`, in a linearly ordered cancellative commutative monoid, subadditive on products. Let
`T` be a set of indices carrying an injective key in another such monoid, such that the product
of two members indexed by `T` has a member with the sum of the keys and of the degrees as its
leading term. Let `ω` be an index and `T'` a set of indices such that for every `i` in `T'` and
every `N` from `N₀ i` on the products `b ω ^ N * b i` and `b i * b ω ^ N` have leading terms
indexed by `T`, distinct for distinct `i`, up to members indexed by `T` of the same degree and
smaller key and members of lower degree. If every finite set of indices is carried into `T'`
by an algebra automorphism that carries the members of the basis to multiples of members of
the basis, then `A` has no zero divisors. -/
theorem noZeroDivisors_of_leading_pow_of_exists_algEquiv [AddCommMonoid Λ]
    [IsOrderedCancelAddMonoid Λ] (b : Module.Basis ι R A) (d : ι → D)
    (hF : ∀ i j, b i * b j ∈ span R (b '' {k | d k ≤ d i + d j}))
    (T : Set ι) (key : ι → Λ) (hkey : Set.InjOn key T)
    (hmul : ∀ i ∈ T, ∀ j ∈ T, ∃ k, key k = key i + key j ∧ d k = d i + d j ∧
      ∃ u : R, u ≠ 0 ∧ b i * b j - u • b k ∈
        span R (b '' ({l | d l = d k ∧ key l < key k} ∪ {l | d l < d k})))
    (T' : Set ι) (ω : ι) (φ ψ : ℕ → ι → ι) (N₀ : ι → ℕ)
    (hφ : ∀ i ∈ T', ∀ N, N₀ i ≤ N → φ N i ∈ T ∧
      ∃ v : R, v ≠ 0 ∧ b ω ^ N * b i - v • b (φ N i) ∈ span R
        (b '' ({l | l ∈ T ∧ d l = d (φ N i) ∧ key l < key (φ N i)} ∪ {l | d l < d (φ N i)})))
    (hψ : ∀ i ∈ T', ∀ N, N₀ i ≤ N → ψ N i ∈ T ∧
      ∃ v : R, v ≠ 0 ∧ b i * b ω ^ N - v • b (ψ N i) ∈ span R
        (b '' ({l | l ∈ T ∧ d l = d (ψ N i) ∧ key l < key (ψ N i)} ∪ {l | d l < d (ψ N i)})))
    (hφinj : ∀ N, ∀ i ∈ T', ∀ j ∈ T', N₀ i ≤ N → N₀ j ≤ N → φ N i = φ N j → i = j)
    (hψinj : ∀ N, ∀ i ∈ T', ∀ j ∈ T', N₀ i ≤ N → N₀ j ≤ N → ψ N i = ψ N j → i = j)
    (hT : ∀ s : Finset ι, ∃ (e : A ≃ₐ[R] A) (σ : ι → ι),
      (∀ i, ∃ c : R, e (b i) = c • b (σ i)) ∧ ∀ i ∈ s, σ i ∈ T') :
    NoZeroDivisors A := by
  classical
  refine ⟨fun {x y} hxy => ?_⟩
  by_contra hne
  rw [not_or] at hne
  obtain ⟨e, σ, heσ, hσ⟩ := hT ((b.repr x).support ∪ (b.repr y).support)
  have hxT' : (↑(b.repr (e x)).support : Set ι) ⊆ T' := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := support_repr_map_subset b e.toLinearMap σ heσ x hk
    exact hσ i (Finset.mem_union_left _ hi)
  have hyT' : (↑(b.repr (e y)).support : Set ι) ⊆ T' := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := support_repr_map_subset b e.toLinearMap σ heσ y hk
    exact hσ i (Finset.mem_union_right _ hi)
  have hex : e x ≠ 0 := fun h => hne.1 (e.map_eq_zero_iff.1 h)
  have hey : e y ≠ 0 := fun h => hne.2 (e.map_eq_zero_iff.1 h)
  obtain ⟨N₁, hN₁⟩ := exists_forall_top_mem_of_leading_pow b d T T' key
    (fun N => LinearMap.mulLeft R (b ω ^ N)) φ N₀ hφ hφinj hex hxT'
  obtain ⟨N₂, hN₂⟩ := exists_forall_top_mem_of_leading_pow b d T T' key
    (fun N => LinearMap.mulRight R (b ω ^ N)) ψ N₀ hψ hψinj hey hyT'
  obtain ⟨h1, h1T⟩ := hN₁ (max N₁ N₂) (le_max_left _ _)
  obtain ⟨h2, h2T⟩ := hN₂ (max N₁ N₂) (le_max_right _ _)
  refine mul_ne_zero_of_top_mem_key b d T key hkey hmul h1 h2
    (fun i _ j _ _ => hF i j) h1T h2T ?_
  change b ω ^ max N₁ N₂ * e x * (e y * b ω ^ max N₁ N₂) = 0
  rw [mul_assoc, ← mul_assoc (e x), ← map_mul, hxy, map_zero, zero_mul, mul_zero]

end Degree

end Skein.GradedDomain
