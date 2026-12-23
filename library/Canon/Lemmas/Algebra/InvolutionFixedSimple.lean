import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Tactic.Abel

/-!
# The fixed ring of an involution of a simple domain

Let `T` be a simple ring without zero divisors which is an algebra over a commutative ring `k` in
which `2` is invertible, and let `σ` be an involution of the algebra `T`.  Then the subalgebra of
the elements fixed by `σ` is a simple ring (`Canon.isSimpleRing_of_involution_fixed`).

The proof works with the two eigenspaces of `σ`: the fixed elements `S` and the elements `N`
that `σ` negates, so that `T = S ⊕ N`, `N * N ⊆ S` and `S * N + N * S ⊆ N`.  For a non-zero
two-sided ideal `I` of `S`, the elements `x` of `I` with `N * x * N ⊆ I` form a set `K` which is
stable under `S * _ * S` and `N * _ * N`; it contains the non-zero element `x * n * x * n` for
`x` in `I` and `n` in `N` non-zero.  Since `T` is simple, `1` is a sum of products `a * y * b`
with `y` in `K`, and the `S`-component of `a * y * b` lies in `K`.
-/

namespace Canon

variable {k T : Type*} [CommRing k] [Invertible (2 : k)] [Ring T] [Algebra k T]

/-- The fixed subalgebra of an involution of a simple algebra without zero divisors, over a
commutative ring in which `2` is invertible, is a simple ring. -/
theorem isSimpleRing_of_involution_fixed [NoZeroDivisors T] [IsSimpleRing T] (σ : T ≃ₐ[k] T)
    (hσ : ∀ x, σ (σ x) = x) (S : Subalgebra k T) (hS : ∀ x, x ∈ S ↔ σ x = x) :
    IsSimpleRing S := by
  have : Nontrivial S := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  refine .of_eq_bot_or_eq_top fun I => ?_
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro hI
  obtain ⟨x, hxI, hx0 : x ≠ 0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hI : ⊥ < I)
  -- products of anti-invariant and invariant elements
  have hNN : ∀ n n' : T, σ n = -n → σ n' = -n' → n * n' ∈ S := fun n n' hn hn' => by
    rw [hS, map_mul, hn, hn', neg_mul_neg]
  have hNS : ∀ n s : T, σ n = -n → s ∈ S → σ (n * s) = -(n * s) := fun n s hn hs => by
    rw [map_mul, hn, (hS s).1 hs, neg_mul]
  have hSN : ∀ s n : T, s ∈ S → σ n = -n → σ (s * n) = -(s * n) := fun s n hs hn => by
    rw [map_mul, hn, (hS s).1 hs, mul_neg]
  -- the ideal `I`, as a set of elements of `T`
  let IT : Set T := {t | ∃ h : t ∈ S, (⟨t, h⟩ : S) ∈ I}
  have hIT0 : (0 : T) ∈ IT := ⟨S.zero_mem, I.zero_mem⟩
  have hITadd : ∀ t t', t ∈ IT → t' ∈ IT → t + t' ∈ IT := by
    rintro t t' ⟨h, ht⟩ ⟨h', ht'⟩
    exact ⟨S.add_mem h h', I.add_mem ht ht'⟩
  have hITneg : ∀ t, t ∈ IT → -t ∈ IT := by
    rintro t ⟨h, ht⟩
    exact ⟨S.neg_mem h, I.neg_mem ht⟩
  have hITmul : ∀ s t s', s ∈ S → t ∈ IT → s' ∈ S → s * t * s' ∈ IT := by
    rintro s t s' hs ⟨h, ht⟩ hs'
    exact ⟨S.mul_mem (S.mul_mem hs h) hs',
      I.mul_mem_right _ ⟨s', hs'⟩ (I.mul_mem_left ⟨s, hs⟩ _ ht)⟩
  -- the elements of `I` whose sandwiches by anti-invariant elements lie in `I`
  let K : Set T := {t | t ∈ IT ∧ ∀ n n', σ n = -n → σ n' = -n' → n * t * n' ∈ IT}
  have hK0 : (0 : T) ∈ K := ⟨hIT0, fun n n' _ _ => by rw [mul_zero, zero_mul]; exact hIT0⟩
  have hKadd : ∀ t t', t ∈ K → t' ∈ K → t + t' ∈ K := by
    rintro t t' ⟨h, ht⟩ ⟨h', ht'⟩
    refine ⟨hITadd _ _ h h', fun n n' hn hn' => ?_⟩
    rw [mul_add, add_mul]
    exact hITadd _ _ (ht n n' hn hn') (ht' n n' hn hn')
  have hKneg : ∀ t, t ∈ K → -t ∈ K := by
    rintro t ⟨h, ht⟩
    refine ⟨hITneg _ h, fun n n' hn hn' => ?_⟩
    rw [mul_neg, neg_mul]
    exact hITneg _ (ht n n' hn hn')
  have hKS : ∀ s t s', s ∈ S → t ∈ K → s' ∈ S → s * t * s' ∈ K := by
    rintro s t s' hs ⟨h, ht⟩ hs'
    refine ⟨hITmul s t s' hs h hs', fun n n' hn hn' => ?_⟩
    have e : n * (s * t * s') * n' = (n * s) * t * (s' * n') := by simp only [mul_assoc]
    rw [e]
    exact ht _ _ (hNS n s hn hs) (hSN s' n' hs' hn')
  have hKN : ∀ m t m', σ m = -m → t ∈ K → σ m' = -m' → m * t * m' ∈ K := by
    rintro m t m' hm ⟨h, ht⟩ hm'
    refine ⟨ht m m' hm hm', fun n n' hn hn' => ?_⟩
    have e : n * (m * t * m') * n' = (n * m) * t * (m' * n') := by simp only [mul_assoc]
    rw [e]
    exact hITmul _ _ _ (hNN n m hn hm) h (hNN m' n' hm' hn')
  -- a non-zero element of `K`
  have hxIT : (x : T) ∈ IT := ⟨x.2, hxI⟩
  have hx0' : (x : T) ≠ 0 := fun h => hx0 (Subtype.ext h)
  obtain ⟨y, hyK, hy0⟩ : ∃ y, y ∈ K ∧ y ≠ 0 := by
    by_cases hN : ∃ n₀ : T, σ n₀ = -n₀ ∧ n₀ ≠ 0
    · obtain ⟨n₀, hn₀, hn₀0⟩ := hN
      refine ⟨x * n₀ * x * n₀, ⟨?_, fun n n' hn hn' => ?_⟩,
        mul_ne_zero (mul_ne_zero (mul_ne_zero hx0' hn₀0) hx0') hn₀0⟩
      · have e : (x : T) * n₀ * x * n₀ = 1 * x * (n₀ * x * n₀) := by simp only [mul_assoc, one_mul]
        rw [e]
        refine hITmul _ _ _ S.one_mem hxIT ?_
        rw [mul_assoc]
        exact hNN _ _ hn₀ (hSN _ _ x.2 hn₀)
      · have e : n * ((x : T) * n₀ * x * n₀) * n' = (n * x * n₀) * x * (n₀ * n') := by
          simp only [mul_assoc]
        rw [e]
        refine hITmul _ _ _ ?_ hxIT (hNN _ _ hn₀ hn')
        rw [mul_assoc]
        exact hNN _ _ hn (hSN _ _ x.2 hn₀)
    · refine ⟨x, ⟨hxIT, fun n n' hn hn' => ?_⟩, hx0'⟩
      have hn0 : n = 0 := by_contra fun h0 => hN ⟨n, hn, h0⟩
      rw [hn0, zero_mul, zero_mul]
      exact hIT0
  have hyS : σ y = y := (hS y).1 hyK.1.1
  -- `1` is a sum of products `a * y * b`
  let s : Set T := {z | ∃ a b, z = a * y * b}
  have hys : y ∈ s := ⟨1, 1, by rw [one_mul, mul_one]⟩
  have h1 : (1 : T) ∈ TwoSidedIdeal.span s :=
    IsSimpleRing.one_mem_of_ne_zero_mem _ hy0 (TwoSidedIdeal.subset_span hys)
  rw [TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure_absorbing
    (by rintro u _ ⟨a, b, rfl⟩; exact ⟨u * a, b, by simp only [mul_assoc]⟩)
    (by rintro _ u ⟨a, b, rfl⟩; exact ⟨a, b * u, by simp only [mul_assoc]⟩)] at h1
  -- the invariant part of each such sum lies in `K`
  have key : ∀ z ∈ AddSubgroup.closure s, z + σ z ∈ K := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨a, b, rfl⟩ := hz
      have e : a * y * b + σ (a * y * b) =
          ((⅟2 : k) • (a + σ a)) * y * (b + σ b) + ((⅟2 : k) • (a - σ a)) * y * (b - σ b) := by
        have e2 : (a + σ a) * y * (b + σ b) + (a - σ a) * y * (b - σ b) =
            (2 : k) • (a * y * b + σ a * y * σ b) := by
          simp only [add_mul, mul_add, sub_mul, mul_sub, two_smul]
          abel
        rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, ← smul_add, e2,
          smul_smul, invOf_mul_self, one_smul, map_mul, map_mul, hyS]
      rw [e]
      refine hKadd _ _ (hKS _ _ _ ?_ hyK ?_) (hKN _ _ _ ?_ hyK ?_)
      · rw [hS, map_smul, map_add, hσ, add_comm]
      · rw [hS, map_add, hσ, add_comm]
      · rw [map_smul, map_sub, hσ, ← smul_neg, neg_sub]
      · rw [map_sub, hσ, neg_sub]
    | zero => rw [map_zero, add_zero]; exact hK0
    | add u v _ _ hu hv =>
      have e : u + v + σ (u + v) = (u + σ u) + (v + σ v) := by rw [map_add]; abel
      rw [e]
      exact hKadd _ _ hu hv
    | neg u _ hu =>
      have e : -u + σ (-u) = -(u + σ u) := by rw [map_neg]; abel
      rw [e]
      exact hKneg _ hu
  obtain ⟨h, h2I⟩ := (key 1 h1).1
  have hhalf : (⅟2 : k) • (1 : T) ∈ S := S.smul_mem S.one_mem _
  have e : (1 : S) = ⟨(⅟2 : k) • (1 : T), hhalf⟩ * ⟨1 + σ 1, h⟩ := by
    apply Subtype.ext
    show (1 : T) = (⅟2 : k) • (1 : T) * (1 + σ 1)
    rw [map_one, smul_mul_assoc, one_mul, ← two_smul k (1 : T), smul_smul, invOf_mul_self,
      one_smul]
  rw [e]
  exact I.mul_mem_left _ _ h2I

end Canon
