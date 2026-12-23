/-
Leading terms of lifts: the classes of top degree of an element that commutes are radical.
-/
import Canon.Lemmas.Algebra.LeadingLow

/-!
# The centre by leading terms of lifts: the commutation factors of the top classes

In the situation of `Skein.GradedDomain.noZeroDivisors_of_leading_lift` an algebra `A` with a
basis `b` is reached from a family `c` whose members carry vectors.  Suppose that the products
of two members in the two orders have the same leading member, with coefficients which differ by
a factor `χ` of the two vectors.  Let `x` be an element which commutes with the members with
vectors in `M`, all of whose classes have lifts with vectors in `M'`.

* `Skein.GradedDomain.commutator_eq_one_of_forall_deg_le`: for a class of `x` whose lift has the
  greatest degree, the factor `χ` of the lift and of every vector in `M` is `1`.
-/

open Submodule

namespace Skein.GradedDomain

section Commutator

variable {R A ι L V D Λ : Type*} [CommRing R] [NoZeroDivisors R] [Ring A] [Algebra R A]
  [AddCommMonoid V] [PartialOrder V] [IsOrderedCancelAddMonoid V]
  [AddCommMonoid D] [LinearOrder D] [IsOrderedCancelAddMonoid D]
  [AddCommMonoid Λ] [LinearOrder Λ] [IsOrderedCancelAddMonoid Λ]

/-- **The top classes of an element that commutes are radical.**  Let `A` be an algebra with a
basis `b`, reached from a family `c` with vectors `vec` as in
`Skein.GradedDomain.noZeroDivisors_of_leading_lift`, and suppose that `c s * c s'` and
`c s' * c s` are `a` and `χ (vec s) (vec s') * a` times the same member with the vector
`vec s + vec s'`, up to essential members with smaller vectors, with `a ≠ 0`.  Let `x` commute
with every member with a vector in `M`, let every class `j` of the support of `x` have a lift
`lift j` with a vector in `M'`, and let `i` be a class of the support whose lift has the greatest
degree.  Then `χ (vec (lift i)) (vec s') = 1` for every member `s'` with a vector in `M`. -/
theorem commutator_eq_one_of_forall_deg_le (b : Module.Basis ι R A) (c : L → A) (vec : L → V)
    (ess : Set L) (cls : L → ι) (hc : ∀ t ∈ ess, c t = b (cls t))
    (hess : ∀ s, ∃ t ∈ ess, vec t ≤ vec s ∧ ∃ r : R, c s = r • c t)
    (χ : V → V → R)
    (hprod : ∀ s s', ∃ s'', vec s'' = vec s + vec s' ∧ ∃ a : R, a ≠ 0 ∧
      c s * c s' - a • c s'' ∈ span R (c '' {t | t ∈ ess ∧ vec t < vec s + vec s'}) ∧
      c s' * c s - (χ (vec s) (vec s') * a) • c s'' ∈
        span R (c '' {t | t ∈ ess ∧ vec t < vec s + vec s'}))
    (deg : V → D) (hdeg : ∀ s s', deg (vec s + vec s') = deg (vec s) + deg (vec s'))
    (hlt : ∀ t s, vec t < vec s → deg (vec t) < deg (vec s))
    (d : ι → D) (hd : ∀ t ∈ ess, d (cls t) ≤ deg (vec t))
    (M M' : Set V) (hMM' : M ⊆ M') (hM : ∀ k ∈ M, ∀ k' ∈ M, k + k' ∈ M)
    (htaut : ∀ s, vec s ∈ M' → s ∈ ess) (hmin : ∀ s, vec s ∈ M → deg (vec s) ≤ d (cls s))
    (κ : V → Λ) (hκ : ∀ k k', κ (k + k') = κ k + κ k')
    (hκM : ∀ s s', vec s ∈ M → vec s' ∈ M → cls s = cls s' → κ (vec s) = κ (vec s'))
    (hκM' : ∀ s s', vec s ∈ M' → vec s' ∈ M' → κ (vec s) = κ (vec s') → cls s = cls s')
    (sω : L) (hω : ∀ g ∈ M', ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → N • vec sω + g ∈ M)
    {x : A} (hx : ∀ s', vec s' ∈ M → x * c s' = c s' * x) (lift : ι → L)
    (hlift : ∀ j ∈ (b.repr x).support, vec (lift j) ∈ M' ∧ cls (lift j) = j)
    {i : ι} (hi : i ∈ (b.repr x).support)
    (htop : ∀ j ∈ (b.repr x).support, deg (vec (lift j)) ≤ deg (vec (lift i)))
    {s' : L} (hs' : vec s' ∈ M) : χ (vec (lift i)) (vec s') = 1 := by
  classical
  have : Nontrivial R := by
    obtain ⟨-, -, a, ha, -⟩ := hprod sω sω
    exact ⟨⟨a, 0, ha⟩⟩
  have hprod₁ : ∀ s s', ∃ s'', vec s'' = vec s + vec s' ∧ ∃ a : R, a ≠ 0 ∧
      c s * c s' - a • c s'' ∈ span R (c '' {t | t ∈ ess ∧ vec t < vec s + vec s'}) := by
    intro s s'
    obtain ⟨s'', hv, a, ha, h, -⟩ := hprod s s'
    exact ⟨s'', hv, a, ha, h⟩
  have hsum : ∀ s s', ∃ s'', vec s'' = vec s + vec s' := fun s s' =>
    (hprod s s').imp fun _ h => h.1
  have hdM : ∀ s, vec s ∈ M → d (cls s) = deg (vec s) := fun s hs =>
    le_antisymm (hd s (htaut s (hMM' hs))) (hmin s hs)
  -- the two products of the lifts with `c s'`
  choose r hrv a ha hra hra' using fun j => hprod (lift j) s'
  -- the leading terms of the products with the powers of `c sω`
  have hμ : ∀ s, ∃ s', vec s' = vec sω + vec s ∧ ∃ a : R, a ≠ 0 ∧
      LinearMap.mulLeft R (c sω) (c s) - a • c s' ∈
        span R (c '' {t | t ∈ ess ∧ vec t < vec sω + vec s}) := fun s => hprod₁ sω s
  choose P hPv β hβ hP using
    pow_apply_sub_smul_mem_span_image c vec ess hess (LinearMap.mulLeft R (c sω)) (vec sω) hμ
  -- a number of steps which brings the lifts of all classes of `x` into `M`
  have hN : ∀ j, ∃ N₀, j ∈ (b.repr x).support → ∀ N, N₀ ≤ N →
      N • vec sω + vec (lift j) ∈ M := fun j => by
    by_cases h : j ∈ (b.repr x).support
    · obtain ⟨N₀, hN₀⟩ := hω _ (hlift j h).1
      exact ⟨N₀, fun _ => hN₀⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose N₀ hN₀ using hN
  set N := (b.repr x).support.sup N₀ with hNdef
  set μ := LinearMap.mulLeft R (c sω) ^ N with hμdef
  -- the members `q j` that lead `c sω ^ N * (c (lift j) * c s')`
  have hqv : ∀ j, vec (P N (r j)) = N • vec sω + vec (lift j) + vec s' := fun j => by
    rw [hPv, hrv, add_assoc]
  have hqM : ∀ j ∈ (b.repr x).support, vec (P N (r j)) ∈ M := fun j hj => by
    rw [hqv]
    exact hM _ (hN₀ j hj N (Finset.le_sup hj)) _ hs'
  have hqc : ∀ j ∈ (b.repr x).support, c (P N (r j)) = b (cls (P N (r j))) := fun j hj =>
    hc _ (htaut _ (hMM' (hqM j hj)))
  have hqdeg : ∀ j, deg (vec (P N (r j))) =
      N • deg (vec sω) + (deg (vec (lift j)) + deg (vec s')) := fun j => by
    rw [hPv, deg_nsmul_add vec hsum deg hdeg, hrv, hdeg]
  have hqne : ∀ j ∈ (b.repr x).support, j ≠ i → cls (P N (r j)) ≠ cls (P N (r i)) := by
    intro j hj hne e
    have h1 := hκM _ _ (hqM j hj) (hqM i hi) e
    rw [hqv, hqv, hκ, hκ, hκ, hκ] at h1
    have h2 := hκM' _ _ (hlift j hj).1 (hlift i hi).1 (add_left_cancel (add_right_cancel h1))
    rw [(hlift j hj).2, (hlift i hi).2] at h2
    exact hne h2
  -- the image of each commutator under `μ`, up to members of the basis of smaller degree
  set k := cls (P N (r i)) with hk
  have hlow : ∀ j ∈ (b.repr x).support,
      span R (c '' {t | t ∈ ess ∧ vec t < N • vec sω + (vec (lift j) + vec s')}) ≤
        span R (b '' {l | d l < d k}) := by
    intro j hj
    refine span_image_lt_le_span_image_lt b c vec ess cls hc deg d hd fun t _ ht => ?_
    rw [← hrv, ← hPv] at ht
    refine (hlt t _ ht).trans_le ?_
    rw [hk, hdM _ (hqM i hi), hqdeg, hqdeg]
    exact add_le_add le_rfl (add_le_add (htop j hj) le_rfl)
  have hcomm : ∀ j ∈ (b.repr x).support,
      μ (c (lift j) * c s' - c s' * c (lift j)) -
        ((1 - χ (vec (lift j)) (vec s')) * a j * β N (r j)) • b (cls (P N (r j))) ∈
        span R (b '' {l | d l < d k}) := by
    intro j hj
    have h1 := pow_apply_mem_span_image_lt c vec ess hess (LinearMap.mulLeft R (c sω)) (vec sω)
      hμ N (hra j)
    have h2 := pow_apply_mem_span_image_lt c vec ess hess (LinearMap.mulLeft R (c sω)) (vec sω)
      hμ N (hra' j)
    have h3 := hP N (r j)
    rw [hrv] at h3
    have e : μ (c (lift j) * c s' - c s' * c (lift j)) -
        ((1 - χ (vec (lift j)) (vec s')) * a j * β N (r j)) • b (cls (P N (r j))) =
        μ (c (lift j) * c s' - a j • c (r j)) -
          μ (c s' * c (lift j) - (χ (vec (lift j)) (vec s') * a j) • c (r j)) +
          ((1 - χ (vec (lift j)) (vec s')) * a j) •
            (μ (c (r j)) - β N (r j) • c (P N (r j))) := by
      rw [← hqc j hj]
      simp only [map_sub, map_smul]
      rw [smul_sub, smul_smul, sub_mul, one_mul, sub_smul]
      abel
    rw [e]
    exact hlow j hj (add_mem (sub_mem h1 h2) (smul_mem _ _ h3))
  -- `x` as a combination of the lifts of its classes, and its commutator with `c s'`
  have hxsum : x = ∑ j ∈ (b.repr x).support, b.repr x j • c (lift j) := by
    conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hc _ (htaut _ (hlift j hj).1), (hlift j hj).2]
  have hzero : ∑ j ∈ (b.repr x).support,
      b.repr x j • μ (c (lift j) * c s' - c s' * c (lift j)) = 0 := by
    have h1 : x * c s' - c s' * x = ∑ j ∈ (b.repr x).support,
        b.repr x j • (c (lift j) * c s' - c s' * c (lift j)) := by
      conv_lhs => rw [hxsum]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_sub]
    have h2 : μ (x * c s' - c s' * x) = 0 := by rw [hx s' hs', sub_self, map_zero]
    rw [h1, map_sum] at h2
    simpa only [map_smul] using h2
  -- the coefficient of `b k`
  have hmem : (0 : A) - (b.repr x i * ((1 - χ (vec (lift i)) (vec s')) * a i * β N (r i))) • b k ∈
      span R (b '' {l | l ≠ k}) := by
    have hsub : span R (b '' {l | d l < d k}) ≤ span R (b '' {l | l ≠ k}) :=
      span_mono (Set.image_mono fun l (hl : d l < d k) => fun e => lt_irrefl _ (e ▸ hl))
    have e : (0 : A) -
        (b.repr x i * ((1 - χ (vec (lift i)) (vec s')) * a i * β N (r i))) • b k =
        b.repr x i • (μ (c (lift i) * c s' - c s' * c (lift i)) -
          ((1 - χ (vec (lift i)) (vec s')) * a i * β N (r i)) • b k) +
        ∑ j ∈ (b.repr x).support.erase i,
          b.repr x j • μ (c (lift j) * c s' - c s' * c (lift j)) := by
      rw [← hzero, ← Finset.add_sum_erase _ _ hi, mul_smul, smul_sub]
      abel
    rw [e]
    refine add_mem (smul_mem _ _ (hsub (hcomm i hi))) (sum_mem fun j hj => smul_mem _ _ ?_)
    obtain ⟨hne, hj⟩ := Finset.mem_erase.1 hj
    have e : μ (c (lift j) * c s' - c s' * c (lift j)) =
        (μ (c (lift j) * c s' - c s' * c (lift j)) -
          ((1 - χ (vec (lift j)) (vec s')) * a j * β N (r j)) • b (cls (P N (r j)))) +
          ((1 - χ (vec (lift j)) (vec s')) * a j * β N (r j)) • b (cls (P N (r j))) := by abel
    rw [e]
    exact add_mem (hsub (hcomm j hj)) (smul_mem _ _ (subset_span ⟨_, hqne j hj hne, rfl⟩))
  have h0 := repr_eq_of_sub_smul_mem_span b (fun h : k ∈ {l | l ≠ k} => h rfl) hmem
  rw [map_zero, Finsupp.zero_apply] at h0
  have h1 : 1 - χ (vec (lift i)) (vec s') = 0 := by
    rcases mul_eq_zero.1 h0.symm with h | h
    · exact absurd h (Finsupp.mem_support_iff.1 hi)
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact h
        · exact absurd h (ha i)
      · exact absurd h (hβ N (r i))
  exact (sub_eq_zero.1 h1).symm

end Commutator

end Skein.GradedDomain
