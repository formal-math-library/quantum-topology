import Canon.Lemmas.Algebra.LeadingDomain

/-!
# Rings without zero divisors by leading terms of lifts

The criterion of `Canon.Lemmas.Algebra.LeadingDomain` for an algebra whose basis is reached from
a larger family: the members of the family carry a vector in a partially ordered cancellative
commutative monoid, the product of two members is a nonzero multiple of a member whose vector is
the sum, up to members with smaller vectors, and some members, the essential ones, are members of
the basis, the others being multiples of essential members with a vector at most theirs.  This is
how the skein algebra of a closed surface is reached from the curves in normal position with
respect to an ideal triangulation of the surface without finitely many points, the vector being
the numbers of points on the edges.

* `Skein.GradedDomain.pow_apply_sub_smul_mem_span_image`: the leading term of the iterates of a
  linear map that adds a fixed vector to the leading term.
* `Skein.GradedDomain.noZeroDivisors_of_leading_lift`: the algebra has no zero divisors if a
  degree on the vectors is additive and strictly monotone, the degree of the members of the
  basis is the least degree of their lifts, the lifts with vectors in a set `M` closed under
  addition are essential, realise the degree of their member and are classified by an additive
  key, a member `sω` brings the vectors of a larger set `M'` into `M` after enough additions,
  and every finite set of members of the basis is carried into the members with a lift in `M'`
  by an automorphism that permutes the basis up to scalars.
-/

open Submodule

namespace Skein.GradedDomain

section Lift

variable {R A ι L V D Λ : Type*} [CommRing R] [NoZeroDivisors R] [Ring A] [Algebra R A]
  [AddCommMonoid V] [PartialOrder V] [IsOrderedCancelAddMonoid V]

/-- **Iterating the leading term of a lift.** Let `c` be a family with vectors `vec` in a
partially ordered cancellative commutative monoid, every member being a multiple of an essential
member with a vector at most its own. Let `μ` be a linear map that carries every `c s` to a
nonzero multiple of a member with the vector `ω + vec s`, up to essential members with smaller
vectors. Then `μ ^ N` carries `c s` to a nonzero multiple of a member with the vector
`N • ω + vec s`, up to essential members with smaller vectors. -/
theorem pow_apply_sub_smul_mem_span_image [Nontrivial R] (c : L → A) (vec : L → V)
    (ess : Set L) (hess : ∀ s, ∃ t ∈ ess, vec t ≤ vec s ∧ ∃ r : R, c s = r • c t)
    (μ : A →ₗ[R] A) (ω : V)
    (hμ : ∀ s, ∃ s', vec s' = ω + vec s ∧ ∃ a : R, a ≠ 0 ∧
      μ (c s) - a • c s' ∈ span R (c '' {t | t ∈ ess ∧ vec t < ω + vec s}))
    (N : ℕ) (s : L) :
    ∃ s', vec s' = N • ω + vec s ∧ ∃ a : R, a ≠ 0 ∧
      (μ ^ N) (c s) - a • c s' ∈ span R (c '' {t | t ∈ ess ∧ vec t < N • ω + vec s}) := by
  induction N with
  | zero =>
    refine ⟨s, by rw [zero_nsmul, zero_add], 1, one_ne_zero, ?_⟩
    rw [pow_zero, Module.End.one_apply, one_smul, sub_self]
    exact zero_mem _
  | succ N ih =>
    obtain ⟨s₁, hv₁, a₁, ha₁, h₁⟩ := ih
    obtain ⟨s₂, hv₂, a₂, ha₂, h₂⟩ := hμ s₁
    have hv : ω + vec s₁ = (N + 1) • ω + vec s := by rw [hv₁, succ_nsmul', add_assoc]
    refine ⟨s₂, hv₂.trans hv, a₁ * a₂, mul_ne_zero ha₁ ha₂, ?_⟩
    have e : (μ ^ (N + 1)) (c s) - (a₁ * a₂) • c s₂ =
        μ ((μ ^ N) (c s) - a₁ • c s₁) + a₁ • (μ (c s₁) - a₂ • c s₂) := by
      rw [pow_succ', Module.End.mul_apply, map_sub, map_smul, smul_sub, smul_smul]
      abel
    rw [e]
    have hle : span R (c '' {t | t ∈ ess ∧ vec t < N • ω + vec s}) ≤
        (span R (c '' {t | t ∈ ess ∧ vec t < (N + 1) • ω + vec s})).comap μ := by
      rw [span_le]
      rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
      obtain ⟨s', hv', a, -, h⟩ := hμ t
      obtain ⟨t', ht', hvt', r, hr⟩ := hess s'
      have hlt : ω + vec t < (N + 1) • ω + vec s := by
        rw [succ_nsmul', add_assoc]
        exact add_lt_add_of_le_of_lt le_rfl ht
      have h1 : μ (c t) = (μ (c t) - a • c s') + a • c s' := by abel
      change μ (c t) ∈ span R (c '' {t | t ∈ ess ∧ vec t < (N + 1) • ω + vec s})
      rw [h1]
      have hsub : {t'' | t'' ∈ ess ∧ vec t'' < ω + vec t} ⊆
          {t'' | t'' ∈ ess ∧ vec t'' < (N + 1) • ω + vec s} :=
        fun t'' ht'' => ⟨ht''.1, ht''.2.trans hlt⟩
      refine add_mem (span_mono (Set.image_mono hsub) h) (smul_mem _ _ ?_)
      rw [hr]
      exact smul_mem _ _ (subset_span ⟨t', ⟨ht', lt_of_le_of_lt hvt' (hv' ▸ hlt)⟩, rfl⟩)
    refine add_mem (hle h₁) (smul_mem _ _ ?_)
    rw [← hv]
    exact h₂

variable [AddCommMonoid D] [LinearOrder D] [IsOrderedCancelAddMonoid D]
  [AddCommMonoid Λ] [LinearOrder Λ] [IsOrderedCancelAddMonoid Λ]

/-- **The algebra of the unicity theorem, through lifts.** Let `A` be an algebra over a domain
`R` with a basis `b`, and let `c` be a family of elements of `A` with vectors `vec` in a
partially ordered cancellative commutative monoid, such that

* the essential members of the family are members of the basis, `c t = b (cls t)`, and every
  member is a multiple of an essential member with a vector at most its own;
* the product `c s * c s'` is a nonzero multiple of a member with the vector `vec s + vec s'`,
  up to essential members with smaller vectors;
* a degree `deg` is additive and strictly monotone on the vectors of the family, and `d i` is
  the least degree of the essential members of class `i`;
* the members with vectors in a set `M` closed under addition are essential and realise the
  degree of their class, and an additive key `κ` takes equal values on the members with vectors
  in `M` of one class;
* the members with vectors in a larger set `M'` are essential, two of them with equal keys
  have the same class, and adding the vector of a member `sω` with vector in `M'` often enough
  brings every vector of `M'` into `M`;
* every finite set of members of the basis is carried into the classes of members with vectors
  in `M'` by an algebra automorphism that carries the members of the basis to multiples of
  members of the basis.

Then `A` has no zero divisors. -/
theorem noZeroDivisors_of_leading_lift (b : Module.Basis ι R A) (c : L → A) (vec : L → V)
    (ess : Set L) (cls : L → ι) (hc : ∀ t ∈ ess, c t = b (cls t))
    (hess : ∀ s, ∃ t ∈ ess, vec t ≤ vec s ∧ ∃ r : R, c s = r • c t)
    (hprod : ∀ s s', ∃ s'', vec s'' = vec s + vec s' ∧ ∃ a : R, a ≠ 0 ∧
      c s * c s' - a • c s'' ∈ span R (c '' {t | t ∈ ess ∧ vec t < vec s + vec s'}))
    (deg : V → D) (hdeg : ∀ s s', deg (vec s + vec s') = deg (vec s) + deg (vec s'))
    (hlt : ∀ t s, vec t < vec s → deg (vec t) < deg (vec s))
    (d : ι → D) (hd : ∀ t ∈ ess, d (cls t) ≤ deg (vec t))
    (hlift : ∀ i, ∃ t ∈ ess, cls t = i ∧ deg (vec t) = d i)
    (M M' : Set V) (hMM' : M ⊆ M') (hM : ∀ k ∈ M, ∀ k' ∈ M, k + k' ∈ M)
    (htaut : ∀ s, vec s ∈ M' → s ∈ ess) (hmin : ∀ s, vec s ∈ M → deg (vec s) ≤ d (cls s))
    (κ : V → Λ) (hκ : ∀ k k', κ (k + k') = κ k + κ k')
    (hκM : ∀ s s', vec s ∈ M → vec s' ∈ M → cls s = cls s' → κ (vec s) = κ (vec s'))
    (hκM' : ∀ s s', vec s ∈ M' → vec s' ∈ M' → κ (vec s) = κ (vec s') → cls s = cls s')
    (sω : L) (hsω : vec sω ∈ M')
    (hω : ∀ g ∈ M', ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → N • vec sω + g ∈ M)
    (hT : ∀ s : Finset ι, ∃ (e : A ≃ₐ[R] A) (σ : ι → ι),
      (∀ i, ∃ r : R, e (b i) = r • b (σ i)) ∧ ∀ i ∈ s, ∃ t, vec t ∈ M' ∧ cls t = σ i) :
    NoZeroDivisors A := by
  classical
  have : Nontrivial R := by
    obtain ⟨-, -, a, ha, -⟩ := hprod sω sω
    exact ⟨⟨a, 0, ha⟩⟩
  -- the degree on sums and on smaller vectors
  have hlt' : ∀ t s s', vec t < vec s + vec s' → deg (vec t) < deg (vec s) + deg (vec s') := by
    intro t s s' h
    obtain ⟨s'', hv, -⟩ := hprod s s'
    rw [← hdeg, ← hv]
    exact hlt t s'' (hv ▸ h)
  have hle' : ∀ t s s', vec t ≤ vec s + vec s' → deg (vec t) ≤ deg (vec s) + deg (vec s') := by
    intro t s s' h
    rcases h.lt_or_eq with h | h
    · exact (hlt' t s s' h).le
    · rw [h, hdeg]
  have hdM : ∀ s, vec s ∈ M → d (cls s) = deg (vec s) := fun s hs =>
    le_antisymm (hd s (htaut s (hMM' hs))) (hmin s hs)
  -- the products are bounded by the degree
  have hF : ∀ i j, b i * b j ∈ span R (b '' {k | d k ≤ d i + d j}) := by
    intro i j
    obtain ⟨ti, hti, rfl, hdi⟩ := hlift i
    obtain ⟨tj, htj, rfl, hdj⟩ := hlift j
    obtain ⟨s'', hv, a, -, hmem⟩ := hprod ti tj
    obtain ⟨t'', ht'', hvt, r, hr⟩ := hess s''
    rw [← hc ti hti, ← hc tj htj, ← hdi, ← hdj]
    have h1 : c ti * c tj = (c ti * c tj - a • c s'') + a • c s'' := by abel
    rw [h1]
    refine add_mem (span_mono ?_ hmem) (smul_mem _ _ ?_)
    · rintro _ ⟨t, ⟨hte, hlt_t⟩, rfl⟩
      exact ⟨cls t, (hd t hte).trans (hlt' t ti tj hlt_t).le, (hc t hte).symm⟩
    · rw [hr]
      refine smul_mem _ _ (subset_span ⟨cls t'', ?_, (hc t'' ht'').symm⟩)
      exact (hd t'' ht'').trans (hle' t'' ti tj (hv ▸ hvt))
  -- the distinguished classes and their keys
  let T : Set ι := {i | ∃ s, vec s ∈ M ∧ cls s = i}
  let T' : Set ι := {i | ∃ s, vec s ∈ M' ∧ cls s = i}
  let key : ι → Λ := fun i => if h : i ∈ T then κ (vec h.choose) else 0
  have hkeyeq : ∀ s, vec s ∈ M → key (cls s) = κ (vec s) := by
    intro s hs
    have hmem : cls s ∈ T := ⟨s, hs, rfl⟩
    simp only [key, dif_pos hmem]
    exact hκM _ _ hmem.choose_spec.1 hs hmem.choose_spec.2
  have hkey : Set.InjOn key T := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ h
    rw [hkeyeq s hs, hkeyeq s' hs'] at h
    exact hκM' s s' (hMM' hs) (hMM' hs') h
  have hmul : ∀ i ∈ T, ∀ j ∈ T, ∃ k, key k = key i + key j ∧ d k = d i + d j ∧
      ∃ u : R, u ≠ 0 ∧ b i * b j - u • b k ∈
        span R (b '' ({l | d l = d k ∧ key l < key k} ∪ {l | d l < d k})) := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
    obtain ⟨s'', hv, a, ha, hmem⟩ := hprod s s'
    have hs'' : vec s'' ∈ M := hv ▸ hM _ hs _ hs'
    refine ⟨cls s'', ?_, ?_, a, ha, ?_⟩
    · rw [hkeyeq s'' hs'', hkeyeq s hs, hkeyeq s' hs', hv, hκ]
    · rw [hdM s'' hs'', hdM s hs, hdM s' hs', hv, hdeg]
    · rw [← hc s (htaut s (hMM' hs)), ← hc s' (htaut s' (hMM' hs')),
        ← hc s'' (htaut s'' (hMM' hs''))]
      refine span_mono ?_ hmem
      rintro _ ⟨t, ⟨hte, hlt_t⟩, rfl⟩
      refine ⟨cls t, Or.inr ?_, (hc t hte).symm⟩
      change d (cls t) < d (cls s'')
      rw [hdM s'' hs'']
      exact lt_of_le_of_lt (hd t hte) (hlt t s'' (hv ▸ hlt_t))
  -- the leading terms of the products with the powers of `c sω`
  have hpl := pow_apply_sub_smul_mem_span_image c vec ess hess (LinearMap.mulLeft R (c sω))
    (vec sω) fun s => hprod sω s
  have hpr := pow_apply_sub_smul_mem_span_image c vec ess hess (LinearMap.mulRight R (c sω))
    (vec sω) fun s => by
      obtain ⟨s', hv, a, ha, h⟩ := hprod s sω
      rw [add_comm] at hv h
      exact ⟨s', hv, a, ha, h⟩
  choose Pl hPlv al hal hPl using hpl
  choose Pr hPrv ar har hPr using hpr
  -- a lift in `M'` of every class that has one, and the number of steps that brings it to `M`
  have hTl : ∀ i, ∃ s, i ∈ T' → vec s ∈ M' ∧ cls s = i := fun i => by
    by_cases h : i ∈ T'
    · obtain ⟨s, hs, e⟩ := h
      exact ⟨s, fun _ => ⟨hs, e⟩⟩
    · exact ⟨sω, fun h' => absurd h' h⟩
  choose lift hlift' using hTl
  have hN : ∀ i, ∃ N₀, i ∈ T' → ∀ N, N₀ ≤ N → N • vec sω + vec (lift i) ∈ M := fun i => by
    by_cases h : i ∈ T'
    · obtain ⟨N₀, hN₀⟩ := hω _ (hlift' i h).1
      exact ⟨N₀, fun _ => hN₀⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose N₀ hN₀ using hN
  refine noZeroDivisors_of_leading_pow_of_exists_algEquiv b d hF T key hkey hmul T' (cls sω)
    (fun N i => cls (Pl N (lift i))) (fun N i => cls (Pr N (lift i))) N₀ ?_ ?_ ?_ ?_ hT
  · intro i hi N hN
    obtain ⟨hiM', he⟩ := hlift' i hi
    have hvM : vec (Pl N (lift i)) ∈ M := by
      rw [hPlv]
      exact hN₀ i hi N hN
    refine ⟨⟨_, hvM, rfl⟩, al N (lift i), hal N (lift i), ?_⟩
    have h := hPl N (lift i)
    rw [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, hc sω (htaut sω hsω),
      hc (lift i) (htaut _ hiM'), he, hc _ (htaut _ (hMM' hvM))] at h
    refine span_mono ?_ h
    rintro _ ⟨t, ⟨hte, hlt_t⟩, rfl⟩
    refine ⟨cls t, Or.inr ?_, (hc t hte).symm⟩
    change d (cls t) < d (cls (Pl N (lift i)))
    rw [hdM _ hvM]
    refine lt_of_le_of_lt (hd t hte) (hlt t _ ?_)
    rw [hPlv]
    exact hlt_t
  · intro i hi N hN
    obtain ⟨hiM', he⟩ := hlift' i hi
    have hvM : vec (Pr N (lift i)) ∈ M := by
      rw [hPrv]
      exact hN₀ i hi N hN
    refine ⟨⟨_, hvM, rfl⟩, ar N (lift i), har N (lift i), ?_⟩
    have h := hPr N (lift i)
    rw [LinearMap.pow_mulRight, LinearMap.mulRight_apply, hc sω (htaut sω hsω),
      hc (lift i) (htaut _ hiM'), he, hc _ (htaut _ (hMM' hvM))] at h
    refine span_mono ?_ h
    rintro _ ⟨t, ⟨hte, hlt_t⟩, rfl⟩
    refine ⟨cls t, Or.inr ?_, (hc t hte).symm⟩
    change d (cls t) < d (cls (Pr N (lift i)))
    rw [hdM _ hvM]
    refine lt_of_le_of_lt (hd t hte) (hlt t _ ?_)
    rw [hPrv]
    exact hlt_t
  · intro N i hi j hj hNi hNj e
    have hvi : vec (Pl N (lift i)) ∈ M := by
      rw [hPlv]
      exact hN₀ i hi N hNi
    have hvj : vec (Pl N (lift j)) ∈ M := by
      rw [hPlv]
      exact hN₀ j hj N hNj
    have h1 := hκM _ _ hvi hvj e
    rw [hPlv, hPlv, hκ, hκ] at h1
    have h3 := hκM' _ _ (hlift' i hi).1 (hlift' j hj).1 (add_left_cancel h1)
    rw [(hlift' i hi).2, (hlift' j hj).2] at h3
    exact h3
  · intro N i hi j hj hNi hNj e
    have hvi : vec (Pr N (lift i)) ∈ M := by
      rw [hPrv]
      exact hN₀ i hi N hNi
    have hvj : vec (Pr N (lift j)) ∈ M := by
      rw [hPrv]
      exact hN₀ j hj N hNj
    have h1 := hκM _ _ hvi hvj e
    rw [hPrv, hPrv, hκ, hκ] at h1
    have h3 := hκM' _ _ (hlift' i hi).1 (hlift' j hj).1 (add_left_cancel h1)
    rw [(hlift' i hi).2, (hlift' j hj).2] at h3
    exact h3

end Lift

end Skein.GradedDomain
