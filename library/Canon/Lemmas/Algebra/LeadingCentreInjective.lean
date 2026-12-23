import Canon.Lemmas.Algebra.LeadingCentre

/-!
# Injectivity by leading terms of lifts

In the setting of `Canon.Lemmas.Algebra.LeadingLift`, an algebra with a basis reached from a
family of lifts with vectors, degrees and keys, a linear map into the algebra is injective if it
carries the members of a basis over the same index set to elements whose leading lifts have `m`
times the key and the degree.  This is how the Chebyshev-Frobenius homomorphism of a closed
surface is shown to be injective: the class of a multicurve in the cone of a pants
decomposition goes to the class of its `m`-fold cable, up to classes of smaller degree.

* `Skein.GradedDomain.injective_of_leading_lift`: the criterion.
-/

open Submodule

namespace Skein.GradedDomain

section Injective

variable {R A ι L V D Λ : Type*} [CommRing R] [NoZeroDivisors R] [Ring A] [Algebra R A]
  [AddCommMonoid V] [PartialOrder V] [IsOrderedCancelAddMonoid V]
  [AddCommMonoid D] [LinearOrder D] [IsOrderedCancelAddMonoid D]
  [AddCommMonoid Λ] [LinearOrder Λ] [IsOrderedCancelAddMonoid Λ]

/-- **Injectivity by leading terms of lifts.** In the setting of
`Skein.GradedDomain.noZeroDivisors_of_leading_lift`, let `A'` be a module with a basis `b'` over
the same index set as the basis `b` of the algebra `A`, and let `Ch` be a linear map from `A'` to
`A` which, for every member `t` of the family with vector in `M'`, carries the member `b' (cls t)`
to a member `c t'` with vector in `M'` whose key and degree are `m` times those of `t`, `m`
positive, up to members with vectors in `M'` of smaller degree. If every finite set of indices is
carried into the classes of members with vectors in `M'` by a linear automorphism of `A'` that
carries the members of `b'` to multiples of members of `b'` and that `Ch` intertwines with a
linear automorphism of `A`, then `Ch` is injective: after moving the support of a nonzero
element, the leading class of a class of top degree in it has a nonzero coefficient in the
image. -/
theorem injective_of_leading_lift {A' : Type*} [AddCommGroup A'] [Module R A']
    (b : Module.Basis ι R A) (c : L → A)
    (vec : L → V) (ess : Set L) (cls : L → ι) (hc : ∀ t ∈ ess, c t = b (cls t))
    (hess : ∀ s, ∃ t ∈ ess, vec t ≤ vec s ∧ ∃ r : R, c s = r • c t)
    (hprod : ∀ s s', ∃ s'', vec s'' = vec s + vec s' ∧ ∃ a : R, a ≠ 0 ∧
      c s * c s' - a • c s'' ∈ span R (c '' {t | t ∈ ess ∧ vec t < vec s + vec s'}))
    (deg : V → D) (hdeg : ∀ s s', deg (vec s + vec s') = deg (vec s) + deg (vec s'))
    (hlt : ∀ t s, vec t < vec s → deg (vec t) < deg (vec s))
    (d : ι → D) (hd : ∀ t ∈ ess, d (cls t) ≤ deg (vec t))
    (M M' : Set V) (hMM' : M ⊆ M')
    (htaut : ∀ s, vec s ∈ M' → s ∈ ess) (hmin : ∀ s, vec s ∈ M → deg (vec s) ≤ d (cls s))
    (κ : V → Λ) (hκ : ∀ k k', κ (k + k') = κ k + κ k')
    (hκM : ∀ s s', vec s ∈ M → vec s' ∈ M → cls s = cls s' → κ (vec s) = κ (vec s'))
    (hκM' : ∀ s s', vec s ∈ M' → vec s' ∈ M' → κ (vec s) = κ (vec s') → cls s = cls s')
    (sω : L)
    (hω : ∀ g ∈ M', ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → N • vec sω + g ∈ M)
    (b' : Module.Basis ι R A') (Ch : A' →ₗ[R] A) {m : ℕ} (hm : 0 < m)
    (hE : ∀ t, vec t ∈ M' → ∃ t', vec t' ∈ M' ∧ κ (vec t') = m • κ (vec t) ∧
      deg (vec t') = m • deg (vec t) ∧
      Ch (b' (cls t)) - c t' ∈ span R (c '' {u | vec u ∈ M' ∧ deg (vec u) < deg (vec t')}))
    (hT : ∀ s : Finset ι, ∃ (e : A ≃ₗ[R] A) (e' : A' ≃ₗ[R] A') (σ : ι → ι),
      (∀ i, ∃ r : R, e' (b' i) = r • b' (σ i)) ∧ (∀ i ∈ s, ∃ t, vec t ∈ M' ∧ cls t = σ i) ∧
        ∀ y, e (Ch y) = Ch (e' y)) :
    Function.Injective Ch := by
  classical
  -- the degree and the key of a lift in `M'` depend only on its class
  have ha : ∀ u u', vec u ∈ M' → vec u' ∈ M' → cls u = cls u' →
      deg (vec u) = deg (vec u') ∧ κ (vec u) = κ (vec u') := fun u u' hu hu' h =>
    deg_eq_and_key_eq_of_cls_eq b c vec ess cls hc hess hprod deg hdeg hlt d hd M M' hMM' htaut
      hmin κ hκ hκM sω hω hu hu' h
  have hcM' : ∀ u, vec u ∈ M' → c u = b (cls u) := fun u hu => hc u (htaut u hu)
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  -- move the support of `x` into the classes with a lift in `M'`
  obtain ⟨e, e', σ, he', hσ, hcomm⟩ := hT (b'.repr x).support
  have hy0 : e' x ≠ 0 := (LinearEquiv.map_ne_zero_iff e').2 hx0
  have hChy : Ch (e' x) = 0 := by rw [← hcomm, hx, map_zero]
  have hsupp : ∀ j ∈ (b'.repr (e' x)).support, ∃ t, vec t ∈ M' ∧ cls t = j := by
    intro j hj
    have hsub : (↑(b'.repr (e' x)).support : Set ι) ⊆ σ '' ↑(b'.repr x).support := by
      refine b'.mem_span_image.1 ?_
      have hle : span R (b' '' (↑(b'.repr x).support : Set ι)) ≤
          (span R (b' '' (σ '' (↑(b'.repr x).support : Set ι)))).comap e'.toLinearMap := by
        rw [span_le]
        rintro _ ⟨i, hi, rfl⟩
        obtain ⟨r, hr⟩ := he' i
        have h1 : e' (b' i) ∈ span R (b' '' (σ '' (↑(b'.repr x).support : Set ι))) := by
          rw [hr]
          exact smul_mem _ _ (subset_span ⟨σ i, ⟨i, hi, rfl⟩, rfl⟩)
        exact h1
      exact hle (b'.mem_span_repr_support x)
    obtain ⟨i, hi, rfl⟩ := hsub hj
    exact hσ i hi
  generalize e' x = y at hy0 hChy hsupp
  -- lifts of the classes of the support, and the leading lifts of their images
  have hTl : ∀ j, ∃ t, j ∈ (b'.repr y).support → vec t ∈ M' ∧ cls t = j := fun j => by
    by_cases h : j ∈ (b'.repr y).support
    · obtain ⟨t, ht⟩ := hsupp j h
      exact ⟨t, fun _ => ht⟩
    · exact ⟨sω, fun h' => absurd h' h⟩
  choose lift hlift using hTl
  have hTl' : ∀ j, ∃ t', j ∈ (b'.repr y).support → vec t' ∈ M' ∧
      κ (vec t') = m • κ (vec (lift j)) ∧ deg (vec t') = m • deg (vec (lift j)) ∧
      Ch (b' j) - c t' ∈ span R (c '' {u | vec u ∈ M' ∧ deg (vec u) < deg (vec t')}) :=
    fun j => by
      by_cases h : j ∈ (b'.repr y).support
      · obtain ⟨t', h1, h2, h3, h4⟩ := hE (lift j) (hlift j h).1
        rw [(hlift j h).2] at h4
        exact ⟨t', fun _ => ⟨h1, h2, h3, h4⟩⟩
      · exact ⟨sω, fun h' => absurd h' h⟩
  choose lift' hlift' using hTl'
  -- a class of the support of top degree
  have hne : (b'.repr y).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h => hy0 (b'.repr.map_eq_zero_iff.1 h)
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ (fun j => deg (vec (lift j))) hne
  -- the lower terms miss the class of the leading lift of `i`
  have hlow : ∀ j ∈ (b'.repr y).support,
      span R (c '' {u | vec u ∈ M' ∧ deg (vec u) < deg (vec (lift' j))}) ≤
        span R (b '' {l | l ≠ cls (lift' i)}) := by
    intro j hj
    rw [span_le]
    rintro _ ⟨u, ⟨huM, hu⟩, rfl⟩
    rw [hcM' u huM]
    refine subset_span ⟨cls u, ?_, rfl⟩
    intro hcu
    have h1 := (ha u (lift' i) huM (hlift' i hi).1 hcu).1
    have h2 : deg (vec (lift' j)) ≤ deg (vec (lift' i)) := by
      rw [(hlift' j hj).2.2.1, (hlift' i hi).2.2.1]
      exact nsmul_le_nsmul_right (hmax j hj) m
    exact absurd (h1 ▸ hu) (not_lt.2 h2)
  -- the leading lifts of the other classes have other classes
  have hcls : ∀ j ∈ (b'.repr y).support, j ≠ i → cls (lift' j) ≠ cls (lift' i) := by
    intro j hj hji hcj
    have h1 := (ha (lift' j) (lift' i) (hlift' j hj).1 (hlift' i hi).1 hcj).2
    rw [(hlift' j hj).2.1, (hlift' i hi).2.1] at h1
    have h2 : κ (vec (lift j)) = κ (vec (lift i)) := by
      rcases lt_trichotomy (κ (vec (lift j))) (κ (vec (lift i))) with h | h | h
      · exact absurd h1 (nsmul_lt_nsmul_right hm.ne' h).ne
      · exact h
      · exact absurd h1 (nsmul_lt_nsmul_right hm.ne' h).ne'
    have h3 := hκM' _ _ (hlift j hj).1 (hlift i hi).1 h2
    rw [(hlift j hj).2, (hlift i hi).2] at h3
    exact hji h3
  -- the coefficient of the class of the leading lift of `i` in `Ch y`
  have hmem : Ch y - b'.repr y i • b (cls (lift' i)) ∈
      span R (b '' {l | l ≠ cls (lift' i)}) := by
    have hsum : Ch y = ∑ j ∈ (b'.repr y).support, b'.repr y j • Ch (b' j) := by
      conv_lhs => rw [← b'.linearCombination_repr y]
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      simp only [map_smul]
    have hterm : ∀ j ∈ (b'.repr y).support,
        Ch (b' j) - (if j = i then b (cls (lift' i)) else 0) ∈
          span R (b '' {l | l ≠ cls (lift' i)}) := by
      intro j hj
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl, ← hcM' _ (hlift' j hj).1]
        exact hlow j hj (hlift' j hj).2.2.2
      · rw [if_neg hji, sub_zero]
        have h1 : Ch (b' j) = (Ch (b' j) - c (lift' j)) + c (lift' j) := by abel
        rw [h1]
        refine add_mem (hlow j hj (hlift' j hj).2.2.2) ?_
        rw [hcM' _ (hlift' j hj).1]
        exact subset_span ⟨_, hcls j hj hji, rfl⟩
    have h2 : Ch y - b'.repr y i • b (cls (lift' i)) = ∑ j ∈ (b'.repr y).support,
        b'.repr y j • (Ch (b' j) - (if j = i then b (cls (lift' i)) else 0)) := by
      rw [hsum]
      simp only [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero]
      rw [Finset.sum_ite_eq' _ i, if_pos hi]
    rw [h2]
    exact sum_mem fun j hj => smul_mem _ _ (hterm j hj)
  have hrepr : b.repr (Ch y) (cls (lift' i)) = b'.repr y i :=
    repr_eq_of_sub_smul_mem_span b (s := {l | l ≠ cls (lift' i)}) (fun h => h rfl) hmem
  rw [hChy, map_zero, Finsupp.zero_apply] at hrepr
  exact (Finsupp.mem_support_iff.1 hi) hrepr.symm

end Injective

end Skein.GradedDomain
