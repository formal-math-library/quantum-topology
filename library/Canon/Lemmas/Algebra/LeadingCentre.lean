/-
Leading terms of lifts: the degree and the key of a lift are invariants of its class.
-/
import Canon.Lemmas.Algebra.LeadingLift

/-!
# The centre by leading terms of lifts: invariants of a class

In the situation of `Skein.GradedDomain.noZeroDivisors_of_leading_lift` an algebra `A` with a
basis `b` is reached from a family `c` whose members carry vectors; the members with vectors in
a set `M'` are members of the basis, and adding the vector of a member `sω` often enough brings
the vectors of `M'` into a smaller set `M`, on which the degree of a member is the degree of its
class and an additive key is determined by the class.

* `Skein.GradedDomain.deg_eq_and_key_eq_of_cls_eq`: two members with vectors in `M'` and the
  same class have the same degree and the same key.
-/

open Submodule

namespace Skein.GradedDomain

section Centre

variable {R A ι L V D Λ : Type*} [CommRing R] [NoZeroDivisors R] [Ring A] [Algebra R A]
  [AddCommMonoid V] [PartialOrder V] [IsOrderedCancelAddMonoid V]
  [AddCommMonoid D] [LinearOrder D] [IsOrderedCancelAddMonoid D]
  [AddCommMonoid Λ] [LinearOrder Λ] [IsOrderedCancelAddMonoid Λ]

/-- **The degree and the key of a lift are invariants of its class.**  Let `A` be an algebra
with a basis `b`, reached from a family `c` with vectors `vec` as in
`Skein.GradedDomain.noZeroDivisors_of_leading_lift`: the essential members are members of the
basis, products have leading terms, the degree is additive and strictly monotone, the members
with vectors in `M` realise the degree of their class and have a key determined by their class,
the members with vectors in `M' ⊇ M` are essential, and adding the vector of `sω` often enough
brings every vector of `M'` into `M`.  Then two members with vectors in `M'` and the same class
have the same degree and the same key. -/
theorem deg_eq_and_key_eq_of_cls_eq (b : Module.Basis ι R A) (c : L → A) (vec : L → V)
    (ess : Set L) (cls : L → ι) (hc : ∀ t ∈ ess, c t = b (cls t))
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
    (sω : L) (hω : ∀ g ∈ M', ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → N • vec sω + g ∈ M)
    {u u' : L} (hu : vec u ∈ M') (hu' : vec u' ∈ M') (h : cls u = cls u') :
    deg (vec u) = deg (vec u') ∧ κ (vec u) = κ (vec u') := by
  classical
  have : Nontrivial R := by
    obtain ⟨-, -, a, ha, -⟩ := hprod sω sω
    exact ⟨⟨a, 0, ha⟩⟩
  have hdM : ∀ s, vec s ∈ M → d (cls s) = deg (vec s) := fun s hs =>
    le_antisymm (hd s (htaut s (hMM' hs))) (hmin s hs)
  -- the leading terms of `c sω ^ N * c u`, for `N` large, from the two lifts
  have hpl := pow_apply_sub_smul_mem_span_image c vec ess hess (LinearMap.mulLeft R (c sω))
    (vec sω) fun s => hprod sω s
  obtain ⟨N₁, hN₁⟩ := hω _ hu
  obtain ⟨N₂, hN₂⟩ := hω _ hu'
  obtain ⟨n, hn⟩ : ∃ n, max (max N₁ N₂) 1 = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 (le_max_right _ _))
  have hn₁ : N₁ ≤ n + 1 := hn ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hn₂ : N₂ ≤ n + 1 := hn ▸ (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨p, hvp, α, hα, hp⟩ := hpl (n + 1) u
  obtain ⟨p', hvp', α', hα', hp'⟩ := hpl (n + 1) u'
  have hcu : c u' = c u := by rw [hc u (htaut u hu), hc u' (htaut u' hu'), h]
  rw [hcu, ← hvp'] at hp'
  rw [← hvp] at hp
  have hpM : vec p ∈ M := hvp ▸ hN₁ _ hn₁
  have hpM' : vec p' ∈ M := hvp' ▸ hN₂ _ hn₂
  have hlow : ∀ q, vec q ∈ M → span R (c '' {t | t ∈ ess ∧ vec t < vec q}) ≤
      span R (b '' {l | d l < d (cls q)}) := by
    intro q hq
    refine span_mono ?_
    rintro _ ⟨t, ⟨hte, hlt_t⟩, rfl⟩
    exact ⟨cls t, lt_of_le_of_lt (hd t hte) ((hlt t q hlt_t).trans_eq (hdM q hq).symm),
      (hc t hte).symm⟩
  have hX := hlow p hpM hp
  have hX' := hlow p' hpM' hp'
  rw [hc p (htaut p (hMM' hpM))] at hX
  rw [hc p' (htaut p' (hMM' hpM'))] at hX'
  -- an element with two such expansions: the two leading members coincide
  have key : ∀ (X : A) (i i' : ι) (a a' : R), a' ≠ 0 →
      X - a • b i ∈ span R (b '' {l | d l < d i}) →
      X - a' • b i' ∈ span R (b '' {l | d l < d i'}) → i' ≠ i → d i' < d i := by
    intro X i i' a a' ha' h1 h2 hne
    by_contra hnot
    have h3 : b.repr X i' = a' :=
      repr_eq_of_sub_smul_mem_span b (fun hmem : i' ∈ {l | d l < d i'} => lt_irrefl _ hmem) h2
    have h4 : b.repr X i' = 0 := by
      have h5 : X - (0 : R) • b i' ∈ span R (b '' ({l | d l < d i} ∪ {i})) := by
        rw [zero_smul, sub_zero]
        have h6 : X = (X - a • b i) + a • b i := by abel
        rw [h6]
        exact add_mem (span_mono (Set.image_mono Set.subset_union_left) h1)
          (smul_mem _ _ (subset_span ⟨i, Or.inr rfl, rfl⟩))
      exact repr_eq_of_sub_smul_mem_span b (fun hmem => hmem.elim hnot hne) h5
    exact ha' (h3.symm.trans h4)
  have hcls : cls p = cls p' := by
    by_contra hne
    exact lt_asymm (key _ _ _ α α' hα' hX hX' (Ne.symm hne)) (key _ _ _ α' α hα hX' hX hne)
  -- a member with the vector `(n + 1) • vec sω`
  have hq : ∀ m : ℕ, ∃ q, vec q = (m + 1) • vec sω := by
    intro m
    induction m with
    | zero => exact ⟨sω, by rw [zero_add, one_nsmul]⟩
    | succ m ih =>
      obtain ⟨q, hq⟩ := ih
      obtain ⟨q', hq', -⟩ := hprod sω q
      exact ⟨q', by rw [hq', hq, succ_nsmul' (vec sω) (m + 1)]⟩
  obtain ⟨q, hq⟩ := hq n
  constructor
  · have h1 : deg (vec p) = deg (vec p') := by rw [← hdM p hpM, ← hdM p' hpM', hcls]
    rw [hvp, hvp', ← hq, hdeg, hdeg] at h1
    exact add_left_cancel h1
  · have h1 := hκM p p' hpM hpM' hcls
    rw [hvp, hvp', hκ, hκ] at h1
    exact add_left_cancel h1

end Centre

end Skein.GradedDomain
