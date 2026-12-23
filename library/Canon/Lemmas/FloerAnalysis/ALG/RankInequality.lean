/-
The dimension of the homology of a filtered complex against the pages of its spectral sequence.
-/
import Canon.Lemmas.Homology.FiniteFiltration
import Canon.Lemmas.Homology.PageEulerCharacteristic
import Canon.Lemmas.Homology.PageHomology

/-!
# The rank inequality of a spectral sequence

For a differential with a filtration from the whole space to zero, the dimension of the homology
is the total dimension of the page `r` for large `r`, hence at most that of every page whose
terms are finite-dimensional.

## Main results

* `FloerAnalysis.finrank_page_succ_le`: a term of a page is no larger than that of the page before.
* `FloerAnalysis.finrank_homology_eq_sum_page`: equality for a page far out.
* `FloerAnalysis.finrank_homology_le_sum_page`: the inequality for every page.
* `FloerAnalysis.finrank_homology_le_finrank_page_two`: the inequality for a space isomorphic,
  degree by degree, to the second page.
-/

namespace FloerAnalysis

open FilteredComplex Module

open scoped DirectSum

variable {K : Type*} [Field K] {V : Type} [AddCommGroup V] [Module K V]
  {d : V →ₗ[K] V} (hd : d ∘ₗ d = 0) {F : ℤ → Submodule K V} (hF : ∀ q, F (q + 1) ≤ F q)

include hd hF in
/-- A term of a page is a subquotient of the term of the page before. -/
theorem finrank_page_succ_le (r p : ℤ) [Module.Finite K (page d d F F F r p)] :
    Module.Finite K (page d d F F F (r + 1) p) ∧
      finrank K (page d d F F F (r + 1) p) ≤ finrank K (page d d F F F r p) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + r := ⟨p - r, by ring⟩
  obtain ⟨e⟩ := nonempty_homology_pageDifferential_equiv d d d d F F F F F hd hd hd hF hF hF r q
  exact ⟨Module.Finite.equiv e,
    e.finrank_eq ▸ (Submodule.finrank_quotient_le _).trans (Submodule.finrank_le _)⟩

variable {a b : ℤ} (ha : F a = ⊤) (hb : F b = ⊥)
include hd hF ha hb

omit hd hb in
/-- Below a step that is everything, every step is everything. -/
theorem filtration_eq_top_of_le (q : ℤ) (hq : q ≤ a) : F q = ⊤ :=
  top_le_iff.1 (ha ▸ antitone_int_of_succ_le hF hq)

omit hd ha in
/-- Above a step that is zero, every step is zero. -/
theorem filtration_eq_bot_of_le (q : ℤ) (hq : b ≤ q) : F q = ⊥ :=
  le_bot_iff.1 (hb ▸ antitone_int_of_succ_le hF hq)

/-- **A page far out has the dimension of the homology.** -/
theorem finrank_homology_eq_sum_page (r : ℤ) (hr : b - a ≤ r)
    [∀ p, Module.Finite K (page d d F F F r p)] :
    finrank K (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) =
      ∑ p ∈ Finset.Ico a b, finrank K (page d d F F F r p) := by
  have hanti := antitone_int_of_succ_le hF
  have h₀ : ∀ p ≤ a, F p = F a := fun p hp => (filtration_eq_top_of_le hF ha p hp).trans ha.symm
  obtain ⟨e⟩ := nonempty_directSum_pageInfty_equiv d d F F F hd hanti hanti hanti h₀ h₀ hb hb
  have hsup : (⨆ p, F p) = ⊤ := top_le_iff.1 (ha ▸ le_iSup F a)
  rw [hsup, Submodule.map_top, top_inf_eq] at e
  rw [← e.finrank_eq]
  have hstop := nonempty_page_equiv_pageInfty_of_le d d F F F hd hanti hanti hanti h₀ h₀ hb hb r hr
  have hlim : ∀ p, finrank K (pageInfty d d F F F p) = finrank K (page d d F F F r p) := fun p =>
    (hstop p).elim fun f => f.finrank_eq.symm
  have hfin : ∀ p, Module.Finite K (pageInfty d d F F F p) := fun p =>
    (hstop p).elim fun f => Module.Finite.equiv f
  rw [Module.finrank_directSum_of_subsingleton _ (Finset.Ico a b) fun p hp => ?_]
  · exact Finset.sum_congr rfl fun p _ => hlim p
  · obtain ⟨f⟩ := hstop p
    have := subsingleton_page_of_notMem_Ico d d F F F h₀
      (filtration_eq_bot_of_le hF hb) r hp
    exact f.symm.toEquiv.subsingleton

/-- **The homology is at most as large as any page.** -/
theorem finrank_homology_le_sum_page (r : ℤ) [∀ p, Module.Finite K (page d d F F F r p)] :
    finrank K (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≤
      ∑ p ∈ Finset.Ico a b, finrank K (page d d F F F r p) := by
  have key : ∀ k, r ≤ k → ∀ p, Module.Finite K (page d d F F F k p) ∧
      finrank K (page d d F F F k p) ≤ finrank K (page d d F F F r p) := fun k hk => by
    induction k, hk using Int.leInduction with
    | base => exact fun p => ⟨inferInstance, le_rfl⟩
    | succ k _ ih => ?_
    intro p
    have := (ih p).1
    obtain ⟨h1, h2⟩ := finrank_page_succ_le hd hF k p
    exact ⟨h1, h2.trans (ih p).2⟩
  have := fun p => (key (max r (b - a)) (le_max_left _ _) p).1
  rw [finrank_homology_eq_sum_page hd hF ha hb (max r (b - a)) (le_max_right _ _)]
  exact Finset.sum_le_sum fun p _ => (key _ (le_max_left _ _) p).2

/-- **The homology is at most as large as the second page.** -/
theorem finrank_homology_le_finrank_page_two {W : ℤ → Type} [∀ q, AddCommGroup (W q)]
    [∀ q, Module K (W q)] [∀ q, Module.Finite K (W q)]
    (e : ∀ q, Nonempty (page d d F F F 2 q ≃ₗ[K] W q)) :
    finrank K (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≤
      finrank K (⨁ q, W q) := by
  have he : ∀ q, finrank K (page d d F F F 2 q) = finrank K (W q) := fun q => by
    obtain ⟨f⟩ := e q
    exact f.finrank_eq
  have hpage : ∀ q, Module.Finite K (page d d F F F 2 q) := fun q => by
    obtain ⟨f⟩ := e q
    exact Module.Finite.equiv f.symm
  refine (finrank_homology_le_sum_page hd hF ha hb 2).trans (le_of_eq ?_)
  rw [Module.finrank_directSum_of_subsingleton _ (Finset.Ico a b) fun q hq => ?_]
  · exact Finset.sum_congr rfl fun q _ => he q
  · obtain ⟨f⟩ := e q
    have := subsingleton_page_of_notMem_Ico d d F F F
      (fun p hp => (filtration_eq_top_of_le hF ha p hp).trans ha.symm)
      (filtration_eq_bot_of_le hF hb) 2 hq
    exact f.symm.toEquiv.subsingleton

end FloerAnalysis
