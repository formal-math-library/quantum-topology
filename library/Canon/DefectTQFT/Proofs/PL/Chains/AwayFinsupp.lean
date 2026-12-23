/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Stellar.ChainsStar
import Canon.Bridge.Proofs.Stellar.TopChain
import Canon.Lemmas.DefectTQFT.Pachner.Away.Exchange

/-!
# Top cycles as chains

A top cycle is the same thing as a cycle of tuples: a finitely supported alternating chain whose
push-forward along forgetting the first vertex vanishes. As chains, cycles can be pushed along
maps of the vertices that are not injective.

* `DefectTQFT.Away.tailSum`: the boundary read at a ridge.
* `DefectTQFT.Away.isTopCycle_coe`, `DefectTQFT.Away.IsTopCycle.isCycle_ofSupportFinite`: the two
  passages.
* `DefectTQFT.Away.push_eq_of_agree`: push-forwards of agreeing chains agree.
-/

open Finset Function
open Canon.Stellar (IsCycle push)

namespace DefectTQFT.Away

variable {U V : Type*} {d : ℕ}

/-- Forgetting the first vertex sums over it. -/
theorem tailSum (c : (Fin (d + 1) → V) →₀ ℤ) (r : Fin d → V) :
    c.mapDomain Fin.tail r = ∑ᶠ x, c (Fin.cons x r) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' =>
    simp only [Finsupp.mapDomain_add, Finsupp.add_apply, h, h']
    exact (finsum_add_distrib (finite_support_cons c.hasFiniteSupport r)
      (finite_support_cons c'.hasFiniteSupport r)).symm
  | single g a =>
    rw [Finsupp.mapDomain_single]
    by_cases h : Fin.tail g = r
    · subst h
      rw [Finsupp.single_eq_same, finsum_eq_single _ (g 0) fun x hx =>
        Finsupp.single_eq_of_ne fun e => hx (by rw [← e, Fin.cons_zero]), Fin.cons_self_tail,
        Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), finsum_eq_zero_of_forall_eq_zero]
      exact fun x => Finsupp.single_eq_of_ne fun e => h (by rw [← e, Fin.tail_cons])

variable [DecidableEq V] {X : Set (Finset V)}

/-- A cycle of tuples is a top cycle. -/
theorem isTopCycle_coe {c : (Fin (d + 1) → V) →₀ ℤ} (h : IsCycle X c) : IsTopCycle d X c where
  mem_of_ne_zero g hg := ⟨h.injective_of_mem_support (Finsupp.mem_support_iff.2 hg),
    h.image_mem g (Finsupp.mem_support_iff.2 hg)⟩
  finite := c.hasFiniteSupport
  alternating g σ := h.apply_perm σ g
  boundary r := by rw [← tailSum, h.mapDomain_tail, Finsupp.zero_apply]

/-- A top cycle is a cycle of tuples. -/
theorem IsTopCycle.isCycle_ofSupportFinite {Ω : (Fin (d + 1) → V) → ℤ} (h : IsTopCycle d X Ω) :
    IsCycle X (Finsupp.ofSupportFinite Ω h.finite) where
  mapDomain_swap i j hij := Finsupp.ext fun g => by
    obtain ⟨g, rfl⟩ : ∃ g', g' ∘ Equiv.swap i j = g :=
      ⟨g ∘ Equiv.swap i j, funext fun x => by simp⟩
    rw [Finsupp.mapDomain_apply (Equiv.swap i j).surjective.injective_comp_right,
      Finsupp.neg_apply]
    simp only [Finsupp.ofSupportFinite_coe]
    rw [h.alternating, Equiv.Perm.sign_swap hij]
    simp
  mapDomain_tail := Finsupp.ext fun r => by
    simp only [tailSum, Finsupp.ofSupportFinite_coe, Finsupp.zero_apply]
    exact h.boundary r
  image_mem g hg := (h.mem_of_ne_zero g (Finsupp.mem_support_iff.1 hg)).2

/-- Two cycles of one complex that agree off the faces of an exchange with the first face absent
are equal. -/
theorem eq_of_agree {c c' : (Fin (d + 1) → V) →₀ ℤ} (h : IsCycle X c) (h' : IsCycle X c')
    {A Q : Finset V} (hA : ∀ t ∈ X, ¬A ⊆ t) (hQ : Q.Nonempty) (hag : Agree A Q c c') : c' = c :=
  DFunLike.coe_injective ((isTopCycle_coe h).eq_of_agree (isTopCycle_coe h') hA hQ hag)

variable [DecidableEq U]

/-- Push-forwards of chains that agree off two faces agree off their images. -/
theorem push_eq_of_agree {c c' : (Fin (d + 1) → U) →₀ ℤ} {A Q : Finset U}
    (h : Agree A Q c c') (F : U → V) : Agree (A.image F) (Q.image F) (push F c) (push F c') := by
  intro t hA hQ
  rw [← sub_eq_zero, ← Finsupp.sub_apply, ← Canon.Stellar.push_sub]
  by_contra hne
  obtain ⟨g, hg, rfl⟩ :=
    Canon.Stellar.exists_of_mem_support_push (Finsupp.mem_support_iff.2 hne)
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply, sub_ne_zero] at hg
  rw [← image_image] at hA hQ
  exact hg (h g (fun hs => hA (image_subset_image hs)) fun hs => hQ (image_subset_image hs))

omit [DecidableEq U] [DecidableEq V] in
/-- A chain pushed along a map is unchanged at the tuples that only come from themselves. -/
theorem push_apply_eq {c : (Fin (d + 1) → V) →₀ ℤ} {F : V → V} {t : Fin (d + 1) → V}
    (hfix : F ∘ t = t) (h : ∀ g ∈ c.support, F ∘ g = t → g = t) : push F c t = c t := by
  classical
  rw [push, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum,
    Finset.sum_eq_single t (fun g hg hne => Finsupp.single_eq_of_ne fun e => hne (h g hg e.symm))
      fun ht => by rw [Finsupp.notMem_support_iff.1 ht]; simp]
  rw [hfix, Finsupp.single_eq_same]

end DefectTQFT.Away
