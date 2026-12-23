import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.Ring.Int

/-!
# Finitely supported integer functions on a set with a free action of a cyclic group

Let `τ` be a self-map of a set `α` and `π : α → β` a surjection whose fibres are contained in the
orbits of `τ`.  A finitely supported integer function on `α` whose push-forward to `β` vanishes is
of the form `τ_* x - x`; the same holds for a function whose sum of translates under
`1, τ, …, τ ^ (p - 1)` vanishes.  If `τ` generates a free action of the cyclic group of order `p`,
a function fixed by `τ_*` is the sum of the translates of a function under
`1, τ, …, τ ^ (p - 1)`.
-/

open Finset

namespace Finsupp

variable {α β : Type*} (τ : α → α) (π : α → β) (p : ℕ)

/-- The push-forward of finitely supported integer functions commutes with subtraction. -/
private theorem mapDomain_sub_int {γ : Type*} (f : α → γ) (v w : α →₀ ℤ) :
    mapDomain f (v - w) = mapDomain f v - mapDomain f w :=
  map_sub (mapDomain.addMonoidHom f) v w

/-- If the fibres of a surjection `π` are contained in the orbits of `τ`, every finitely supported
integer function `c` whose push-forward along `π` vanishes is of the form `τ_* x - x`. -/
theorem exists_eq_mapDomain_sub_of_mapDomain_eq_zero
    (hπ : Function.Surjective π) (hfib : ∀ a b, π a = π b → ∃ i : ℕ, b = τ^[i] a)
    (c : α →₀ ℤ) (hc : mapDomain π c = 0) : ∃ x : α →₀ ℤ, c = mapDomain τ x - x := by
  classical
  choose s hs using hπ
  choose j hj using fun a => hfib (s (π a)) a (hs (π a))
  let H : (α →₀ ℤ) →+ (α →₀ ℤ) :=
    liftAddHom fun a => ∑ i ∈ range (j a), singleAddHom (τ^[i] (s (π a)))
  have hH : ∀ a n, H (single a n) = ∑ i ∈ range (j a), single (τ^[i] (s (π a))) n := by
    intro a n
    simp [H]
  have key : (mapDomain.addMonoidHom (s ∘ π) + ((mapDomain.addMonoidHom τ).comp H - H) :
      (α →₀ ℤ) →+ (α →₀ ℤ)) = AddMonoidHom.id _ := by
    refine addHom_ext fun a n => ?_
    simp only [AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
      mapDomain.addMonoidHom_apply, AddMonoidHom.id_apply, mapDomain_single, hH,
      mapDomain_finsetSum, Function.comp_apply]
    rw [← Finset.sum_sub_distrib]
    have hstep : ∀ i, single (τ (τ^[i] (s (π a)))) n = single (τ^[i + 1] (s (π a))) n :=
      fun i => by rw [Function.iterate_succ_apply']
    simp only [hstep]
    rw [Finset.sum_range_sub (fun i => single (τ^[i] (s (π a))) n), Function.iterate_zero, id,
      ← hj a, add_sub_cancel]
  refine ⟨H c, ?_⟩
  have h1 : mapDomain (s ∘ π) c = 0 := by rw [mapDomain_comp, hc, mapDomain_zero]
  have h2 := DFunLike.congr_fun key c
  simp only [AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
    mapDomain.addMonoidHom_apply, AddMonoidHom.id_apply, h1, zero_add] at h2
  exact h2.symm

/-- If the fibres of a surjection `π` are the orbits of `τ`, every finitely supported integer
function `c` whose translates under `1, τ, …, τ ^ (p - 1)` add up to zero, with `p ≠ 0`, is of
the form `τ_* x - x`. -/
theorem exists_eq_mapDomain_sub_of_sum_mapDomain_iterate_eq_zero (hp : p ≠ 0)
    (hπ : Function.Surjective π) (hπτ : ∀ a, π (τ a) = π a)
    (hfib : ∀ a b, π a = π b → ∃ i : ℕ, b = τ^[i] a)
    (c : α →₀ ℤ) (hc : ∑ i ∈ range p, mapDomain τ^[i] c = 0) :
    ∃ x : α →₀ ℤ, c = mapDomain τ x - x := by
  refine exists_eq_mapDomain_sub_of_mapDomain_eq_zero τ π hπ hfib c ?_
  have hit : ∀ i : ℕ, π ∘ τ^[i] = π := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      funext a
      rw [Function.comp_apply, Function.iterate_succ_apply', hπτ]
      exact congrFun ih a
  have h1 := congrArg (mapDomain π) hc
  rw [mapDomain_finsetSum, mapDomain_zero] at h1
  simp only [← mapDomain_comp, hit] at h1
  ext b
  have h2 := DFunLike.congr_fun h1 b
  rw [Finsupp.finsetSum_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd (Nat.cast_eq_zero.mp h) hp
  · exact h

/-- If `τ` generates a free action of the cyclic group of order `p`, every finitely supported
integer function fixed by `τ_*` is the sum of the translates under `1, τ, …, τ ^ (p - 1)` of a
finitely supported integer function. -/
theorem exists_eq_sum_mapDomain_iterate_of_mapDomain_eq (hp : p ≠ 0)
    (hτ : ∀ a, τ^[p] a = a) (hfree : ∀ a i, 0 < i → i < p → τ^[i] a ≠ a)
    (c : α →₀ ℤ) (hc : mapDomain τ c = c) :
    ∃ x : α →₀ ℤ, c = ∑ i ∈ range p, mapDomain τ^[i] x := by
  classical
  have hinj : Function.Injective τ := by
    intro a b hab
    have h1 : τ^[p - 1] (τ a) = τ^[p - 1] (τ b) := by rw [hab]
    rwa [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.pos_of_ne_zero hp), hτ, hτ] at h1
  have main : ∀ (n : ℕ) (c : α →₀ ℤ), c.support.card = n → mapDomain τ c = c →
      ∃ x : α →₀ ℤ, c = ∑ i ∈ range p, mapDomain τ^[i] x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hn hc
      by_cases h0 : c = 0
      · exact ⟨0, by simp [h0]⟩
      · obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr h0
        have hca : c a ≠ 0 := Finsupp.mem_support_iff.mp ha
        have hcτ : ∀ b, c (τ b) = c b := fun b => by
          conv_lhs => rw [← hc]
          exact mapDomain_apply hinj c b
        have hcit : ∀ (i : ℕ) (b : α), c (τ^[i] b) = c b := by
          intro i
          induction i with
          | zero => intro b; rfl
          | succ i ihi => intro b; rw [Function.iterate_succ_apply', hcτ, ihi]
        have hoτ : mapDomain τ (∑ i ∈ range p, single (τ^[i] a) (c a)) =
            ∑ i ∈ range p, single (τ^[i] a) (c a) := by
          rw [mapDomain_finsetSum]
          have hstep : ∀ i, mapDomain τ (single (τ^[i] a) (c a)) =
              single (τ^[i + 1] a) (c a) := fun i => by
            rw [mapDomain_single, Function.iterate_succ_apply']
          simp only [hstep]
          have e1 := Finset.sum_range_succ' (fun i => single (τ^[i] a) (c a)) p
          rw [Finset.sum_range_succ] at e1
          simp only [hτ a, Function.iterate_zero, id] at e1
          exact (add_right_cancel e1).symm
        have hoa : (∑ i ∈ range p, single (τ^[i] a) (c a)) a = c a := by
          rw [Finsupp.finsetSum_apply, Finset.sum_eq_single 0]
          · simp
          · intro i hi hi0
            rw [single_apply, if_neg]
            exact hfree a i (Nat.pos_of_ne_zero hi0) (Finset.mem_range.mp hi)
          · intro h
            exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hp)) h
        have hob : ∀ b, c b = 0 → (∑ i ∈ range p, single (τ^[i] a) (c a)) b = 0 := by
          intro b hb
          rw [Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [single_apply, if_neg]
          intro h
          apply hca
          rw [← hcit i a, h, hb]
        have hsub' : (c - ∑ i ∈ range p, single (τ^[i] a) (c a)).support ⊆ c.support := by
          intro b hb
          rw [Finsupp.mem_support_iff] at hb ⊢
          intro hcb
          apply hb
          rw [Finsupp.sub_apply, hcb, hob b hcb, sub_zero]
        have hsub : (c - ∑ i ∈ range p, single (τ^[i] a) (c a)).support ⊂ c.support := by
          refine (Finset.ssubset_iff_of_subset hsub').mpr ⟨a, ha, ?_⟩
          rw [Finsupp.mem_support_iff, not_not, Finsupp.sub_apply, hoa, sub_self]
        have hc' : mapDomain τ (c - ∑ i ∈ range p, single (τ^[i] a) (c a)) =
            c - ∑ i ∈ range p, single (τ^[i] a) (c a) := by
          rw [mapDomain_sub_int, hc, hoτ]
        obtain ⟨x', hx'⟩ := ih _ (hn ▸ Finset.card_lt_card hsub) _ rfl hc'
        refine ⟨x' + single a (c a), ?_⟩
        simp only [mapDomain_add, mapDomain_single, Finset.sum_add_distrib]
        rw [← hx', sub_add_cancel]
  exact main _ c rfl hc

end Finsupp

