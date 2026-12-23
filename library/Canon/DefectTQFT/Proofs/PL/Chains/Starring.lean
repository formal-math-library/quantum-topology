/-
Orientations of starred fillings.
-/
import Canon.Bridge.Proofs.Stellar.ChainsStar
import Canon.Bridge.Proofs.Stellar.LinkedOrientation
import Canon.Lemmas.DefectTQFT.Orbifold.NormalForm

/-!
# Starred fillings

Starring a filling at a face `A` off the boundary is a chain of oriented moves to every orientation
of the starred complex that folds back to the orientation, the new vertex going to any vertex of
`A`: such an orientation agrees with the old one off `A` and has the same boundary.

* `DefectTQFT.IsFilling.orientedMoves_star`: the chain.
-/

open Finset Function Pachner
open Canon.Stellar (push mapDomain_tail_push push_apply_of_unique)
open DefectTQFT.Away (Agree)

namespace DefectTQFT

variable {V : Type*} {d : ℕ}

/-- The sum over the first entry is the value with the first entry forgotten. -/
theorem finsum_cons_eq (c : (Fin (d + 1) → V) →₀ ℤ) (f : Fin d → V) :
    ∑ᶠ x, c (Fin.cons x f) = c.mapDomain Fin.tail f := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    simp only [Finsupp.mapDomain_add, Finsupp.add_apply]
    rw [finsum_add_distrib (Away.finite_support_cons c.hasFiniteSupport f)
      (Away.finite_support_cons c'.hasFiniteSupport f), hc, hc']
  | single g k =>
    rw [Finsupp.mapDomain_single, Finsupp.single_apply]
    by_cases hg : Fin.tail g = f
    · rw [if_pos hg, finsum_eq_single _ (g 0) fun x hx => ?_, ← hg, Fin.cons_self_tail,
        Finsupp.single_eq_same]
      exact Finsupp.single_eq_of_ne fun e => hx (by rw [← e, Fin.cons_zero])
    · rw [if_neg hg]
      exact finsum_eq_zero_of_forall_eq_zero fun x =>
        Finsupp.single_eq_of_ne fun e => hg (by rw [← e, Fin.tail_cons])

variable [DecidableEq V] {B K : Set (Finset V)}

/-- A tuple without `a` and `x` has only itself over it along `a ↦ x`. -/
theorem eq_of_update_comp {k : ℕ} {a x : V} {r g : Fin k → V} (hx : x ∉ univ.image g)
    (h : update id a x ∘ r = g) : r = g :=
  funext fun i => by
    have hi := congrFun h i
    by_cases hr : r i = a
    · rw [comp_apply, hr, update_self] at hi
      exact absurd (hi ▸ mem_image_of_mem g (mem_univ i)) hx
    · rwa [comp_apply, update_of_ne hr, id] at hi

/-- **Starring carries orientations.** Starring at a face off the boundary is a chain of oriented
moves to each orientation that folds back to the given one. -/
theorem IsFilling.orientedMoves_star [Infinite V] (hK : IsFilling d B K) (hd : 1 ≤ d)
    {A : Finset V} (hA : A.Nonempty) (hAK : A ∈ K) (hAB : A ∉ B) {a : V} (ha : ∀ t ∈ K, a ∉ t)
    {c c' : (Fin (d + 1) → V) →₀ ℤ} (hc : IsOrientation d B K c)
    (hc' : IsOrientation d B (exchange K A {a}) c')
    (hpush : ∀ x ∈ A, push (update id a x) c' = c) :
    Relation.ReflTransGen (OrientedMove B d) (K, ⇑c) (exchange K A {a}, ⇑c') := by
  have hB := hK.isFiniteComplex_bound
  have hfix : ∀ {k : ℕ} {g : Fin k → V} {x : V}, a ∉ univ.image g →
      update id a x ∘ g = g := fun {k g x} hg =>
    funext fun i => by
      have hi : g i ≠ a := fun e => hg (mem_image.2 ⟨i, mem_univ i, e⟩)
      simp [update_of_ne hi]
  have hag : Agree A {a} (⇑c) (⇑c') := fun g hAg hag => by
    obtain ⟨x, hx, hxg⟩ := not_subset.1 hAg
    conv_rhs => rw [← hpush x hx]
    rw [singleton_subset_iff] at hag
    exact (push_apply_of_unique (hfix hag) fun r _ hr => eq_of_update_comp hxg hr).symm
  have hbd : ∀ f : Fin d → V, ∑ᶠ x, c' (Fin.cons x f) = ∑ᶠ x, c (Fin.cons x f) := fun f => by
    by_cases hf : univ.image f ∈ B
    swap
    · rw [hc.boundary f hf, hc'.boundary f hf]
    obtain ⟨x, hx, hxf⟩ := not_subset.1 fun h => hAB (hB.mem_of_subset hf h)
    rw [finsum_cons_eq, finsum_cons_eq]
    conv_rhs => rw [← hpush x hx, mapDomain_tail_push]
    exact (push_apply_of_unique (hfix (ha _ (hK.bound_subset hf))) fun r _ hr =>
      eq_of_update_comp hxf hr).symm
  have hX := isFiniteComplex_capped hK.isFiniteComplex fun _ _ => hB.mem_of_subset
  have ho : {none} ∈ capped B K := by
    rw [mem_capped, show eraseNone {(none : Option V)} = ∅ by ext; simp]
    exact ⟨hK.isFiniteComplex.empty_mem, fun _ => hB.empty_mem⟩
  obtain ⟨hex, e⟩ := isExchange_capped (isExchange_singleton hA hAK ha) hK.bound_subset
    fun t _ hm => absurd (hB.mem_of_subset hm subset_union_left) hAB
  rw [exchange_eq_self (fun _ _ => hB.mem_of_subset) hAB] at e
  have hm := Away.signedMoves_exchange hX hK.sphereLinks_capped hd ho hex
    (fun h => hAB ((insert_none_mem_capped hK.bound_subset).1 h)) (by simp)
    (hc.isTopCycle_capped hK.isFiniteComplex)
    (e ▸ hc'.isTopCycle_capped (hK.isFiniteComplex.exchange hA {a}))
    (hc.isRelativeCycle_univ.coneCycle_agree hc'.isRelativeCycle_univ hag hbd)
  rw [← e] at hm
  obtain ⟨M, α, he, -, -, -, hch⟩ :=
    hc.orientedMoves_of_signedMoves hK.isFiniteComplex hB hK.bound_subset hm
  simp only [Prod.mk.injEq] at he
  obtain rfl : exchange K A {a} = M := by
    have := congrArg Away.base he.1
    rwa [base_capped, base_capped] at this
  obtain rfl : ⇑c' = α := by
    have := congrArg Away.baseCycle he.2
    rwa [Away.baseCycle_coneCycle, Away.baseCycle_coneCycle] at this
  exact hch

end DefectTQFT
