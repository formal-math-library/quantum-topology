/-
The order of a finitely generated module over a Noetherian factorial ring.
-/
import Canon.Lemmas.RingTheory.ModuleOrder
import Mathlib.Algebra.Exact.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# The order of a module through one presentation

Over a Noetherian unique factorisation domain `S` a finitely generated module `A` has a free
presentation `S^r → S^s → A → 0` with `s ≤ r`.  The greatest common divisors of the `s × s` minors
of its matrix exist, do not depend on the presentation, and are the elements `d` with
`Module.IsOrderB S A d`.  They generate the smallest principal ideal that contains the minors.

## Main statements

* `Checks.ModuleOrder.exists_presentation`
* `Checks.ModuleOrder.isOrderB_iff_isGreatestCommonDivisor`
* `Checks.ModuleOrder.isOrderB_iff_isLeast`
* `Checks.ModuleOrder.exists_isOrderB`
-/

namespace Checks.ModuleOrder

variable {S A : Type*} [CommRing S] [AddCommGroup A] [Module S A]

/-- A finitely generated module over a Noetherian ring has a free presentation with at least as
many relations as generators. -/
theorem exists_presentation [IsNoetherianRing S] [Module.Finite S A] :
    ∃ (s r : ℕ) (P : Matrix (Fin s) (Fin r) S) (p : (Fin s → S) →ₗ[S] A), s ≤ r ∧
      Function.Exact P.mulVecLin p ∧ Function.Surjective p := by
  obtain ⟨s, r, P, hP⟩ := Module.exists_isPresentationMatrix_iff.2
    (Module.finitePresentation_of_finite S A)
  have key (k : ℕ) : ∃ P' : Matrix (Fin s) (Fin (r + k)) S, Module.IsPresentationMatrix S A P' := by
    induction k with
    | zero => exact ⟨P, hP⟩
    | succ k ih =>
      obtain ⟨P', hP'⟩ := ih
      exact ⟨_, hP'.snoc_zero⟩
  obtain ⟨P', p, hp, hker⟩ := key s
  exact ⟨s, r + s, P', p, Nat.le_add_left s r, LinearMap.exact_iff.2 hker, hp⟩

/-- For a free presentation `S^r → S^s → A → 0` of `A` with matrix `P`, the orders of `A` are the
greatest common divisors of the `s × s` minors of `P`. -/
theorem isOrderB_iff_isGreatestCommonDivisor {s r : ℕ} (P : Matrix (Fin s) (Fin r) S)
    (p : (Fin s → S) →ₗ[S] A) (hP : Function.Exact P.mulVecLin p) (hp : Function.Surjective p)
    (d : S) :
    Module.IsOrderB S A d ↔ (∀ c : Fin s ↪ Fin r, d ∣ (P.submatrix id c).det) ∧
      ∀ e : S, (∀ c : Fin s ↪ Fin r, e ∣ (P.submatrix id c).det) → e ∣ d :=
  Module.isOrder_iff_of_isPresentationMatrix P ⟨p, hp, LinearMap.exact_iff.1 hP⟩ d

/-- For a free presentation `S^r → S^s → A → 0` of `A` with matrix `P`, an element is an order of
`A` exactly when it generates the smallest principal ideal that contains the `s × s` minors
of `P`. -/
theorem isOrderB_iff_isLeast {s r : ℕ} (P : Matrix (Fin s) (Fin r) S)
    (p : (Fin s → S) →ₗ[S] A) (hP : Function.Exact P.mulVecLin p) (hp : Function.Surjective p)
    (d : S) :
    Module.IsOrderB S A d ↔ IsLeast {I : Ideal S | I.IsPrincipal ∧
      Ideal.span (Set.range fun c : Fin s ↪ Fin r => (P.submatrix id c).det) ≤ I}
        (Ideal.span {d}) := by
  have key (x : S) : Ideal.span (Set.range fun c : Fin s ↪ Fin r => (P.submatrix id c).det) ≤
      Ideal.span {x} ↔ ∀ c : Fin s ↪ Fin r, x ∣ (P.submatrix id c).det := by
    rw [Ideal.span_le, Set.range_subset_iff]
    exact forall_congr' fun c => Ideal.mem_span_singleton
  rw [isOrderB_iff_isGreatestCommonDivisor P p hP hp]
  refine ⟨fun h => ⟨⟨⟨⟨d, rfl⟩⟩, (key d).2 h.1⟩, ?_⟩, fun h => ⟨(key d).1 h.1.2, fun e he => ?_⟩⟩
  · rintro I ⟨⟨⟨e, rfl⟩⟩, he⟩
    exact Ideal.span_singleton_le_span_singleton.2 (h.2 e ((key e).1 he))
  · exact Ideal.span_singleton_le_span_singleton.1 (h.2 ⟨⟨⟨e, rfl⟩⟩, (key e).2 he⟩)

/-- Over a unique factorisation domain an order exists, and it is unique up to a unit. -/
theorem exists_isOrderB [IsDomain S] [UniqueFactorizationMonoid S] :
    ∃ d : S, ∀ e : S, Module.IsOrderB S A e ↔ Associated d e := by
  obtain ⟨d, hd⟩ := Module.exists_isOrder (R := S) (M := A)
  exact ⟨d, fun e => hd.iff_associated⟩

end Checks.ModuleOrder
