/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Labels of the classes on the boundary of a cut book

A sum over labels of the rim and of two halves for each arc and component in which the halves of
the arcs are summands is a sum over the summands, the labels of the components and the rim.

## Main results

* `FieldTheoryResults.CouponRows.sum_classLabels`: the sum.
-/

open scoped Classical

noncomputable section

namespace FieldTheoryResults.CouponRows

variable {K J A Cc : Type*} [AddCommMonoid K] [Fintype A] [Fintype Cc]

/-- **A sum over labels of the classes** with the arcs at summands is a sum over the summands,
the labels of the components and the rim. -/
theorem sum_classLabels (colR : Fin 6 → Finset J) (upA lowA : A → Finset J) {Mu Ml : Cc → ℕ}
    (lu : ∀ c, Fin (Mu c) → J) (ll : ∀ c, Fin (Ml c) → J) (hlu : ∀ c, Function.Injective (lu c))
    (hll : ∀ c, Function.Injective (ll c)) {L : A → Type*} [∀ a, Fintype (L a)]
    (hi lo : ∀ a, L a → J) (hhi : ∀ a l, hi a l ∈ upA a) (hlo : ∀ a l, lo a l ∈ lowA a)
    (f : (Fin 6 ⊕ (A ⊕ Cc) × Bool → J) → (∀ a, L a) → K) :
    ∑ ℓ ∈ Fintype.piFinset (Sum.elim colR fun p : (A ⊕ Cc) × Bool =>
        Sum.elim (fun a => bif p.2 then upA a else lowA a)
          (fun c => bif p.2 then Finset.univ.image (lu c) else Finset.univ.image (ll c)) p.1),
      ∑ κ : ∀ a, L a,
        (if ∀ a, ℓ (.inr (.inl a, true)) = hi a (κ a) ∧ ℓ (.inr (.inl a, false)) = lo a (κ a)
          then f ℓ κ else 0) =
      ∑ i : ∀ c, Fin (Ml c), ∑ j : ∀ c, Fin (Mu c), ∑ κ : ∀ a, L a,
        ∑ r ∈ Fintype.piFinset colR,
          f (Sum.elim r fun p =>
            bif p.2 then Sum.elim (fun a => hi a (κ a)) (fun c => lu c (j c)) p.1
            else Sum.elim (fun a => lo a (κ a)) (fun c => ll c (i c)) p.1) κ := by
  rw [Finset.sum_comm]
  conv_rhs => enter [2, i]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_product', ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun x _ => Sum.elim x.2 fun p => bif p.2
      then Sum.elim (fun a => hi a (κ a)) (fun c => lu c (x.1.2 c)) p.1
      else Sum.elim (fun a => lo a (κ a)) (fun c => ll c (x.1.1 c)) p.1)
    (fun x hx => ?_) (fun x _ y _ e => ?_) (fun ℓ hℓ => ?_) fun x _ => rfl
  · refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 ?_, fun a => ⟨rfl, rfl⟩⟩
    rintro (q | ⟨a | c, _ | _⟩)
    · exact Fintype.mem_piFinset.1 (Finset.mem_product.1 hx).2 q
    all_goals simp [hhi, hlo]
  · refine Prod.ext (Prod.ext (funext fun c => hll c ?_) (funext fun c => hlu c ?_))
      (funext fun q => congrFun e (.inl q))
    exacts [congrFun e (.inr (.inr c, false)), congrFun e (.inr (.inr c, true))]
  · obtain ⟨hmem, hκ⟩ := Finset.mem_filter.1 hℓ
    rw [Fintype.mem_piFinset] at hmem
    choose i _ hi' using fun c => Finset.mem_image.1 (hmem (.inr (.inr c, false)))
    choose j _ hj' using fun c => Finset.mem_image.1 (hmem (.inr (.inr c, true)))
    refine ⟨((i, j), fun q => ℓ (.inl q)), Finset.mem_product.2
      ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun q => hmem (.inl q)⟩, funext ?_⟩
    rintro (q | ⟨a | c, _ | _⟩)
    exacts [rfl, (hκ a).2.symm, (hκ a).1.symm, hi' c, hj' c]

end FieldTheoryResults.CouponRows

end
