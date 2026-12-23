/-
The left greedy normal form by longest first factors.
-/
import Canon.Lemmas.Garside.SummitValues
import Canon.Lemmas.Braid.Summit

/-!
# The left greedy normal form by longest first factors

Birman and Brendle write a braid as `Δ ^ i * P` with `i` greatest and `P` positive, split off from
`P` a permutation braid of greatest length, from the rest again one of greatest length, and so on.
The result is the left-canonical form `Garside.IsLeftCanonicalForm`, in which only neighbouring
factors are compared.

## Main results

* `Checks.Garside.isLeftCanonicalForm_iff_longest`: the two forms agree.
-/

namespace Checks.Garside

open _root_.Garside _root_.Garside.Summit

variable {G : Type*} [Group G] {S : Set G} {Δ : G} {ℓ : G → ℤ}

/-- A list of simple elements, each a longest first factor of the product of the elements from it
onwards, is the greedy list with the same product. -/
theorem eq_of_isGreedy (h : Hyp S Δ ℓ) {l l' : List G} (hl : ∀ A ∈ l, A ≠ 1)
    (hlong : ∀ l₁ A l₂, l = l₁ ++ A :: l₂ → A ∈ simples S Δ ∧ ∀ Q ∈ simples S Δ,
      Q⁻¹ * (A :: l₂).prod ∈ Submonoid.closure S → positiveLength S Q ≤ positiveLength S A)
    (hl' : IsGreedy (Submonoid.closure S) Δ l') (hp : l.prod = l'.prod) : l = l' := by
  have hg := h.isGarside
  induction l generalizing l' with
  | nil => exact (hg.eq_nil_of_isGreedy_of_prod_eq_one hl' hp.symm).symm
  | cons A t ih =>
    obtain ⟨hA, hmax⟩ := hlong [] A t rfl
    have ht : t.prod ∈ Submonoid.closure S := Submonoid.list_prod_mem _ fun B hB => by
      obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem hB
      exact (hlong (A :: t₁) B t₂ rfl).1.1
    rcases l' with _ | ⟨B, t'⟩
    · refine absurd (hg.eq_one_of_len_nonpos hA.1 ?_) (hl A List.mem_cons_self)
      have h1 := congrArg ℓ hp
      rw [List.prod_cons, h.len_mul, List.prod_nil, h.len_one] at h1
      have := hg.len_nonneg ht
      omega
    · have hB := hg.isHead_prod_of_isGreedy hl'
      have hAB : A⁻¹ * B ∈ Submonoid.closure S := hB.2.2 A hA <| by
        show A⁻¹ * (B :: t').prod ∈ Submonoid.closure S
        rwa [← hp, List.prod_cons, inv_mul_cancel_left]
      have hle := hmax B hB.1 (by rw [hp]; exact hB.2.1)
      obtain rfl : A = B := hg.eq_of_prefix_of_len_le hAB <| by
        rw [← h.natCast_positiveLength hA.1, ← h.natCast_positiveLength hB.1.1]
        exact_mod_cast hle
      rw [ih (fun C hC => hl C (List.mem_cons_of_mem _ hC))
        (fun l₁ C l₂ e => hlong (A :: l₁) C l₂ (by rw [e, List.cons_append])) hl'.tail
        (by simpa using hp)]

/-- **The left greedy normal form.**  In the braid group with the Artin generators and the half
twist, the left-canonical form `Δ ^ u * (A₁ * ⋯ * Aₖ)` of `W` is the one of Birman and Brendle: `u`
is the greatest exponent for which the rest is positive, and every `Aᵢ` is a nontrivial permutation
braid of greatest length among those that `Aᵢ * ⋯ * Aₖ` begins with. -/
theorem isLeftCanonicalForm_iff_longest {n : ℕ} (hn : 2 ≤ n) (W : Braid.BraidGroup n) (u : ℤ)
    (l : List (Braid.BraidGroup n)) :
    IsLeftCanonicalForm (Set.range Braid.BraidGroup.σ) (Braid.garside n) W u l ↔
      W = Braid.garside n ^ u * l.prod ∧
      (∀ r : ℤ, (Braid.garside n ^ r)⁻¹ * W ∈ Braid.positiveSubmonoid n → r ≤ u) ∧
      (∀ A ∈ l, A ≠ 1) ∧
      ∀ l₁ A l₂, l = l₁ ++ A :: l₂ →
        A ∈ simples (Set.range Braid.BraidGroup.σ) (Braid.garside n) ∧
        ∀ Q ∈ simples (Set.range Braid.BraidGroup.σ) (Braid.garside n),
          Q⁻¹ * (A :: l₂).prod ∈ Braid.positiveSubmonoid n →
            positiveLength (Set.range Braid.BraidGroup.σ) Q ≤
              positiveLength (Set.range Braid.BraidGroup.σ) A := by
  have h := Braid.summitHyp n hn
  constructor
  · intro hW
    refine ⟨hW.2.2, fun r hr => ?_, fun A hA => (hW.1 A hA).2.1, ?_⟩
    · rw [← h.inf_eq_of_isLeftCanonicalForm hW]
      exact h.le_inf_iff.2 hr
    · rintro l₁ A l₂ rfl
      exact ⟨(hW.1 A (by simp)).1, fun Q hQ hQA =>
        (h.positiveLength_le_of_isLeftCanonicalForm hW hQ hQA).2⟩
  · rintro ⟨hW, hu, hl, hlong⟩
    obtain ⟨⟨v, l'⟩, hv, -⟩ := h.existsUnique_isLeftCanonicalForm W
    have hlp : l.prod ∈ Submonoid.closure (Set.range Braid.BraidGroup.σ) :=
      Submonoid.list_prod_mem _ fun B hB => by
        obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem hB
        exact (hlong t₁ B t₂ rfl).1.1
    obtain rfl : u = v := by
      rw [← show _ = v from h.inf_eq_of_isLeftCanonicalForm hv]
      refine le_antisymm (h.le_inf_iff.2 ?_) (hu _ (h.inf_mem W))
      rwa [hW, inv_mul_cancel_left]
    rwa [eq_of_isGreedy h hl hlong (h.isLeftCanonicalForm_iff.1 hv).1
      (mul_left_cancel (hW.symm.trans hv.2.2))]

end Checks.Garside
