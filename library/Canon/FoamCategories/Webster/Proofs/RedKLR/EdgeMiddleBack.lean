import Canon.FoamCategories.Webster.Proofs.RedKLR.BlockEdgeBack
import Canon.FoamCategories.Webster.Proofs.RedKLR.EdgeMiddle

/-!
# Black strands at the right edge of a part in the middle

What factors through a black strand at the right edge of the positions of a part in the middle is
killed in the part, once the part kills the sequences that end with a black strand.

## Main results

* `FloerLinks.Webster.RedKLR.inMiddle_mul_mem_of_mem_edgeSpanBack`: the edge is killed.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.KLR
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {ν₁ ν₂ ν₃ : I →₀ ℕ} {R : Set I}
  {X : Submodule k (KLRAlgebra P ν₂)} {b : KLRAlgebra P ν₂}

/-- **What factors through a black strand at the right edge of the middle part is killed.** -/
theorem inMiddle_mul_mem_of_mem_edgeSpanBack
    (hXR : ∀ t : Canon.KLR.Seq ν₂, ∀ l a, t.1 = l ++ [a] → a ∉ R → ∀ u, b * u * e P t ∈ X)
    (hn : size ν₂ ≠ 0) {y : KLRAlgebra P (ν₁ + (ν₂ + ν₃))}
    (hy : y ∈ edgeSpanBack P (ν₁ + (ν₂ + ν₃)) R (size ν₁) (size ν₂)) :
    inMiddle ν₁ ν₃ b * y ∈ middleKilled ν₁ ν₃ X := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  | mem y hy =>
    obtain ⟨u, hu, w, ⟨a₀, ha₀, hw⟩, r, rfl⟩ := hy
    refine inMiddle_mul_blockAlg_e_mem hu w (fun s t q hstq => ?_) r
    subst hstq
    simp only [Seq.append_val] at hw
    obtain ⟨l, a, ht⟩ : ∃ l a, t.1 = l ++ [a] :=
      ⟨t.1.dropLast, t.1.getLast (fun h => hn (by rw [← t.length_eq, h]; rfl)),
        (List.dropLast_concat_getLast _).symm⟩
    have hl : l.length + 1 = size ν₂ := by rw [← t.length_eq, ht]; simp
    rw [List.getElem?_append_right (by rw [s.length_eq]; omega), ht, s.length_eq,
      show size ν₁ + size ν₂ - 1 - size ν₁ = l.length by omega, List.append_assoc,
      List.getElem?_append_right le_rfl, Nat.sub_self] at hw
    simp only [List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hw
    exact hXR t l a ht (hw ▸ ha₀)

end FloerLinks.Webster.RedKLR

end
