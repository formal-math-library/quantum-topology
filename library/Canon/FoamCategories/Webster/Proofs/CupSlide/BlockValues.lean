import Canon.FoamCategories.Webster.Proofs.CapPositions
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidValue

/-!
# Dots and crossings of positions in the block of an order

Read in the corner of an order of the red colours, the sum of the dots in one position is the dot
of that position, and the sum of the crossings there is that crossing between the idempotents of
the order: two red strands that are neighbours give `0` on both sides.

## Main definitions

* `FloerLinks.Webster.RedStrip.colourValue`: an element of the coloured algebra in the block.

## Main statements

* `FloerLinks.Webster.RedStrip.val_algebraValue_dotPos`,
  `FloerLinks.Webster.RedStrip.val_algebraValue_crossPos`: the values.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedStrip

universe u v

open Canon.Stendhal (Triple RedAlgebra redIdeal redQuotientMap extParams redContent colours colourOf
  redCount)
open KLR KLR.StendhalTriple RedKLR
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {l : ℕ}

section Block

variable {D : Canon.CartanDatum I} (P : Canon.KLRParameters D k) (lam : Fin l → I → ℕ)
  (μ : I →₀ ℕ)

/-- An element of the coloured algebra in the block. -/
def colourValue : RedAlgebra P lam μ →ₐ[k] CutBlock P lam μ :=
  (blockMap P lam μ).comp (redQuotientMap P lam μ)

variable {P lam μ} (π : Equiv.Perm (Fin l))

/-- The idempotent of an order absorbs those of its sequences. -/
theorem blockUnit_mul_colourValue_e (z : Triple μ l) :
    blockUnit P lam μ π * colourValue P lam μ (Canon.KLR.e _ (orderSeq μ π z)) =
      colourValue P lam μ (Canon.KLR.e _ (orderSeq μ π z)) := by
  show blockMap P lam μ _ * blockMap P lam μ
      (redQuotientMap P lam μ (Canon.KLR.e _ (orderSeq μ π z))) =
    blockMap P lam μ (redQuotientMap P lam μ (Canon.KLR.e _ (orderSeq μ π z)))
  rw [← map_mul, ← orderEmbedding_e, ← orderEmbedding_one, ← orderEmbedding_mul, one_mul]

/-- The idempotent of an order is the sum of those of its sequences. -/
theorem blockUnit_eq_sum :
    blockUnit P lam μ π =
      ∑ z : Triple μ l, colourValue P lam μ (Canon.KLR.e _ (orderSeq μ π z)) := by
  rw [← map_sum]
  rfl

/-- Two neighbouring red colours exchanged leave the order. -/
theorem orderSeq_ne_swap_of_red {z : Triple μ l} {l₁ l₂ : List (Option I)} {a : ℕ}
    (hz : z.1 = l₁ ++ none :: none :: l₂) (ha : a = l₁.length) (z' : Triple μ l) :
    orderSeq μ π z' ≠ (orderSeq μ π z).swap a := by
  intro h
  replace h := congrArg Canon.KLR.Seq.val h
  change (colours 0 z'.1).map _ = Canon.KLR.swapAt ((colours 0 z.1).map _) a at h
  rw [Canon.KLR.swapAt_map] at h
  replace h := List.map_injective_iff.2 (orderColour I π).injective h
  rw [hz, Canon.Stendhal.colours_append, Canon.Stendhal.colours, Canon.Stendhal.colours, ha,
    show l₁.length = (colours 0 l₁).length by simp, Canon.KLR.swapAt_append] at h
  have h0 := congrArg (·[(colours 0 l₁).length]?) h
  have h1 := congrArg (·[(colours 0 l₁).length + 1]?) h
  simp [getElem?_colours] at h0 h1
  obtain ⟨o, ho, hc⟩ := h0
  obtain ⟨o', ho', hc'⟩ := h1
  rcases o with _ | i <;> simp [colourOf] at hc
  rcases o' with _ | i <;> simp [colourOf] at hc'
  rw [List.take_add_one, ho, Canon.Stendhal.redCount_append] at hc'
  simp at hc'
  omega

/-- **The crossing of two neighbouring red strands has no part in the corner of their order.** -/
theorem blockUnit_mul_colourValue_tau_of_red {z : Triple μ l} {l₁ l₂ : List (Option I)} {a : ℕ}
    (hz : z.1 = l₁ ++ none :: none :: l₂) (ha : a = l₁.length) :
    blockUnit P lam μ π * colourValue P lam μ
      (Canon.KLR.tau _ _ a * Canon.KLR.e _ (orderSeq μ π z)) = 0 := by
  rw [Canon.KLR.tau_mul_e, map_mul, blockUnit_eq_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun z' _ => ?_
  rw [← mul_assoc, ← map_mul, Canon.KLR.e_mul_of_ne _ (orderSeq_ne_swap_of_red π hz ha z'),
    map_zero, zero_mul]

end Block

variable {C : QuantumGroup.CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  (hQ : IsParameterPolynomials C Q) (lam : Fin l → I → ℕ) {lam' : Fin l → I → ℕ}
  {ν : Multiset I} {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν) (π : Equiv.Perm (Fin l))
  (h : lam' = lam ∘ ⇑π⁻¹)

/-- The value of an idempotent. -/
theorem val_algebraValue_idem (s : StendhalTriple lam' ν) :
    (algebraValue hQ lam hν π h (TensorProductAlgebra.idem Q lam' s)).val =
      colourValue hQ.toOther lam μ (Canon.KLR.e _ (orderSeq μ π (s.toTriple hν))) := by
  subst h
  rw [← TensorProductAlgebra.mk_idem, val_algebraValue_mk, StendhalAlgebra.toOther_idem,
    orderEmbedding_e]
  rfl

/-- **The dots of a position.** -/
theorem val_algebraValue_dotPos (p : ℕ) :
    (algebraValue hQ lam hν π h (dotPos Q lam' p)).val =
      colourValue hQ.toOther lam μ (Canon.KLR.x _ _ p) * blockUnit hQ.toOther lam μ π := by
  subst h
  rw [dotPos, val_algebraValue_mk, StendhalAlgebra.xPos, blockUnit_eq_sum, Finset.mul_sum,
    map_sum, map_sum, map_sum]
  refine Fintype.sum_equiv (tripleEquiv hν) _ _ fun s => ?_
  rw [StendhalAlgebra.toOther_xAt, orderEmbedding_x_mul_e, ← map_mul]
  rfl

/-- **The crossings of a position.** -/
theorem val_algebraValue_crossPos (p : ℕ) :
    (algebraValue hQ lam hν π h (crossPos Q lam' p)).val =
      blockUnit hQ.toOther lam μ π * colourValue hQ.toOther lam μ (Canon.KLR.tau _ _ p) *
        blockUnit hQ.toOther lam μ π := by
  subst h
  conv_rhs => arg 2; rw [blockUnit_eq_sum]
  rw [crossPos, val_algebraValue_mk, StendhalAlgebra.tauPos, Finset.mul_sum, map_sum, map_sum,
    map_sum]
  refine Fintype.sum_equiv (tripleEquiv hν) _ _ fun s => ?_
  rw [tripleEquiv_apply, StendhalAlgebra.toOther_tauAt, mul_assoc, ← map_mul]
  by_cases hp : p + 1 < Canon.KLR.size μ + l
  swap
  · rw [Canon.StendhalAlgebra.tau_out _ _ (not_lt.1 hp), zero_mul, map_zero, map_zero,
      Canon.KLR.tau_out (P := extParams hQ.toOther lam)
        (by rw [Canon.Stendhal.size_redContent]; exact not_lt.1 hp), zero_mul,
      map_zero, mul_zero]
  obtain ⟨l₁, l₂, x, y, hz, ha⟩ := (s.toTriple hν).exists_split₂ hp
  by_cases hxy : x = none ∧ y = none
  · obtain ⟨rfl, rfl⟩ := hxy
    rw [Canon.StendhalAlgebra.tau_red _ _ hz ha, map_zero, map_zero,
      blockUnit_mul_colourValue_tau_of_red π hz ha]
  · have hs := orderSeq_swap (μ := μ) π hz ha (not_and_or.1 hxy)
    rw [orderEmbedding_tau_mul_e _ hz ha (not_and_or.1 hxy), Canon.KLR.tau_mul_e, ← hs,
      map_mul (colourValue _ _ _), ← mul_assoc, blockUnit_mul_colourValue_e, ← map_mul]
    rfl

end FloerLinks.Webster.RedStrip

end
