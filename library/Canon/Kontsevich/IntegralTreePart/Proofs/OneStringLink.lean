import Canon.Lemmas.Kontsevich.Bracketed.FirstTree
import Canon.Lemmas.FurtherNotions.BracketedIntegral

/-!
# The tree part and the Milnor invariants of one string link

The tree part of the logarithm of the Kontsevich integral of a string link, for a Drinfeld
associator, vanishes as far as the Milnor invariants do.

## Main results

* `Kontsevich.forall_treeReduction_log_eq_zero_iff`: the tree part has no term in the degrees from
  `1` to `k - 1` exactly when the Milnor invariants of length at most `k` vanish.
-/

open GradedCompletion Jacobi.TangleSpace FurtherNotions FurtherNotions.BracketedIntegral StrandChord

namespace Kontsevich

/-- **The tree part vanishes in low degrees exactly when the Milnor invariants do.** For a string
link `T` with the zero framing and any brackets `b` on its end points, the tree part of `log Z(T)`
has no term in any degree `d` with `1 ≤ d < k` if and only if every Milnor invariant `μ(i₁ ⋯ i_r j)`
of length `r + 1 ≤ k` is zero. -/
theorem forall_treeReduction_log_eq_zero_iff {K : Type*} [Field K] [iK : Algebra ℚ K] [CharZero K]
    {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
    (hφ : Associator.IsDrinfeldAssociator (1 : K) φ) {m : ℕ} {p : Fin m → ℝ} {T : TangleB m 0}
    (hT : T.IsStringLink p) {b : NonAssocWord Unit} (hb : b.length = m) {k : ℕ} :
    (∀ d, 1 ≤ d → d < k → treeReduction (log (bracketedIntegral hφ hT hb 0)) d = 0) ↔
      ∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length + 1 ≤ k →
        hT.IsMilnorInvariant I j 0 := by
  obtain rfl : iK = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨D, hD⟩ := exists_isStringLinkDiagram hT hb 0
  have h0 := component_zero_diagramIntegral (isGroupLike_associatorOfSeries hφ.groupLike) D
  rw [← forall_component_diagramIntegral_mem_cyclePart_iff hφ hT hD]
  rcases k with _ | k
  · simp
  have hpos {f : ℕ → Prop} (hf : f 0) : (∀ d, 1 ≤ d → d < k + 1 → f d) ↔ ∀ d ≤ k, f d :=
    ⟨fun h d hd => d.eq_zero_or_pos.elim (fun e => e ▸ hf) fun h1 => h d h1 (by omega),
      fun h d _ hd => h d (by omega)⟩
  -- the integral is compared with `1`
  have h := forall_component_log_sub_mem_iff (k := k)
    (fun y _ hx => stack_mem_cyclePart_right (fun _ => Or.inl rfl) y hx)
    (fun y _ hx => stack_mem_cyclePart_left (fun _ => Or.inl rfl) hx y) h0 component_zero_one
  simp only [log_one, map_zero, sub_zero] at h
  simp only [treeReduction_eq_zero_iff, bracketedIntegral_eq_diagramIntegral hφ hT hb hD]
  rw [hpos (by rw [component_zero_log]; exact zero_mem _), h, ← hpos (by
    rw [h0, component_zero_one, sub_self]; exact zero_mem _)]
  refine forall₃_congr fun d hd _ => ?_
  rw [component_one, if_neg (by omega), sub_zero]

end Kontsevich
