/-
The constants of a collapsing subgraph.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.CollapseForm
import Canon.Lemmas.FieldTheoryResults.BVBFV.Collapse.Sign

/-!
# The constants of a collapsing subgraph

The Feynman rules give a collapsing subgraph the constant
`(-i ħ) ^ loops ((-1) ^ d i ħ) ^ derivatives` times its sign.  The faces of configuration spaces
give it as a product over its vertices and edges.

## Main results

* `FieldTheoryResults.BVBFV.CollapsingGraph.loops_add_derivatives`: the power of `ħ`.
* `FieldTheoryResults.BVBFV.collapseScalar_eq`: the two constants agree.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

/-- Counting the halves of edges of which at most one counts. -/
theorem countP_flatMap_pair {H : Type*} (p : H → Bool) {L : List (H × H)}
    (h : ∀ e ∈ L, ¬(p e.1 = true ∧ p e.2 = true)) :
    (L.flatMap fun e => [e.1, e.2]).countP p + L.countP (fun e => !p e.1 && !p e.2) =
      L.length := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    have ih := ih fun e he => h e (List.mem_cons_of_mem _ he)
    have he := h e List.mem_cons_self
    rw [List.flatMap_cons, List.countP_append, List.countP_cons, List.length_cons]
    rcases h1 : p e.1 with - | - <;> rcases h2 : p e.2 with - | - <;> simp [h1, h2] at he ⊢ <;>
      omega

/-- Powers of `i` and `-1` with the same product. -/
theorem I_zpow_mul_neg_one_zpow {a b a' b' c : ℤ} (h : a = a' + 2 * c) (h' : Even (b + c - b')) :
    Complex.I ^ a * (-1) ^ b = Complex.I ^ a' * (-1) ^ b' := by
  have h1 : (-1 : ℂ) ^ b' = (-1) ^ (b + c) := by
    rw [show b + c = b + c - b' + b' by ring, zpow_add₀ (by norm_num), h'.neg_one_zpow, one_mul]
  rw [h, h1, zpow_add₀ Complex.I_ne_zero, zpow_mul, zpow_add₀ (by norm_num)]
  simp only [zpow_ofNat, Complex.I_sq]
  ring

/-- The constant of a face, as a product over vertices and edges, in terms of loops and
derivatives. -/
theorem collapseConstant_eq (c : ℂ) (n k f E D p J : ℕ) {ext K loops : ℤ} (σ w v : ℤˣ)
    (h : loops + D = 1 + (E : ℤ) - (k + 1) - p + J) :
    c * (((n + 1 + f + f * (ext + 1) : ℤ).negOnePow : ℤ) : ℂ) * Complex.I * Complex.I ^ (k + 1) *
        (Complex.I ^ p * ((w : ℤ) : ℂ)) * ((-1) ^ (n + 1) * Complex.I) ^ E *
          (Complex.I ^ (J : ℤ) * ((v : ℤ) : ℂ))⁻¹ =
      c * (-Complex.I) ^ loops * ((-1) ^ (n + 1) * Complex.I) ^ D *
        ((σ * (K * (n * E - f) - ext * f).negOnePow * (n * (1 + E + D) : ℤ).negOnePow * w * v *
          (σ * ((n * E + f) * K).negOnePow) : ℤˣ) : ℤ) := by
  have hI := Complex.I_ne_zero
  have h1 : (-1 : ℂ) ≠ 0 := by norm_num
  have hσ : ∀ a b d : ℤˣ, σ * a * b * w * v * (σ * d) = a * b * d * w * v := fun a b d => by
    rw [show σ * a * b * w * v * (σ * d) = σ * σ * (a * b * d * w * v) by ac_rfl,
      Int.units_mul_self, one_mul]
  have hv : (((v : ℤ) : ℂ))⁻¹ = ((v : ℤ) : ℂ) := inv_eq_of_mul_eq_one_right (by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one])
  have hpow : ∀ j : ℕ, ((-1) ^ (n + 1) * Complex.I) ^ j =
      Complex.I ^ (j : ℤ) * (-1) ^ (((n + 1) * j : ℕ) : ℤ) := fun j => by
    rw [mul_pow, ← pow_mul, zpow_natCast, zpow_natCast, mul_comm]
  have hneg : (-Complex.I) ^ loops = Complex.I ^ loops * (-1) ^ loops := by
    rw [← mul_zpow, mul_neg_one]
  have key := I_zpow_mul_neg_one_zpow
    (a := 1 + ((k + 1 : ℕ) : ℤ) + p + E - J) (a' := loops + D) (c := 1 + k + p - J)
    (b := n + 1 + f + f * (ext + 1) + ((n + 1) * E : ℕ))
    (b' := loops + (((n + 1) * D : ℕ) : ℤ) + (K * (n * E - f) - ext * f) +
      (n * (1 + E + D)) + (n * E + f) * K)
    (by push_cast; linear_combination -h)
    ⟨f + 1 + f * ext + k + p - J - n * D - n * E * K, by push_cast; linear_combination -h⟩
  simp only [zpow_add₀ hI, zpow_sub₀ hI, zpow_add₀ h1, zpow_one] at key
  rw [hσ]
  simp only [Units.val_mul, Int.cast_mul, Int.cast_negOnePow, hpow, hneg, mul_inv, hv,
    zpow_add₀ h1]
  simp only [zpow_natCast, zpow_one, div_eq_mul_inv] at key ⊢
  linear_combination (c * ((w : ℤ) : ℂ) * ((v : ℤ) : ℂ)) * key

/-- The constant of a boundary vertex. -/
theorem blockConstant_eq (n : ℕ) (inA : Bool) (p : ℕ) :
    blockConstant n inA p = Complex.I ^ (p : ℤ) * ((wordSign n inA p : ℤ) : ℂ) := by
  rw [blockConstant, wordSign, Int.cast_negOnePow, zpow_natCast]
  cases inA
  · simp only [Bool.false_eq_true, if_false]
    rw [mul_pow, ← pow_mul, mul_comm (_ ^ _) (Complex.I ^ p), mul_assoc, ← pow_add, ← zpow_natCast]
    congr 2
    push_cast
    ring
  · simp only [if_true]
    rw [← zpow_natCast (-1 : ℂ)]
    congr 2
    push_cast
    ring

section Count

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} {V : BFLikeTheory n M (1 : ι → ℤ)} {inA : Bool}
  {k m : ℕ} {I : Fin m → List ι} (Γ : CollapsingGraph V inA k I)

/-- One end of an edge is in the bulk. -/
theorem CollapsingGraph.not_isRight_and_isRight {e : _ × _} (he : e ∈ Γ.edges) :
    ¬(e.1.isRight = true ∧ e.2.isRight = true) := by
  have hf := Γ.field_partner (FeynmanGraph.partner_of_mem_edges he).1
  rcases e with ⟨h | h, h' | h'⟩ <;> simp
  cases inA <;> simp [FeynmanGraph.HalfEdge.field] at hf

/-- The number of letters of the composite fields. -/
theorem CollapsingGraph.sum_length :
    ∑ b, (I b).length + Γ.edges.countP (fun e => e.1.isLeft && e.2.isLeft) =
      Γ.edges.length + Γ.leaves.countP (·.isRight) := by
  have h : _ = ∑ b, (I b).length := Γ.countP_isRight_halfEdges
  have he := countP_flatMap_pair (fun h => h.isRight) fun e he => Γ.not_isRight_and_isRight he
  rw [Γ.halfEdges_perm.countP_eq, List.countP_append] at h
  simp only [Sum.bnot_isRight] at he
  omega

/-- **The power of `ħ` of a collapsing subgraph.** -/
theorem CollapsingGraph.loops_add_derivatives :
    Γ.loops + Γ.derivatives =
      1 + (Γ.edges.length : ℤ) - (k + 1) - (∑ b, ((I b).length : ℤ)) + Γ.word.length := by
  have h := Γ.sum_length
  have hl : Γ.word.length = Γ.derivatives + Γ.leaves.countP (·.isRight) := by
    rw [CollapsingGraph.word, List.length_map, CollapsingGraph.derivatives,
      List.length_eq_countP_add_countP (·.isLeft)]
    simp
  rw [CollapsingGraph.loops, ← Nat.cast_sum]
  omega

end Count

section Scalar

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N} {V : BFLikeTheory n M (1 : ι → ℤ)} {inA : Bool}
  {S : List (G.variables ι).Point} {k : ℕ} (Γ : CollapsingGraph V inA k (blockWord S))

/-- **The constant of a face is that of the Feynman rules**, up to signs. -/
theorem collapseScalar_eq (hS : IsOnPart G inA S) :
    collapseScalar V.toInteraction G inA Γ.monomial S Γ.partner =
      constantCoefficient (((k + 1).factorial : ℂ)⁻¹ * (-Complex.I) ^ Γ.loops *
        ((-1) ^ (n + 1) * Complex.I) ^ Γ.derivatives *
          ((Γ.sign * (sortingSign (actionOrder V.toInteraction G Γ.monomial S
              (collapsedRank V.toInteraction G Γ.monomial S Γ.partner HalfEdge.position)) *
            ((n * Γ.edges.length + Γ.fibreDim : ℤ) *
              ∑ b, compositeDegree n inA (blockWord S b).length).negOnePow) : ℤˣ) : ℤ))
        (Γ.loops + Γ.derivatives) := by
  have hprod : ∏ b, blockConstant n (blockAt G S b).1 (blockAt G S b).2.length =
      Complex.I ^ (∑ b, (blockWord S b).length) *
        (((∏ b, wordSign n inA (blockWord S b).length : ℤˣ) : ℤ) : ℂ) := by
    simp only [blockAt_fst hS, blockConstant_eq, zpow_natCast, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Units.coe_prod, Int.cast_prod]
  have hloops := Γ.loops_add_derivatives
  refine congrArg₂ constantCoefficient ?_ ?_
  · have h := collapseConstant_eq ((k + 1).factorial : ℂ)⁻¹ n k Γ.fibreDim Γ.edges.length
      Γ.derivatives (∑ b, (blockWord S b).length) Γ.word.length
      (ext := (Γ.leaves.map fun h => fieldDegree n h.field).sum)
      (K := ∑ b, compositeDegree n inA (blockWord S b).length)
      (sortingSign (actionOrder V.toInteraction G Γ.monomial S
        (collapsedRank V.toInteraction G Γ.monomial S Γ.partner HalfEdge.position)))
      (∏ b, wordSign n inA (blockWord S b).length) (wordSign n inA Γ.word.length)
      (by rw [hloops]; push_cast; ring)
    rw [← blockConstant_eq, ← hprod, ← sign_eq Γ hS] at h
    refine Eq.trans ?_ h
    have hext : ((externalInsertions V.toInteraction G Γ.monomial S Γ.partner).map
        fun h => fieldDegree n h.field).sum =
          (Γ.leaves.map fun h => fieldDegree n h.field).sum := by
      rw [leaves_eq Γ]
      exact congrArg List.sum (List.map_congr_left fun h _ =>
        congrArg (fieldDegree n) (field_toInsertion hS h))
    rw [word_eq Γ hS, length_edges Γ hS, hext, CollapsingGraph.fibreDim]
    push_cast
    refine congrArg (fun a : ℤ => _ * ((a.negOnePow : ℤ) : ℂ) * _ * _ * _ * _ * _) ?_
    ring
  · rw [hloops, word_eq Γ hS, length_edges Γ hS]

end Scalar

end FieldTheoryResults.BVBFV
