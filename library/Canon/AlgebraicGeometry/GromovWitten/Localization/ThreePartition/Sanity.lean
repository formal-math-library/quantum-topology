import Canon.AlgebraicGeometry.GromovWitten.Localization.Sanity
import Canon.AlgebraicGeometry.GromovWitten.Localization.ThreePartition
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# Tests for three-partition Hodge integrals
-/

noncomputable section

namespace FurtherTheory.ThreePartitionSanity

open Finset GromovWitten

variable {K : Type*} [Field K] [Algebra ℚ K]

/-! ### Values -/

/-- The parts of diagrams given by their rows. -/
theorem partFlags_ofRowLens (r : Fin 3 → List ℕ) (hr : ∀ i, (r i).SortedGE)
    (h : ∀ i, ∀ d ∈ r i, 0 < d) :
    partFlags (fun i => YoungDiagram.ofRowLens (r i) (hr i)) =
      (List.finRange 3).flatMap fun i => (r i).map (Prod.mk i) := by
  simp only [partFlags, YoungDiagram.rowLens_ofRowLens_eq_self (h _)]

/-- The integral from the list of the parts. -/
theorem eq_of_partFlags {I : {I : K // I ^ 2 = -1}} {g : ℕ} {w : Fin 3 → K}
    {μ : Fin 3 → YoungDiagram} {L : List (Fin 3 × ℕ)} (h : partFlags μ = L) :
    threePartitionHodgeIntegral I g w μ =
      (-I : K) ^ L.length / ((∏ p ∈ L.toFinset, (L.count p).factorial : ℕ) : K) *
        (L.map (legFactor w)).prod *
        vertexContribution g w fun j : Fin L.length => (w L[j].1, L[j].2) := by
  subst h
  rfl

/-- **One part** `d` on the first axis, genus zero:
`-√-1 / d² * ∏ (d w₁ + b w₀) / ((d - 1)! w₀ ^ (d - 1))`, the product over `1 ≤ b < d`. -/
theorem one_part (I : {I : K // I ^ 2 = -1}) (w : Fin 3 → K) (hw : w 0 ≠ 0) {d : ℕ} (hd : 0 < d) :
    threePartitionHodgeIntegral I 0 w (fun i => YoungDiagram.ofRowLens (![[d], [], []] i)
      (by fin_cases i <;> exact List.Pairwise.sortedGE (by simp))) =
      (-I : K) / (d : K) ^ 2 * ((∏ b ∈ Icc 1 (d - 1), ((d : K) * w 1 + (b : K) * w 0)) /
        (((d - 1).factorial : K) * w 0 ^ (d - 1))) := by
  have := algebraRat.charZero K
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  rw [eq_of_partFlags (L := [(0, d)])]
  · simp [legFactor, vertexContribution, mul_comm _ (w 0)]
    field_simp
  · rw [partFlags_ofRowLens _ _ (by simpa [Fin.forall_fin_succ] using hd)]
    simp [List.finRange_succ]

/-- The part two at the weights `(1, 2, -3)`: `-5 √-1 / 4`, the second weight counting. -/
theorem part_two : threePartitionHodgeIntegral ⟨Complex.I, Complex.I_sq⟩ 0 ![1, 2, -3] (fun i =>
    YoungDiagram.ofRowLens (![[2], [], []] i) (by fin_cases i <;> decide)) =
      -5 * Complex.I / 4 := by
  rw [one_part _ _ one_ne_zero two_pos]
  norm_num
  ring

/-- **Two equal parts** on the first axis, genus zero: they have one non-trivial automorphism. -/
theorem two_boxes (w : Fin 3 → ℂ) (hw : w 0 ≠ 0) :
    threePartitionHodgeIntegral ⟨Complex.I, Complex.I_sq⟩ 0 w (fun i =>
      YoungDiagram.ofRowLens (![[1, 1], [], []] i) (by fin_cases i <;> decide)) =
      -(w 1 * w 2) / (4 * w 0 ^ 2) := by
  rw [eq_of_partFlags (L := [(0, 1), (0, 1)])]
  · simp [legFactor, vertexContribution, Fin.prod_univ_three, Fin.sum_univ_two]
    field_simp
    simp
    ring
  · rw [partFlags_ofRowLens _ _ (by decide)]
    decide

/-- **One box on each axis**, genus zero: the value is `√-1`, at any weights. -/
theorem three_boxes (w : Fin 3 → ℂ) (hw : ∀ i, w i ≠ 0) :
    threePartitionHodgeIntegral ⟨Complex.I, Complex.I_sq⟩ 0 w
      (fun _ => YoungDiagram.ofRowLens [1] (by decide)) = Complex.I := by
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  rw [eq_of_partFlags (L := [(0, 1), (1, 1), (2, 1)]),
    LocalizationSanity.vertex_genus_zero w (by decide)
      fun j => ⟨hw _, by fin_cases j <;> simp⟩]
  · simp [legFactor, Fin.prod_univ_three]
    field_simp
    simp [pow_succ]
  · rw [partFlags_ofRowLens (fun _ => [1]) _ (by decide)]
    decide

/-- **One box in genus one**: `-√-1 / 24`, at weights with sum zero. -/
theorem genus_one_box (I : {I : K // I ^ 2 = -1}) (w : Fin 3 → K) (hw : w 0 ≠ 0)
    (h : w 0 + w 1 + w 2 = 0) :
    threePartitionHodgeIntegral I 1 w (fun i => YoungDiagram.ofRowLens (![[1], [], []] i)
      (by fin_cases i <;> decide)) = (-I : K) / 24 := by
  rw [eq_of_partFlags (L := [(0, 1)])]
  · have e := LocalizationSanity.vertex_genus_one w (w 0) 1
    have h2 : w 2 = -w 0 - w 1 := by linear_combination h
    rw [show (fun j : Fin [((0 : Fin 3), 1)].length => (w [((0 : Fin 3), 1)][j].1,
      [((0 : Fin 3), 1)][j].2)) = ![(w 0, 1)] by funext j; fin_cases j; rfl, e]
    simp [legFactor, h2]
    field_simp
    ring
  · rw [partFlags_ofRowLens _ _ (by decide)]
    decide

/-! ### The formula of the source -/

/-- The parts are positive. -/
theorem partFlags_pos (μ : Fin 3 → YoungDiagram) (j : Fin (partFlags μ).length) :
    0 < (partFlags μ)[j].2 := by
  have h : (partFlags μ)[j] ∈ partFlags μ := List.getElem_mem _
  obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
  obtain ⟨d, hd, h⟩ := List.mem_map.1 h
  rw [← h]
  exact YoungDiagram.pos_of_mem_rowLens _ _ hd

/-- **The integral as the source writes it**, for a stable curve. -/
theorem eq_integral (I : {I : K // I ^ 2 = -1}) (g : ℕ) (w : Fin 3 → K) (μ : Fin 3 → YoungDiagram)
    (hs : 2 < 2 * g + (partFlags μ).length) :
    threePartitionHodgeIntegral I g w μ =
      (-I : K) ^ (partFlags μ).length /
          ((∏ p ∈ (partFlags μ).toFinset, ((partFlags μ).count p).factorial : ℕ) : K) *
        ((partFlags μ).map (legFactor w)).prod *
        ((∏ i, w i) ^ (((partFlags μ).length : ℤ) - 1) *
          ∑ k : Fin (partFlags μ).length → Fin (3 * g + (partFlags μ).length + 1),
            (∏ j, ((partFlags μ)[j].2 : K) ^ (k j : ℕ) /
                w (partFlags μ)[j].1 ^ ((k j : ℕ) + 2)) *
              hodgeIntegral g (univ.val.map fun j => (k j : ℕ))
                (∏ i, dualHodgePolynomial g (w i))) := by
  rw [threePartitionHodgeIntegral, vertexContribution, if_neg (by omega), if_neg (by omega)]

/-- The factor `|Aut μ|` counts the permutations that keep axes and parts. -/
theorem card_automorphisms (L : List (Fin 3 × ℕ)) :
    Nat.card {e : Equiv.Perm (Fin L.length) //
      (fun j => L[j].1) ∘ e = (fun j => L[j].1) ∧ (fun j => L[j].2) ∘ e = fun j => L[j].2} =
      ∏ p ∈ L.toFinset, (L.count p).factorial := by
  let f : Fin L.length → Fin 3 × ℕ := fun j => L[j]
  have hf : univ.val.map f = L := by
    rw [Fin.univ_val_map]
    exact congrArg _ List.ofFn_getElem
  have h : ∀ e : Equiv.Perm (Fin L.length), ((fun j => L[j].1) ∘ e = (fun j => L[j].1) ∧
      (fun j => L[j].2) ∘ e = fun j => L[j].2) ↔ f ∘ e = f := fun e => by
    simp [funext_iff, f, Prod.ext_iff, forall_and]
  simp only [h]
  rw [Nat.card_eq_fintype_card, DomMulAct.stabilizer_card']
  refine Finset.prod_congr ?_ fun p _ => ?_
  · ext p
    simp [f, List.mem_iff_getElem, Fin.exists_iff]
  · have hc : L.count p = Multiset.count p L := by
      rw [Multiset.coe_count]
      congr 1
      exact lawful_beq_subsingleton ..
    rw [hc, ← hf, Multiset.count_map, Fintype.card_subtype, Finset.card_def, Finset.filter_val]
    simp only [eq_comm]

/-- **The integral from a numbering of the parts**, the automorphisms being permutations of the
numbers. -/
theorem eq_listing (I : {I : K // I ^ 2 = -1}) (g : ℕ) (w : Fin 3 → K) (μ : Fin 3 → YoungDiagram) :
    threePartitionHodgeIntegral I g w μ =
      LocalizationSanity.threePartitionHodgeIntegral (I : K) g w
        (fun j : Fin (partFlags μ).length => (partFlags μ)[j].1) fun j => (partFlags μ)[j].2 := by
  rw [LocalizationSanity.threePartitionHodgeIntegral, card_automorphisms,
    threePartitionHodgeIntegral, ← Fin.prod_univ_fun_getElem]
  rfl

/-! ### Properties -/

/-- **Homogeneous of degree zero** in the weights. -/
theorem smul (I : {I : K // I ^ 2 = -1}) (g : ℕ) {w : Fin 3 → K} (hw : ∀ i, w i ≠ 0)
    (μ : Fin 3 → YoungDiagram) {c : K} (hc : c ≠ 0) :
    threePartitionHodgeIntegral I g (fun i => c * w i) μ =
      threePartitionHodgeIntegral I g w μ := by
  rw [eq_listing, eq_listing,
    LocalizationSanity.threePartitionHodgeIntegral_smul (I : K) g hw _ (partFlags_pos μ) hc]

/-- **The choice of the square root** of `-1` is undone by its `ℓ`-th power. -/
theorem pow_mul (I J : {I : K // I ^ 2 = -1}) (g : ℕ) (w : Fin 3 → K) (μ : Fin 3 → YoungDiagram) :
    (I : K) ^ (partFlags μ).length * threePartitionHodgeIntegral I g w μ =
      (J : K) ^ (partFlags μ).length * threePartitionHodgeIntegral J g w μ := by
  have h : ∀ (I : {I : K // I ^ 2 = -1}) (n : ℕ), (I : K) ^ n * (-I : K) ^ n = 1 := fun I n => by
    rw [← mul_pow, show (I : K) * -I = 1 by linear_combination -I.2, one_pow]
  simp only [threePartitionHodgeIntegral, div_eq_mul_inv, ← mul_assoc, h]

/-- The flags of a vertex may be listed from any place on. -/
theorem vertex_append_comm (g : ℕ) (w : Fin 3 → K) {α : Type*} (f : α → K × ℕ) (A B : List α) :
    vertexContribution g w (fun j : Fin (A ++ B).length => f (A ++ B)[j]) =
      vertexContribution g w (fun j : Fin (B ++ A).length => f (B ++ A)[j]) := by
  let e : Fin (A ++ B).length ≃ Fin (B ++ A).length :=
    (finCongr (List.length_append ..)).trans
      (finAddFlip.trans (finCongr (List.length_append ..).symm))
  rw [← vertexContribution_comp_equiv g w e]
  congr 1
  funext ⟨j, hj⟩
  congr 1
  by_cases h : j < A.length
  · have : e ⟨j, hj⟩ = ⟨B.length + j, by simp at hj ⊢; omega⟩ := by
      ext
      simp [e, finAddFlip_apply_mk_left h]
    simp only [this, Fin.getElem_fin]
    rw [List.getElem_append_left h, List.getElem_append_right (by omega)]
    simp
  · have h' : j < A.length + B.length := by simpa using hj
    have : e ⟨j, hj⟩ = ⟨j - A.length, by simp at hj ⊢; omega⟩ := by
      ext
      simp [e, finAddFlip_apply_mk_right (not_lt.1 h) h']
    simp only [this, Fin.getElem_fin]
    rw [List.getElem_append_right (not_lt.1 h), List.getElem_append_left]

/-- **Cyclic symmetry**: the partitions and the weights may be turned together. -/
theorem cyclic (I : {I : K // I ^ 2 = -1}) (g : ℕ) (w : Fin 3 → K) (μ : Fin 3 → YoungDiagram) :
    threePartitionHodgeIntegral I g (fun i => w (i + 1)) (fun i => μ (i + 1)) =
      threePartitionHodgeIntegral I g w μ := by
  let τ : Fin 3 × ℕ → Fin 3 × ℕ := fun p => (p.1 + 1, p.2)
  have hτ : Function.Injective τ := fun p q h => by
    simpa [τ, Prod.ext_iff] using h
  let V : List (Fin 3 × ℕ) → K := fun L =>
    vertexContribution g w fun j : Fin L.length => (w L[j].1, L[j].2)
  have hV : ∀ A B, V (A ++ B) = V (B ++ A) :=
    vertex_append_comm g w fun p : Fin 3 × ℕ => (w p.1, p.2)
  obtain ⟨L, L', hL, hL', hp, hv⟩ : ∃ L L', L = partFlags μ ∧
      L' = partFlags (fun i => μ (i + 1)) ∧ (L'.map τ).Perm L ∧ V (L'.map τ) = V L := by
    have hA : partFlags μ = (μ 0).rowLens.map (Prod.mk 0) ++
        ((μ 1).rowLens.map (Prod.mk 1) ++ (μ 2).rowLens.map (Prod.mk 2)) := by
      simp [partFlags, List.finRange_succ]
    have hB : (partFlags fun i => μ (i + 1)).map τ =
        ((μ 1).rowLens.map (Prod.mk 1) ++ (μ 2).rowLens.map (Prod.mk 2)) ++
          (μ 0).rowLens.map (Prod.mk 0) := by
      simp [partFlags, List.finRange_succ, τ, Function.comp_def]
    refine ⟨_, _, rfl, rfl, ?_⟩
    rw [hA, hB]
    exact ⟨List.perm_append_comm, hV _ _⟩
  let F : (Fin 3 → K) → List (Fin 3 × ℕ) → K := fun w L =>
    (-I : K) ^ L.length / ((∏ p ∈ L.toFinset, (L.count p).factorial : ℕ) : K) *
      (L.map (legFactor w)).prod *
      vertexContribution g w fun j : Fin L.length => (w L[j].1, L[j].2)
  change F (fun i => w (i + 1)) (partFlags fun i => μ (i + 1)) = F w (partFlags μ)
  rw [← hL, ← hL']
  simp only [F]
  have h1 : L'.length = L.length := by simpa using hp.length_eq
  have h2 : ∏ p ∈ L'.toFinset, (L'.count p).factorial =
      ∏ p ∈ L.toFinset, (L.count p).factorial := by
    rw [← List.toFinset_eq_of_perm _ _ hp,
      show (L'.map τ).toFinset = L'.toFinset.image τ by ext; simp, Finset.prod_image hτ.injOn]
    exact Finset.prod_congr rfl fun p _ => by
      rw [← hp.count_eq, List.count_map_of_injective _ _ hτ]
  have h3 : (L'.map (legFactor fun i => w (i + 1))).prod = (L.map (legFactor w)).prod := by
    rw [← (hp.map (legFactor w)).prod_eq, List.map_map]
    rfl
  have h4 : vertexContribution g (fun i => w (i + 1))
      (fun j : Fin L'.length => (w (L'[j].1 + 1), L'[j].2)) =
      vertexContribution g w (fun j : Fin L.length => (w L[j].1, L[j].2)) := by
    refine Eq.trans ?_ hv
    simp only [V]
    rw [← vertexContribution_comp_equiv g w (finCongr (List.length_map (as := L') τ).symm),
      ← LocalizationSanity.vertex_perm_axes g w (Equiv.addRight 1)]
    congr 1
    funext j
    simp [τ]
  rw [h4, h3, h2, h1]

end FurtherTheory.ThreePartitionSanity

end
