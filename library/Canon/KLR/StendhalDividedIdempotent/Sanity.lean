import Canon.KLR.StendhalDividedIdempotent
import Canon.Lemmas.KLR.StendhalDividedIdempotent

/-!
# Tests for `KLR.StendhalAlgebra.dividedIdem`

* The black blocks: the block `0` is the first `κ 0` entries, a middle block the entries
  between two neighbouring red strands, the last block what remains (`block_zero`,
  `block_succ`, `block_last`, `block_of_no_red`); written one after another the blocks are the
  sequence (`flatten_block`), so their weights add up to the weight of the sequence
  (`sum_divContent_block`).
* Values: `e(i, κ)` is the ordered product of the diagrams of the idempotents of the blocks
  (`dividedIdem_eq_prod`); the empty sequence gives the unit (`dividedIdem_nil`), and so does
  an entry of multiplicity `0`, which stands for no strand (`dividedIdem_single_zero`).
* Property: `e(i, κ)` is an idempotent (`dividedIdem_mul_self`).
* Link: if all multiplicities are `1`, `e(i, κ)` is the idempotent of the Stendhal triple
  `(i, κ)` (`dividedIdem_eq_idem_of_forall_eq_one`).
* Examples with one red strand: two black strands with labels `0`, `1` and the red strand
  between them (`dividedIdem_two_labels_example`); one black strand on the left or on the right
  of the red strand (`dividedIdem_black_red_example`, `dividedIdem_red_black_example`); the
  block `0^(2)` on the left of the red strand, where `e(i, κ)` is a dot times a crossing
  (`dividedIdem_square_example`).
* Non-examples: for the block `0^(2)` the element is not zero and not the idempotent of a
  Stendhal triple (`dividedIdem_square_ne_example`); `e(i, κ)` is not the unit in general
  (`dividedIdem_ne_one_example`).
-/

namespace KLR.StendhalAlgebra.DividedIdemSanity

universe u v

open KLRAlgebra (Seq lo hi divContent dividedSeqIdem)

open ofTensorKLR dividedIdem

open scoped TensorProduct

section General

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ)

/-- Value. The block `i₀` on the left of the first red strand has the first `κ 0` entries. -/
theorem block_zero (w : List (I × ℕ)) (κ : Fin (l + 1) →o Fin (w.length + 1)) :
    block w κ 0 = w.take (κ 0) := by
  simp [block]

/-- Value. The block between the red strands `m` and `m + 1` has the entries number
`κ m, …, κ (m + 1) - 1`: the first `κ (m + 1)` entries without the first `κ m`. -/
theorem block_succ (w : List (I × ℕ)) (κ : Fin (l + 1) →o Fin (w.length + 1))
    (m : Fin l) :
    block w κ m.succ.castSucc = (w.take (κ m.succ)).drop (κ m.castSucc) := by
  have h1 : ((m.succ.castSucc : Fin (l + 2)) : ℕ) < l + 1 := by simp
  have h2 : ¬ ((m.succ.castSucc : Fin (l + 2)) : ℕ) = 0 := by simp
  unfold block
  rw [dif_pos h1, dif_neg h2]
  rfl

/-- Value. The block `i_ℓ` on the right of the last red strand has the entries that remain
after the first `κ ℓ`. -/
theorem block_last (w : List (I × ℕ)) (κ : Fin (l + 1) →o Fin (w.length + 1)) :
    block w κ (Fin.last (l + 1)) = w.drop (κ (Fin.last l)) := by
  have h1 : ¬ ((Fin.last (l + 1) : Fin (l + 2)) : ℕ) < l + 1 := by simp
  have h2 : ¬ ((Fin.last (l + 1) : Fin (l + 2)) : ℕ) = 0 := by simp
  unfold block
  rw [dif_neg h1, dif_neg h2, List.take_length]
  rfl

/-- Value. Without red strands the only block is the sequence. -/
theorem block_of_no_red (w : List (I × ℕ)) (κ : Fin 0 →o Fin (w.length + 1)) :
    block w κ 0 = w := by
  simp [block]

/-- Property. The black blocks `i₀, …, i_ℓ`, written one after another, are the sequence
`i`. -/
theorem flatten_block (w : List (I × ℕ)) (κ : Fin l →o Fin (w.length + 1)) :
    (List.ofFn (block w κ)).flatten = w :=
  List.flatten_ofFn_of_cut w κ (block w κ) fun _ => rfl

/-- Property. The weights `ν₀, …, ν_ℓ` of the black blocks add up to the weight of the
sequence, so `e(i, κ)` lies in the block of `T̃^λ` whose black strands carry the labels of the
sequence. -/
theorem sum_divContent_block (w : List (I × ℕ)) (κ : Fin l →o Fin (w.length + 1)) :
    ∑ j, divContent (block w κ j) = divContent w := by
  have h := congrArg divContent (flatten_block w κ)
  rw [KLRAlgebra.divContent_flatten, List.map_ofFn, List.sum_ofFn] at h
  exact h

/-- Value. `e(i, κ)` is the product, from the left to the right, of the diagrams of the
idempotents `e(i_j)` of the black blocks, each drawn on the strands of its block. -/
theorem dividedIdem_eq_prod (w : List (I × ℕ)) (κ : Fin l →o Fin (w.length + 1)) :
    dividedIdem Q lam w κ = (List.ofFn fun j =>
      segmentHom Q lam (fun j => divContent (block w κ j)) j
        (dividedSeqIdem Q (block w κ j))).prod :=
  ofTensorKLR_tprod Q lam _ _

/-- Property. `e(i, κ)` is an idempotent. -/
theorem dividedIdem_mul_self (w : List (I × ℕ)) (κ : Fin l →o Fin (w.length + 1)) :
    dividedIdem Q lam w κ * dividedIdem Q lam w κ = dividedIdem Q lam w κ :=
  ofTensorKLR_tprod_mul_self Q lam _ _ fun _ => KLRAlgebra.dividedSeqIdem_mul_self Q _

/-- Value. For the empty sequence, with no black strands, `e(i, κ)` is the unit. -/
theorem dividedIdem_nil (κ : Fin l →o Fin (([] : List (I × ℕ)).length + 1)) :
    dividedIdem Q lam [] κ = 1 := by
  have hb : ∀ j, block ([] : List (I × ℕ)) κ j = [] := fun j => by simp [block]
  have h1 := tprod_dividedSeqIdem_of_forall_single Q (block ([] : List (I × ℕ)) κ)
    fun j => Or.inl (hb j)
  change ofTensorKLR Q lam _ (PiTensorProduct.tprod k fun j =>
    dividedSeqIdem Q (block ([] : List (I × ℕ)) κ j)) = 1
  rw [h1]
  exact ofTensorKLR_one_of_forall_eq_zero Q lam _ fun j => by rw [hb j]; rfl

/-- Value. An entry of multiplicity `0` stands for no strand: for the sequence `i^(0)` the
element `e(i, κ)` is the unit. -/
theorem dividedIdem_single_zero (i : I) (κ : Fin l →o Fin ([(i, 0)].length + 1)) :
    dividedIdem Q lam [(i, 0)] κ = 1 := by
  have hb : ∀ j, block [(i, 0)] κ j = [] ∨ block [(i, 0)] κ j = [(i, 0)] := fun j =>
    List.sublist_singleton.1 ((List.drop_sublist _ _).trans (List.take_sublist _ _))
  have h1 : ∀ j, dividedSeqIdem Q (block [(i, 0)] κ j) = 1 := fun j => by
    rcases hb j with h | h <;> rw [h]
    · rfl
    · exact KLRAlgebra.dividedSeqIdem_single_zero Q i
  have h2 : ∀ j, divContent (block [(i, 0)] κ j) = 0 := fun j => by
    rcases hb j with h | h <;> rw [h]
    · rfl
    · exact (add_zero _).trans (zero_nsmul _)
  change ofTensorKLR Q lam _ (PiTensorProduct.tprod k fun j =>
    dividedSeqIdem Q (block [(i, 0)] κ j)) = 1
  rw [funext h1]
  exact ofTensorKLR_one_of_forall_eq_zero Q lam _ h2

/-- Link. If all multiplicities are `1`, then `e(i, κ)` is the idempotent `e(s)` of the
Stendhal triple `s = (i, κ)`: its black strands carry the entries of the sequence, in their
order, and its `m`-th red strand has `κ m` black strands on its left. -/
theorem dividedIdem_eq_idem_of_forall_eq_one (w : List (I × ℕ))
    (κ : Fin l →o Fin (w.length + 1)) (hw : ∀ p ∈ w, p.2 = 1) :
    ∃ s : StendhalTriple lam (∑ j, divContent (block w κ j)),
      (∀ m, (s.kappa m : ℕ) = κ m) ∧ List.ofFn s.seq.1 = w.map Prod.fst ∧
        dividedIdem Q lam w κ = idem Q lam s :=
  exists_ofTensorKLR_tprod_dividedSeqIdem_eq_idem Q lam w κ hw (block w κ)
    fun _ => rfl

end General

section Examples

/-- Example. Two black strands with labels `0`, `1`, each of multiplicity `1`, and one red
strand with one entry on its left, over the rationals: `e(i, κ)` is the idempotent of the
Stendhal triple with the labels `0`, `1` and the red strand between the two black strands. -/
theorem dividedIdem_two_labels_example :
    ∃ s : StendhalTriple (fun _ _ => 1 : Fin 1 → Fin 2 → ℕ)
        (∑ j, divContent (block [((0 : Fin 2), 1), (1, 1)] (OrderHom.const (Fin 1) 1) j)),
      (∀ c, (s.seq c : ℕ) = c) ∧ (s.kappa 0 : ℕ) = 1 ∧
        dividedIdem (fun i j => if i = j then 0 else (1 : MvPolynomial (Fin 2) ℚ)) (fun _ _ => 1)
          [((0 : Fin 2), 1), (1, 1)] (OrderHom.const (Fin 1) 1) = idem _ _ s := by
  let w : List (Fin 2 × ℕ) := [(0, 1), (1, 1)]
  let κ : Fin 1 →o Fin (w.length + 1) := OrderHom.const (Fin 1) 1
  let ν : Fin 2 → Multiset (Fin 2) := fun j => divContent (block w κ j)
  let lam : Fin 1 → Fin 2 → ℕ := fun _ _ => 1
  let s : StendhalTriple lam (∑ j, ν j) :=
    ⟨⟨fun c => if (c : ℕ) = 0 then 0 else 1, by decide⟩, ⟨fun _ => ⟨1, by decide⟩, monotone_const⟩⟩
  have hs : s ∈ splitTriples lam ν :=
    mem_splitTriples.2 ⟨fun m => by fin_cases m; decide, fun j => by fin_cases j <;> decide⟩
  have hν : ∀ j, ∀ x ∈ ν j, ∀ y ∈ ν j, x = y := by decide
  refine ⟨s, by decide, rfl, ?_⟩
  refine (ofTensorKLR_tprod_dividedSeqIdem_of_forall_single _ lam (block w κ)
    (by decide)).trans ?_
  exact Finset.sum_eq_single_of_mem s hs fun t ht hts =>
    absurd (eq_of_mem_splitTriples hs ht fun j a =>
      hν j _ ((isBlock_splitTriples lam ν j).seq_blockPos_mem ht a) _
        ((isBlock_splitTriples lam ν j).seq_blockPos_mem hs a)) hts

/-- Example. One black strand of multiplicity `1` and one red strand with the entry on its
left, over the rationals: `e(i, κ)` is the idempotent of the Stendhal triple whose red strand
has one black strand on its left. -/
theorem dividedIdem_black_red_example :
    ∃ s : StendhalTriple (fun _ _ => 1 : Fin 1 → Fin 1 → ℕ)
        (∑ j, divContent (block [((0 : Fin 1), 1)] (OrderHom.const (Fin 1) 1) j)),
      (s.kappa 0 : ℕ) = 1 ∧
        dividedIdem (fun _ _ => (0 : MvPolynomial (Fin 2) ℚ)) (fun _ _ => 1)
          [((0 : Fin 1), 1)] (OrderHom.const (Fin 1) 1) = idem _ _ s := by
  let w : List (Fin 1 × ℕ) := [(0, 1)]
  let κ : Fin 1 →o Fin (w.length + 1) := OrderHom.const (Fin 1) 1
  let ν : Fin 2 → Multiset (Fin 1) := fun j => divContent (block w κ j)
  let lam : Fin 1 → Fin 1 → ℕ := fun _ _ => 1
  let s : StendhalTriple lam (∑ j, ν j) :=
    ⟨⟨fun _ => 0, by decide⟩, ⟨fun _ => ⟨1, by decide⟩, monotone_const⟩⟩
  have hs : s ∈ splitTriples lam ν :=
    mem_splitTriples.2 ⟨fun m => by fin_cases m; decide, fun j => by fin_cases j <;> decide⟩
  refine ⟨s, rfl, ?_⟩
  refine (ofTensorKLR_tprod_dividedSeqIdem_of_forall_single _ lam (block w κ)
    (by decide)).trans ?_
  exact Finset.sum_eq_single_of_mem s hs fun t ht hts =>
    absurd (eq_of_mem_splitTriples hs ht fun j a => Subsingleton.elim _ _) hts

/-- Example. One black strand of multiplicity `1` and one red strand with no entry on its
left, over the rationals: `e(i, κ)` is the idempotent of the Stendhal triple whose red strand
has no black strand on its left. -/
theorem dividedIdem_red_black_example :
    ∃ s : StendhalTriple (fun _ _ => 1 : Fin 1 → Fin 1 → ℕ)
        (∑ j, divContent (block [((0 : Fin 1), 1)] (OrderHom.const (Fin 1) 0) j)),
      (s.kappa 0 : ℕ) = 0 ∧
        dividedIdem (fun _ _ => (0 : MvPolynomial (Fin 2) ℚ)) (fun _ _ => 1)
          [((0 : Fin 1), 1)] (OrderHom.const (Fin 1) 0) = idem _ _ s := by
  let w : List (Fin 1 × ℕ) := [(0, 1)]
  let κ : Fin 1 →o Fin (w.length + 1) := OrderHom.const (Fin 1) 0
  let ν : Fin 2 → Multiset (Fin 1) := fun j => divContent (block w κ j)
  let lam : Fin 1 → Fin 1 → ℕ := fun _ _ => 1
  let s : StendhalTriple lam (∑ j, ν j) :=
    ⟨⟨fun _ => 0, by decide⟩, ⟨fun _ => ⟨0, by decide⟩, monotone_const⟩⟩
  have hs : s ∈ splitTriples lam ν :=
    mem_splitTriples.2 ⟨fun m => by fin_cases m; decide, fun j => by fin_cases j <;> decide⟩
  refine ⟨s, rfl, ?_⟩
  refine (ofTensorKLR_tprod_dividedSeqIdem_of_forall_single _ lam (block w κ)
    (by decide)).trans ?_
  exact Finset.sum_eq_single_of_mem s hs fun t ht hts =>
    absurd (eq_of_mem_splitTriples hs ht fun j a => Subsingleton.elim _ _) hts

/-- Example. The divided power `0^(2)`, two black strands of one colour, and one red strand
with the entry on its left, over the rationals: `e(i, κ)` is the idempotent `x_1 τ_1` of the
nilHecke ring drawn on the left of the red strand, a dot on the first black strand times the
crossing of the two black strands. -/
theorem dividedIdem_square_example :
    ∃ (s : StendhalTriple (fun _ _ => 1 : Fin 1 → Fin 1 → ℕ)
        (∑ j, divContent (block [((0 : Fin 1), 2)] (OrderHom.const (Fin 1) 1) j)))
      (a : Fin (Multiset.card
        (∑ j, divContent (block [((0 : Fin 1), 2)] (OrderHom.const (Fin 1) 1) j)) - 1))
      (h : s.Adjacent a), (s.kappa 0 : ℕ) = 2 ∧
        dividedIdem (fun _ _ => (0 : MvPolynomial (Fin 2) ℚ)) (fun _ _ => 1)
          [((0 : Fin 1), 2)] (OrderHom.const (Fin 1) 1) = dot _ _ (lo a) s * cross _ _ a s h := by
  let w : List (Fin 1 × ℕ) := [(0, 2)]
  let κ : Fin 1 →o Fin (w.length + 1) := OrderHom.const (Fin 1) 1
  let ν : Fin 2 → Multiset (Fin 1) := fun j => divContent (block w κ j)
  let lam : Fin 1 → Fin 1 → ℕ := fun _ _ => 1
  let s : StendhalTriple lam (∑ j, ν j) :=
    ⟨⟨fun _ => 0, by decide⟩, ⟨fun _ => ⟨2, by decide⟩, monotone_const⟩⟩
  have h : s.Adjacent ⟨0, by decide⟩ := by decide
  exact ⟨s, ⟨0, by decide⟩, h, rfl,
    ofTensorKLR_tprod_dividedSeqIdem_square _ lam (block w κ) rfl rfl s _ h rfl⟩

/-- Non-example. For the divided power `0^(2)` on the left of one red strand, over the
rationals, `e(i, κ)` is not zero and is not the idempotent of a Stendhal triple: the
multiplicities matter. -/
theorem dividedIdem_square_ne_example :
    dividedIdem (fun _ _ => (0 : MvPolynomial (Fin 2) ℚ)) (fun _ _ => 1 : Fin 1 → Fin 1 → ℕ)
        [((0 : Fin 1), 2)] (OrderHom.const (Fin 1) 1) ≠ 0 ∧
      ∀ s, dividedIdem (fun _ _ => (0 : MvPolynomial (Fin 2) ℚ)) (fun _ _ => 1 : Fin 1 → Fin 1 → ℕ)
        [((0 : Fin 1), 2)] (OrderHom.const (Fin 1) 1) ≠ idem _ _ s := by
  obtain ⟨s₀, a, h, -, hval⟩ := dividedIdem_square_example
  have hN : (2 : ℕ) • ({0} : Multiset (Fin 1)) =
      ∑ j, divContent (block [((0 : Fin 1), 2)] (OrderHom.const (Fin 1) 1) j) := by
    decide
  refine ⟨fun e => ?_, fun s e => ?_⟩
  · exact sum_idem_ne_dot_lo_mul_cross _ _ 0 hN ∅ a s₀ h
      (by rw [Finset.sum_empty, ← hval, e])
  · exact sum_idem_ne_dot_lo_mul_cross _ _ 0 hN {s} a s₀ h
      (by rw [Finset.sum_singleton, ← hval, e])

/-- Non-example. `e(i, κ)` is not the unit in general: for one black strand on the left of one
red strand, over the rationals, it is not the unit of `T̃^λ`, which has also the idempotent
of the triple with the black strand on the right. -/
theorem dividedIdem_ne_one_example :
    dividedIdem (fun _ _ => (0 : MvPolynomial (Fin 2) ℚ)) (fun _ _ => 1 : Fin 1 → Fin 1 → ℕ)
      [((0 : Fin 1), 1)] (OrderHom.const (Fin 1) 1) ≠ 1 := by
  let w : List (Fin 1 × ℕ) := [(0, 1)]
  let κ : Fin 1 →o Fin (w.length + 1) := OrderHom.const (Fin 1) 1
  let ν : Fin 2 → Multiset (Fin 1) := fun j => divContent (block w κ j)
  let lam : Fin 1 → Fin 1 → ℕ := fun _ _ => 1
  let Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) ℚ := fun _ _ => 0
  let t : StendhalTriple lam (∑ j, ν j) :=
    ⟨⟨fun _ => 0, by decide⟩, ⟨fun _ => ⟨0, by decide⟩, monotone_const⟩⟩
  obtain ⟨s, hs, hval⟩ := dividedIdem_black_red_example
  intro e
  have hst : s ≠ t := fun h => absurd (h ▸ hs : (t.kappa 0 : ℕ) = 1) (by decide)
  have h1 : idem Q lam s * idem Q lam t = 0 := idem_mul_idem_of_ne Q lam hst
  rw [← hval, e, one_mul] at h1
  exact idem_ne_zero_of_nodup Q lam (by decide)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) t h1

end Examples

end KLR.StendhalAlgebra.DividedIdemSanity
