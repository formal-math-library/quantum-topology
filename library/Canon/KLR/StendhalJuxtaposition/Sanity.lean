import Canon.KLR.StendhalJuxtaposition
import Canon.Lemmas.KLR.StendhalJuxtaposition
import Canon.Lemmas.KLR.OneRedNonzero
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for `KLR.StendhalAlgebra.ofTensorKLR`

* Values, as in the source: a pure tensor goes to the ordered product of the diagrams of its
  factors (`ofTensorKLR_pure`); a tensor of idempotents goes to the idempotent of the triple
  with these labels (`ofTensorKLR_idempotents`), in which the sequences of labels stand one
  after the other with the red strands between them (`ofTensorKLR_idempotents_concat`); an
  idempotent, a dot or a crossing of one factor goes to the idempotents, the dots or the
  crossings on the strands of that factor, without a sign (`ofTensorKLR_idempotent`,
  `ofTensorKLR_dot`, `ofTensorKLR_crossing`).
* The places of the strands: the `m`-th red strand has the black strands of the factors
  `0, …, m` on its left (`kappa_of_mem_splitTriples`), the strands of a factor follow those of
  the factors before it (`segStart_zero`, `segStart_succ`), and every black strand belongs to
  exactly one factor (`blackStrand_cases`).
* The unit goes to the sum of the idempotents of the triples in the image
  (`ofTensorKLR_unit`); this is the unit when there are no black strands
  (`ofTensorKLR_unit_of_empty`) and not in general (`ofTensorKLR_unit_ne_one_example`); it is
  not zero (`ofTensorKLR_unit_ne_zero_example`).
* One black strand and one red strand: a strand of the factor `0` stands on the left of the
  red strand (`ofTensorKLR_black_red_example`), a strand of the factor `1` on its right
  (`ofTensorKLR_red_black_example`).
* Two black strands with labels `0`, `1` and a red strand between them
  (`ofTensorKLR_two_labels_example`).
-/

namespace KLR.StendhalAlgebra.OfTensorKLRSanity

universe u v

open KLRAlgebra (Seq lo hi)

open ofTensorKLR

open scoped TensorProduct

section General

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) (ν : Fin (l + 1) → Multiset I)

/-- A pure tensor `r₀ ⊗ ⋯ ⊗ r_ℓ` goes to the product `r₀ ⋯ r_ℓ` of the diagrams of its factors,
taken from the left to the right. -/
theorem ofTensorKLR_pure (x : ∀ j, KLRAlgebra Q (ν j)) :
    ofTensorKLR Q lam ν (PiTensorProduct.tprod k x) =
      (List.ofFn fun j => segmentHom Q lam ν j (x j)).prod :=
  ofTensorKLR_tprod Q lam ν x

/-- For two factors and one red strand, `r₀ ⊗ r₁` goes to the diagram of `r₀` times the diagram
of `r₁`. -/
theorem ofTensorKLR_pure_two (lam : Fin 1 → I → ℕ) (ν : Fin 2 → Multiset I)
    (x : ∀ j, KLRAlgebra Q (ν j)) :
    ofTensorKLR Q lam ν (PiTensorProduct.tprod k x) =
      segmentHom Q lam ν 0 (x 0) * segmentHom Q lam ν 1 (x 1) := by
  rw [ofTensorKLR_tprod]
  simp [List.ofFn_succ]

/-- The unit goes to the sum of the idempotents of the triples in `splitTriples lam ν`. -/
theorem ofTensorKLR_unit :
    ofTensorKLR Q lam ν 1 = ∑ s ∈ splitTriples lam ν, idem Q lam s :=
  ofTensorKLR_one Q lam ν

/-- A tensor of idempotents goes to one idempotent: for a triple `s` of `splitTriples lam ν`,
the tensor of the idempotents of the labels that `s` carries on the strands of the factors
goes to `e(s)`. -/
theorem ofTensorKLR_idempotents {s : StendhalTriple lam (∑ j, ν j)}
    (hs : s ∈ splitTriples lam ν) :
    ofTensorKLR Q lam ν (PiTensorProduct.tprod k fun j =>
      KLRAlgebra.idem Q ((isBlock_splitTriples lam ν j).seq hs)) = idem Q lam s :=
  ofTensorKLR_tprod_idem Q lam ν hs

/-- The labels named in the test `ofTensorKLR_idempotents`: the `a`-th label of the `j`-th
sequence is the label of the black strand number `segStart ν j + a` of `s`. -/
theorem seq_apply {s : StendhalTriple lam (∑ j, ν j)} (hs : s ∈ splitTriples lam ν)
    (j : Fin (l + 1)) (a : Fin (Multiset.card (ν j))) :
    (isBlock_splitTriples lam ν j).seq hs a =
        s.seq (blockPos (segStart ν j) (segStart_add_card_le ν j) a) ∧
      (blockPos (segStart ν j) (segStart_add_card_le ν j) a : ℕ) = segStart ν j + a :=
  ⟨rfl, rfl⟩

/-- An idempotent of the `j`-th factor, with units in the other factors, goes to the sum of
the idempotents of the triples of `splitTriples lam ν` that carry its labels on the strands of
the `j`-th factor. -/
theorem ofTensorKLR_idempotent (j : Fin (l + 1)) (i : Seq (ν j)) :
    ofTensorKLR Q lam ν (PiTensorProduct.tprod k (Pi.mulSingle j (KLRAlgebra.idem Q i))) =
      ∑ s ∈ blockTriples (splitTriples lam ν) (segStart ν j) (segStart_add_card_le ν j) i,
        idem Q lam s :=
  ofTensorKLR_mulSingle_idem Q lam ν j i

/-- A dot on the strand `a` of the `j`-th factor goes to the dots on the black strand number
`segStart ν j + a`. -/
theorem ofTensorKLR_dot (j : Fin (l + 1)) (a : Fin (Multiset.card (ν j))) (i : Seq (ν j)) :
    ofTensorKLR Q lam ν (PiTensorProduct.tprod k (Pi.mulSingle j (KLRAlgebra.dot Q a i))) =
      ∑ s ∈ blockTriples (splitTriples lam ν) (segStart ν j) (segStart_add_card_le ν j) i,
        dot Q lam (blockPos (segStart ν j) (segStart_add_card_le ν j) a) s :=
  ofTensorKLR_mulSingle_dot Q lam ν j a i

/-- A crossing of the strands `a`, `a + 1` of the `j`-th factor goes to the crossings of the
black strands number `segStart ν j + a` and `segStart ν j + a + 1`, with the sign `+`. -/
theorem ofTensorKLR_crossing (j : Fin (l + 1)) (a : Fin (Multiset.card (ν j) - 1))
    (i : Seq (ν j)) :
    ofTensorKLR Q lam ν (PiTensorProduct.tprod k (Pi.mulSingle j (KLRAlgebra.cross Q a i))) =
      ∑ s ∈ (blockTriples (splitTriples lam ν) (segStart ν j)
          (segStart_add_card_le ν j) i).attach,
        cross Q lam (blockPair (segStart ν j) (segStart_add_card_le ν j) a) s.1
          ((isBlock_splitTriples lam ν j).adjacent s.1 (mem_of_mem_blockTriples s.2) a) :=
  ofTensorKLR_mulSingle_cross Q lam ν j a i

/-- The triples over which the three tests above sum: those of `splitTriples lam ν` whose
black strand number `segStart ν j + a` has the label `i a`, for all `a`. -/
theorem mem_blockTriples_iff (j : Fin (l + 1)) (i : Seq (ν j))
    (s : StendhalTriple lam (∑ j, ν j)) :
    s ∈ blockTriples (splitTriples lam ν) (segStart ν j) (segStart_add_card_le ν j) i ↔
      s ∈ splitTriples lam ν ∧
        ∀ a, s.seq (blockPos (segStart ν j) (segStart_add_card_le ν j) a) = i a :=
  mem_blockTriples

/-- The strands of the factor `0` come first. -/
theorem segStart_zero : segStart ν 0 = 0 := by
  simp [segStart]

/-- The strands of a factor follow those of the factor before it. -/
theorem segStart_succ (j : Fin l) :
    segStart ν j.succ = segStart ν j.castSucc + Multiset.card (ν j.castSucc) := by
  have h : Finset.Iio j.succ = insert j.castSucc (Finset.Iio j.castSucc) := by
    ext x
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc]
    omega
  rw [segStart, h, Finset.sum_insert (by simp), add_comm]
  rfl

/-- In a triple of `splitTriples lam ν` the `m`-th red strand has on its left exactly the black
strands of the factors `0, …, m`: their number is `|ν 0| + ⋯ + |ν m|`. -/
theorem kappa_of_mem_splitTriples {s : StendhalTriple lam (∑ j, ν j)}
    (hs : s ∈ splitTriples lam ν) (m : Fin l) :
    (s.kappa m : ℕ) = ∑ j ∈ Finset.Iic m.castSucc, Multiset.card (ν j) := by
  rw [(mem_splitTriples.1 hs).1 m, segStart_succ, ← Finset.Iio_insert,
    Finset.sum_insert (by simp), add_comm]
  rfl

/-- Every black strand belongs to exactly one factor: its number is `segStart ν j + a` for
exactly one `j` and one `a < |ν j|`. -/
theorem blackStrand_cases (c : Fin (Multiset.card (∑ j, ν j))) :
    ∃! x : Σ j : Fin (l + 1), Fin (Multiset.card (ν j)), (c : ℕ) = segStart ν x.1 + x.2 := by
  obtain ⟨j, a, rfl⟩ := exists_blockPos_eq ν c
  refine ⟨⟨j, a⟩, rfl, ?_⟩
  rintro ⟨j', a'⟩ h
  have h' : segStart ν j + a = segStart ν j' + a' := h
  have ha := a.isLt
  have ha' := a'.isLt
  rcases lt_trichotomy j j' with hlt | rfl | hlt
  · have := segStart_add_card_le_segStart ν hlt
    omega
  · have e : a' = a := Fin.ext (by omega)
    rw [e]
  · have := segStart_add_card_le_segStart ν hlt
    omega

/-- A tensor of idempotents goes to the idempotent of the sequences of labels put one after the
other, with the red strands between them: there is a triple `s` in which the `m`-th red strand
has `|ν 0| + ⋯ + |ν m|` black strands on its left and the black strand number
`|ν 0| + ⋯ + |ν (j - 1)| + a` carries the `a`-th label of the `j`-th factor, and the tensor of
the idempotents goes to `e(s)`. -/
theorem ofTensorKLR_idempotents_concat (i : ∀ j, Seq (ν j)) :
    ∃ s : StendhalTriple lam (∑ j, ν j),
      (∀ m : Fin l, (s.kappa m : ℕ) = ∑ j ∈ Finset.Iic m.castSucc, Multiset.card (ν j)) ∧
        (∀ (j : Fin (l + 1)) (a : Fin (Multiset.card (ν j)))
          (c : Fin (Multiset.card (∑ j, ν j))),
          (c : ℕ) = (∑ j' ∈ Finset.Iio j, Multiset.card (ν j')) + a → s.seq c = i j a) ∧
        ofTensorKLR Q lam ν (PiTensorProduct.tprod k fun j => KLRAlgebra.idem Q (i j)) =
          idem Q lam s := by
  obtain ⟨s, hs, h⟩ := exists_mem_splitTriples lam ν i
  refine ⟨s, kappa_of_mem_splitTriples lam ν hs, fun j a c hc => ?_,
    ofTensorKLR_tprod_idem_of_seq Q lam ν hs i h⟩
  have hc' : c = blockPos (segStart ν j) (segStart_add_card_le ν j) a := Fin.ext hc
  rw [hc']
  exact h j a

/-- Without black strands the unit goes to the unit. -/
theorem ofTensorKLR_unit_of_empty :
    ofTensorKLR Q lam (fun _ : Fin (l + 1) => (0 : Multiset I)) 1 = 1 := by
  rw [ofTensorKLR_one]
  have h : splitTriples lam (fun _ : Fin (l + 1) => (0 : Multiset I)) = Finset.univ := by
    refine Finset.eq_univ_of_forall fun s => mem_splitTriples.2 ⟨fun m => ?_, fun j => rfl⟩
    have h1 : segStart (fun _ : Fin (l + 1) => (0 : Multiset I)) m.succ = 0 := by
      simp [segStart]
    have h2 := (s.kappa m).isLt
    have h3 : Multiset.card (∑ _j : Fin (l + 1), (0 : Multiset I)) = 0 := by simp
    omega
  rw [h, sum_idem]

end General

section Examples

/-- One black strand with label `0` in the factor `0` and one red strand, over the rationals:
the black strand stands on the left of the red strand. The unit, the tensor of the two units,
goes to the idempotent of a triple whose red strand has one black strand on its left. -/
theorem ofTensorKLR_black_red_example :
    ∃ s : StendhalTriple (fun _ _ => 1 : Fin 1 → Fin 1 → ℕ)
        (∑ j, (![{0}, 0] : Fin 2 → Multiset (Fin 1)) j),
      (s.kappa 0 : ℕ) = 1 ∧
        ofTensorKLR (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) (fun _ _ => 1) ![{0}, 0] 1 =
          idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) (fun _ _ => 1) s := by
  let ν : Fin 2 → Multiset (Fin 1) := ![{0}, 0]
  let lam : Fin 1 → Fin 1 → ℕ := fun _ _ => 1
  let s : StendhalTriple lam (∑ j, ν j) :=
    ⟨⟨fun _ => 0, by decide⟩, ⟨fun _ => ⟨1, by decide⟩, monotone_const⟩⟩
  have hs : s ∈ splitTriples lam ν :=
    mem_splitTriples.2 ⟨fun m => by fin_cases m; decide, fun j => by fin_cases j <;> decide⟩
  exact ⟨s, rfl, ofTensorKLR_one_eq_idem _ lam ν hs fun t ht =>
    eq_of_mem_splitTriples hs ht fun j a => Subsingleton.elim _ _⟩

/-- One red strand and one black strand with label `0` in the factor `1`, over the rationals:
the black strand stands on the right of the red strand. The unit goes to the idempotent of a
triple whose red strand has no black strand on its left. -/
theorem ofTensorKLR_red_black_example :
    ∃ s : StendhalTriple (fun _ _ => 1 : Fin 1 → Fin 1 → ℕ)
        (∑ j, (![0, {0}] : Fin 2 → Multiset (Fin 1)) j),
      (s.kappa 0 : ℕ) = 0 ∧
        ofTensorKLR (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) (fun _ _ => 1) ![0, {0}] 1 =
          idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) (fun _ _ => 1) s := by
  let ν : Fin 2 → Multiset (Fin 1) := ![0, {0}]
  let lam : Fin 1 → Fin 1 → ℕ := fun _ _ => 1
  let s : StendhalTriple lam (∑ j, ν j) :=
    ⟨⟨fun _ => 0, by decide⟩, ⟨fun _ => ⟨0, by decide⟩, monotone_const⟩⟩
  have hs : s ∈ splitTriples lam ν :=
    mem_splitTriples.2 ⟨fun m => by fin_cases m; decide, fun j => by fin_cases j <;> decide⟩
  exact ⟨s, rfl, ofTensorKLR_one_eq_idem _ lam ν hs fun t ht =>
    eq_of_mem_splitTriples hs ht fun j a => Subsingleton.elim _ _⟩

/-- Two black strands with labels `0` and `1` in the factors `0` and `1`, and one red strand,
over the rationals: the unit goes to the idempotent of the triple in which the strand with
label `0` is the black strand number `0`, the strand with label `1` is the black strand
number `1`, and the red strand stands between them. -/
theorem ofTensorKLR_two_labels_example :
    ∃ s : StendhalTriple (fun _ _ => 1 : Fin 1 → Fin 2 → ℕ)
        (∑ j, (![{0}, {1}] : Fin 2 → Multiset (Fin 2)) j),
      (∀ c, (s.seq c : ℕ) = c) ∧ (s.kappa 0 : ℕ) = 1 ∧
        ofTensorKLR (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) (fun _ _ => 1) ![{0}, {1}] 1 =
          idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) (fun _ _ => 1) s := by
  let ν : Fin 2 → Multiset (Fin 2) := ![{0}, {1}]
  let lam : Fin 1 → Fin 2 → ℕ := fun _ _ => 1
  let s : StendhalTriple lam (∑ j, ν j) :=
    ⟨⟨fun c => if (c : ℕ) = 0 then 0 else 1, by decide⟩, ⟨fun _ => ⟨1, by decide⟩, monotone_const⟩⟩
  have hs : s ∈ splitTriples lam ν :=
    mem_splitTriples.2 ⟨fun m => by fin_cases m; decide, fun j => by fin_cases j <;> decide⟩
  refine ⟨s, by decide, rfl, ofTensorKLR_one_eq_idem _ lam ν hs fun t ht =>
    eq_of_mem_splitTriples hs ht fun j a => ?_⟩
  have h1 := (isBlock_splitTriples lam ν j).seq_blockPos_mem ht a
  have h2 := (isBlock_splitTriples lam ν j).seq_blockPos_mem hs a
  fin_cases j
  · exact (Multiset.mem_singleton.1 h1).trans (Multiset.mem_singleton.1 h2).symm
  · exact (Multiset.mem_singleton.1 h1).trans (Multiset.mem_singleton.1 h2).symm

/-- The unit is not preserved in general: for one black strand in the factor `0` and one red
strand, over the rationals, the image of the unit is not the unit. -/
theorem ofTensorKLR_unit_ne_one_example :
    ofTensorKLR (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) (fun _ _ => 1 : Fin 1 → Fin 1 → ℕ)
      ![{0}, 0] 1 ≠ 1 := by
  let ν : Fin 2 → Multiset (Fin 1) := ![{0}, 0]
  let lam : Fin 1 → Fin 1 → ℕ := fun _ _ => 1
  let Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) ℚ := fun _ _ => 1
  let s : StendhalTriple lam (∑ j, ν j) :=
    ⟨⟨fun _ => 0, by decide⟩, ⟨fun _ => ⟨0, by decide⟩, monotone_const⟩⟩
  have hs : s ∉ splitTriples lam ν := fun h =>
    absurd ((mem_splitTriples.1 h).1 0) (by decide)
  intro h
  have h1 : ofTensorKLR Q lam ν 1 = ∑ t ∈ splitTriples lam ν, idem Q lam t :=
    ofTensorKLR_one Q lam ν
  have h2 : (∑ t ∈ splitTriples lam ν, idem Q lam t) * idem Q lam s = 0 := by
    rw [finsetSum_mul]
    exact Finset.sum_eq_zero fun t ht => idem_mul_idem_of_ne Q lam fun e => hs (e ▸ ht)
  rw [← h1, h, one_mul] at h2
  exact idem_ne_zero_of_nodup Q lam (by decide) (fun _ _ _ => rfl) s h2

/-- The map is not zero: for one black strand in the factor `0` and one red strand, over the
rationals, the image of the unit is not zero. -/
theorem ofTensorKLR_unit_ne_zero_example :
    ofTensorKLR (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) (fun _ _ => 1 : Fin 1 → Fin 1 → ℕ)
      ![{0}, 0] 1 ≠ 0 := by
  obtain ⟨s, -, hs⟩ := ofTensorKLR_black_red_example
  rw [hs]
  exact idem_ne_zero_of_nodup _ _ (by decide) (fun _ _ _ => rfl) s

end Examples

end KLR.StendhalAlgebra.OfTensorKLRSanity
