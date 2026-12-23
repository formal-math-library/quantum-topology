/-
Standard vectors of Stendhal triples in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.HighestWeightTensor
import Canon.Bridge.Proofs.Stendhal.Word
import Canon.Lemmas.QuantumGroup.StandardVector
import Canon.Other.Proofs.Lemmas.QuantumGroup.StandardVectorPairing

/-!
# Standard vectors of Stendhal triples in the two parts of the library

The standard vector of a Stendhal triple is the standard vector of the word of its strands in the
other part of the library: both are built strand by strand from the left, a red strand tensoring with a
highest weight vector and a black one applying a generator `F_i`.

## Main statements

* `QuantumGroup.IntegrableModule.RootForm.tensorOfOther_standardVector`.
-/

noncomputable section

namespace QuantumGroup

namespace IntegrableModule.RootForm

open KLR.StendhalTriple

universe u

variable {I : Type u} (C : CartanDatum I)

/-- The word of `n` labels and the places of `l` red strands among them. -/
def rawWord {l n : ℕ} (i : Fin n → I) (κ : Fin l →o Fin (n + 1)) : List (Option I) :=
  List.ofFn fun p => Sum.elim (fun a => some (i a)) (fun _ => none) ((strandEquiv κ).symm p)

/-- The length of the word. -/
theorem length_rawWord {l n : ℕ} (i : Fin n → I) (κ : Fin l →o Fin (n + 1)) :
    (rawWord i κ).length = n + l := by
  simp [rawWord]

/-- The letter at the position of a black strand. -/
theorem getElem?_rawWord_blackPos {l n : ℕ} (i : Fin n → I) (κ : Fin l →o Fin (n + 1))
    (a : Fin n) : (rawWord i κ)[blackPos κ a]? = some (some (i a)) := by
  rw [rawWord, List.getElem?_ofFn, dif_pos (blackPos_lt κ a)]
  have : (strandEquiv κ).symm ⟨blackPos κ a, blackPos_lt κ a⟩ = .inl a :=
    (Equiv.symm_apply_eq _).2 rfl
  simp [this]

/-- The letter at the position of a red strand. -/
theorem getElem?_rawWord_redPos {l n : ℕ} (i : Fin n → I) (κ : Fin l →o Fin (n + 1))
    (m : Fin l) : (rawWord i κ)[redPos κ m]? = some none := by
  rw [rawWord, List.getElem?_ofFn, dif_pos (redPos_lt κ m)]
  have : (strandEquiv κ).symm ⟨redPos κ m, redPos_lt κ m⟩ = .inr m :=
    (Equiv.symm_apply_eq _).2 rfl
  simp [this]

/-- A rightmost red strand is the last letter of the word. -/
theorem rawWord_eq_append_none {l n : ℕ} (i : Fin n → I) (κ : Fin (l + 1) →o Fin (n + 1))
    (h : (κ (Fin.last l) : ℕ) = n) :
    rawWord i κ = rawWord i (κ.comp ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩) ++
      [none] := by
  set κ' : Fin l →o Fin (n + 1) := κ.comp ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩
  have hb : ∀ a : Fin n, blackPos κ a = blackPos κ' a := fun a => by
    simp only [blackPos, kappaCount, Finset.card_filter, Fin.sum_univ_castSucc]
    rw [if_neg (by omega), add_zero]
    rfl
  refine List.ext_getElem? fun p => ?_
  by_cases hp : p < n + (l + 1)
  · rcases exists_pos κ hp with ⟨a, rfl⟩ | ⟨m, rfl⟩
    · rw [getElem?_rawWord_blackPos, hb, List.getElem?_append_left
        (by rw [length_rawWord]; exact blackPos_lt κ' a), getElem?_rawWord_blackPos]
    · rw [getElem?_rawWord_redPos]
      induction m using Fin.lastCases with
      | last =>
        have hr : redPos κ (Fin.last l) = n + l := by simp [redPos, h]
        rw [hr, List.getElem?_append_right (by rw [length_rawWord]), length_rawWord]
        simp
      | cast m =>
        have hr : redPos κ m.castSucc = redPos κ' m := rfl
        rw [hr, List.getElem?_append_left (by rw [length_rawWord]; exact redPos_lt κ' m),
          getElem?_rawWord_redPos]
  · rw [List.getElem?_eq_none (by rw [length_rawWord]; omega),
      List.getElem?_eq_none (by rw [List.length_append, length_rawWord]; simp; omega)]

/-- A rightmost black strand is the last letter of the word. -/
theorem rawWord_eq_append_some {l n : ℕ} (i : Fin (n + 1) → I) (κ : Fin l →o Fin (n + 2))
    (h : ∀ m, (κ m : ℕ) ≤ n) :
    rawWord i κ = rawWord (fun a : Fin n => i a.castSucc)
        ⟨fun m => ⟨κ m, Nat.lt_succ_of_le (h m)⟩,
          fun _ _ hm => Fin.le_def.2 (Fin.le_def.1 (κ.monotone hm) :)⟩ ++
      [some (i (Fin.last n))] := by
  set κ' : Fin l →o Fin (n + 1) := ⟨fun m => ⟨κ m, Nat.lt_succ_of_le (h m)⟩,
    fun _ _ hm => Fin.le_def.2 (Fin.le_def.1 (κ.monotone hm) :)⟩
  have hb : ∀ a : Fin n, blackPos κ a.castSucc = blackPos κ' a := fun a => rfl
  have hl : blackPos κ (Fin.last n) = n + l := by
    simp [blackPos, kappaCount, Finset.filter_true_of_mem, h]
  refine List.ext_getElem? fun p => ?_
  by_cases hp : p < n + 1 + l
  · rcases exists_pos κ hp with ⟨a, rfl⟩ | ⟨m, rfl⟩
    · rw [getElem?_rawWord_blackPos]
      induction a using Fin.lastCases with
      | last =>
        rw [hl, List.getElem?_append_right (by rw [length_rawWord]), length_rawWord]
        simp
      | cast a =>
        rw [hb, List.getElem?_append_left (by rw [length_rawWord]; exact blackPos_lt κ' a),
          getElem?_rawWord_blackPos]
    · have hr : redPos κ m = redPos κ' m := rfl
      rw [getElem?_rawWord_redPos, hr, List.getElem?_append_left
        (by rw [length_rawWord]; exact redPos_lt κ' m), getElem?_rawWord_redPos]
  · rw [List.getElem?_eq_none (by rw [length_rawWord]; omega),
      List.getElem?_eq_none (by rw [List.length_append, length_rawWord]; simp; omega)]

/-- The standard vector of a word is the fold over its black strands. -/
theorem tensorOfOther_standardVector_rawWord : ∀ (N : ℕ) {l : ℕ} (lam : Fin l → I → ℕ) {n : ℕ}
    (i : Fin n → I) (κ : Fin l →o Fin (n + 1)), n + l = N →
    tensorOfOther C lam
        (Canon.QuantumGroup.HighestWeightTensor.standardVector C.toOther lam (rawWord i κ)) =
      standardFold C lam n i fun m => (κ m : ℕ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro l lam n i κ hN
    by_cases h : ∃ m : Fin l, (κ m : ℕ) = n
    · obtain ⟨m, hm⟩ := h
      cases l with
      | zero => exact m.elim0
      | succ l =>
        have hlast : (κ (Fin.last l) : ℕ) = n := by
          have := Fin.le_def.1 (κ.monotone (Fin.le_last m))
          have := (κ (Fin.last l)).isLt
          omega
        rw [rawWord_eq_append_none i κ hlast,
          Canon.QuantumGroup.HighestWeightTensor.standardVector_append_none, tensorOfOther_snoc,
          ofOther_vector, standardFold_snoc C lam n i _ hlast.ge]
        exact congrArg (fun z => PiTensorProduct.snocTensor
            (fun k => IntegrableModule.RootForm C (lam k)) z (vector C (lam (Fin.last l))))
          (ih (n + l) (by omega) (fun k : Fin l => lam k.castSucc) i _ rfl)
    · cases n with
      | zero =>
        cases l with
        | zero =>
          rw [show rawWord i κ = [] from List.eq_nil_of_length_eq_zero (length_rawWord i κ),
            Canon.QuantumGroup.HighestWeightTensor.standardVector_nil, tensorOfOther_empty,
            one_smul, standardFold_zero]
          congr 1
          exact funext fun m => m.elim0
        | succ l => exact absurd ⟨0, by have := (κ 0).isLt; omega⟩ h
      | succ n =>
        have h' : ∀ m, (κ m : ℕ) ≤ n := fun m => by
          have h1 := (κ m).isLt
          have h2 : (κ m : ℕ) ≠ n + 1 := fun he => h ⟨m, he⟩
          omega
        rw [rawWord_eq_append_some i κ h',
          Canon.QuantumGroup.HighestWeightTensor.standardVector_append_some, tensorOfOther_F_smul,
          ih (n + l) (by omega) lam _ _ rfl, standardFold_succ,
          show Finset.card {m : Fin l | (κ m : ℕ) ≤ n} = l by
            rw [Finset.filter_true_of_mem fun m _ => h' m, Finset.card_univ, Fintype.card_fin],
          lowerGen_eq_piTensorF C lam le_rfl]
        rfl

/-- The standard vector of a Stendhal triple is that of its word. -/
theorem tensorOfOther_standardVector {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    (s : KLR.StendhalTriple lam ν) :
    tensorOfOther C lam
        (Canon.QuantumGroup.HighestWeightTensor.standardVector C.toOther lam s.word) =
      Carrier.standardVector C lam s :=
  (tensorOfOther_standardVector_rawWord C _ lam s.seq s.kappa rfl).trans
    (standardVector_eq_standardFold C lam s).symm

end IntegrableModule.RootForm

end QuantumGroup

end
