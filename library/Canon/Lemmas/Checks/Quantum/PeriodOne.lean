/-
Haah's cubic code has no logical operators of period one on a line.
-/
import Canon.Quantum.CubicCode.Lattice

/-!
# Operators of period one in the cubic code

A Pauli operator on `ℤ³` may act on infinitely many qubits.  It still commutes or anticommutes with
each generator of the cubic code, since a generator acts on eight qubits only.  The code has no
logical operator other than the identity that repeats one operator on the sites of a line whose
direction has all its coordinates in `{-1, 0, 1}`.

* `Checks.Quantum.latticeForm`: the commutation of a generator with an operator of any support.
* `Checks.Quantum.mem_excitation_iff`: for finite support it gives the excitations.
* `Checks.Quantum.eq_zero_of_line`: no logical operator of period one.
-/

open Quantum Quantum.CubicCode

namespace Checks.Quantum

/-- The number, modulo 2, of qubits at which a generator of the cubic code anticommutes with a Pauli
operator of any support. -/
noncomputable def latticeForm (t : (Fin 3 → ℤ) ⊕ (Fin 3 → ℤ)) (P : Qubit ℤ → ZMod 2 × ZMod 2) :
    ZMod 2 :=
  (generator t).sum fun q b => b.1 * (P q).2 + b.2 * (P q).1

/-- For an operator of finite support it is the commutation form, so the generators that excite the
operator are those with the value `1`. -/
theorem mem_excitation_iff (t : (Fin 3 → ℤ) ⊕ (Fin 3 → ℤ)) (P : Qubit ℤ →₀ ZMod 2 × ZMod 2) :
    t ∈ excitation P ↔ latticeForm t P = 1 := by
  classical
  rw [excitation, Set.mem_ofPred_eq, pauliForm, latticeForm,
    Finsupp.sum_of_support_subset P (s := P.support ∪ (generator t).support)
      Finset.subset_union_left _ (fun i _ => by simp),
    Finsupp.sum_of_support_subset (generator t) (s := P.support ∪ (generator t).support)
      Finset.subset_union_right _ (fun i _ => by simp)]
  exact iff_of_eq (congrArg (· = 1) (Finset.sum_congr rfl fun i _ => by ring))

/-- The commutation with a generator of `X`-type, as a sum over its eight qubits. -/
theorem latticeForm_inl (v : Fin 3 → ℤ) (P : Qubit ℤ → ZMod 2 × ZMod 2) :
    latticeForm (Sum.inl v) P = ∑ j, ((xOffsets j).map fun o => (P (v + o, j)).2).sum := by
  simp [latticeForm, generator, xPattern, xOffsets, Fin.sum_univ_two, Finsupp.sum_mapRange_index,
    Finsupp.sum_add_index', Finsupp.sum_single_index, add_mul, add_assoc]

/-- The commutation with a generator of `Z`-type, as a sum over its eight qubits. -/
theorem latticeForm_inr (v : Fin 3 → ℤ) (P : Qubit ℤ → ZMod 2 × ZMod 2) :
    latticeForm (Sum.inr v) P = ∑ j, ((zOffsets j).map fun o => (P (v + o, j)).1).sum := by
  simp [latticeForm, generator, zPattern, zOffsets, Fin.sum_univ_two, Finsupp.sum_mapRange_index,
    Finsupp.sum_add_index', Finsupp.sum_single_index, add_mul, add_assoc]

/-- A small vector on a line through the origin of direction `d`, with coordinates in `{-1, 0, 1}`,
is `0`, `d` or `-d`. -/
theorem exists_eq_zsmul_iff {d w : Fin 3 → ℤ} (hd : d ≠ 0) (hw : ∀ i, |w i| ≤ 1) :
    (∃ n : ℤ, w = n • d) ↔ w = 0 ∨ w = d ∨ w = -d := by
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hd
    have h1 : |n| * |d i| ≤ 1 := by simpa [abs_mul] using hw i
    have h2 : 1 ≤ |d i| := Int.one_le_abs hi
    have h3 := abs_le.1 (show |n| ≤ 1 by nlinarith [abs_nonneg n])
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    · exact Or.inr (Or.inr (by simp))
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simp))
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨-1, by simp⟩]

/-- The table of the code on the lines of period one, for the cubes that contain the origin: the
cubes of `Z`-type detect each operator of `X`-type, and those of `X`-type each of `Z`-type. -/
theorem line_table : ∀ (d : Fin 3 → Fin 3) (a : Fin 2 → ZMod 2), d ≠ 1 →
    ((∀ u : Fin 3 → Fin 2, ∑ j, ((zOffsets j).map fun o : Fin 3 → ℤ =>
      if (fun i => (u i : ℤ)) + o = 0 ∨ ((fun i => (u i : ℤ)) + o = fun i => (d i : ℤ) - 1) ∨
        ((fun i => (u i : ℤ)) + o = -fun i => (d i : ℤ) - 1) then a j else 0).sum = 0) → a = 0) ∧
    ((∀ u : Fin 3 → Fin 2, ∑ j, ((xOffsets j).map fun o : Fin 3 → ℤ =>
      if (fun i => -(u i : ℤ)) + o = 0 ∨ ((fun i => -(u i : ℤ)) + o = fun i => (d i : ℤ) - 1) ∨
        ((fun i => -(u i : ℤ)) + o = -fun i => (d i : ℤ) - 1) then a j else 0).sum = 0) →
      a = 0) := by
  decide +kernel

/-- **No logical operator of period one.** If the operator that carries the one-site operator `E` at
each site of the line through `p` of direction `d`, with coordinates in `{-1, 0, 1}`, commutes with
every generator of the cubic code, then `E` is the identity. -/
theorem eq_zero_of_line {E : Fin 2 → ZMod 2 × ZMod 2} {p d : Fin 3 → ℤ} (hd : d ≠ 0)
    (h1 : ∀ i, |d i| ≤ 1) {P : Qubit ℤ → ZMod 2 × ZMod 2}
    (hP : ∀ (n : ℤ) (j : Fin 2), P (p + n • d, j) = E j)
    (hP0 : ∀ q : Qubit ℤ, (∀ n : ℤ, q.1 ≠ p + n • d) → P q = 0)
    (h : ∀ t, latticeForm t P = 0) : E = 0 := by
  classical
  have hval : ∀ (w : Fin 3 → ℤ) (j : Fin 2), (∀ i, |w i| ≤ 1) →
      P (p + w, j) = if w = 0 ∨ w = d ∨ w = -d then E j else 0 := fun w j hw => by
    split_ifs with hc
    · obtain ⟨n, rfl⟩ := (exists_eq_zsmul_iff hd hw).2 hc
      exact hP n j
    · exact hP0 _ fun n hn => hc ((exists_eq_zsmul_iff hd hw).1 ⟨n, add_left_cancel hn⟩)
  obtain ⟨e, rfl⟩ : ∃ e : Fin 3 → Fin 3, d = fun i => (e i : ℤ) - 1 := by
    refine ⟨fun i => ⟨(d i + 1).toNat, ?_⟩, funext fun i => ?_⟩ <;>
      have := abs_le.1 (h1 i) <;> simp <;> omega
  have he : e ≠ 1 := fun he => hd (by subst he; rfl)
  have ht := line_table e
  have hz : ∀ u : Fin 3 → Fin 2, ∀ j, ∀ o ∈ (zOffsets j : List (Fin 3 → ℤ)), ∀ i,
      |((fun i => (u i : ℤ)) + o) i| ≤ 1 := by decide +kernel
  have hx : ∀ u : Fin 3 → Fin 2, ∀ j, ∀ o ∈ (xOffsets j : List (Fin 3 → ℤ)), ∀ i,
      |((fun i => -(u i : ℤ)) + o) i| ≤ 1 := by decide +kernel
  have e1 := (ht (fun j => (E j).1) he).1 fun u => by
    refine Eq.trans ?_ ((latticeForm_inr _ P).symm.trans (h (Sum.inr (p + fun i => (u i : ℤ)))))
    refine Finset.sum_congr rfl fun j _ => congrArg List.sum (List.map_congr_left fun o ho => ?_)
    rw [add_assoc, hval _ j (hz u j o ho)]
    split_ifs <;> rfl
  have e2 := (ht (fun j => (E j).2) he).2 fun u => by
    refine Eq.trans ?_ ((latticeForm_inl _ P).symm.trans (h (Sum.inl (p + fun i => -(u i : ℤ)))))
    refine Finset.sum_congr rfl fun j _ => congrArg List.sum (List.map_congr_left fun o ho => ?_)
    rw [add_assoc, hval _ j (hx u j o ho)]
    split_ifs <;> rfl
  exact funext fun j => Prod.ext (congrFun e1 j) (congrFun e2 j)

end Checks.Quantum
