/-
Solvability of linear systems over the integers is decidable.
-/
import Canon.Lemmas.StandardForms.JonesTail.IntPrimrec
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Computability.Partrec
import Mathlib.Data.List.GetD

/-!
# Linear systems over the integers

A system is a list of equations, each a list of coefficients and a right hand side.  It has no
integer solution exactly when some rational combination of the equations has integral
coefficients and a right hand side that is no integer: a character of the cokernel.  So two
searches decide solvability, with no normal form of the matrix.

## Main definitions

* `Computability.IntegerSystem.IsSolvable`.

## Main results

* `Computability.IntegerSystem.exists_computable_decider`.
-/

open Finset

namespace Computability.IntegerSystem

/-- The value of the linear form with coefficients `a` at the vector `x`, both read with zeros
beyond their ends. -/
def eval (a x : List ℤ) : ℤ :=
  ∑ j ∈ range a.length, a.getD j 0 * x.getD j 0

/-- The system has an integer solution. -/
def IsSolvable (q : List (List ℤ × ℤ)) : Prop :=
  ∃ x : List ℤ, ∀ e ∈ q, eval e.1 x = e.2

/-- The number of unknowns of a system. -/
def width (q : List (List ℤ × ℤ)) : ℕ :=
  (q.map fun e => e.1.length).sum

/-- The combination with the weights `y` of the right hand sides. -/
def rightSum (q : List (List ℤ × ℤ)) (y : List ℤ) : ℤ :=
  ∑ i ∈ range q.length, y.getD i 0 * (q.getD i ([], 0)).2

/-- The combination with the weights `y` of the coefficients of one unknown. -/
def columnSum (q : List (List ℤ × ℤ)) (y : List ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ range q.length, y.getD i 0 * (q.getD i ([], 0)).1.getD j 0

/-- The test of a solution. -/
def solves (q : List (List ℤ × ℤ)) (x : List ℤ) : Bool :=
  decide (∀ i < q.length, eval (q.getD i ([], 0)).1 x = (q.getD i ([], 0)).2)

/-- The test of an obstruction: a combination with denominator `d` that is integral on the
unknowns and not on the right. -/
def obstructs (q : List (List ℤ × ℤ)) (c : ℕ × List ℤ) : Bool :=
  decide ((∀ j < width q, (columnSum q c.2 j).natAbs % c.1 = 0) ∧
    (rightSum q c.2).natAbs % c.1 ≠ 0)

/-- A form is read the same with more unknowns than coefficients. -/
theorem eval_eq_sum {a : List ℤ} (x : List ℤ) {n : ℕ} (h : a.length ≤ n) :
    eval a x = ∑ j ∈ range n, a.getD j 0 * x.getD j 0 :=
  sum_subset (range_subset_range.2 h) fun j _ hj => by
    rw [List.getD_eq_default _ _ (not_lt.1 fun hlt => hj (mem_range.2 hlt)), zero_mul]

/-- Every equation fits into the width. -/
theorem length_le_width {q : List (List ℤ × ℤ)} {i : ℕ} (hi : i < q.length) :
    (q.getD i ([], 0)).1.length ≤ width q := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩)

/-- A remainder that vanishes is a divisibility. -/
theorem natAbs_mod_eq_zero_iff {d : ℕ} {z : ℤ} : z.natAbs % d = 0 ↔ (d : ℤ) ∣ z := by
  rw [← Nat.dvd_iff_mod_eq_zero, Int.natCast_dvd]

/-- A system with a solution has no obstruction. -/
theorem not_obstructs {q : List (List ℤ × ℤ)} (h : IsSolvable q) (c : ℕ × List ℤ) :
    obstructs q c = false := by
  obtain ⟨x, hx⟩ := h
  simp only [obstructs, decide_eq_false_iff_not, not_and, ne_eq, not_not, natAbs_mod_eq_zero_iff]
  intro hcol
  have hright : rightSum q c.2 = ∑ j ∈ range (width q), x.getD j 0 * columnSum q c.2 j := by
    simp only [rightSum, columnSum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [← hx (q.getD i ([], 0)) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi),
      eval_eq_sum x (length_le_width hi), mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [hright]
  exact dvd_sum fun j hj => dvd_mul_of_dvd_right (hcol j (mem_range.1 hj)) _

/-- A vector that passes solves the system. -/
theorem isSolvable_of_solves {q : List (List ℤ × ℤ)} {x : List ℤ} (h : solves q x = true) :
    IsSolvable q := by
  refine ⟨x, fun e he => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  simpa [List.getD_eq_getElem, hi] using (of_decide_eq_true h) i hi

/-- A solution passes. -/
theorem exists_solves {q : List (List ℤ × ℤ)} (h : IsSolvable q) : ∃ x, solves q x = true := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x, decide_eq_true fun i hi => hx _ ?_⟩
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-- **A system without solution has an obstruction.** -/
theorem exists_obstructs {q : List (List ℤ × ℤ)} (h : ¬ IsSolvable q) :
    ∃ c, obstructs q c = true := by
  let e : Fin q.length → List ℤ × ℤ := fun i => q.getD i ([], 0)
  let v : Fin (width q) → Fin q.length → ℤ := fun j i => (e i).1.getD j 0
  let b : Fin q.length → ℤ := fun i => (e i).2
  let L : Submodule ℤ (Fin q.length → ℤ) := Submodule.span ℤ (Set.range v)
  have hb : b ∉ L := by
    intro hb
    obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hb
    refine h ⟨List.ofFn x, fun a ha => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hxi := congr_fun hx ⟨i, hi⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, b, e] at hxi
    rw [List.getD_eq_getElem _ _ hi] at hxi
    rw [eval_eq_sum _ (List.getD_eq_getElem q ([], 0) hi ▸ length_le_width hi), ← hxi,
      ← Fin.sum_univ_eq_sum_range fun j => q[i].1.getD j 0 * (List.ofFn x).getD j 0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.getD_eq_getElem (List.ofFn x) 0 (by simp), List.getElem_ofFn, mul_comm]
  obtain ⟨χ, hχ⟩ : ∃ χ : CharacterModule ((Fin q.length → ℤ) ⧸ L),
      χ (Submodule.Quotient.mk b) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hb ((Submodule.Quotient.mk_eq_zero L).1
      (CharacterModule.eq_zero_of_character_apply hcon))
  have hrep : ∀ i, ∃ r : ℚ, (r : AddCircle (1 : ℚ)) =
      χ (Submodule.Quotient.mk (Pi.single i 1)) := fun i => QuotientAddGroup.mk_surjective _
  choose r hr using hrep
  have hχr : ∀ w : Fin q.length → ℤ,
      χ (Submodule.Quotient.mk w) = ((∑ i, (w i : ℚ) * r i : ℚ) : AddCircle (1 : ℚ)) := by
    intro w
    conv_lhs => rw [← Finset.univ_sum_single w, ← Submodule.mkQ_apply, map_sum, map_sum]
    rw [QuotientAddGroup.mk_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Pi.single i (w i) = w i • (Pi.single i 1 : Fin q.length → ℤ) by
      rw [← Pi.single_smul]; simp, map_zsmul, Submodule.mkQ_apply, map_zsmul, ← hr i,
      ← AddCircle.coe_zsmul, zsmul_eq_mul]
  let d : ℕ := ∏ i, (r i).den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (r i).den_nz
  have hy : ∀ i, ∃ y : ℤ, (y : ℚ) = r i * d := fun i => by
    obtain ⟨k, hk⟩ : (r i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨(r i).num * k, ?_⟩
    rw [hk]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  choose y hy using hy
  have hsum : ∀ w : Fin q.length → ℤ,
      ((∑ i, y i * w i : ℤ) : ℚ) = (∑ i, (w i : ℚ) * r i) * d := fun w => by
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hy]; ring
  have hget : ∀ i : Fin q.length, (List.ofFn y).getD i 0 = y i := fun i => by
    rw [List.getD_eq_getElem (List.ofFn y) 0 (by simp)]
    simp
  have hcolumn : ∀ j : Fin (width q), columnSum q (List.ofFn y) j = ∑ i, y i * v j i := fun j => by
    rw [columnSum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [hget]
  have hright : rightSum q (List.ofFn y) = ∑ i, y i * b i := by
    rw [rightSum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [hget]
  refine ⟨(d, List.ofFn y), decide_eq_true ⟨fun j hj => ?_, ?_⟩⟩
  · rw [natAbs_mod_eq_zero_iff, show j = ((⟨j, hj⟩ : Fin (width q)) : ℕ) from rfl, hcolumn]
    have h0 : χ (Submodule.Quotient.mk (v ⟨j, hj⟩)) = 0 := by
      rw [(Submodule.Quotient.mk_eq_zero L).2 (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩), map_zero]
    rw [hχr, AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    refine ⟨k, ?_⟩
    have h2 := hsum (v ⟨j, hj⟩)
    rw [← hk, zsmul_eq_mul, mul_one] at h2
    rw [mul_comm]
    exact_mod_cast h2
  · rw [ne_eq, natAbs_mod_eq_zero_iff, hright]
    rintro ⟨k, hk⟩
    refine hχ ?_
    rw [hχr, AddCircle.coe_eq_zero_iff]
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    refine mul_right_cancel₀ (Nat.cast_ne_zero.2 hd) ((hsum b).symm.trans ?_).symm
    rw [hk]
    push_cast
    exact mul_comm _ _

section Computability

open Primrec

variable {α : Type*} [Primcodable α]

/-- A sum over an initial range of natural numbers is primitive recursive. -/
theorem primrec_rangeSum {n : α → ℕ} {f : α → ℕ → ℤ} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun a => ∑ j ∈ Finset.range (n a), f a j :=
  (StandardForms.JonesTail.primrec_int_list_sum.comp (list_map (list_range.comp hn) hf)).of_eq
    fun a => by simp [Finset.sum, List.range_eq_range', Multiset.range]

/-- The remainder of the absolute value is primitive recursive. -/
theorem primrec_natAbs_mod {d : α → ℕ} {z : α → ℤ} (hd : Primrec d) (hz : Primrec z) :
    Primrec fun a => (z a).natAbs % d a :=
  (nat_mod.comp (nat_add.comp (int_toNat.comp hz) (int_toNat.comp (int_neg.comp hz))) hd).of_eq
    fun a => by rw [show (z a).toNat + (-z a).toNat = (z a).natAbs by omega]

/-- An entry of a system is primitive recursive. -/
theorem primrec_entry : Primrec₂ fun (q : List (List ℤ × ℤ)) (i : ℕ) => q.getD i ([], 0) :=
  list_getD _

/-- The weights of a combination are primitive recursive. -/
theorem primrec_weight : Primrec₂ fun (y : List ℤ) (i : ℕ) => y.getD i (0 : ℤ) :=
  list_getD _

/-- The value of a form is primitive recursive. -/
theorem primrec_eval : Primrec₂ eval :=
  (primrec_rangeSum (list_length.comp fst)
    (StandardForms.JonesTail.primrec_int_mul.comp
      (primrec_weight.comp (fst.comp fst) Primrec.snd)
      (primrec_weight.comp (snd.comp fst) Primrec.snd)).to₂).to₂

/-- The test of a solution is primitive recursive. -/
theorem primrec_solves : Primrec₂ solves := by
  have hp : PrimrecRel fun (i : ℕ) (p : List (List ℤ × ℤ) × List ℤ) =>
      eval (p.1.getD i ([], 0)).1 p.2 = (p.1.getD i ([], 0)).2 :=
    PrimrecPred.primrecRel <| Primrec.eq.comp
      (primrec_eval.comp (fst.comp (primrec_entry.comp (fst.comp snd) fst)) (snd.comp snd))
      (snd.comp (primrec_entry.comp (fst.comp snd) fst))
  have h : PrimrecPred fun p : List (List ℤ × ℤ) × List ℤ => ∀ i < p.1.length,
      eval (p.1.getD i ([], 0)).1 p.2 = (p.1.getD i ([], 0)).2 :=
    (PrimrecRel.comp (g := fun p => p) hp.forall_mem_list
      (list_range.comp (list_length.comp fst)) Primrec.id).of_eq fun p => by simp
  exact h.decide.to₂

/-- The test of an obstruction is primitive recursive. -/
theorem primrec_obstructs : Primrec₂ obstructs := by
  have hcolumn : Primrec₂ fun (q : List (List ℤ × ℤ) × List ℤ) (j : ℕ) => columnSum q.1 q.2 j :=
    (primrec_rangeSum (list_length.comp (fst.comp fst))
      (StandardForms.JonesTail.primrec_int_mul.comp
        (primrec_weight.comp (snd.comp (fst.comp fst)) Primrec.snd)
        (primrec_weight.comp (fst.comp (primrec_entry.comp (fst.comp (fst.comp fst)) Primrec.snd))
          (snd.comp fst))).to₂).to₂
  have hcol : PrimrecRel fun (j : ℕ) (p : List (List ℤ × ℤ) × ℕ × List ℤ) =>
      (columnSum p.1 p.2.2 j).natAbs % p.2.1 = 0 :=
    PrimrecPred.primrecRel <| Primrec.eq.comp (primrec_natAbs_mod (fst.comp (snd.comp snd))
      (hcolumn.comp (Primrec.pair (fst.comp snd) (snd.comp (snd.comp snd))) fst)) (const 0)
  have hwidth : Primrec fun p : List (List ℤ × ℤ) × ℕ × List ℤ => width p.1 :=
    (list_foldr (list_map fst (list_length.comp (fst.comp snd)).to₂) (const 0)
      (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun p => by
        simp [width, List.sum_eq_foldr]
  have hright : PrimrecPred fun p : List (List ℤ × ℤ) × ℕ × List ℤ =>
      (rightSum p.1 p.2.2).natAbs % p.2.1 ≠ 0 := by
    refine (Primrec.eq.comp (primrec_natAbs_mod (fst.comp snd)
      (primrec_rangeSum (list_length.comp fst) ?_)) (const 0)).not
    exact (StandardForms.JonesTail.primrec_int_mul.comp
      (primrec_weight.comp (snd.comp (snd.comp fst)) Primrec.snd)
      (snd.comp (primrec_entry.comp (fst.comp fst) Primrec.snd))).to₂
  have hall : PrimrecPred fun p : List (List ℤ × ℤ) × ℕ × List ℤ =>
      ∀ j < width p.1, (columnSum p.1 p.2.2 j).natAbs % p.2.1 = 0 :=
    (PrimrecRel.comp (g := fun p => p) hcol.forall_mem_list
      (list_range.comp hwidth) Primrec.id).of_eq fun p => by simp
  exact (hall.and hright).decide.to₂

end Computability

/-- **Solvability over the integers is decidable**: a computable function answers whether a
linear system has an integer solution. -/
theorem exists_computable_decider :
    ∃ f : List (List ℤ × ℤ) → Bool, Computable f ∧ ∀ q, f q = true ↔ IsSolvable q := by
  let g : List (List ℤ × ℤ) → ℕ → Option Bool := fun q k =>
    (Encodable.decode (α := List ℤ ⊕ (ℕ × List ℤ)) k).bind fun s =>
      Sum.casesOn s (fun x => bif solves q x then some true else none)
        (fun c => bif obstructs q c then some false else none)
  have hy : Computable₂ fun (x : (List (List ℤ × ℤ) × ℕ) × (List ℤ ⊕ (ℕ × List ℤ))) (a : List ℤ) =>
      bif solves x.1.1 a then some true else none :=
    (Computable.cond (primrec_solves.to_comp.comp
      (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd)
      (Computable.const (some true)) (Computable.const none)).to₂
  have hn : Computable₂ fun (x : (List (List ℤ × ℤ) × ℕ) × (List ℤ ⊕ (ℕ × List ℤ)))
      (a : ℕ × List ℤ) => bif obstructs x.1.1 a then some false else none :=
    (Computable.cond (primrec_obstructs.to_comp.comp
      (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd)
      (Computable.const (some false)) (Computable.const none)).to₂
  have hg : Computable₂ g :=
    (Computable.option_bind (Computable.decode.comp Computable.snd)
      (Computable.sumCasesOn Computable.snd hy hn).to₂).to₂
  have hdom : ∀ q, (Nat.rfindOpt (g q)).Dom := fun q => by
    by_cases hq : IsSolvable q
    · obtain ⟨x, hx⟩ := exists_solves hq
      refine Nat.rfindOpt_dom.2 ⟨Encodable.encode (Sum.inl x : List ℤ ⊕ (ℕ × List ℤ)), true, ?_⟩
      simp only [g, Encodable.encodek, Option.mem_def, Option.bind_some, hx, cond_true]
    · obtain ⟨c, hc⟩ := exists_obstructs hq
      refine Nat.rfindOpt_dom.2 ⟨Encodable.encode (Sum.inr c : List ℤ ⊕ (ℕ × List ℤ)), false, ?_⟩
      simp only [g, Encodable.encodek, Option.mem_def, Option.bind_some, hc, cond_true]
  refine ⟨fun q => (Nat.rfindOpt (g q)).get (hdom q), ?_, fun q => ?_⟩
  · exact (Partrec.rfindOpt hg).of_eq fun q => (Part.some_get _).symm
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec (Part.get_mem (hdom q))
  simp only [g, Option.mem_def, Option.bind_eq_some_iff] at hk
  obtain ⟨s, -, hs⟩ := hk
  dsimp only
  generalize (Nat.rfindOpt (g q)).get (hdom q) = b at hs ⊢
  rcases s with x | c
  · cases h : solves q x <;> simp [h] at hs
    exact iff_of_true (by simp [← hs]) (isSolvable_of_solves h)
  · cases h : obstructs q c <;> simp [h] at hs
    exact iff_of_false (by simp [← hs]) fun hq => by simp [not_obstructs hq] at h

end Computability.IntegerSystem
