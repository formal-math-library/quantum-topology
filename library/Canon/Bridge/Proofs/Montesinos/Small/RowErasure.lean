/-
The crossings of a closed row that touch a marked colour.
-/
import Canon.Bridge.Proofs.Montesinos.Small.Clasps
import Canon.Bridge.Proofs.Montesinos.Small.Deletion
import Canon.Bridge.Proofs.Montesinos.Small.Separation

/-!
# Erasing the marked strands of a closed row

The code of a closed row in either part of the library has the crossings of its tangles in blocks, in the
order of the tangles.  For a colouring of a row of three tangles and a band by reflections and a
mark that generates the group, the crossings that touch the mark fill the blocks of the two
tangles beside the marked gap, as soon as these are clasps, and no others.  So the bracket of the
rest is that of the row with `∞` in their places.

## Main results

* `Canon.RowBracket.kauffmanBracket_erasure_closedRow`
* `Montesinos.exists_erased_blocks`
* `Montesinos.kauffmanBracket_erased`
-/

noncomputable section

namespace Canon.RowBracket

open UnorientedVirtualTangleDiagram
open Sum (inl inr)

theorem numCrossings_rationalTangle (l : List ℤ) :
    (rationalTangle l).numCrossings = (Diagram.rationalTangle l).numCrossings := by
  obtain ⟨-, e, -⟩ := isIso_iff.1 (Diagram.isIso_rationalTangle_toUnoriented l)
  exact Fin.equiv_iff_eq.1 ⟨e⟩

/-- The two codes of a row have their flagged crossings at corresponding numbers. -/
theorem exists_blockEquiv : ∀ ks : List (Bool × List ℤ),
    (∀ p ∈ ks, (rationalTangle p.2).edge (inr 0) ≠ inr 3) →
    (rowCode (ks.map Prod.snd)).edge (inr 0) ≠ inr 3 ∧
      ∃ (e : Fin (rowCode (ks.map Prod.snd)).numCrossings ≃
          Fin (Diagram.rowTangle (ks.map Prod.snd)).numCrossings)
        (r : Fin (rowCode (ks.map Prod.snd)).numCrossings → Bool),
        (rowCode (ks.map Prod.snd)).numFreeCircles =
          (Diagram.rowTangle (ks.map Prod.snd)).loops ∧
        (∀ x, placeEquiv (D' := (Diagram.rowTangle (ks.map Prod.snd)).toUnoriented) e r
            ((rowCode (ks.map Prod.snd)).edge x) =
          (Diagram.rowTangle (ks.map Prod.snd)).toUnoriented.edge (placeEquiv e r x)) ∧
        ∀ c : Fin _, ErasedAt ks (e c) ↔ ErasedAt ks c
  | [], _ => by
    obtain ⟨hf, e, r, he⟩ := isIso_iff.1 (Diagram.isIso_rationalTangleAux_toUnoriented false [])
    exact ⟨by decide, e, r, hf, he, fun _ => Iff.rfl⟩
  | (b, l) :: ks, h => by
    obtain ⟨hl, hks⟩ := List.forall_mem_cons.1 h
    obtain ⟨h0, eV, rV, hfV, hedgeV, hblock⟩ := exists_blockEquiv ks hks
    obtain ⟨hfU, eU, rU, hedgeU⟩ :=
      isIso_iff.1 (Diagram.isIso_rationalTangle_toUnoriented l)
    obtain ⟨hfree, hedge⟩ := Diagram.edge_sum_tangleSum eU rU hfU hedgeU eV rV hfV hedgeV h0
    refine ⟨edge_sum_zero_ne hl h0, _, _, hfree, hedge, fun c => ?_⟩
    refine Fin.addCases (fun k => ?_) (fun k => ?_) c
    · rw [erasedAt_cons_of_lt (c := (Fin.castAdd _ k).val) k.isLt]
      refine erasedAt_cons_of_lt ?_
      refine lt_of_eq_of_lt (b := (eU k).val) ?_
        (lt_of_lt_of_eq (eU k).isLt (numCrossings_rationalTangle l).symm)
      exact congrArg Fin.val ((congrArg finSumFinEquiv (congrArg (Sum.map eU eV)
        (finSumFinEquiv_symm_apply_castAdd k))).trans (finSumFinEquiv_apply_left _))
    · have hk : (finSumFinEquiv.symm.trans ((Equiv.sumCongr eU eV).trans finSumFinEquiv))
          (Fin.natAdd (rationalTangle l).numCrossings k) = Fin.natAdd _ (eV k) :=
        (congrArg finSumFinEquiv (congrArg (Sum.map eU eV)
          (finSumFinEquiv_symm_apply_natAdd k))).trans (finSumFinEquiv_apply_right _)
      refine Iff.trans ?_ ((hblock k).trans (erasedAt_cons_add b l ks k).symm)
      rw [← erasedAt_cons_add b l ks (eV k)]
      exact iff_of_eq (congrArg (ErasedAt ((b, l) :: ks)) ((congrArg Fin.val hk).trans
        (congrArg (· + (eV k).val) (numCrossings_rationalTangle l).symm)))

/-- The crossing of a dart in a row does not depend on its slot. -/
theorem rowDart_mk : ∀ (l : List (List ℤ)) (j : Fin l.length)
    (k : Fin (Diagram.rationalTangle l[j]).numCrossings) (i i' : ZMod 4),
    (Diagram.rowDart l j (k, i)).1 = (Diagram.rowDart l j (k, i')).1 ∧
      (Diagram.rowDart l j (k, i)).2 = i
  | _ :: _, ⟨0, _⟩, _, _, _ => ⟨rfl, rfl⟩
  | _ :: l, ⟨j + 1, h⟩, k, i, i' =>
    have := rowDart_mk l ⟨j, Nat.lt_of_succ_lt_succ h⟩ k i i'
    ⟨congrArg (Fin.natAdd _) this.1, this.2⟩

/-- The crossings of a tangle are flagged with the tangle. -/
theorem erasedAt_rowDart : ∀ (ks : List (Bool × List ℤ)) (j : Fin (ks.map Prod.snd).length)
    (d : Fin (Diagram.rationalTangle (ks.map Prod.snd)[j]).numCrossings × ZMod 4),
    ErasedAt ks (Diagram.rowDart (ks.map Prod.snd) j d).1.val ↔
      (ks[j.val]'(by simpa using j.isLt)).1 = true
  | (b, l) :: ks, ⟨0, h⟩, d =>
    erasedAt_cons_of_lt (lt_of_lt_of_eq d.1.isLt (numCrossings_rationalTangle l).symm)
  | (b, l) :: ks, ⟨j + 1, h⟩, d => by
    refine Iff.trans ?_ (erasedAt_rowDart ks ⟨j, Nat.lt_of_succ_lt_succ h⟩ d)
    rw [← erasedAt_cons_add b l ks, numCrossings_rationalTangle]
    exact Iff.rfl

/-- **The bracket of a closed row after some clasps are erased.** -/
theorem kauffmanBracket_erasure_closedRow (ks : List (Bool × List ℤ))
    (hne : ∀ p ∈ ks, (rationalTangle p.2).edge (inr 0) ≠ inr 3)
    (hks : ∀ p ∈ ks, p.1 = true → IsClasp p.2)
    {S : Finset (Fin (Diagram.closedRow (ks.map Prod.snd)).toUnoriented.numCrossings)}
    (hS : ∀ c : Fin _, c ∈ S ↔ ErasedAt ks c) {E : UnorientedDiagram}
    {i : Fin E.numCrossings → Fin (Diagram.closedRow (ks.map Prod.snd)).toUnoriented.numCrossings}
    (h : (Diagram.closedRow (ks.map Prod.snd)).toUnoriented.IsErasure S E i) :
    E.kauffmanBracket = circleValue * value variableUnit (withInfty ks) := by
  classical
  obtain ⟨-, e, r, hfree, hedge, hblock⟩ := exists_blockEquiv ks hne
  have hclose := Diagram.edge_joinLastEnds_closeUp e r hfree hedge Diagram.endNW Diagram.endNE
    Diagram.endSW Diagram.endSE (by decide) (by decide) (Equiv.refl _)
    (Or.inl ⟨by decide, by decide, by decide, by decide⟩)
  obtain ⟨hf, hslots⟩ := hclose
  have key : ∀ X, (rowCode (ks.map Prod.snd)).renumberEnds (Equiv.refl (Fin 4)) = X →
      ∀ {E₀ : UnorientedDiagram} {i₀ : Fin E₀.numCrossings → Fin X.numeratorClosure.numCrossings},
        X.numeratorClosure.IsErasure (Finset.univ.filter fun c => ErasedAt ks c.val) E₀ i₀ →
        E₀.IsIso E := by
    rintro X rfl E₀ i₀ h₀
    exact h₀.isIso_of_slotEquiv h (UnorientedDiagram.IsIso.numComponents_eq ⟨hf, e, r, hslots⟩)
      e r (fun c => (hS (e c)).trans ((hblock c).trans
        (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]))) hslots
  obtain ⟨E₀, i₀, h₀⟩ := UnorientedDiagram.exists_isErasure
    (rowCode (ks.map Prod.snd)).numeratorClosure
    (Finset.univ.filter fun c => ErasedAt ks c.val)
  rw [← (key _ (renumberEnds_equiv_refl _) h₀).kauffmanBracket_eq]
  exact kauffmanBracket_erasure_flagged ks hks (fun c => by simp) h₀

end Canon.RowBracket

namespace Montesinos

open Sum (inl inr)
open Canon (InvolutionClass)
open Canon.RowBracket (IsClasp ErasedAt withInfty rowDart_mk erasedAt_rowDart)
open Diagram (endNW endNE endSW endSE montesinosOfRat continuedFraction IsTangleColouring)

section Walk

variable {G : Type} [Group G] {M : InvolutionClass G} {P : G → Prop}

/-- From a dart at a crossing along the strand through it and the arc after it. -/
def strandStep (T : TangleB.PD 2 2) : T.Dart → T.Dart
  | inl (k, i) => T.edge (inl (k, i + 2))
  | inr z => inr z

variable (hP : ∀ g x, P (g * x * g⁻¹) ↔ P x) {T : TangleB.PD 2 2} {c : T.Dart → G}
include hP

theorem pred_add_two (hc : IsTangleColouring M T c) (k : Fin T.numCrossings) (i : ZMod 4) :
    P (c (inl (k, i + 2))) ↔ P (c (inl (k, i))) := by
  obtain ⟨h₁, h₂⟩ := hc.crossing k
  have h₂' : P (c (inl (k, 2 + if T.oddOver k then 0 else 1))) ↔
      P (c (inl (k, if T.oddOver k then 0 else 1))) := by
    rw [show c (inl (k, 2 + if T.oddOver k then 0 else 1)) = _ from h₂]
    exact Canon.UnorientedDiagram.pred_conj hP (hc.mem _)
  have h₁' : P (c (inl (k, 3 + if T.oddOver k then 0 else 1))) ↔
      P (c (inl (k, 1 + if T.oddOver k then 0 else 1))) := by
    rw [show c (inl (k, 3 + if T.oddOver k then 0 else 1)) = _ from h₁]
  generalize (if T.oddOver k then (0 : ZMod 4) else 1) = s at h₁' h₂'
  rcases (by decide : ∀ i s : ZMod 4, i = s ∨ i = 1 + s ∨ i = 2 + s ∨ i = 3 + s) i s with
    rfl | rfl | rfl | rfl
  · rwa [add_comm]
  · rwa [show 1 + s + 2 = 3 + s by ring]
  · rw [show 2 + s + 2 = s + 4 by ring, show (4 : ZMod 4) = 0 from rfl, add_zero]
    exact h₂'.symm
  · rw [show 3 + s + 2 = 1 + s + 4 by ring, show (4 : ZMod 4) = 0 from rfl, add_zero]
    exact h₁'.symm

theorem pred_iterate_strandStep (hc : IsTangleColouring M T c) (m : ℕ) (z : Fin 2 ⊕ Fin 2) :
    P (c ((strandStep T)^[m] (T.edge (inr z)))) ↔ P (c (inr z)) := by
  induction m with
  | zero => exact iff_of_eq (congrArg P (hc.edge _))
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    refine Iff.trans ?_ ih
    rcases (strandStep T)^[m] (T.edge (inr z)) with ⟨k, i⟩ | w
    · exact (iff_of_eq (congrArg P (hc.edge _))).trans (pred_add_two hP hc k i)
    · exact Iff.rfl

omit hP in
/-- Both strands of a clasp pass every crossing. -/
theorem exists_strandStep_eq {a : ℤ} (ha : a = 2 ∨ a = -2 ∨ a = 4 ∨ a = -4) :
    ∀ z ∈ [endNW, endNE], ∀ k : Fin (Diagram.rationalTangle [0, a]).numCrossings,
      ∃ m : Fin 9, ∃ i : ZMod 4,
        (strandStep (Diagram.rationalTangle [0, a]))^[m.val]
          ((Diagram.rationalTangle [0, a]).edge (inr z)) = inl (k, i) := by
  rcases ha with rfl | rfl | rfl | rfl <;> decide +kernel

/-- A clasp with a marked upper end is marked at every crossing. -/
theorem exists_pred_clasp {l : List ℤ} (hl : IsClasp l) {c : (Diagram.rationalTangle l).Dart → G}
    (hc : IsTangleColouring M (Diagram.rationalTangle l) c)
    (h : P (c (inr endNW)) ∨ P (c (inr endNE))) (k : Fin (Diagram.rationalTangle l).numCrossings) :
    ∃ i, P (c (inl (k, i))) := by
  obtain ⟨a, ha, rfl⟩ := hl
  obtain ⟨z, hz, hPz⟩ : ∃ z ∈ [endNW, endNE], P (c (inr z)) := by
    rcases h with h | h
    exacts [⟨_, by simp, h⟩, ⟨_, by simp, h⟩]
  obtain ⟨m, i, hm⟩ := exists_strandStep_eq ha z hz k
  exact ⟨i, hm ▸ (pred_iterate_strandStep hP hc m.val z).2 hPz⟩

end Walk

/-- A tangle whose left ends and upper right end are unmarked has no marked colour. -/
theorem not_isMarked_of_ends {n : ℕ} {l : List ℤ}
    {c : (Diagram.rationalTangle l).Dart → MarkedGroup n}
    (hc : IsTangleColouring (markedClass n) (Diagram.rationalTangle l) c)
    (h₁ : ¬IsMarked (c (inr endNW))) (h₂ : ¬IsMarked (c (inr endSW)))
    (h₃ : ¬IsMarked (c (inr endNE))) (y) : ¬IsMarked (c y) := by
  obtain ⟨N, hN⟩ := Diagram.exists_isPattern_rationalTangle l
  have h := (Diagram.IsPattern.colours_spec (p := (Diagram.fraction l).1)
    (q := (Diagram.fraction l).2) hN hc).2.2.1 y
  have hle : Subgroup.closure {c (inr endNW), c (inr endSW), c (inr endNE)} ≤
      (MonoidHom.snd (DihedralGroup n) (Multiplicative (ZMod 2))).ker := by
    refine (Subgroup.closure_le _).2 ?_
    rintro x (rfl | rfl | rfl)
    exacts [not_not.1 h₁, not_not.1 h₂, not_not.1 h₃]
  exact fun hy => hy (hle h)

/-- A colouring of a row of three tangles and a band is a family of colourings of these tangles,
and its colours at the cuts form a tuple of the row. -/
theorem exists_cuts {G : Type} [Group G] {M : InvolutionClass G} {e : ℤ} {a b c : ℚ}
    (hden : ∀ x ∈ [a, b, c], 2 ≤ x.den)
    (C : (montesinosOfRat e [a, b, c]).toUnoriented.Colouring M)
    (hC : Subgroup.closure C.colours = ⊤) :
    ∃ Q cs h, Diagram.IsRowData M ([a, b, c].map continuedFraction ++ [[e]]) Q cs ∧
      (∀ j d, C.slot ((Diagram.closedRow ([a, b, c].map continuedFraction ++ [[e]])).slotMap.symm
        (Diagram.rowDart _ j d)) = cs j (inl d)) ∧
      Diagram.IsMontesinosTuple M e [a, b, c] (fun j => (Q j).1) h ∧
      (∀ j ≤ 4, (Q j).2 = (Q j).1 * h) ∧ (Q 4).1 = (Q 0).1 ∧
      Subgroup.closure {x | ∃ j < 3, x = (Q j).1 ∨ x = (Q j).1 * h} = ⊤ := by
  obtain ⟨s, -, hfree, -, -⟩ := Diagram.exists_montesinosEndSlots e [a, b, c] (by simp) hden
  set l := [a, b, c].map continuedFraction ++ [[e]] with hl
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∈ M.carrier := ⟨_, C.slot_mem (s ⟨0, by simp⟩)⟩
  obtain ⟨cT, hcT, hN, -, hslot⟩ := Diagram.exists_tangleColouring_of_numerator
    (T := Diagram.rowTangle l) C hx₀
  obtain ⟨Q, cs, hd, hcs, f₁, -, f₃, -⟩ := hcT.exists_rowData l
  choose N hN' using fun j : Fin l.length => Diagram.exists_isPattern_rationalTangle l[j]
  have hspec := fun j : Fin l.length => Diagram.IsPattern.colours_spec
    (p := (Diagram.fraction l[j]).1) (q := (Diagram.fraction l[j]).2) (hN' j) (hd.colouring j)
  set h := (Q 0).1 * (Q 0).2 with hh
  have hlen : l.length = 4 := rfl
  have hprod : ∀ j ≤ 4, (Q j).1 * (Q j).2 = h := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      have := (hspec ⟨j, by omega⟩).1
      rw [(hd.east _).1, (hd.east _).2, (hd.west _).1, (hd.west _).2] at this
      exact this.trans (ih (by omega))
  have h2 : ∀ j ≤ 4, (Q j).2 = (Q j).1 * h := fun j hj => by
    rw [← hprod j hj, ← mul_assoc, M.mul_self _ (hd.mem j (hlen ▸ hj)).1, one_mul]
  have h4 : (Q 4).1 = (Q 0).1 := f₃.symm.trans (hN.symm.trans f₁)
  have hrel : ∀ j : Fin l.length, ((Q j).1 * (Q (j + 1)).1) ^ (Diagram.fraction l[j]).2 =
      h ^ (Diagram.fraction l[j]).1 := fun j => by
    have := (hspec j).2.1
    rw [(hd.east _).1, (hd.west _).1, (hd.west _).2, hprod j (hlen ▸ j.2.le)] at this
    exact this
  have h3 : (Q 3).1 = h ^ e * (Q 0).1 := by
    have := hrel ⟨3, by omega⟩
    simp only [show l[(⟨3, by omega⟩ : Fin l.length)] = [e] from rfl, Diagram.fraction, mul_one,
      add_zero, zpow_one] at this
    rw [← this, h4, mul_assoc, M.mul_self _ (hd.mem 0 (Nat.zero_le _)).1, mul_one]
  refine ⟨Q, cs, h, hd, fun j d => (hslot _).trans (hcs j d),
    ⟨fun j hj => ?_, h3, fun j hj => ?_⟩, h2, h4, ?_⟩
  · simp only [List.length_cons, List.length_nil] at hj
    exact ⟨(hd.mem j (by omega)).1, h2 j (by omega) ▸ (hd.mem j (by omega)).2⟩
  · simp only [List.length_cons, List.length_nil] at hj
    obtain ⟨ε, hε, hf⟩ := Diagram.fraction_continuedFraction_eq [a, b, c][j]
    have := hrel ⟨j, by omega⟩
    have hget : l[(⟨j, by omega⟩ : Fin l.length)] = continuedFraction [a, b, c][j] := by
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      all_goals rfl
    rw [hget, hf] at this
    exact (Diagram.zpow_eq_zpow_sign hε).1 this
  · set K := Subgroup.closure {x | ∃ j < 3, x = (Q j).1 ∨ x = (Q j).1 * h}
    have hK : ∀ j < 3, (Q j).1 ∈ K ∧ (Q j).1 * h ∈ K := fun j hj =>
      ⟨Subgroup.subset_closure ⟨j, hj, Or.inl rfl⟩, Subgroup.subset_closure ⟨j, hj, Or.inr rfl⟩⟩
    have hhK : h ∈ K := by
      simpa using mul_mem (inv_mem (hK 0 (by omega)).1) (hK 0 (by omega)).2
    have hQ : ∀ j ≤ 4, (Q j).1 ∈ K ∧ (Q j).2 ∈ K := fun j hj => by
      have h1 : (Q j).1 ∈ K := by
        rcases (by omega : j < 3 ∨ j = 3 ∨ j = 4) with hj' | rfl | rfl
        exacts [(hK j hj').1, h3 ▸ mul_mem (zpow_mem hhK e) (hK 0 (by omega)).1,
          h4 ▸ (hK 0 (by omega)).1]
      exact ⟨h1, h2 j hj ▸ mul_mem h1 hhK⟩
    refine eq_top_iff.2 (hC ▸ (Subgroup.closure_le _).2 ?_)
    rintro x (⟨y, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨j, d, hjd⟩ := Diagram.rowDart_surjective l ((Diagram.closedRow l).slotMap y)
      have hy : C.slot y = cs j (inl d) := by
        refine Eq.trans ?_ ((hslot _).trans (hcs j d))
        rw [hjd]
        exact congrArg C.slot ((Diagram.closedRow l).slotMap.symm_apply_apply y).symm
      rw [hy]
      refine (Subgroup.closure_le _).2 ?_ ((hspec j).2.2.1 (inl d))
      have := j.isLt
      rintro z (rfl | rfl | rfl)
      · exact (hd.west j).1 ▸ (hQ j (by omega)).1
      · exact (hd.west j).2 ▸ (hQ j (by omega)).2
      · exact (hd.east j).1 ▸ (hQ (j + 1) (by omega)).1
    · exact (finCongr hfree i).elim0

variable {n : ℕ}

/-- The tangles beside the gap `j` of a row of three tangles and a band are flagged. -/
def gapFlags (e : ℤ) (a b c : ℚ) (j : ℕ) : List (Bool × List ℤ) :=
  [(decide (j ≠ 2), continuedFraction a), (decide (j ≠ 0), continuedFraction b),
    (decide (j ≠ 1), continuedFraction c), (false, [e])]

/-- **The crossings that touch the mark**: those of the two tangles beside the marked gap, when
these are clasps and the gap is not that of the band. -/
theorem exists_erased_blocks (hn : 3 ≤ n) {e : ℤ} {a b c : ℚ}
    (hden : ∀ x ∈ [a, b, c], 2 ≤ x.den)
    (C : (montesinosOfRat e [a, b, c]).toUnoriented.Colouring (markedClass n))
    (hC : Subgroup.closure C.colours = ⊤) :
    ∃ j < 3, (∀ hj : (j + 1) % 3 < [a, b, c].length, n ∣ ([a, b, c][(j + 1) % 3]'hj).den) ∧
      ((j ≠ 0 ∧ ∀ p ∈ gapFlags e a b c j, p.1 = true → IsClasp p.2) →
        ∀ x : Fin _, x ∈ C.erased IsMarked ↔ ErasedAt (gapFlags e a b c j) x) := by
  obtain ⟨Q, cs, h, hd, hcs, ht, h2, h4, hgen⟩ := exists_cuts hden C hC
  obtain ⟨rfl, j, hj, hjm, hother, hdvd⟩ :=
    exists_marked_gap (l := [a, b, c]) hn rfl ht hgen
  refine ⟨j, hj, hdvd, fun ⟨hj0, hclasp⟩ x => ?_⟩
  have h3 : (Q 3).1 = (Q 0).1 := by
    have h := ht.closing
    simp only [one_zpow, one_mul] at h
    exact h
  have hU : ∀ i ≤ 4, i ≠ j → ¬IsMarked (Q i).1 ∧ ¬IsMarked (Q i).2 := fun i hi hij => by
    rw [h2 i hi, mul_one, and_self]
    rcases (by omega : i < 3 ∨ i = 3 ∨ i = 4) with hi' | rfl | rfl
    exacts [hother i hi' hij, h3 ▸ hother 0 (by omega) (Ne.symm hj0),
      h4 ▸ hother 0 (by omega) (Ne.symm hj0)]
  have hmark : IsMarked (Q j).1 := by
    rw [show (Q j).1 = mark from hjm]
    exact isMarked_mark
  obtain ⟨j', ⟨k, i₀⟩, hk⟩ := Diagram.rowDart_surjective ([a, b, c].map continuedFraction ++ [[e]])
    ((Diagram.closedRow ([a, b, c].map continuedFraction ++ [[e]])).slotMap (x, (0 : Fin 4)))
  have hx : (Diagram.rowDart ([a, b, c].map continuedFraction ++ [[e]]) j' (k, i₀)).1 = x := congrArg Prod.fst hk
  have hslots : (∃ s, IsMarked (C.slot (x, s))) ↔ ∃ i, IsMarked (cs j' (inl (k, i))) := by
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨((Diagram.closedRow ([a, b, c].map continuedFraction ++ [[e]])).slotMap (x, s)).2, ?_⟩
      rw [← hcs]
      convert hs using 2
      refine congrArg C.slot (?_ : _ = (x, s))
      refine ((Diagram.closedRow ([a, b, c].map continuedFraction ++ [[e]])).slotMap.symm_apply_eq).2 (Prod.ext ?_ (rowDart_mk ([a, b, c].map continuedFraction ++ [[e]]) j' k _ i₀).2)
      exact (rowDart_mk ([a, b, c].map continuedFraction ++ [[e]]) j' k _ i₀).1.trans hx
    · rintro ⟨i, hi⟩
      rw [← hcs] at hi
      refine ⟨((Diagram.closedRow ([a, b, c].map continuedFraction ++ [[e]])).slotMap.symm (Diagram.rowDart ([a, b, c].map continuedFraction ++ [[e]]) j' (k, i))).2, ?_⟩
      convert hi using 2
      refine congrArg C.slot ?_
      exact Prod.ext (hx.symm.trans (rowDart_mk ([a, b, c].map continuedFraction ++ [[e]]) j' k i i₀).1.symm) rfl
  have herased : x ∈ C.erased IsMarked ↔ ∃ s, IsMarked (C.slot (x, s)) :=
    ⟨fun h => ((C.mem_erased isMarked_conj x 0).1 h).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩,
      fun ⟨s, hs⟩ => (C.mem_erased isMarked_conj x s).2 (Or.inl hs)⟩
  rw [herased, hslots, ← hx]
  refine Iff.trans ?_ (erasedAt_rowDart (gapFlags e a b c j) j' (k, i₀)).symm
  by_cases hb : ((gapFlags e a b c j)[j'.val]'(by simpa [gapFlags] using j'.isLt)).1 = true
  · refine iff_of_true ?_ hb
    refine exists_pred_clasp isMarked_conj ?_ (hd.colouring j') ?_ k
    · have := hclasp _ (List.getElem_mem _) hb
      fin_cases j' <;> exact this
    · rw [(hd.west j').1, (hd.east j').1]
      have := j'.isLt
      obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
      all_goals fin_cases j' <;> simp_all [gapFlags]
  · refine iff_of_false (fun ⟨i, hi⟩ => ?_) hb
    have hne : j'.val ≠ j ∧ j'.val + 1 ≠ j := by
      obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
      all_goals fin_cases j' <;> simp_all [gapFlags]
    have := j'.isLt
    exact not_isMarked_of_ends (hd.colouring j')
      ((hd.west j').1 ▸ (hU j' (by simp at this; omega) hne.1).1)
      ((hd.west j').2 ▸ (hU j' (by simp at this; omega) hne.1).2)
      ((hd.east j').1 ▸ (hU (j' + 1) (by simp at this; omega) hne.2).1) _ hi

open Canon Canon.RowBracket Canon.UnorientedDiagram Canon.UnorientedVirtualTangleDiagram in
/-- **The bracket that remains**: when the marked gap can only lie beside two clasps and the
tangle between the reflections is `l`, that of `l + ∞` and a circle, up to the band. -/
theorem kauffmanBracket_erased (hn : 3 ≤ n) {e : ℤ} {a b c : ℚ}
    (hden : ∀ x ∈ [a, b, c], 2 ≤ x.den) {l : List ℤ}
    (hgap : ∀ j < 3, (∀ hj : (j + 1) % 3 < [a, b, c].length,
        n ∣ ([a, b, c][(j + 1) % 3]'hj).den) →
      j = 1 ∧ l = continuedFraction c ∧ IsClasp (continuedFraction a) ∧
          IsClasp (continuedFraction b) ∨
        j = 2 ∧ l = continuedFraction a ∧ IsClasp (continuedFraction b) ∧
          IsClasp (continuedFraction c))
    (C : (montesinosOfRat e [a, b, c]).toUnoriented.Colouring (markedClass n))
    (hC : Subgroup.closure C.colours = ⊤) {E : UnorientedDiagram}
    {i : Fin E.numCrossings → Fin (montesinosOfRat e [a, b, c]).toUnoriented.numCrossings}
    (h : (montesinosOfRat e [a, b, c]).toUnoriented.IsErasure (C.erased IsMarked) E i) :
    E.kauffmanBracket = circleValue * (circleValue *
      (((kinkUnit ^ e : _ˣ) : LaurentPolynomial ℤ) * value variableUnit [l, []])) := by
  obtain ⟨j, hj, hdvd, hblocks⟩ := exists_erased_blocks hn hden C hC
  have hcases := hgap j hj hdvd
  have hclasp : j ≠ 0 ∧ ∀ p ∈ gapFlags e a b c j, p.1 = true → IsClasp p.2 := by
    rcases hcases with ⟨rfl, -, ha, hb⟩ | ⟨rfl, -, hb, hc⟩ <;> simp [gapFlags, *]
  have hne : ∀ p ∈ gapFlags e a b c j,
      (UnorientedVirtualTangleDiagram.rationalTangle p.2).edge (inr 0) ≠ inr 3 := by
    have hcf : ∀ x ∈ [a, b, c], (UnorientedVirtualTangleDiagram.rationalTangle
        (continuedFraction x)).edge (inr 0) ≠ inr 3 := fun x hx => by
      obtain ⟨q, r, hq, hr⟩ := exists_continuedFraction_eq_cons (hden x hx)
      rw [hq]
      exact UnorientedVirtualTangleDiagram.edge_rationalTangle_zero_ne hr
    simp only [gapFlags, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true] at hcf ⊢
    exact ⟨hcf.1, hcf.2.1, hcf.2.2,
      UnorientedVirtualTangleDiagram.edge_rationalTangle_zero_ne (by simp)⟩
  have key := kauffmanBracket_erasure_closedRow (gapFlags e a b c j) hne hclasp.2
    (fun x => hblocks hclasp x) h
  rw [key]
  congr 1
  have hband : rationalPair variableUnit [e] = bandPair variableUnit e := by
    simp [rationalPair, rationalPairAux, combMul]
  have hk : (bandPair variableUnit e).1 + circleValue * (bandPair variableUnit e).2 =
      ((kinkUnit ^ e : _ˣ) : LaurentPolynomial ℤ) := by
    rw [← loop_variableUnit, (split_bandPair variableUnit e).2]
    rfl
  have hz : rationalPair variableUnit ([] : List ℤ) = (0, 1) := rfl
  rcases hcases with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ <;>
    · simp only [withInfty, gapFlags, ne_eq, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one,
        OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, not_true_eq_false, decide_true,
        decide_false, List.map_cons, List.map_nil, Bool.false_eq_true, if_true, if_false, value,
        rowPair, List.foldr_cons, List.foldr_nil, hband, hz, combMul, ← hk, loop_variableUnit]
      ring

end Montesinos
