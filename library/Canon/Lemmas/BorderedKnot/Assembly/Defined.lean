/-
The partial products of a marked sliced diagram are type D structures and its complex is one.
-/
import Canon.BorderedKnot.Complex
import Canon.Lemmas.BorderedKnot.Assembly.Pairing
import Canon.Lemmas.BorderedKnot.Assembly.Start
import Canon.Lemmas.BorderedKnot.Euler.Partial
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Basis
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Glue
import Canon.Lemmas.BorderedKnot.RowProduct
import Canon.Lemmas.BorderedKnot.TerminalLaws

/-!
# The assembly of the complex

Row by row the partial products stay defined type D structures, graded by the pairing of the
points of their line by the strands above.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.isAssembled`: all partial products.
* `BorderedKnot.MarkedSlicedDiagram.isComplex_complex_of_crossing`: the complex is a complex.
-/

namespace BorderedKnot

open Diagram DAOperations BorderedKnot.StateSum Finset

namespace MarkedSlicedDiagram

variable (D : MarkedSlicedDiagram)

/-- A partial product that is defined, is a type D structure, and is graded by a pairing of the
points of its line by the strands above it. -/
structure IsAssembled (j : ℕ) (A : PartialProduct) : Prop where
  defined : A.defined
  subset : A.upward ⊆ Icc 1 A.points
  bimodule : A.module.IsDABimodule
  paired : ∃ f, A.module.IsGradedBy (Sum.map f id) ∧ IsPairing D.word j f

/-- The upward points of an image stay on the line. -/
theorem image_swap_subset {m i : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 m) (hi : 1 ≤ i)
    (him : i + 1 ≤ m) : S.image (Equiv.swap i (i + 1)) ⊆ Icc 1 m := by
  intro t ht
  obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
  have := mem_Icc.1 (hS ha)
  rw [mem_Icc, Equiv.swap_apply_def]
  split_ifs <;> omega

/-- **One more row keeps the assembly.** -/
theorem IsAssembled.addRow
    (hpos : ∀ (m k : ℕ) (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule)
    {j : ℕ} {A : PartialProduct} (h : D.IsAssembled j A) (hA : D.IsPartialOf j A)
    (hj : j + 1 < D.word.length) :
    D.IsAssembled (j + 1) (A.addRow (Sliced.layer D.word j) (D.dir.getD (j + 1) [])) := by
  obtain ⟨m, k, S, X, corners, dfd⟩ := A
  obtain ⟨hdef, hS, hX, f, hAA, hf⟩ := h
  obtain ⟨hpts, hocc, hup, -⟩ := hA
  dsimp only at hdef hS hX hAA hpts hocc hup
  obtain ⟨q, hr⟩ := RowShape.exists D.closed.1 D.closed.2 D.oriented
    (show j < D.word.length by omega)
  set s := Sliced.layer D.word j with hs
  set p := turnAt s with hp
  have hkind : pieceKind s = turnPiece s := pieceKind_eq_turnPiece s
  have hc : pieceIndex s = p + 1 := pieceIndex_eq_turnAt s
  have htop : simpleEnds s true = _ := hr.top
  have hne := hr.ne_id
  cases he : turnPiece s <;> rw [he] at hkind htop hr hne <;>
    simp only [Elementary.ends, ne_eq, not_true] at htop hne
  case crossPos | crossNeg =>
    have hi : 1 ≤ p + 1 ∧ p + 1 + 1 ≤ m := by omega
    rw [PartialProduct.addRow, hc, hkind]
    dsimp only
    first
    | obtain ⟨h₁, h₂, h₃⟩ :=
        positiveCrossing_box hi.1 hi.2 (hpos m k S (p + 1) hi.1 hi.2) hX hAA
      exact ⟨⟨hdef, h₁, h₂, hocc, image_swap_subset hS hi.1 hi.2, _,
        h₃.isAdapted_pairs fun _ => hocc⟩, image_swap_subset hS hi.1 hi.2, h₂, _, h₃,
        hf.crossing hr rfl fun t => rfl⟩
    | obtain ⟨h₁, h₂, h₃⟩ := negativeCrossing_box (S := S) hi.1 hi.2
        (negativeCrossing_isDABimodule_of_structure_eq
          fun g as g' => (hpos m k S (p + 1) hi.1 hi.2).structure_eq g as g') hX hAA
      exact ⟨⟨hdef, h₁, h₂, hocc, image_swap_subset hS hi.1 hi.2, _,
        h₃.isAdapted_pairs fun _ => hocc⟩, image_swap_subset hS hi.1 hi.2, h₂, _, h₃,
        hf.crossing hr rfl fun t => rfl⟩
  case max =>
    rw [PartialProduct.addRow, hc, hkind]
    dsimp only
    obtain ⟨h₁, h₂, h₃⟩ := maximum_box hS (Nat.le_add_left 1 p) (by omega)
      ((D.dir.getD (j + 1) []).getD p false) hX hAA
    have hsub : maximumPoints (p + 1) ((D.dir.getD (j + 1) []).getD p false) S ⊆ Icc 1 (m + 2) := by
      intro t ht
      simp only [maximumPoints, mem_insert, mem_image] at ht
      rcases ht with rfl | ⟨a, ha, rfl⟩
      · rw [mem_Icc]
        split_ifs <;> omega
      · exact shiftUp_mem_Icc (hS ha)
    have hk : 2 * (k + 1) = m + 2 := by omega
    refine ⟨⟨hdef, h₁, h₂, hk, hsub, _, h₃.isAdapted_pairs fun _ => hk⟩, hsub, h₂, _, h₃,
      hf.maximum hr rfl ?_ ?_ fun t ht₁ ht₂ => ?_⟩
    · simp [maximumPairing]
    · simp [maximumPairing]
    · rw [maximumPairing, if_neg ht₁, if_neg (by omega)]
      rfl
  case min =>
    have hone : p + 1 ∈ S ↔ p + 1 + 1 ∉ S := by
      have hm : StateSum.dir D.dir j (p + 1) = !StateSum.dir D.dir j p := hr.min_turn rfl
      rw [hup, mem_upwardPoints_getD, mem_upwardPoints_getD]
      simp only [Nat.add_sub_cancel]
      rw [hm]
      cases StateSum.dir D.dir j p <;> simp
    have hne' : f (p + 1) ≠ p + 1 + 1 :=
      hf.ne_minimum D.isRowDiagram D.sameCycle_stepPerm hr rfl hj
    rw [PartialProduct.addRow, hc, hkind]
    dsimp only [reducedMinimum]
    obtain ⟨h₁, h₂, h₃⟩ :=
      minimum_box (hpos m k) hS (Nat.le_add_left 1 p) (by omega) hone hX hAA hne'
    have hsub : minimumPoints (p + 1) S ⊆ Icc 1 (m - 2) := by
      intro t ht
      rw [minimumPoints_eq_image, mem_image] at ht
      obtain ⟨a, ha, rfl⟩ := ht
      rw [mem_erase, mem_erase] at ha
      have := mem_Icc.1 (hS ha.2.2)
      rw [mem_Icc]
      split_ifs <;> omega
    have hk : 2 * (k - 1) = m - 2 := by omega
    exact ⟨⟨hdef, h₁, h₂, hk, hsub, _, h₃.isAdapted_pairs fun _ => hk⟩, hsub, h₂, _, h₃,
      hf.minimum hr rfl hne' fun t => rfl⟩

/-- **The partial products above the last row are assembled.** -/
theorem isAssembled
    (hpos : ∀ (m k : ℕ) (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule)
    (j : ℕ) (hj : j < D.word.length) : D.IsAssembled j (D.productUpTo j) := by
  induction j with
  | zero =>
    exact ⟨trivial, Finset.empty_subset _, (start_laws (Sum.map id id)).1, id,
      (start_laws (Sum.map id id)).2, isPairing_zero D.isRowDiagram id⟩
  | succ j ih =>
    rw [D.productUpTo_succ (by omega)]
    exact (ih (by omega)).addRow D hpos (D.isPartialOf j (by omega)) hj

/-- The product of the rows above the last one is defined. -/
theorem defined_partialProduct
    (hpos : ∀ (m k : ℕ) (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule) : D.partialProduct.defined := by
  have := D.isRowDiagram.two_le
  rw [partialProduct_eq_productUpTo]
  exact (D.isAssembled hpos _ (by omega)).defined

/-- **The complex of a marked sliced diagram is a complex.** -/
theorem isComplex_complex_of_crossing
    (hpos : ∀ (m k : ℕ) (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule) : D.complex.IsComplex := by
  rw [complex, vComplex, partialProduct_eq_productUpTo]
  have hX := (D.isAssembled hpos (D.word.length - 1) (by
    have := D.isRowDiagram.two_le
    omega)).bimodule
  have hS := D.upward_productUpTo_last
  have htr := D.isTracked_productUpTo (D.word.length - 1) (by
    have := D.isRowDiagram.two_le
    omega)
  obtain ⟨hm, hk⟩ := D.productUpTo_last
  generalize D.productUpTo (D.word.length - 1) = A at hX hS htr hm hk
  obtain ⟨m, k, S, X, corners, dfd⟩ := A
  dsimp only at hX hS htr hm hk
  have hmid := D.left_productUpTo_last htr hm hk
  subst hm hk
  rw [PartialProduct.close_eq hS]
  exact BigradedVComplex.restrictToSquare_isComplex (closeUp_isComplex hS X hX)
    fun p q n hn => closeUp_coeff_even hS X hmid p q hn

/-- **The complex over `F[v]`** is a complex, and its restriction to `F[v ^ 2]` gives it back:
every coefficient has even powers of `v` alone. -/
theorem vComplex_isComplex_and_expand
    (hpos : ∀ (m k : ℕ) (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule) :
    D.vComplex.IsComplex ∧
      ∀ g h, Polynomial.expand (ZMod 2) 2 (D.complex.coefficient g h) =
        D.vComplex.coefficient g h := by
  unfold complex vComplex
  rw [D.partialProduct_eq_productUpTo]
  have hlen := D.isRowDiagram.two_le
  have hX := (D.isAssembled hpos (D.word.length - 1) (by omega)).bimodule
  have htr := D.isTracked_productUpTo (D.word.length - 1) (by omega)
  have hS := D.upward_productUpTo_last
  obtain ⟨hm, hk⟩ := D.productUpTo_last
  generalize D.productUpTo (D.word.length - 1) = A at hX htr hS hm hk
  obtain ⟨m, k, S, X, corners, dfd⟩ := A
  dsimp only at hX htr hS hm hk
  have hmid := D.left_productUpTo_last htr hm hk
  subst hm hk
  rw [PartialProduct.close_eq hS]
  exact ⟨closeUp_isComplex hS X hX, fun g h => BigradedVComplex.expand_contract_of_even
    fun n hn => closeUp_coeff_even hS X hmid g h hn⟩

end MarkedSlicedDiagram

end BorderedKnot
