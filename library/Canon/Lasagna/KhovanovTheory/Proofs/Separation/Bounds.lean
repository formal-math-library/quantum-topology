/-
The rows at and above the top line of the cables of a knot.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.CableHomology
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.TopLine

/-!
# Bounds of the rows of cables from those of codes

Let a code `P` be a diagram of writhe one of the mirror image of a knot with framing minus one.
Its cable with `2r + 1` copies, `r` or `r + 1` of them reversed, has one number of negative
crossings, and the row `j` of such a cable of the knot has the dimension of the rational homology
of the code cable in degree `(0, 1 - j)`.  So bounds for these groups of the code give the bounds
of a top line.

## Main results

* `Lasagna.Theory.IsKhRTwo.exists_cableRow_finrank_of_writhe_one`: the dimensions.
* `Lasagna.Theory.IsKhRTwo.cableRow_bounds`: the bounds at and above the line.
* `Lasagna.Theory.IsKhRTwo.finrank_cableRow_le_cableSize`: the row two below the height.
* `Lasagna.Theory.IsKhRTwo.finrank_cableRow_add_one_le_choose`: the row below the line.
-/

open scoped Manifold ContDiff DirectSum
open Metric Module

noncomputable section

namespace Lasagna

variable {F : Type} [Field F] [CharZero F] {A : Theory.{0} F 2}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube L)
  {P : _root_.Diagram.PD} {o : P.Orientation}

/-- For a code of writhe one the row `j` of a cable of odd class with `2r + 1` strands is seen in
the degree `(0, 1 - j)` of the code cable with `2r + 1` copies. -/
theorem Theory.IsKhRTwo.exists_cableRow_finrank_of_writhe_one (hA : A.IsKhRTwo)
    (hP : P.IsDiagramOfSphere o L.sphereMirror) (hw : P.writhe o = 1)
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1) {α : Fin 1 → ℤ}
    (hα : α 0 = 1 ∨ α 0 = -1) (k : Multiplicity α) :
    ∃ r : ℕ, cableSize k.1 = 2 * (r : ℤ) + 1 ∧
      ∃ od : (P.cable fun _ => 2 * r + 1).Orientation,
        ((Finset.univ.filter fun c => (P.cable fun _ => 2 * r + 1).sign od c = -1).card : ℤ) =
            (2 * r + 1) ^ 2 * (Finset.univ.filter fun c => P.sign o c = -1).card +
              2 * P.writhe o * r * (r + 1) ∧
        ∀ j : ℤ, FiniteDimensional F (A.cableRow T k.1 j) ∧
          finrank F (A.cableRow T k.1 j) =
            finrank ℚ (KhovanovB.homology ℚ (P.cable fun _ => 2 * r + 1) od 0 (1 - j)) := by
  obtain ⟨⟨p, q⟩, h⟩ := k
  have h0 := h 0
  simp only at h0
  have hsq : ((p 0 : ℤ) - q 0) ^ 2 = 1 := by
    rcases hα with hα | hα <;> rw [h0, hα] <;> norm_num
  obtain ⟨od, hneg, hrow⟩ := hA.exists_finrank_cableRow_eq T hP (by rw [hw, hT, neg_neg]) (p, q)
    (n := 2 * min (p 0) (q 0) + 1) (by
      simp only
      rcases hα with hα | hα <;> omega)
  refine ⟨min (p 0) (q 0), ?_, od, ?_, fun j => ⟨(hrow j).1, ?_⟩⟩
  · simp only [cableSize]
    rcases hα with hα | hα <;> omega
  · rw [hneg]
    simp only
    push_cast
    rcases le_total (p 0) (q 0) with hle | hle
    · have hq : (q 0 : ℤ) = p 0 + 1 := by rcases hα with hα | hα <;> omega
      rw [hq, min_eq_left (by omega : (p 0 : ℤ) ≤ p 0 + 1)]
    · have hp : (p 0 : ℤ) = q 0 + 1 := by rcases hα with hα | hα <;> omega
      rw [hp, min_eq_right (by omega : (q 0 : ℤ) ≤ q 0 + 1)]
      ring
  · have e := (hrow j).2
    simp only at e
    rwa [hw, hsq, mul_one, neg_add_eq_sub] at e

/-- **The bounds at and above the line.**  If the code cables have nothing in degree `(0, j)` for
`j` below `-2r - c` and a line there, the cables of the knot of odd class have nothing more than
`c` above their numbers of strands and a line at that height. -/
theorem Theory.IsKhRTwo.cableRow_bounds (hA : A.IsKhRTwo)
    (hP : P.IsDiagramOfSphere o L.sphereMirror) (hw : P.writhe o = 1)
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1) {α : Fin 1 → ℤ}
    (hα : α 0 = 1 ∨ α 0 = -1) (c : ℤ)
    (hcode : ∀ (r : ℕ) (od : (P.cable fun _ => 2 * r + 1).Orientation),
      ((Finset.univ.filter fun c => (P.cable fun _ => 2 * r + 1).sign od c = -1).card : ℤ) =
          (2 * r + 1) ^ 2 * (Finset.univ.filter fun c => P.sign o c = -1).card +
            2 * P.writhe o * r * (r + 1) →
      (∀ j : ℤ, j < -2 * (r : ℤ) - c →
        finrank ℚ (KhovanovB.homology ℚ (P.cable fun _ => 2 * r + 1) od 0 j) = 0) ∧
      finrank ℚ (KhovanovB.homology ℚ (P.cable fun _ => 2 * r + 1) od 0 (-2 * (r : ℤ) - c)) = 1)
    (k : Multiplicity α) :
    (∀ j : ℤ, cableSize k.1 + c < j → A.cableRow T k.1 j = ⊥) ∧
      (∀ v ∈ A.cableRow T k.1 (cableSize k.1 + c), v ≠ 0 →
        ∀ w ∈ A.cableRow T k.1 (cableSize k.1 + c), ∃ s : F, w = s • v) ∧
      A.cableRow T k.1 (cableSize k.1 + c) ≠ ⊥ := by
  obtain ⟨r, hr, od, hneg, hrow⟩ :=
    hA.exists_cableRow_finrank_of_writhe_one T hP hw hT hα k
  obtain ⟨habove, hline⟩ := hcode r od hneg
  have h1 : finrank F (A.cableRow T k.1 (cableSize k.1 + c)) = 1 := by
    rw [(hrow _).2, show (1 : ℤ) - (cableSize k.1 + c) = -2 * (r : ℤ) - c by rw [hr]; ring]
    exact hline
  have := (hrow (cableSize k.1 + c)).1
  refine ⟨fun j hj => ?_, fun v hv hv0 w hw' => ?_, fun h => ?_⟩
  · have := (hrow j).1
    refine Submodule.finrank_eq_zero.1 ?_
    rw [(hrow j).2]
    exact habove _ (by omega)
  · obtain ⟨s, hs⟩ := exists_smul_eq_of_finrank_eq_one h1
      (x := (⟨v, hv⟩ : A.cableRow T k.1 (cableSize k.1 + c)))
      (fun h => hv0 (congrArg Subtype.val h)) ⟨w, hw'⟩
    exact ⟨s, (congrArg Subtype.val hs).symm⟩
  · rw [h, finrank_bot] at h1
    exact zero_ne_one h1

/-- **The row two below the height.**  If the code cables have at most `2r + 1` dimensions in
degree `(0, 2 - c - 2r)`, the row two below `c` above the number of strands has at most as many
dimensions as there are strands. -/
theorem Theory.IsKhRTwo.finrank_cableRow_le_cableSize (hA : A.IsKhRTwo)
    (hP : P.IsDiagramOfSphere o L.sphereMirror) (hw : P.writhe o = 1)
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1) {α : Fin 1 → ℤ}
    (hα : α 0 = 1 ∨ α 0 = -1) (c : ℤ)
    (hcode : ∀ (r : ℕ) (od : (P.cable fun _ => 2 * r + 1).Orientation),
      ((Finset.univ.filter fun c => (P.cable fun _ => 2 * r + 1).sign od c = -1).card : ℤ) =
          (2 * r + 1) ^ 2 * (Finset.univ.filter fun c => P.sign o c = -1).card +
            2 * P.writhe o * r * (r + 1) →
      finrank ℚ (KhovanovB.homology ℚ (P.cable fun _ => 2 * r + 1) od 0 (2 - c - 2 * (r : ℤ))) ≤
        2 * r + 1)
    (k : Multiplicity α) :
    FiniteDimensional F (A.cableRow T k.1 (cableSize k.1 + c - 2)) ∧
      (finrank F (A.cableRow T k.1 (cableSize k.1 + c - 2)) : ℤ) ≤ cableSize k.1 := by
  obtain ⟨r, hr, od, hneg, hrow⟩ :=
    hA.exists_cableRow_finrank_of_writhe_one T hP hw hT hα k
  refine ⟨(hrow _).1, ?_⟩
  rw [(hrow _).2, hr, show (1 : ℤ) - (2 * (r : ℤ) + 1 + c - 2) = 2 - c - 2 * (r : ℤ) by ring]
  exact_mod_cast hcode r od hneg

/-- **The row below the line.**  If the code cables have less than `C(2r+1, 2)` dimensions in
degree `(0, 1 - 2r)`, the row one below the number of strands is that small. -/
theorem Theory.IsKhRTwo.finrank_cableRow_add_one_le_choose (hA : A.IsKhRTwo)
    (hP : P.IsDiagramOfSphere o L.sphereMirror) (hw : P.writhe o = 1)
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1) {α : Fin 1 → ℤ}
    (hα : α 0 = 1 ∨ α 0 = -1)
    (hcode : ∀ (r : ℕ) (od : (P.cable fun _ => 2 * r + 1).Orientation),
      ((Finset.univ.filter fun c => (P.cable fun _ => 2 * r + 1).sign od c = -1).card : ℤ) =
          (2 * r + 1) ^ 2 * (Finset.univ.filter fun c => P.sign o c = -1).card +
            2 * P.writhe o * r * (r + 1) → 1 ≤ r →
      finrank ℚ (KhovanovB.homology ℚ (P.cable fun _ => 2 * r + 1) od 0 (1 - 2 * (r : ℤ))) + 1 ≤
        (2 * r + 1).choose 2)
    (k : Multiplicity α) (hk : 3 ≤ cableSize k.1) :
    FiniteDimensional F (A.cableRow T k.1 (cableSize k.1 - 1)) ∧
      finrank F (A.cableRow T k.1 (cableSize k.1 - 1)) + 1 ≤ (cableSize k.1).toNat.choose 2 := by
  obtain ⟨r, hr, od, hneg, hrow⟩ :=
    hA.exists_cableRow_finrank_of_writhe_one T hP hw hT hα k
  refine ⟨(hrow _).1, ?_⟩
  rw [(hrow _).2, hr, show (2 * (r : ℤ) + 1 - 1) = 2 * r by ring,
    show (2 * (r : ℤ) + 1).toNat = 2 * r + 1 by omega]
  exact hcode r od hneg (by omega)

/-- If the code has nothing in degree `(0, 1)`, a single strand has nothing in degree `(0, 0)`. -/
theorem Theory.IsKhRTwo.cableRow_zero_eq_bot (hA : A.IsKhRTwo)
    (hP : P.IsDiagramOfSphere o L.sphereMirror) (hw : P.writhe o = 1)
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1) {α : Fin 1 → ℤ}
    (hα : α 0 = 1 ∨ α 0 = -1)
    (hcode : ∀ od : (P.cable fun _ => 2 * 0 + 1).Orientation,
      ((Finset.univ.filter fun c => (P.cable fun _ => 2 * 0 + 1).sign od c = -1).card : ℤ) =
          (Finset.univ.filter fun c => P.sign o c = -1).card →
      finrank ℚ (KhovanovB.homology ℚ (P.cable fun _ => 2 * 0 + 1) od 0 1) = 0)
    (k : Multiplicity α) (hk : cableSize k.1 = 1) : A.cableRow T k.1 0 = ⊥ := by
  obtain ⟨r, hr, od, hneg, hrow⟩ :=
    hA.exists_cableRow_finrank_of_writhe_one T hP hw hT hα k
  obtain rfl : r = 0 := by omega
  have := (hrow 0).1
  refine Submodule.finrank_eq_zero.1 ?_
  rw [(hrow 0).2, sub_zero]
  exact hcode od (by simpa using hneg)

end Lasagna
