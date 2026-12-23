/-
IHX for brackets with the Borromean pair.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.Nested
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LeafRelations

/-!
# IHX

The identity of Hall and Witt for three nested windows gives an exact sum of three composites
with two juxtaposed differences.  Their leaf data are, by additivity and antisymmetry in the
leaves and exchange of graphs, the three terms of IHX.

## Main definitions

* `FiniteTypeFoundations.treeData`: leaf data of two graphs with four legs.

## Main results

* `FiniteTypeFoundations.WordPresentation.ihx`: the relation.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Matrix
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

/-- Crossings undone. -/
def undoWord (w : List (ℕ × Bool)) : List (ℕ × Bool) :=
  w.reverse.map fun c => (c.1, !c.2)

/-- Leaf data on four arcs: the incidences `l` of arcs with leaves and, times `z`, those `q` of
leaves with each other. -/
def treeData (l : List (ℕ × ℕ)) (z : ℤ) (q : List (ℕ × ℕ)) :
    Matrix (LeafIndex 4 0 2) (LeafIndex 4 0 2) ℤ :=
  (fromBlocks 0 (incidenceMatrix 4 (0 + 3 * 2) l) (incidenceMatrix 4 (0 + 3 * 2) l)ᵀ
    (z • incidenceMatrix (0 + 3 * 2) (0 + 3 * 2) q)).submatrix leafArc leafArc

theorem treeData_submatrix (l : List (ℕ × ℕ)) (z : ℤ) (q : List (ℕ × ℕ)) :
    (treeData l z q).submatrix leafArc.symm leafArc.symm =
      fromBlocks 0 (incidenceMatrix 4 (0 + 3 * 2) l) (incidenceMatrix 4 (0 + 3 * 2) l)ᵀ
        (z • incidenceMatrix (0 + 3 * 2) (0 + 3 * 2) q) := by
  simp [treeData, Matrix.submatrix_submatrix]

theorem isLeafData_treeData (l : List (ℕ × ℕ)) (z : ℤ) {q : List (ℕ × ℕ)}
    (hq : ∀ x ∈ q, x.swap ∈ q) : IsLeafData (treeData l z q) where
  symm := by
    refine IsSymm.submatrix (Matrix.IsSymm.fromBlocks Matrix.isSymm_zero rfl ?_) _
    exact (incidenceMatrix_isSymm hq).smul z
  top := fun _ _ => rfl

namespace FourStrands

/-- The conjugators of the three windows of the identity. -/
abbrev firstConj : (Aut strands)ᵐᵒᵖ :=
  left * (middle * middle) * left⁻¹

/-- The second conjugator. -/
abbrev secondConj : (Aut strands)ᵐᵒᵖ :=
  (left * middle * right * middle)⁻¹ * firstConj

/-- The third conjugator. -/
abbrev thirdConj : (Aut strands)ᵐᵒᵖ :=
  (left * middle * right * middle)⁻¹ * (left * middle * right * middle)⁻¹ * firstConj

/-- The crossings of the first conjugator. -/
def firstWord : List (ℕ × Bool) :=
  [(0, true), (1, true), (1, true), (0, false)]

/-- The crossings of the inverse of the shift of the conjugators. -/
def shiftWord : List (ℕ × Bool) :=
  [(1, false), (2, false), (1, false), (0, false)]

/-- The crossings of the clasp of the last two strands. -/
def claspWord : List (ℕ × Bool) :=
  [(2, true), (2, true)]

/-- The hooked first three strands between given crossings. -/
def outerSlabs (p q : List (ℕ × Bool)) : List (Slab RibbonCat.sig) :=
  let r := List.replicate 4 false
  (openingSlabs 4 ++ upwardCrossings 4 [] r p).map (Slab.addLeft (pairSigns 3)) ++
    hookSlabs [] ([true] ++ r) ++ upwardCrossings 4 [] r q ++ closingSlabs 4

/-- The inverse of the first nested window of the identity. -/
abbrev firstUndone : (Aut strands)ᵐᵒᵖ :=
  firstConj * (right * right) * squareWindow left middle * (right * right)⁻¹ *
    (squareWindow left middle)⁻¹ * firstConj⁻¹

/-- The elements above the three hooked slots. -/
abbrev firstTop : (Aut strands)ᵐᵒᵖ :=
  (squareWindow left middle)⁻¹ * firstConj⁻¹

/-- The second of them. -/
abbrev secondTop : (Aut strands)ᵐᵒᵖ :=
  (squareWindow left middle)⁻¹ * secondConj⁻¹ * firstUndone

/-- The third of them. -/
abbrev thirdTop : (Aut strands)ᵐᵒᵖ :=
  right * right * (squareWindow left middle)⁻¹ * (right * right)⁻¹ * thirdConj⁻¹

end FourStrands

open FourStrands

variable {Pres : ∀ {n m : ℕ}, (ofList (pairSigns m) ⟶ ofList (pairSigns n)) →
  LagrangianClass n m → Prop}

variable (hW : WordPresentation Pres) {E B : LagrangianClass 3 0} (hE : Pres capsWord E)
  (hB : Pres windowWord B)


include hW

/-- The class of the first of the three words. -/
theorem WordPresentation.exists_firstNested : ∃ x : LagrangianClass 4 (0 + 3 * 2),
    Pres (hookedWordTwo (nestedBelow (firstConj * (FourStrands.right * FourStrands.right)))
      (nestedAbove firstTop)) x ∧
      x.HasLinking ((treeData [(0, 3), (1, 4), (2, 1), (3, 2), (2, 5)] (-1)
        [(0, 5), (5, 0)]).submatrix leafArc.symm leafArc.symm) := by
  rw [treeData_submatrix]
  exact hW.exists_linking (m := 0 + 3 * 2)
    (nestedSlabs (firstWord ++ claspWord)
      (undoWord (windowCrossings 0) ++ undoWord firstWord))
    (φ := hookedWordTwo (nestedBelow (firstConj * (FourStrands.right * FourStrands.right)))
      (nestedAbove firstTop))
    (h := by decide +kernel) (new := (List.finRange 4).map Sum.inl)
    (by simp only [hookedWordTwo, hookedSlot, nestedBelow, nestedAbove, outerBelow, outerAbove,
          gapBelow, gapAbove, hookPasses, borromeanInv, hookBand, clasp, hooks_leg,
          Pivotal.monodromy, BraidedCategory.braiding_tensor_right_inv, braiding_pt_pt]
        rfl)
    (by decide +kernel)

/-- The class of the second of the three words. -/
theorem WordPresentation.exists_secondNested : ∃ x : LagrangianClass 4 (0 + 3 * 2),
    Pres (hookedWordTwo (nestedBelow (secondConj * (FourStrands.right * FourStrands.right)))
      (nestedAbove secondTop)) x ∧
      x.HasLinking ((treeData [(0, 4), (1, 2), (2, 1), (3, 3), (2, 5)] (-1)
        [(0, 5), (5, 0)]).submatrix leafArc.symm leafArc.symm) := by
  rw [treeData_submatrix]
  exact hW.exists_linking (m := 0 + 3 * 2)
    (nestedSlabs (shiftWord ++ firstWord ++ claspWord)
      (undoWord (windowCrossings 0) ++ undoWord (shiftWord ++ firstWord) ++
        (firstWord ++ claspWord ++ windowCrossings 0 ++ undoWord claspWord ++
          undoWord (windowCrossings 0) ++ undoWord firstWord)))
    (φ := hookedWordTwo (nestedBelow (secondConj * (FourStrands.right * FourStrands.right)))
      (nestedAbove secondTop))
    (h := by decide +kernel) (new := (List.finRange 4).map Sum.inl)
    (by simp only [hookedWordTwo, hookedSlot, nestedBelow, nestedAbove, outerBelow, outerAbove,
          gapBelow, gapAbove, hookPasses, borromeanInv, hookBand, clasp, hooks_leg,
          Pivotal.monodromy, BraidedCategory.braiding_tensor_right_inv, braiding_pt_pt]
        rfl)
    (by decide +kernel)

/-- The class of the third of the three words. -/
theorem WordPresentation.exists_thirdNested : ∃ x : LagrangianClass 4 (0 + 3 * 2),
    Pres (hookedWordTwo (nestedBelow (thirdConj * (FourStrands.right * FourStrands.right)))
      (nestedAbove thirdTop)) x ∧
      x.HasLinking ((treeData [(0, 2), (1, 3), (2, 1), (3, 4), (2, 5)] (-1)
        [(0, 5), (5, 0)]).submatrix leafArc.symm leafArc.symm) := by
  rw [treeData_submatrix]
  exact hW.exists_linking (m := 0 + 3 * 2)
    (nestedSlabs (shiftWord ++ shiftWord ++ firstWord ++ claspWord)
      (claspWord ++ undoWord (windowCrossings 0) ++ undoWord claspWord ++
        undoWord (shiftWord ++ shiftWord ++ firstWord)))
    (φ := hookedWordTwo (nestedBelow (thirdConj * (FourStrands.right * FourStrands.right)))
      (nestedAbove thirdTop))
    (h := by decide +kernel) (new := (List.finRange 4).map Sum.inl)
    (by simp only [hookedWordTwo, hookedSlot, nestedBelow, nestedAbove, outerBelow, outerAbove,
          gapBelow, gapAbove, hookPasses, borromeanInv, hookBand, clasp, hooks_leg,
          Pivotal.monodromy, BraidedCategory.braiding_tensor_right_inv, braiding_pt_pt]
        rfl)
    (by decide +kernel)

include hE hB

/-- The composites of the first word insert the first nested window. -/
theorem WordPresentation.exists_compL_first : ∃ x : LagrangianClass 4 (0 + 3 * 2),
    x.HasLinking ((treeData [(0, 3), (1, 4), (2, 1), (3, 2), (2, 5)] (-1)
      [(0, 5), (5, 0)]).submatrix leafArc.symm leafArc.symm) ∧
    compL (classVec x) (tensorL (pairVec E B) (pairVec E B)) =
      elementVec Pres (firstConj * (FourStrands.right * FourStrands.right) *
          squareWindow FourStrands.left middle * (FourStrands.right * FourStrands.right)⁻¹ *
            firstTop) -
        elementVec Pres (firstConj * squareWindow FourStrands.left middle * firstTop) := by
  obtain ⟨x, hx, hl⟩ := hW.exists_firstNested
  obtain ⟨y₁, hy₁, -⟩ :=
    hW.exists_incidences (m := 3) (outerSlabs (firstWord ++ claspWord ++ undoWord claspWord)
        (undoWord (windowCrossings 0) ++ undoWord firstWord))
      (φ := outerWordBelow (firstConj * (FourStrands.right * FourStrands.right)) firstTop)
      (h := by decide +kernel) (new := (List.finRange 4).map Sum.inl)
      (l := [(0, 0), (1, 1), (2, 2)]) (q := [])
      (by simp only [outerWordBelow, hookedWord, hookedSlot, hooks_pt, clasp, braiding_pt_pt]; rfl)
      (by decide +kernel)
  obtain ⟨y₂, hy₂, -⟩ :=
    hW.exists_incidences (m := 3) (outerSlabs (firstWord ++ claspWord)
        (undoWord claspWord ++ (undoWord (windowCrossings 0) ++ undoWord firstWord)))
      (φ := outerWordAbove (firstConj * (FourStrands.right * FourStrands.right)) firstTop)
      (h := by decide +kernel) (new := (List.finRange 4).map Sum.inl)
      (l := [(0, 0), (1, 1), (2, 2)]) (q := [])
      (by simp only [outerWordAbove, hookedWord, hookedSlot, hooks_pt, clasp, braiding_pt_pt]; rfl)
      (by decide +kernel)
  exact ⟨x, hl, hW.compL_nested hE hB hx hy₁ hy₂⟩

/-- The composites of the second word insert the second nested window. -/
theorem WordPresentation.exists_compL_second : ∃ x : LagrangianClass 4 (0 + 3 * 2),
    x.HasLinking ((treeData [(0, 4), (1, 2), (2, 1), (3, 3), (2, 5)] (-1)
      [(0, 5), (5, 0)]).submatrix leafArc.symm leafArc.symm) ∧
    compL (classVec x) (tensorL (pairVec E B) (pairVec E B)) =
      elementVec Pres (secondConj * (FourStrands.right * FourStrands.right) *
          squareWindow FourStrands.left middle * (FourStrands.right * FourStrands.right)⁻¹ *
            secondTop) -
        elementVec Pres (secondConj * squareWindow FourStrands.left middle * secondTop) := by
  obtain ⟨x, hx, hl⟩ := hW.exists_secondNested
  obtain ⟨y₁, hy₁, -⟩ :=
    hW.exists_incidences (m := 3) (outerSlabs
        (shiftWord ++ firstWord ++ claspWord ++ undoWord claspWord)
        (undoWord (windowCrossings 0) ++ undoWord (shiftWord ++ firstWord) ++
          (firstWord ++ claspWord ++ windowCrossings 0 ++ undoWord claspWord ++
            undoWord (windowCrossings 0) ++ undoWord firstWord)))
      (φ := outerWordBelow (secondConj * (FourStrands.right * FourStrands.right)) secondTop)
      (h := by decide +kernel) (new := (List.finRange 4).map Sum.inl)
      (l := [(3, 0), (0, 1), (2, 2)]) (q := [])
      (by simp only [outerWordBelow, hookedWord, hookedSlot, hooks_pt, clasp, braiding_pt_pt]; rfl)
      (by decide +kernel)
  obtain ⟨y₂, hy₂, -⟩ :=
    hW.exists_incidences (m := 3) (outerSlabs (shiftWord ++ firstWord ++ claspWord)
        (undoWord claspWord ++ (undoWord (windowCrossings 0) ++ undoWord (shiftWord ++ firstWord) ++
          (firstWord ++ claspWord ++ windowCrossings 0 ++ undoWord claspWord ++
            undoWord (windowCrossings 0) ++ undoWord firstWord))))
      (φ := outerWordAbove (secondConj * (FourStrands.right * FourStrands.right)) secondTop)
      (h := by decide +kernel) (new := (List.finRange 4).map Sum.inl)
      (l := [(3, 0), (0, 1), (2, 2)]) (q := [])
      (by simp only [outerWordAbove, hookedWord, hookedSlot, hooks_pt, clasp, braiding_pt_pt]; rfl)
      (by decide +kernel)
  exact ⟨x, hl, hW.compL_nested hE hB hx hy₁ hy₂⟩

/-- The composites of the third word insert the third nested window. -/
theorem WordPresentation.exists_compL_third : ∃ x : LagrangianClass 4 (0 + 3 * 2),
    x.HasLinking ((treeData [(0, 2), (1, 3), (2, 1), (3, 4), (2, 5)] (-1)
      [(0, 5), (5, 0)]).submatrix leafArc.symm leafArc.symm) ∧
    compL (classVec x) (tensorL (pairVec E B) (pairVec E B)) =
      elementVec Pres (thirdConj * (FourStrands.right * FourStrands.right) *
          squareWindow FourStrands.left middle * (FourStrands.right * FourStrands.right)⁻¹ *
            thirdTop) -
        elementVec Pres (thirdConj * squareWindow FourStrands.left middle * thirdTop) := by
  obtain ⟨x, hx, hl⟩ := hW.exists_thirdNested
  obtain ⟨y₁, hy₁, -⟩ :=
    hW.exists_incidences (m := 3) (outerSlabs
        (shiftWord ++ shiftWord ++ firstWord ++ claspWord ++ undoWord claspWord)
        (claspWord ++ undoWord (windowCrossings 0) ++ undoWord claspWord ++
          undoWord (shiftWord ++ shiftWord ++ firstWord)))
      (φ := outerWordBelow (thirdConj * (FourStrands.right * FourStrands.right)) thirdTop)
      (h := by decide +kernel) (new := (List.finRange 4).map Sum.inl)
      (l := [(1, 0), (3, 1), (2, 2)]) (q := [])
      (by simp only [outerWordBelow, hookedWord, hookedSlot, hooks_pt, clasp, braiding_pt_pt]; rfl)
      (by decide +kernel)
  obtain ⟨y₂, hy₂, -⟩ :=
    hW.exists_incidences (m := 3) (outerSlabs (shiftWord ++ shiftWord ++ firstWord ++ claspWord)
        (undoWord claspWord ++ (claspWord ++ undoWord (windowCrossings 0) ++ undoWord claspWord ++
          undoWord (shiftWord ++ shiftWord ++ firstWord))))
      (φ := outerWordAbove (thirdConj * (FourStrands.right * FourStrands.right)) thirdTop)
      (h := by decide +kernel) (new := (List.finRange 4).map Sum.inl)
      (l := [(1, 0), (3, 1), (2, 2)]) (q := [])
      (by simp only [outerWordAbove, hookedWord, hookedSlot, hooks_pt, clasp, braiding_pt_pt]; rfl)
      (by decide +kernel)
  exact ⟨x, hl, hW.compL_nested hE hB hx hy₁ hy₂⟩

/-- **Three composites of nested windows sum to zero**, by the identity of Hall and Witt. -/
theorem WordPresentation.sum_compL_nested :
    ∃ x₁ x₂ x₃ : LagrangianClass 4 (0 + 3 * 2),
      x₁.HasLinking ((treeData [(0, 3), (1, 4), (2, 1), (3, 2), (2, 5)] (-1)
          [(0, 5), (5, 0)]).submatrix leafArc.symm leafArc.symm) ∧
      x₂.HasLinking ((treeData [(0, 4), (1, 2), (2, 1), (3, 3), (2, 5)] (-1)
          [(0, 5), (5, 0)]).submatrix leafArc.symm leafArc.symm) ∧
      x₃.HasLinking ((treeData [(0, 2), (1, 3), (2, 1), (3, 4), (2, 5)] (-1)
          [(0, 5), (5, 0)]).submatrix leafArc.symm leafArc.symm) ∧
      compL (classVec x₁) (pairPower E B 0 2) + compL (classVec x₂) (pairPower E B 0 2) +
        compL (classVec x₃) (pairPower E B 0 2) = 0 := by
  obtain ⟨x₁, hl₁, h₁⟩ := hW.exists_compL_first hE hB
  obtain ⟨x₂, hl₂, h₂⟩ := hW.exists_compL_second hE hB
  obtain ⟨x₃, hl₃, h₃⟩ := hW.exists_compL_third hE hB
  refine ⟨x₁, x₂, x₃, hl₁, hl₂, hl₃, ?_⟩
  have hT : FourStrands.firstUndone =
      secondConj * (squareWindow FourStrands.left middle *
          (FourStrands.right * FourStrands.right) * (squareWindow FourStrands.left middle)⁻¹ *
            (FourStrands.right * FourStrands.right)⁻¹) * secondConj⁻¹ *
        (thirdConj * (squareWindow FourStrands.left middle *
          (FourStrands.right * FourStrands.right) * (squareWindow FourStrands.left middle)⁻¹ *
            (FourStrands.right * FourStrands.right)⁻¹) * thirdConj⁻¹) := by
    have h : nestedWindow FourStrands.left middle FourStrands.right firstConj *
        nestedWindow FourStrands.left middle FourStrands.right secondConj *
          nestedWindow FourStrands.left middle FourStrands.right thirdConj = 1 :=
      squareWindow_hallWitt braid_left braid_right FourStrands.commute
    rw [mul_assoc] at h
    refine Eq.trans ?_ (inv_eq_of_mul_eq_one_right h)
    simp only [firstUndone, nestedWindow]
    generalize squareWindow FourStrands.left middle = W, firstConj = a,
      FourStrands.right * FourStrands.right = C
    group
  rw [show pairPower E B 0 2 = tensorL (pairVec E B) (pairVec E B) from
    congrArg (fun v => tensorL v (pairVec E B)) (hW.pairPower_one hE hB), h₁, h₂, h₃]
  obtain ⟨W, hw⟩ : ∃ W, W = squareWindow FourStrands.left middle := ⟨_, rfl⟩
  obtain ⟨C, hc⟩ : ∃ C, C = FourStrands.right * FourStrands.right := ⟨_, rfl⟩
  simp only [← hw, ← hc, firstTop, secondTop, thirdTop, firstUndone] at hT ⊢
  generalize firstConj = a, secondConj = b, thirdConj = d at hT ⊢
  have e₁ : a * C * W * C⁻¹ * (W⁻¹ * a⁻¹) = a * C * W * C⁻¹ * W⁻¹ * a⁻¹ := by group
  have e₂ : b * C * W * C⁻¹ * (W⁻¹ * b⁻¹ * (a * C * W * C⁻¹ * W⁻¹ * a⁻¹)) =
      d * (W * C * W⁻¹ * C⁻¹) * d⁻¹ := by rw [hT]; group
  have e₃ : d * C * W * C⁻¹ * (C * W⁻¹ * C⁻¹ * d⁻¹) = 1 := by group
  have f₁ : a * W * (W⁻¹ * a⁻¹) = 1 := by group
  have f₂ : b * W * (W⁻¹ * b⁻¹ * (a * C * W * C⁻¹ * W⁻¹ * a⁻¹)) =
      a * C * W * C⁻¹ * W⁻¹ * a⁻¹ := by group
  have f₃ : d * W * (C * W⁻¹ * C⁻¹ * d⁻¹) = d * (W * C * W⁻¹ * C⁻¹) * d⁻¹ := by group
  rw [e₁, e₂, e₃, f₁, f₂, f₃]
  abel

omit hW hE hB

/-- A graph whose inner leaf links an outer leaf negatively and an arc with it has minus the value
of the graph whose leaves link only each other. -/
theorem LeafCalculus.leafValue_outerLeaf (hP : LeafCalculus E B) (l l' : List (ℕ × ℕ))
    (hl : ∀ c : LeafIndex 4 0 2, c ≠ Sum.inr (0, 0) → treeData l' 0 [] (Sum.inr (0, 0)) c = 0)
    (h₁ : ∀ p : LeafIndex 4 0 2 × LeafIndex 4 0 2,
      p.1 ≠ Sum.inr (1, 2) → p.2 ≠ Sum.inr (1, 2) →
      treeData l' 0 [] p.1 p.2 = treeData l' (-1) [(0, 5), (5, 0)] p.1 p.2)
    (h₂ : ∀ p : LeafIndex 4 0 2 × LeafIndex 4 0 2,
      p.1 ≠ Sum.inr (1, 2) → p.2 ≠ Sum.inr (1, 2) →
      treeData l (-1) [(0, 5), (5, 0)] p.1 p.2 = treeData l' (-1) [(0, 5), (5, 0)] p.1 p.2)
    (h₃ : ∀ c : LeafIndex 4 0 2, c ≠ Sum.inr (1, 2) →
      treeData l' (-1) [(0, 5), (5, 0)] (Sum.inr (1, 2)) c =
        treeData l' 0 [] (Sum.inr (1, 2)) c +
          treeData l (-1) [(0, 5), (5, 0)] (Sum.inr (1, 2)) c)
    (hz : ∀ c : LeafIndex 4 0 2, c ≠ Sum.inr (0, 0) → treeData l 0 [] (Sum.inr (0, 0)) c = 0)
    (h₄ : ∀ p : LeafIndex 4 0 2 × LeafIndex 4 0 2,
      p.1 ≠ Sum.inr (0, 0) → p.2 ≠ Sum.inr (0, 0) →
      treeData l (-1) [(0, 5), (5, 0)] p.1 p.2 = treeData l 0 [] p.1 p.2)
    (h₅ : ∀ p : LeafIndex 4 0 2 × LeafIndex 4 0 2,
      p.1 ≠ Sum.inr (0, 0) → p.2 ≠ Sum.inr (0, 0) →
      treeData l 1 [(0, 5), (5, 0)] p.1 p.2 = treeData l 0 [] p.1 p.2)
    (h₆ : ∀ c : LeafIndex 4 0 2, c ≠ Sum.inr (0, 0) →
      treeData l 0 [] (Sum.inr (0, 0)) c = treeData l (-1) [(0, 5), (5, 0)] (Sum.inr (0, 0)) c +
        treeData l 1 [(0, 5), (5, 0)] (Sum.inr (0, 0)) c) :
    leafValue E B (treeData l' (-1) [(0, 5), (5, 0)]) =
      -leafValue E B (treeData l 1 [(0, 5), (5, 0)]) := by
  have hq : ∀ x ∈ [(0, 5), ((5, 0) : ℕ × ℕ)], x.swap ∈ [(0, 5), ((5, 0) : ℕ × ℕ)] := by simp
  have h0 : ∀ x ∈ ([] : List (ℕ × ℕ)), x.swap ∈ ([] : List (ℕ × ℕ)) := by simp
  rw [hP.leafValue_add (isLeafData_treeData l' _ hq) (isLeafData_treeData l' 0 h0)
      (isLeafData_treeData l (-1) hq) (1, 2) (fun c d => h₁ (c, d)) (fun c d => h₂ (c, d)) h₃,
    hP.leafValue_eq_zero (isLeafData_treeData l' 0 h0) (0, 0) hl, zero_add,
    eq_neg_iff_add_eq_zero, ← hP.leafValue_add (isLeafData_treeData l 0 h0)
      (isLeafData_treeData l (-1) hq) (isLeafData_treeData l 1 hq) (0, 0)
        (fun c d => h₄ (c, d)) (fun c d => h₅ (c, d)) h₆]
  exact hP.leafValue_eq_zero (isLeafData_treeData l 0 h0) (0, 0) hz

include hW hE hB

/-- **IHX.** -/
theorem WordPresentation.ihx (hP : LeafCalculus E B) (M₀ : LagrangianClass 4 0)
    (R R₁ R₂ : LagrangianClass 4 (0 + 3 * 2))
    (hR : R.HasIncidences [(0, 1), (1, 2), (2, 4), (3, 5)] [(0, 3), (3, 0)])
    (hR₁ : R₁.HasIncidences [(0, 1), (2, 2), (1, 4), (3, 5)] [(0, 3), (3, 0)])
    (hR₂ : R₂.HasIncidences [(0, 1), (3, 2), (2, 4), (1, 5)] [(0, 3), (3, 0)]) :
    pairBracket E B M₀ R - (pairBracket E B M₀ R₁ + pairBracket E B M₀ R₂) ∈
      yFiltration M₀ 3 := by
  obtain ⟨x₁, x₂, x₃, hl₁, hl₂, hl₃, hsum⟩ := hW.sum_compL_nested hE hB
  have h := congrArg (Submodule.Quotient.mk (p := pairFiltration E B 4 0 (2 + 1))) hsum
  rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_add, Submodule.Quotient.mk_zero,
    ← hP.leafValue_eq hl₁, ← hP.leafValue_eq hl₂, ← hP.leafValue_eq hl₃,
    hP.leafValue_outerLeaf [(0, 3), (1, 4), (2, 1), (3, 2)] _ (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    hP.leafValue_outerLeaf [(0, 4), (1, 2), (2, 1), (3, 3)] _ (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    hP.leafValue_outerLeaf [(0, 2), (1, 3), (2, 1), (3, 4)] _ (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)] at h
  have hd : ∀ (l : List (ℕ × ℕ)) {σ : LeafIndex 4 0 2 → LeafIndex 4 0 2},
      (∀ x, σ (Sum.inl x) = Sum.inl x) →
      IsLeafData ((treeData l 1 [(0, 5), (5, 0)]).submatrix σ σ) := fun l _ hσ =>
    (isLeafData_treeData l 1 (by simp)).submatrix hσ
  let P : LeafIndex 4 0 2 → LeafIndex 4 0 2 := renamePairs (Equiv.swap 0 1)
  let s : Fin 2 → Fin 3 → Fin 3 → LeafIndex 4 0 2 ≃ LeafIndex 4 0 2 :=
    fun v i j => Equiv.swap (Sum.inr (v, i)) (Sum.inr (v, j))
  have hs : ∀ v i j x, s v i j (Sum.inl x) = Sum.inl x := fun v i j x => by
    simp [s, Equiv.swap_apply_def]
  have e₀ : treeData [(0, 1), (1, 2), (2, 4), (3, 5)] 1 [(0, 3), (3, 0)] =
      (((treeData [(0, 3), (1, 4), (2, 1), (3, 2)] 1 [(0, 5), (5, 0)]).submatrix P P).submatrix
        (s 0 1 2) (s 0 1 2)).submatrix (s 0 0 1) (s 0 0 1) := by decide +kernel
  have e₂ : treeData [(0, 1), (3, 2), (2, 4), (1, 5)] 1 [(0, 3), (3, 0)] =
      ((treeData [(0, 4), (1, 2), (2, 1), (3, 3)] 1 [(0, 5), (5, 0)]).submatrix P P).submatrix
        (s 0 0 2) (s 0 0 2) := by decide +kernel
  have e₁ : treeData [(0, 1), (2, 2), (1, 4), (3, 5)] 1 [(0, 3), (3, 0)] =
      (((treeData [(0, 2), (1, 3), (2, 1), (3, 4)] 1 [(0, 5), (5, 0)]).submatrix
        (s 0 1 2) (s 0 1 2)).submatrix (s 1 1 2) (s 1 1 2)).submatrix (s 1 0 1) (s 1 0 1) := by
    decide +kernel
  have v₀ := hP.leafValue_swap ((hd [(0, 3), (1, 4), (2, 1), (3, 2)] (σ := P)
    fun _ => rfl).submatrix (hs 0 1 2)) 0 (i := 0) (i' := 1) (by decide)
  rw [hP.leafValue_swap (hd _ (σ := P) fun _ => rfl) 0 (i := 1) (i' := 2) (by decide),
    hP.leafValue_perm (isLeafData_treeData _ 1 (by simp)), neg_neg, ← e₀] at v₀
  have v₂ := hP.leafValue_swap (hd [(0, 4), (1, 2), (2, 1), (3, 3)] (σ := P) fun _ => rfl) 0
    (i := 0) (i' := 2) (by decide)
  rw [hP.leafValue_perm (isLeafData_treeData _ 1 (by simp)), ← e₂] at v₂
  have v₁ := hP.leafValue_swap (((isLeafData_treeData [(0, 2), (1, 3), (2, 1), (3, 4)] 1
    (q := [(0, 5), (5, 0)]) (by simp)).submatrix (hs 0 1 2)).submatrix (hs 1 1 2)) 1 (i := 0)
      (i' := 1) (by decide)
  rw [hP.leafValue_swap ((isLeafData_treeData _ 1 (by simp)).submatrix (hs 0 1 2)) 1 (i := 1)
      (i' := 2) (by decide), neg_neg,
    hP.leafValue_swap (isLeafData_treeData _ 1 (by simp)) 0 (i := 1) (i' := 2) (by decide),
    ← e₁] at v₁
  have hlink : ∀ {R : LagrangianClass 4 (0 + 3 * 2)} {l q : List (ℕ × ℕ)}, R.HasIncidences l q →
      R.HasLinking ((treeData l 1 q).submatrix leafArc.symm leafArc.symm) := fun h => by
    rwa [treeData_submatrix, one_smul]
  rw [← v₀, eq_neg_iff_add_eq_zero.1 v₂ |> eq_neg_of_add_eq_zero_right] at h
  rw [eq_neg_iff_add_eq_zero.1 v₁ |> eq_neg_of_add_eq_zero_right, hP.leafValue_eq (hlink hR),
    hP.leafValue_eq (hlink hR₁), hP.leafValue_eq (hlink hR₂), neg_neg, neg_neg,
    ← Submodule.Quotient.mk_neg, ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add,
    Submodule.Quotient.mk_eq_zero] at h
  have hm := hP.linking.sum_pairBracket_mem (fun M₀ R => hP.pairBracket_mem M₀ R)
    (![1, -1, -1] : Fin 3 → ℚ) ![R, R₁, R₂]
    (by convert neg_mem h using 1
        simp [Fin.sum_univ_three]
        abel) M₀
  simpa [Fin.sum_univ_three, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hm

end FiniteTypeFoundations

end
