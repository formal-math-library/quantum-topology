/-
The value of the chord functionals at products of brackets.
-/
import Canon.Lemmas.FiniteTypeBound.BracketClass
import Canon.Lemmas.FiniteTypeBound.WordFunctional

/-!
# Values at products of brackets

A list of indices gives a functional on unframed chord diagrams through the deframing operator.
At the class of a product of as many brackets as indices, its value is a fixed nonzero multiple
of a coefficient of the sum, over the indices of the chords, of the products of the linear forms
given by the diagonals of the commutators of the matrix units.
-/

noncomputable section

namespace FiniteTypeBound

open ChordDiagram MvPolynomial

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- The matrix unit read at a chord end. -/
def endMatrix (φ : κ → ι × ι) (x : κ × Bool) : Matrix ι ι ℚ := unitMatrix (endValue φ x)

omit [Fintype κ] [DecidableEq κ] in
/-- The operator of an iterated commutator of matrix units is that of the matrix commutator. -/
theorem bracketEval_endOp (φ : κ → ι × ι) :
    ∀ T : FreeMagma (κ × Bool),
      bracketEval (endOp φ) T = glEnd (bracketEval (endMatrix φ) T)
  | .of _ => rfl
  | .mul x y => by
    rw [bracketEval, bracketEval, bracketEval_endOp φ x, bracketEval_endOp φ y,
      ← Ring.lie_def (bracketEval (endMatrix φ) x), glEnd_lie, Ring.lie_def]

omit [Fintype κ] [DecidableEq κ] in
/-- The operator of a product of brackets is the product of the operators of the commutators. -/
theorem slotsEval_endOp (φ : κ → ι × ι) (L : List (FreeMagma (κ × Bool))) :
    slotsEval (endOp φ) L = ((L.map (bracketEval (endMatrix φ))).map glEnd).prod := by
  rw [slotsEval, List.map_map]
  congr 1
  exact List.map_congr_left fun T _ => bracketEval_endOp φ T

/-- The functional of a list of indices at the framed class of a list of bracket trees. -/
theorem wordFunctional_classMap_slotsPoly [Nonempty ι] (cs : List ι)
    {L : List (FreeMagma (κ × Bool))} (hL : IsPaired L) :
    wordFunctional cs (classMap (slotsPoly L))
      = ∑ φ : κ → ι × ι, topSymbol cs (slotsEval (endOp φ) L) := by
  have h := eq_on_slotsPoly (L := L) (f := wordFunctional cs ∘ₗ classMap)
    (g := ∑ φ : κ → ι × ι, topSymbol cs ∘ₗ (evalWords (endOp φ)).toLinearMap) fun u hu => ?_
  · simpa [evalWords_slotsPoly] using h
  have hp : IsProper u.toList := hL.count_eq_one hu
  rw [LinearMap.comp_apply, classMap_single,
    show halfCode u.toList = (fun _ : Fin 1 => u.toList.map fun x => chordName x.1) from rfl,
    wordFunctional_ofWords cs hp chordName_injective, chordSum, map_sum, LinearMap.sum_apply]
  simp [evalWords_single]

/-- The functional of a list of indices, read on unframed chord diagrams through the deframing
operator, is at every product of as many brackets as indices a fixed nonzero multiple of the
coefficient of the monomial of the indices in the sum of the products of the diagonal forms. -/
theorem exists_wordFunctional_bracketClass [Nonempty ι] (cs : List ι) :
    ∃ a : ℚ, a ≠ 0 ∧ ∀ L : List (FreeMagma (κ × Bool)), IsPaired L → (∀ T ∈ L, IsBracket T) →
      L.length = cs.length →
      (wordFunctional cs).comp (unframedSection ℚ 1) (bracketClass L)
        = a * coeff (cs.map fun c => Finsupp.single c 1).sum
            (∑ φ : κ → ι × ι, (L.map fun T =>
              ∑ b, C (bracketEval (endMatrix φ) T b b) * X b).prod) := by
  obtain ⟨a, ha, h⟩ := exists_topSymbol_prod cs
  refine ⟨a, ha, fun L hL hB hlen => ?_⟩
  rw [LinearMap.comp_apply, unframedSection_bracketClass hL hB,
    wordFunctional_classMap_slotsPoly cs hL, coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [slotsEval_endOp, h _ (by rw [List.length_map, hlen]), List.map_map]
  rfl

end FiniteTypeBound

end
