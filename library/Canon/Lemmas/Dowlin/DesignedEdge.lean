/-
The edges of the cube of the designed grid.
-/
import Canon.Lemmas.Dowlin.DesignedModel
import Canon.Lemmas.Dowlin.EdgeKilled

/-!
# The edges of the cube of a designed grid are not zero on homology

At a letter the slope of the choice of its crossing is the difference of the two strands coming in
plus or minus that of the two going out, and goes to `4` or `-4` at the vector of ones of the
signed circle variables of every state.  With cyclic homology over every state, an edge whose
later letters have the bits of their crossings is therefore not zero on homology.

## Main results

* `Grid.BraidGrid.eval_one_arcsMap_slope`: the value of the slope.
* `Grid.BraidGrid.edge_ne_zero_of_cyclic`: the field `Grid.BraidGrid.IsDesignedCube.edge_ne_zero`.
-/

open MvPolynomial Dowlin Function

attribute [local instance] MvPolynomial.invertibleTwo

namespace Grid.BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The prescribed bit of a letter: that of its crossing. -/
def crossingBase : (Braid.closureDiagram (flipWord w)).State :=
  fun c => sgn w (c.cast (length_flipWord w))

/-- **The slope of a crossing at the vector of ones** is not zero. -/
theorem eval_one_arcsMap_slope (hm : 0 < m) (S : SignAssignment (size w))
    (v : List (Fin (m - 1) × Bool)) (t : Fin w.length) :
    MvPolynomial.eval (fun _ => (1 : ℚ))
      (arcsMap w v (((blockGrid w ℚ hm).family S).slope t (sgn w t))) ≠ 0 := by
  show MvPolynomial.eval _ (arcsMap w v ((blockGrid w ℚ hm).slope t (sgn w t))) ≠ 0
  cases hb : sgn w t <;>
    simp [BlockGrid.slope, upperRow_blockGrid, lowerRow_blockGrid, leftCol_blockGrid,
      rightCol_blockGrid, arcsMap_X, colW, colE, colSign_colIdx, position, side, hb, lo, hi,
      pow_succ] <;>
    (have h : ((-1 : ℚ) ^ pos w t) ≠ 0 := pow_ne_zero _ (by norm_num)
     intro h'
     exact h (by linarith))

/-- **Edges above the crossings are not zero on homology**, once the homology over every state is
the algebra of its circles. -/
theorem edge_ne_zero_of_cyclic {hm : 0 < m} {S : SignAssignment (size w)}
    {gen : ∀ s, {x // designedVertex w x = s} → MvPolynomial (Fin (size w)) ℚ}
    (hcyc : ∀ s, LinearMap.IsCyclicHomology
      (Matrix.vecMulLinear ((designedMatrix w hm S).submatrix
        (Subtype.val : {x // designedVertex w x = s} → _) Subtype.val))
      ⊥ ((squareIdeal ℚ ((Braid.closureDiagram (flipWord w)).Circle s)).comap
        ((rename ((Braid.closureDiagram (flipWord w)).circleOf s)).comp
          (arcsMap w (flipWord w)))) (gen s))
    (s : (Braid.closureDiagram (flipWord w)).State)
    (c : (Braid.closureDiagram (flipWord w)).Crossing) (hc : s c = false)
    (hlater : ∀ j, c < j → s j = crossingBase w j) :
    Matrix.vecMul (gen s) ((designedMatrix w hm S).submatrix
        (Subtype.val : {x // designedVertex w x = s} → _)
        (Subtype.val : {x // designedVertex w x = update s c true} → _)) ∉
      LinearMap.range (Matrix.vecMulLinear ((designedMatrix w hm S).submatrix
        (Subtype.val : {x // designedVertex w x = update s c true} → _) Subtype.val)) :=
  ((blockGrid w ℚ hm).family S).vecMul_total_notMem_range ⅟2 (sgn w)
    (Fin.castOrderIso (length_flipWord w)) s c hc hlater (hcyc s) (hcyc _)
    (Or.inl (notMem_comap_squareIdeal (arcsMap w (flipWord w)).toRingHom
      ((Braid.closureDiagram (flipWord w)).circleOf s)
      (eval_one_arcsMap_slope w hm S (flipWord w) _)))

end Grid.BraidGrid
