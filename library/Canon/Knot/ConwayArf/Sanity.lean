/-
Tests of `Knot.Link.arf`: it is read off any diagram and is an invariant; it vanishes exactly when
the second Conway coefficient is even; the values on the unknot, the trefoils and the figure-eight
knot; a crossing change alters it by the linking coefficient of the smoothed link.
-/
import Canon.Knot.ConwayArf
import Canon.Knot.ConwayPolynomial.Sanity

namespace Knot

namespace Link

namespace ConwayArfSanity

open scoped Manifold

open Diagram Polynomial ConwayPolynomialSanity

/-! ### Diagrams and invariance -/

/-- The Arf invariant of a knot is the class modulo two of the coefficient of `z ^ 2` in the
Conway polynomial of any oriented diagram of the knot. -/
theorem arf_eq_coeff_conway (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : PD)
    (o : D.Orientation) (h : D.IsDiagramOf o K) :
    K.arf = (((LinkPoly.conway D o).coeff 2 : ℤ) : ZMod 2) := by
  rw [arf, conwayCoefficient_eq_coeff_conway K D o h]

/-- The Arf invariant is the class modulo two of the coefficient of `z ^ 2` of the
Alexander–Conway polynomial `Knot.Link.conwayPolynomial` of the knot. -/
theorem arf_eq_coeff_conwayPolynomial (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.arf = ((K.conwayPolynomial.coeff 2 : ℤ) : ZMod 2) :=
  rfl

/-- The Arf invariant is an invariant of knots: isotopic knots have the same Arf invariant. -/
theorem arf_eq_of_isotopic (K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : K.IsotopicB K') : K.arf = K'.arf := by
  rw [arf, arf, conwayCoefficient_eq_of_isotopic K K' h]

/-! ### The two values -/

/-- The Arf invariant is `0` exactly when the Conway coefficient `c₂` is even. -/
theorem arf_eq_zero_iff (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.arf = 0 ↔ Even (K.conwayCoefficient 2) := by
  rw [arf, ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
  rfl

/-- The Arf invariant is `1` exactly when the Conway coefficient `c₂` is odd. -/
theorem arf_eq_one_iff (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.arf = 1 ↔ Odd (K.conwayCoefficient 2) := by
  rw [← Int.not_even_iff_odd, ← arf_eq_zero_iff]
  have h : ∀ a : ZMod 2, a = 1 ↔ ¬ a = 0 := by decide
  exact h _

/-- Knots whose Conway coefficients `c₂` differ by an even number have the same Arf
invariant. -/
theorem arf_eq_of_even_sub (K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Even (K.conwayCoefficient 2 - K'.conwayCoefficient 2)) : K.arf = K'.arf := by
  rw [arf, arf, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact even_iff_two_dvd.1 h

/-! ### Values -/

/-- The Arf invariant of the unknot is `0`. -/
theorem arf_unknot : unknot.arf = 0 := by
  rw [arf, conwayCoefficient_two.2.2.2.1]
  rfl

/-- The Arf invariant of the two trefoil knots is `1`. -/
theorem arf_trefoil : leftTrefoil.arf = 1 ∧ rightTrefoil.arf = 1 := by
  constructor
  · rw [arf, conwayCoefficient_two.1]
    rfl
  · rw [arf, conwayCoefficient_two.2.1]
    rfl

/-- The Arf invariant of the figure-eight knot is `1`, as for the trefoils, although the Conway
coefficients `c₂` of these knots are `-1` and `1`: only the class modulo two counts. -/
theorem arf_figureEight :
    figureEight.arf = 1 ∧ figureEight.arf = leftTrefoil.arf ∧
      figureEight.conwayCoefficient 2 ≠ leftTrefoil.conwayCoefficient 2 := by
  have h8 : figureEight.arf = 1 := by
    rw [arf, conwayCoefficient_two.2.2.1]
    rfl
  refine ⟨h8, h8.trans arf_trefoil.1.symm, ?_⟩
  rw [conwayCoefficient_two.2.2.1, conwayCoefficient_two.1]
  decide

/-- The Arf invariant tells the trefoils and the figure-eight knot from the unknot. -/
theorem not_isotopic_unknot_of_arf :
    ¬ leftTrefoil.IsotopicB unknot ∧ ¬ rightTrefoil.IsotopicB unknot ∧
      ¬ figureEight.IsotopicB unknot := by
  have h : (1 : ZMod 2) ≠ 0 := by decide
  refine ⟨fun hi => h ?_, fun hi => h ?_, fun hi => h ?_⟩
  · rw [← arf_trefoil.1, arf_eq_of_isotopic _ _ hi, arf_unknot]
  · rw [← arf_trefoil.2, arf_eq_of_isotopic _ _ hi, arf_unknot]
  · rw [← arf_figureEight.1, arf_eq_of_isotopic _ _ hi, arf_unknot]

/-! ### Crossing changes -/

/-- **A crossing change.**  If the knots `K₊`, `K₋` and the link `L₀` have oriented diagrams that
are the same outside one crossing, which is positive in the first, negative in the second and
smoothed along the orientation in the third, then the Arf invariants of `K₊` and `K₋` differ by
the class modulo two of the coefficient of `z` in the Alexander–Conway polynomial of `L₀`. -/
theorem arf_sub_arf_of_isSkeinTriple {m : ℕ} (P M Z : Σ D : PD, D.Orientation)
    (hT : PD.IsSkeinTriple P M Z) (Kp Km : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (L0 : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (hP : P.1.IsDiagramOf P.2 Kp)
    (hM : M.1.IsDiagramOf M.2 Km) (hZ : Z.1.IsDiagramOf Z.2 L0) :
    Kp.arf - Km.arf = ((L0.conwayPolynomial.coeff 1 : ℤ) : ZMod 2) := by
  have h := congrArg (fun p : Polynomial ℤ => p.coeff 2)
    (conwayPolynomial_skein P M Z hT Kp Km L0 hP hM hZ)
  simp only [coeff_sub, coeff_X_mul] at h
  rw [arf, arf, ← Int.cast_sub, conwayCoefficient, conwayCoefficient, h]

/-- The unknot, the left-handed trefoil and the Hopf link: the Arf invariants `0` and `1` differ
by the class of the coefficient `-1` of `z` in the polynomial `-z` of the Hopf link. -/
theorem arf_unknot_sub_arf_leftTrefoil :
    unknot.arf - leftTrefoil.arf = ((hopfLink.conwayPolynomial.coeff 1 : ℤ) : ZMod 2) := by
  rw [arf_unknot, arf_trefoil.1, conwayPolynomial_hopfLink.1]
  simp only [coeff_neg, coeff_X_one]
  decide

end ConwayArfSanity

end Link

end Knot
