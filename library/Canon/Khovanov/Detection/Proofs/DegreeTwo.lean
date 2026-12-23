/-
The degree-two term of the Jones polynomial, by skein induction.
-/
import Canon.Lemmas.LinkPoly.ConwayDescent
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.JonesSkein
import Canon.Lemmas.LinkPoly.KauffmanChain
import Canon.Lemmas.LinkPoly.SmoothingComponents
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansion
import Canon.Lemmas.SkeinInduction.Unique

/-!
# The degree-two term of the Jones polynomial

Substitute `t = e ^ h` in the Jones polynomial of a link with `n + 1` components.  The constant
term is `(-2) ^ n`; for two components the coefficient of `h` is `-3` times the Conway coefficient
of `z` (the linking number); for one component it is `0` and the coefficient of `h ^ 2` is `-3`
times the Conway coefficient of `z ^ 2`.  All three facts are carried together through one skein
induction, so the theory of invariants of finite type is not used.

## Main results

* `FurtherProofs.TrefoilDetection.coeff_two_expExpansion_jones`: the identity for knots.
-/

open scoped Manifold
open Diagram LaurentPolynomial LinkPoly

namespace FurtherProofs.TrefoilDetection

/-- The coefficient of `h ^ k` of the Jones polynomial of a diagram at `t = e ^ h`. -/
noncomputable def jonesTerm (X : Σ D : PD, D.Orientation) (k : ℕ) : ℚ :=
  PowerSeries.coeff k (expExpansion (1 / 2) (jones X.1 X.2))

/-- The Conway coefficient of `z ^ k` of a diagram, as a rational number. -/
noncomputable def conwayTerm (X : Σ D : PD, D.Orientation) (k : ℕ) : ℚ :=
  ((conway X.1 X.2).coeff k : ℚ)

/-- The property carried by the induction, for a diagram of a link with `n + 1` components. -/
def IsMatched (n : ℕ) (X : Σ D : PD, D.Orientation) : Prop :=
  jonesTerm X 0 = (-2) ^ n ∧ conwayTerm X 0 = (if n = 0 then 1 else 0) ∧
    (n = 0 → jonesTerm X 1 = 0 ∧ jonesTerm X 2 = -3 * conwayTerm X 2) ∧
    (n = 1 → jonesTerm X 1 = -3 * conwayTerm X 1)

/-- The skein relation of the Jones polynomial in the first three orders of `h`. -/
theorem jonesTerm_skein {P M Z : Σ D : PD, D.Orientation} (h : PD.IsSkeinTriple P M Z) :
    jonesTerm P 0 = jonesTerm M 0 ∧
      jonesTerm P 1 - jonesTerm M 1 = jonesTerm Z 0 + 2 * jonesTerm P 0 ∧
      jonesTerm P 2 - jonesTerm M 2 = jonesTerm Z 1 + (jonesTerm P 1 + jonesTerm M 1) := by
  have e := congrArg (expExpansion (1 / 2)) (jones_skein h)
  simp only [map_sub, map_mul, expExpansion_T_eq_expUnit] at e
  have e0 := congrArg (PowerSeries.coeff 0) e
  have e1 := congrArg (PowerSeries.coeff 1) e
  have e2 := congrArg (PowerSeries.coeff 2) e
  simp only [map_sub, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_zero, PowerSeries.coeff_coe_expUnit] at e0 e1 e2
  norm_num [Nat.factorial] at e0 e1 e2
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only [jonesTerm] <;> norm_num <;> linarith

/-- The skein relation of the Conway polynomial, coefficient by coefficient. -/
theorem conwayTerm_skein {P M Z : Σ D : PD, D.Orientation} (h : PD.IsSkeinTriple P M Z) :
    conwayTerm P 0 = conwayTerm M 0 ∧
      ∀ k, conwayTerm P (k + 1) - conwayTerm M (k + 1) = conwayTerm Z k := by
  have e := isHomflyPT_conway.skein P M Z Fact.out h
  simp only [inv_one, Units.val_one, one_mul] at e
  refine ⟨?_, fun k => ?_⟩
  · have e0 := congrArg (fun f : Polynomial ℤ => f.coeff 0) e
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero] at e0
    exact congrArg Int.cast (sub_eq_zero.1 e0)
  · have e0 := congrArg (fun f : Polynomial ℤ => f.coeff (k + 1)) e
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul] at e0
    simp [conwayTerm, ← e0]

/-- The property does not depend on the diagram of the link. -/
theorem isMatched_iff {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    {X Y : Σ D : PD, D.Orientation} (hX : X.1.IsDiagramOf X.2 L) (hY : Y.1.IsDiagramOf Y.2 L) :
    IsMatched n X ↔ IsMatched n Y := by
  have hc : conway X.1 X.2 = conway Y.1 Y.2 :=
    isHomflyPT_conway.eq_of_planarChain (hX.planarChain hY)
  simp [IsMatched, jonesTerm, conwayTerm, jones_eq_of_isDiagramOf hX hY, hc]

/-- Smoothing a crossing of two components along the orientation leaves one component less: both
swaps of the passage join cycles. -/
theorem numComponents_resolve_of_componentOf_ne {D : PD} (o : D.Orientation) {c : D.Crossing}
    (h : D.componentOf (c, 0) ≠ D.componentOf (c, 1)) :
    (D.resolve c (D.orientedState o c)).numComponentsB + 1 = D.numComponentsB := by
  obtain ⟨p, q, hp, hq, hpq, hpo, hqo, hp0, hq1⟩ := Descent.exists_out_eq_false o c
  rw [← hp0, ← hq1, Ne, Descent.componentOf_eq_iff_sameCycle_nextPass, not_or] at h
  obtain ⟨hn1, hn2⟩ := h
  have hsame : ∀ u, (Descent.nextPass D).SameCycle (D.opp p) u → u ≠ p ∧ u ≠ q := fun u hu => by
    constructor <;> rintro rfl
    · exact Descent.not_sameCycle_opp D u hu.symm
    · have := Descent.sameCycle_opp hu
      rw [D.opp_opp] at this
      exact hn2 this
  have hn3 : ¬ (Descent.nextPass D * Equiv.swap p q).SameCycle (D.opp p) (D.opp q) := fun h3 =>
    hn1 (by
      have h4 : (Descent.nextPass D).SameCycle (D.opp p) (D.opp q) :=
        Descent.sameCycle_of_agree (fun u => (Descent.nextPass D).SameCycle (D.opp p) u)
          (fun u hu => by
            rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hsame u hu).1 (hsame u hu).2]
            exact Equiv.Perm.sameCycle_apply_right.mpr hu)
          (fun u hu => by
            rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hsame u hu).1 (hsame u hu).2])
          (Equiv.Perm.SameCycle.refl _ _) h3
      simpa [D.opp_opp] using Descent.sameCycle_opp h4)
  have h5 := Descent.numCycles_nextPass_resolve_add_eq D c (D.orientedState o c) hp
  rw [Descent.smooth_orientedState_eq_opp o c hp hq hpq (hqo.trans hpo.symm), D.opp_opp] at h5
  have h1 := Descent.numCycles_mul_swap_of_not_sameCycle (Descent.nextPass D) hn1
  have h2 := Descent.numCycles_mul_swap_of_not_sameCycle _ hn3
  have c1 : ∀ E : PD, numCycles (E.oppPerm * E.edgePerm) = numCycles (Descent.nextPass E) :=
    fun E => Descent.numCycles_mul_comm _ _
  change numCycles ((D.resolve c (D.orientedState o c)).oppPerm *
      (D.resolve c (D.orientedState o c)).edgePerm) / 2 +
    (D.loops + D.resolveLoops c (D.orientedState o c)) + 1 =
      numCycles (D.oppPerm * D.edgePerm) / 2 + D.loops
  rw [c1, c1]
  omega

/-- The unknot has a diagram without crossings, one loop. -/
theorem exists_isDiagramOf_unknot : ∃ (P : PD) (o : P.Orientation),
    P.IsDiagramOf o Knot.unknot ∧ P.numCrossings = 0 ∧ P.loops = 1 := by
  obtain ⟨D, hD, hc⟩ := Knot.exists_isDiagramOf_unknot_crossingNumber_eq_zero
  obtain ⟨P, q, hP, hl⟩ := PD.exists_numCrossings_eq_zero 1
  exact ⟨P, q, ⟨D, PD.presents_of_numCrossings_eq_zero P q D hP hl
    (D.crossingNumber_eq_zero_iff.1 hc), hD⟩, hP, hl⟩

/-- Every diagram of a link has the property. -/
theorem isMatched_of_isDiagramOf {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    {X : Σ D : PD, D.Orientation} (hX : X.1.IsDiagramOf X.2 L) : IsMatched n X := by
  refine Knot.skein_induction
    (Q := fun n L => ∀ X : Σ D : PD, D.Orientation, X.1.IsDiagramOf X.2 L → IsMatched n X)
    (fun n L L' hi => ⟨fun h X hX => h X (hX.of_isotopic hi.symm),
      fun h X hX => h X (hX.of_isotopic hi)⟩)
    ?_ ?_ n L X hX
  · intro n
    induction n with
    | zero =>
      have hu : Knot.unlink 1 = Knot.unknot := by
        refine Knot.Link.ext fun i t => ?_
        obtain rfl : i = 0 := Subsingleton.elim i 0
        change Knot.unlinkCurve ((0 : Fin 1) : ℕ) t = Knot.unknotCurve t
        rw [Fin.val_zero, Knot.unlinkCurve_zero]
      intro X hX
      have hU : X.1.IsDiagramOf X.2 Knot.unknot := hu ▸ hX
      obtain ⟨P, o, hP, hc, hl⟩ := exists_isDiagramOf_unknot
      rw [isMatched_iff hX (Y := ⟨P, o⟩) (hu ▸ hP)]
      simp [IsMatched, jonesTerm, conwayTerm, jones_of_crossingless_of_loops_eq_one P o hc hl,
        isHomflyPT_conway.unknot ⟨P, o⟩ hc hl, Polynomial.coeff_one]
    | succ n ih =>
      intro X hX
      obtain ⟨P, M, Z, hT, hP, hM, hZ⟩ := exists_isSkeinTriple_unlink n
      have hP' := hP.isDiagramOf (Knot.Link.IsotopicB.refl _)
      have hM' := hM.isDiagramOf (Knot.Link.IsotopicB.refl _)
      obtain ⟨j0, j1, j2⟩ := jonesTerm_skein hT
      obtain ⟨-, c⟩ := conwayTerm_skein hT
      have hj : jones P.1 P.2 = jones M.1 M.2 := jones_eq_of_isDiagramOf hP' hM'
      have hc : conway P.1 P.2 = conway M.1 M.2 :=
        isHomflyPT_conway.eq_of_planarChain (hP'.planarChain hM')
      obtain ⟨p0, -, p1, -⟩ := ih P hP'
      rw [isMatched_iff hX (Y := Z) (hZ.isDiagramOf (Knot.Link.IsotopicB.refl _))]
      have c0 := c 0
      have c1 := c 1
      simp only [jonesTerm, conwayTerm, ← hj, ← hc, sub_self] at j1 j2 c0 c1 p0 p1
      refine ⟨?_, ?_, fun h => absurd h n.succ_ne_zero, fun h => ?_⟩
      · rw [pow_succ']
        dsimp only [jonesTerm]
        linarith
      · rw [if_neg n.succ_ne_zero]
        exact c0.symm
      · obtain ⟨p1, -⟩ := p1 (by omega)
        dsimp only [jonesTerm, conwayTerm]
        rw [← c1]
        linarith
  · intro n m Lp Lm L0 P M Z hT hP hM hZ hQ0
    obtain ⟨z0, za, zknot, zpair⟩ := hQ0 Z hZ
    obtain ⟨j0, j1, j2⟩ := jonesTerm_skein hT
    obtain ⟨a0, c⟩ := conwayTerm_skein hT
    have c0 := c 0
    have c1 := c 1
    have hnm : m = n + 1 ∨ m + 1 = n := by
      have := hP.numComponents_eq
      have hz := hZ.numComponents_eq
      obtain ⟨cc, -, -, o', -, rfl⟩ := hT
      dsimp only at hz
      by_cases h : P.1.componentOf (cc, 0) = P.1.componentOf (cc, 1)
      · have := Descent.numComponents_resolve_orientedState_of_componentOf_eq P.2 h
        omega
      · have := numComponents_resolve_of_componentOf_ne P.2 h
        omega
    have key : IsMatched n P ↔ IsMatched n M := by
      constructor <;> rintro ⟨p0, pa, pknot, ppair⟩
      all_goals
        refine ⟨by linarith, by linarith, fun h => ?_, fun h => ?_⟩
        · subst h
          obtain rfl : m = 1 := by omega
          obtain ⟨q1, q2⟩ := pknot rfl
          norm_num at z0 p0 c1
          have := zpair rfl
          constructor <;> linarith
        · subst h
          have q1 := ppair rfl
          rcases (by omega : m = 2 ∨ m = 0) with rfl | rfl <;>
            norm_num at z0 za p0 c0 <;> linarith
    constructor
    · intro h X hX
      exact (isMatched_iff hX hM).2 (key.1 (h P hP))
    · intro h X hX
      exact (isMatched_iff hX hP).2 (key.2 (h M hM))

/-- **The degree-two term of the Jones polynomial.**  The coefficient of `h ^ 2` of the Jones
polynomial of a knot diagram at `t = e ^ h` is `-3` times the Conway coefficient of `z ^ 2`. -/
theorem coeff_two_expExpansion_jones {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {D : PD} {o : D.Orientation} (hD : D.IsDiagramOf o K) :
    PowerSeries.coeff 2 (expExpansion (1 / 2) (jones D o)) = -3 * ((conway D o).coeff 2 : ℚ) :=
  ((isMatched_of_isDiagramOf (X := ⟨D, o⟩) hD).2.2.1 rfl).2

end FurtherProofs.TrefoilDetection
