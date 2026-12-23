/-
The Reshetikhin–Turaev evaluation of a sweep coloured by typical modules at `r = 2`.
-/
import Canon.Lemmas.CGP.Sweep.Local
import Canon.Lemmas.CGP.Sweep.Support

/-!
# The evaluation of a sweep at `r = 2`

For the unrolled quantum group of `sl(2)` at `q = i`, the Reshetikhin–Turaev evaluation of a
sweep coloured by typical modules `V_α`, from the empty row to the row `(V, -), (V, +)`, is the
evaluation of the reference sweep of `V` multiplied by the framing scalar of the sweep and by the
amplitude of its label model at the variables `t = i ^ (1 - α)`.
-/

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

open QuantumGroup UnrolledSl2 WeightModuleB

/-- The framing scalar of the reference sweep is `1`: its curl and its crossing have opposite
signs. -/
theorem refSweep_framing {C : Type*} (A : C → ℂ) (V : C) : (refSweep V).framing A = 1 := by
  change 1 * (CGP.qPow 2 (1 * ((A V * A V - 1) / 2)) *
    (CGP.qPow 2 (-1 * ((A V * A V - 1) / 2)) * 1)) = 1
  rw [one_mul, mul_one, ← CGP.QPow.add]
  exact (CGP.QPow.congr 2 (by ring)).trans (CGP.QPow.zero 2)

/-- The amplitude of the reference sweep is `1`. -/
theorem refSweep_amplitude {C : Type*} {R : Type*} [CommRing R] (t : C → Rˣ) (V : C) :
    (refSweep V).amplitude t = 1 := by
  have h1 : cornerWeight false true true (t V) (t V) 2 = (1 : R) := by
    simp (config := { decide := true }) [cornerWeight, quad]
  have h2 : cornerWeight false true false (t V) (t V) 1 = (1 : R) := by
    simp (config := { decide := true }) [cornerWeight, quad]
  have h : (refSweep V).op t (Finsupp.single [true] 1) =
      Finsupp.single [true, true, false] 1 + Finsupp.single [false, true, true] 1 := by
    change (SweepStep.cross false (V, true) (V, false) []).op t
      ((SweepStep.curl false (V, true) [(V, false)]).op t
        ((SweepStep.cup V []).op t (Finsupp.single [true] 1))) = _
    rw [SweepStep.op_single, SweepStep.moves_cup]
    simp only [if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      map_add]
    rw [SweepStep.op_single, SweepStep.op_single, SweepStep.moves_curl, SweepStep.moves_curl,
      h1]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [SweepStep.op_single, SweepStep.op_single, SweepStep.moves_cross, SweepStep.moves_cross,
      h2]
    simp only [if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [Sweep.amplitude, h, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide), add_zero]

variable (A : WeightModuleB 2 → ℂ)

/-- The first vector of a combination of labellings of a row of two strands that vanishes
outside the labellings `true, true, false` and `false, true, true`. -/
theorem psi_false_of_forall_eq_zero (x y : WeightModuleB 2 × Bool) (f : List Bool →₀ ℂ)
    (hf : ∀ u, u ≠ [true, true, false] → u ≠ [false, true, true] → f u = 0) :
    psi A [x, y] false f =
      f [true, true, false] • psiVec A [x, y] [true, true, false] false := by
  rw [psi, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_eq_single [true, true, false]]
  · intro u _ hu
    by_cases hu' : u = [false, true, true]
    · rw [hu', psiVec_false_cons_false, smul_zero]
    · rw [hf u hu hu', zero_smul]
  · intro h
    rw [Finsupp.notMem_support_iff.1 h, zero_smul]

/-- The evaluation at `1` of a sweep from the empty row to a row of two strands, with cups
coloured by typical modules: the first vector of the labelling `true, true, false` times the
framing scalar, the amplitude, and the scalar of the row. -/
theorem Sweep.eval_diagram_apply_one {x y : WeightModuleB 2 × Bool}
    (S : Sweep (WeightModuleB 2) [] [x, y]) (hS : ∀ V ∈ S.cups, IsTypicalColour A V) :
    (eval (WeightModuleB.twist 2) S.diagram).hom.1 (1 : ℂ) =
      (S.framing A * S.amplitude (potentialVariable A)) •
        rowScalar A 0 [x, y] • psiVec A [x, y] [true, true, false] false := by
  have h := S.eval_psi A (fun x hx => absurd hx List.not_mem_nil) hS false
    (Finsupp.single [true] 1)
  have h1 : psi A [] false (Finsupp.single [true] 1) = (1 : ℂ) := by
    rw [psi_single_one]
    rfl
  have h2 := S.vertexScalar_mul_rowScalar A (fun x hx => absurd hx List.not_mem_nil)
    (fun V hV => (hS V hV).2) 0
  rw [rowScalar_nil, mul_one] at h2
  rw [h1] at h
  rw [h, psi_false_of_forall_eq_zero A x y _ fun u hu hu' =>
    S.op_single_apply_eq_zero _ hu hu', h2, smul_smul, smul_smul]
  congr 1
  rw [Sweep.amplitude]
  ring

/-- The evaluation of a sweep to the row `(V₀, -), (V₀, +)` whose cups are coloured by typical
modules `V_(A V)`, `A V ∉ 2ℤ + 1`: the evaluation of the reference sweep times the framing
scalar and the amplitude of the sweep. -/
theorem Sweep.eval_diagram_eq_smul_refSweep (A : WeightModuleB 2 → ℂ) {V₀ : WeightModuleB 2}
    (S : Sweep (WeightModuleB 2) [] [(V₀, false), (V₀, true)])
    (hA : ∀ V ∈ S.cups, V = typicalModule 2 (A V) ∧ ∀ n : ℤ, A V ≠ 2 * n + 1) :
    eval (WeightModuleB.twist 2) S.diagram =
      (S.framing A * S.amplitude (potentialVariable A)) •
        eval (WeightModuleB.twist 2) (refSweep V₀).diagram := by
  have hS : ∀ V ∈ S.cups, IsTypicalColour A V := fun V hV =>
    ⟨(hA V hV).1, modeCoeff_ne_zero (hA V hV).2⟩
  have hV₀ : IsTypicalColour A V₀ :=
    hS V₀ (S.mem_cups_of_mem (x := (V₀, false)) List.mem_cons_self)
  have href : ∀ V ∈ (refSweep V₀).cups, IsTypicalColour A V := by
    intro V hV
    have hV' : V = V₀ := List.mem_singleton.1 hV
    rw [hV']
    exact hV₀
  have h := (refSweep V₀).eval_diagram_apply_one A href
  rw [refSweep_framing, refSweep_amplitude, one_mul, one_smul] at h
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  apply LinearMap.ext_ring
  refine (S.eval_diagram_apply_one A hS).trans ?_
  exact (congrArg (fun w => (S.framing A * S.amplitude (potentialVariable A)) • w) h).symm

end RibbonDiagramB
