/-
The closed keychain: `S² × S¹` with the images of the three loops, as a surgery on the round circle.
-/
import Canon.Lemmas.CGP.Keychain.Loops
import Canon.Lemmas.CGP.Keychain.SurgeryMap
import Canon.Lemmas.CGP.Keychain.Value

/-!
# The closed keychain on the surgery map

The surgery map of the round circle carries the three loops to `S² × S¹`; the meridians of the
round circle wind once.  So the closed keychain drawn by it has a nonzero value as soon as the
round meridians are presented by the closure of the open Hopf links.

## Main definitions and results

* `CGP.Keychain.surgeryComplMap`: the surgery map on the complement of the round link.
* `CGP.Keychain.loopsKeychain`: the closed keychain of the three loops.
* `CGP.Keychain.isValue_loopsKeychain`, `CGP.Keychain.exists_value_loopsKeychain`: its value.

This file contains lemmas and the auxiliary objects they are about.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open QuantumGroup QuantumGroup.UnrolledSl2

noncomputable section

namespace CGP.Keychain

/-- The surgery map on the complement of the round link. -/
def surgeryComplMap : C(roundLink.complement, Space) :=
  ⟨fun y => surgeryMap y, continuous_iff_continuousAt.2 fun y =>
    (contMDiffAt_surgeryMap y.2).continuousAt.comp continuous_subtype_val.continuousAt⟩

variable {r : ℕ} [NeZero r]

/-- The tube of the round link is the annulus of the round circle among the loops. -/
theorem isAnnulusOf_loops (col : Fin 4 → WeightModuleB r) :
    IsAnnulusOf (fun x => tube 0 x) (Diagram.ofLoops loops.isLoopSystem col) (0 : Fin 4) :=
  isAnnulusOf_tube (fun _ => rfl) fun _ => rfl

/-- The meridians of the round circle wind once under the surgery map. -/
theorem evalLoop_meridian_loops (col : Fin 4 → WeightModuleB r) {A : Type*} [AddCommGroup A]
    (a : A) {p u v : ℝ × ℝ × ℝ}
    (hd : (Diagram.ofLoops loops.isLoopSystem col).IsMeridianDisc (0 : Fin 4) p u v)
    (μ : C(Circle, Space))
    (hμ : ∀ z : Circle,
      μ z = surgeryMap (sphereChart (p + (z : ℂ).re • u + (z : ℂ).im • v))) :
    AlgebraicTopology.singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ)
      (windingClass a) = a := by
  refine (evalLoop_meridian_of_axis (φ := surgeryMap) loops.isLoopSystem col a
    (ψ := roundSimilarity.toHomeomorph) roundSimilarity_stereoInv surgeryComplMap (fun _ => rfl)
    (m := 1) (fun θ y hy => ?_) rfl hd μ hμ).trans (one_zsmul a)
  rw [Int.cast_one, one_mul]
  exact winding_surgeryMap_of_axis hy

variable (r) in
/-- The three loops have colours of degree `0`. -/
theorem hasDegree_tail_loopColours (hr : Odd r) (k : ℤ) (U : WeightModuleB r) (j : Fin 3) :
    WeightModuleB.hasDegree r 0
      (Fin.tail (α := fun _ : Fin 4 => WeightModuleB r) (loopColours r k U) j) := by
  fin_cases j
  exacts [hasDegree_sigmaModule_zero k, hasDegree_typicalModule_zero hr,
    hasDegree_typicalModule_zero hr]

variable (r) in
/-- One of the three loops has a projective colour. -/
theorem exists_projective_tail_loopColours (k : ℤ) (U : WeightModuleB r) :
    ∃ j, Projective (Fin.tail (α := fun _ : Fin 4 => WeightModuleB r) (loopColours r k U) j) :=
  ⟨1, WeightModuleB.projective_typicalModule (Or.inr ⟨0, by simp⟩)⟩

/-- The closed keychain of the three loops, with the class of winding times `a` and the weight
`n`. -/
def loopsKeychain (hr : Odd r) (k : ℤ) (a : ℂ) (n : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r) :=
  closedKeychain isSurgeryMap_surgeryMap loops.isLoopSystem
    (loopColours r k (typicalModule r 0)) (isAnnulusOf_loops _)
    (hasDegree_tail_loopColours r hr k _) (exists_projective_tail_loopColours r k _) a n

/-- A value of `F'` on the loops gives the value of the closed keychain. -/
theorem isValue_loopsKeychain (hr2 : 2 ≤ r) (hr : Odd r) (k : ℤ) {α : ℂ}
    (hα : ∀ m : ℤ, α ≠ m) (n : ℤ) {v : ℂ}
    (hv : IsKirbyColouredValue r
      (Diagram.ofLoops loops.isLoopSystem (loopColours r k (typicalModule r 0)))
      (fun _ : Fin 1 => (0 : Fin 4)) (fun _ => α) v) :
    (loopsKeychain hr k α n).IsValue
      ((lambda r * deltaPlus r) ^ n * (eta r * lambda r * v)) := by
  refine isValue_closedKeychain isSurgeryMap_surgeryMap loops.isLoopSystem _
    (isAnnulusOf_loops _) (hasDegree_tail_loopColours r hr k _)
    (exists_projective_tail_loopColours r k _) α n hr2 (fun h4 => ?_) hα
    sphereLinkingNumber_corePair_tube (fun p u v hd μ hμ => evalLoop_meridian_loops _ _ hd μ hμ) hv
  have h2 : 2 ∣ r := (by norm_num : 2 ∣ 4).trans h4
  exact (Nat.not_even_iff_odd.2 hr) (even_iff_two_dvd.2 h2)

/-- When the round meridians are presented by the closure of the open Hopf links, the closed
keychain has a nonzero value. -/
theorem exists_value_loopsKeychain (hr2 : 2 ≤ r) (hr : Odd r) (k : ℤ) {α : ℂ}
    (hα : ∀ m : ℤ, α ≠ m) (n : ℤ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) {μ : Fin 3 → ℝ}
    (hμ : ∀ i, μ i ≠ 0)
    (hpres : ∀ β : ℂ, (∀ n : ℤ, β ≠ n) →
      ∃ L : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit,
        RibbonDiagramB.IsotopicB
          (RibbonDiagramB.closure
            ((RibbonDiagramB.openHopf (typicalModule r β) (sigmaModule r k)).comp
              ((RibbonDiagramB.openHopf (typicalModule r β) (typicalModule r 0)).comp
                (RibbonDiagramB.openHopfInv (typicalModule r β) (typicalModule r 0))))) L ∧
        (Diagram.ofLoops (loops.isLoopSystem_meridians hδ hδ' hμ)
          (loopColours r k (typicalModule r β))).IsPresentedBy L) :
    ∃ v : ℂ, v ≠ 0 ∧ (loopsKeychain hr k α n).IsValue v := by
  refine ⟨_, value_ne_zero (fun h4 => ?_) n ?_, isValue_loopsKeychain hr2 hr k hα n
    (isKirbyColouredValue_loops hr2 hr hα k _ hδ hδ' hμ hpres)⟩
  · have h2 : 2 ∣ r := (by norm_num : 2 ∣ 4).trans h4
    exact (Nat.not_even_iff_odd.2 hr) (even_iff_two_dvd.2 h2)
  · exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne r))) (Complex.exp_ne_zero _)

end CGP.Keychain

end
