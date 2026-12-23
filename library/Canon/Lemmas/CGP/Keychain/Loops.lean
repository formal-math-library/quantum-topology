/-
The round circle and the preimages of the three circles of the keychain.
-/
import Canon.Lemmas.CGP.Keychain.LoopValue
import Canon.Lemmas.RibbonGraph.MeridionalLoops

/-!
# The loops of the keychain

The preimages in space of the circles over the top, the left and the right pole are the
meridional loops of slope `2` at the quarter turns `1/4`, `1/2` and `1` around the round circle,
linking it positively, positively and negatively, framed radially inward.  With the Kirby colour
on the round circle their value of `F'` follows from the value on the round meridians.

## Main definitions and results

* `CGP.Keychain.loops`, `CGP.Keychain.loopColours`: the loops and their colours.
* `CGP.Keychain.isKirbyColouredValue_loops`: the value, from a presentation of the meridians.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open QuantumGroup QuantumGroup.UnrolledSl2

noncomputable section

namespace CGP.Keychain

/-- The turns at which the loops over the top, the left and the right pole lie. -/
def loopAngle : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1]

/-- The senses of the three loops. -/
def loopSense : Fin 3 → ℝ := ![1, 1, -1]

/-- The three loops of slope `2`, framed radially inward. -/
def loops : MeridionalLoops 3 :=
  MeridionalLoops.ofSlopes loopAngle (fun _ => 2) loopSense (fun _ => 0) (fun _ _ => -1)
    (fun i j k hk => by
      have h4 : ∀ i, ∃ z : ℤ, loopAngle i * 4 = z ∧ z ∈ Icc (1 : ℤ) 4 := by
        intro i
        fin_cases i
        · exact ⟨1, by norm_num [loopAngle], by norm_num⟩
        · exact ⟨2, by norm_num [loopAngle], by norm_num⟩
        · exact ⟨4, by norm_num [loopAngle], by norm_num⟩
      obtain ⟨a, ha, ha'⟩ := h4 i
      obtain ⟨b, hb, hb'⟩ := h4 j
      have e : a - b = 4 * k := by
        have : ((a - b : ℤ) : ℝ) = ((4 * k : ℤ) : ℝ) := by
          push_cast
          linear_combination 4 * hk - ha + hb
        exact_mod_cast this
      have hk0 : k = 0 := by
        have := ha'.1; have := ha'.2; have := hb'.1; have := hb'.2
        omega
      subst hk0
      fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [loopAngle] at hk))
    (fun _ => by norm_num)
    (fun j => by fin_cases j <;> simp [loopSense])
    (fun _ => contDiff_const) (fun _ _ => rfl) (fun _ _ => by norm_num)

variable (r : ℕ) [NeZero r]

/-- The colours of the loops: `σ ^ k` over the top, `V_0` over the left and the right pole; the
round circle carries `U`. -/
def loopColours (k : ℤ) (U : WeightModuleB r) : Fin 4 → WeightModuleB r :=
  Fin.cons U ![sigmaModule r k, typicalModule r 0, typicalModule r 0]

variable {r}

/-- The value of the loops with the Kirby colour of degree `α` on the round circle, from a
presentation of the round meridians for every typical colour of the round circle. -/
theorem isKirbyColouredValue_loops (hr2 : 2 ≤ r) (hr : Odd r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    (k : ℤ) (U : WeightModuleB r) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) {μ : Fin 3 → ℝ}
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
    IsKirbyColouredValue r (Diagram.ofLoops loops.isLoopSystem (loopColours r k U))
      (fun _ : Fin 1 => (0 : Fin 4)) (fun _ => α)
      ((r : ℂ) ^ 3 * qPow r (2 * r * k * α)) := by
  refine isKirbyColouredValue_ofLoops hr2 hr hα k loops.isLoopSystem U fun β hβ => ?_
  obtain ⟨L, hiso, D, hD, hdef⟩ := hpres β hβ
  exact ⟨L, hiso, D, hD, Relation.EqvGen.trans _ _ _ hdef
    (Relation.EqvGen.symm _ _ (loops.isDeformableTo_meridians hδ hδ' hμ _))⟩

end CGP.Keychain

end
