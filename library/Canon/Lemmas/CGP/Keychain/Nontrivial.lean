/-
A nonzero degree of the graded state space of a decorated sphere.
-/
import Canon.Lemmas.CGP.Keychain.Deformation
import Canon.Lemmas.CGP.Keychain.Example
import Canon.Lemmas.CGP.Keychain.Gluing
import Canon.Lemmas.CGP.Keychain.GraphImage
import Canon.Lemmas.CGP.Keychain.Instance

/-!
# A nonzero degree of the graded state space

With the class of winding times `-1/2` the keychain is computable, and it is a gluing of a degree
shift of the bent cylinder with the other bent cylinder.

## Main results

* `CGP.Keychain.nontrivial_gradedStateSpace`: the part of degree `m ≠ 0` is nontrivial.
-/

open RibbonGraphB Set CategoryTheory MonoidalCategory
open QuantumGroup QuantumGroup.UnrolledSl2

noncomputable section

namespace CGP.Keychain

variable {r : ℕ} [NeZero r]

/-- The number `1 / 2` is not an integer. -/
theorem half_ne_intCast (n : ℤ) : (1 / 2 : ℂ) ≠ n := by
  intro h
  have h2 : ((2 * n : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    push_cast
    linear_combination (-2 : ℂ) * h
  have : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- **A nonzero degree.**  At an odd level `r ≥ 3` the part of degree `m ≠ 0` of the graded
state space of the mirror of `Ŝ_{-m}` is nontrivial. -/
theorem nontrivial_gradedStateSpace (hr : Odd r) (hr2 : 2 ≤ r) {m : ℤ} (hm : m ≠ 0) :
    Nontrivial (GradedStateSpace (mirrorSphere hr (-m)) m) := by
  obtain ⟨β, hβ⟩ := BordismB.exists_isCylinderReparam
  obtain ⟨δ₀, hδ₀, hlinks⟩ := RibbonDiagramB.HopfRing.exists_isPresentedBy_threeLinks
    (C := WeightModuleB r) (θ := loopAngle)
    (fun a b h => by fin_cases a <;> fin_cases b <;> simp [loopAngle] at h ⊢ <;> norm_num)
    (fun j k => by fin_cases j <;> fin_cases k <;> simp [loopAngle] <;> norm_num)
  have hδ : 0 < min δ₀ (1 / 8) := lt_min hδ₀ (by norm_num)
  have hδ' : min δ₀ (1 / 8) < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨v, hv0, hv⟩ := exists_value_loopsKeychain hr2 hr (-m) half_ne_intCast 0 hδ hδ'
    (μ := fun _ => 1) (fun _ => one_ne_zero) fun b _ => by
      obtain ⟨h, hp⟩ := hlinks (min δ₀ (1 / 8)) ⟨hδ, min_le_left _ _⟩ (typicalModule r b)
        ![sigmaModule r (-m), typicalModule r 0, typicalModule r 0]
      exact ⟨_, RibbonDiagramB.IsotopicB.refl _, hp⟩
  let φ : Fin (surface hr (-m)).numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
    Fin.addCases (fun _ => ((1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) fun _ => 0
  refine nontrivial_gradedStateSpace_of_isGluing hr m
    (isGluing_keychain hr (neg_ne_zero.2 hm) hβ φ isSurgeryMap_surgeryMap loops.isLoopSystem
      (loopColours r (-m) (typicalModule r 0)) (isAnnulusOf_loops _)
      (hasDegree_tail_loopColours r hr (-m) _) (exists_projective_tail_loopColours r (-m) _)
      ?_ (figure_loopsKeychain (neg_ne_zero.2 hm) hr (1 / 2) 0)
      (support_loopsKeychain (neg_ne_zero.2 hm) hr (1 / 2) 0)) hv hv0
  simp [φ]

end CGP.Keychain
