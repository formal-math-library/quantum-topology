/-
The commutant of three of four neighbouring arcs.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleStandard
import Canon.Lemmas.VonNeumann.SpatialTensor.Algebra

/-!
# Commutants of neighbouring arcs

By strong additivity the two halves of a circle generate the algebras of all its arcs.

## Main results

* `ConformalNet.Net.CircleRep.commute_act_of_upper_lower`: what commutes with the two halves
  commutes with every arc.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Net.CircleRep

variable {A : Net} {C : CircleRep A}

/-- An operator that commutes with the actions on two neighbouring arcs commutes with the action
on their union. -/
theorem commute_act_of_halves (hA : A.IsConformal) (J : Interval) (hJ : J.hi - J.lo < 4) {m : ℝ}
    (h₁ : J.lo < m) (h₂ : m < J.hi) (hJ₁ : (J.initial h₁).hi - (J.initial h₁).lo < 4)
    (hJ₂ : (J.final h₂).hi - (J.final h₂).lo < 4) {T : C.space →L[ℂ] C.space}
    (hl : ∀ x, Commute T (C.act _ hJ₁ x)) (hr : ∀ x, Commute T (C.act _ hJ₂ x))
    (x : (A.alg J).Elements) : Commute T (C.act J hJ x) := by
  have hT : T ∈ (C.algebra J hJ).commutant := by
    rw [algebra_eq_generated hA J hJ h₁ h₂ hJ₁ hJ₂, mem_commutant_generated_iff]
    rintro g (hg | hg) <;> obtain ⟨y, rfl⟩ := IsNormalMap.mem_range.1 hg <;>
      rw [← StarHomClass.map_star (C.act _ _)]
    · exact ⟨(hl y).eq.symm, (hl _).eq.symm⟩
    · exact ⟨(hr y).eq.symm, (hr _).eq.symm⟩
  exact (mem_commutant_iff.1 hT _ (C.act_mem_algebra J hJ x)).symm

/-- An operator that commutes with the two halves commutes with every arc, in any representation
on the circle. -/
theorem commute_act_of_upper_lower (hA : A.IsConformal) {T : C.space →L[ℂ] C.space}
    (hu : ∀ x, Commute T (C.act upperHalf upperHalf_length x))
    (hl : ∀ x, Commute T (C.act lowerHalf lowerHalf_length x)) (J : Interval)
    (hJ : J.hi - J.lo < 4) (x : (A.alg J).Elements) : Commute T (C.act J hJ x) := by
  suffices key : ∀ hK : J.hi - J.lo < 4, ∀ x, Commute T (C.act J hK x) from key hJ x
  refine induction_halves J (P := fun K => ∀ hK : K.hi - K.lo < 4, ∀ x, Commute T (C.act K hK x))
    (fun K j _ _ h₁ h₂ hK x => ?_) fun K m h₁ h₂ _ _ ih₁ ih₂ hK x => ?_
  · rcases Int.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · let f : Interval.Emb K upperHalf := Interval.Emb.shift (-(4 * (i : ℝ)))
        (show (-1 : ℝ) ≤ _ by push_cast at h₁; linarith)
        (show _ ≤ (1 : ℝ) by push_cast at h₂; linarith)
      rw [← C.act_translate_int hK upperHalf_length (-i) f (fun t => by
        show (t : ℝ) + -(4 * (i : ℝ)) = _
        push_cast; ring) x]
      exact hu _
    · let f : Interval.Emb K lowerHalf := Interval.Emb.shift (-(4 * (i : ℝ)))
        (show (1 : ℝ) ≤ _ by push_cast at h₁; linarith)
        (show _ ≤ (3 : ℝ) by push_cast at h₂; linarith)
      rw [← C.act_translate_int hK lowerHalf_length (-i) f (fun t => by
        show (t : ℝ) + -(4 * (i : ℝ)) = _
        push_cast; ring) x]
      exact hl _
  · exact commute_act_of_halves hA K hK h₁ h₂ (show m - K.lo < 4 by linarith)
      (show K.hi - m < 4 by linarith) (ih₁ _) (ih₂ _) x

end Net.CircleRep

end ConformalNet
