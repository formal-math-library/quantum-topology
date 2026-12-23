/-
Sets of loops and labelled circles.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.KhovanovEdge
import Canon.Lemmas.BarNatan.KhovanovFunctor
import Canon.Lemmas.Khovanov.IncidenceBridge

/-!
# Sets of loops and labelled circles

The sets of loops of a smoothing of a code are the labellings of its circles, in the same degree,
and the edge map of Khovanov's cube is the matrix of a merge or a split.
-/

namespace BarNatan

noncomputable section

namespace ArcDiagram

open Diagram

variable (Q : PD)

/-- Every set of loops is the set of the circles labelled `x` of exactly one labelling. -/
theorem labelState_bijective (s : Q.State) : Function.Bijective (labelState Q s) := by
  refine ⟨fun ℓ ℓ' h => funext fun a => ?_, fun S =>
    ⟨fun a => decide (circleLoopEquiv Q s a ∈ S), ?_⟩⟩
  · have h1 := Finset.ext_iff.1 h (circleLoopEquiv Q s a)
    simp only [labelState, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.symm_apply_apply] at h1
    exact Bool.eq_iff_iff.2 h1
  · ext l
    simp [labelState]

/-- The degree of a set of loops and the shift add up to Khovanov's degree. -/
theorem stateDegree_labelState (s : Q.State) (ℓ : Q.Circle s → Bool) :
    Smoothing.stateDegree ((ofPD Q).smoothing (stateSmoothings Q s)) (labelState Q s ℓ) +
        ((Finset.univ.filter fun c => s c = true).card : ℤ) =
      (KhovanovB.EnhancedState.mk s ℓ).qDegree := by
  have hloop : Fintype.card ((ofPD Q).smoothing (stateSmoothings Q s)).Loop =
      (Finset.univ.filter fun C : Q.Circle s => ℓ C = true).card +
        (Finset.univ.filter fun C : Q.Circle s => ℓ C = false).card := by
    rw [← Fintype.card_congr (circleLoopEquiv Q s), ← Finset.card_univ,
      ← Finset.card_filter_add_card_filter_not (fun C : Q.Circle s => ℓ C = true)]
    simp only [Bool.not_eq_true]
  have hx : (labelState Q s ℓ).card =
      (Finset.univ.filter fun C : Q.Circle s => ℓ C = true).card :=
    Finset.card_equiv (circleLoopEquiv Q s).symm fun l => by simp [labelState]
  unfold Smoothing.stateDegree KhovanovB.EnhancedState.qDegree KhovanovB.EnhancedState.height
  rw [hloop, hx]
  push_cast
  ring

/-- The edge map of structure constants `m` and `Δ` on an edge is the matrix of its merge or split. -/
theorem edgeIncidence_update_eq_edgeCoeff (m Δ : Bool → Bool → Bool → ℤ) {s : Q.State}
    {c : Q.Crossing} (hc : s c = false) (ℓ : Q.Circle s → Bool)
    (ℓ' : Q.Circle (Function.update s c true) → Bool) :
    KhovanovB.edgeIncidence m Δ Q c ⟨s, ℓ⟩ ⟨Function.update s c true, ℓ'⟩ =
      KhovanovB.CubeCommutes.edgeCoeff (Q.circleOf s) (Q.circleOf (Function.update s c true))
        (Q.edgeOf (c, 0)) (Q.edgeOf (c, 2)) m Δ ℓ ℓ' := by
  unfold KhovanovB.edgeIncidence KhovanovB.CubeCommutes.edgeCoeff
  refine if_congr ⟨fun h => (KhovanovB.label_condition_iff c _ _ ℓ ℓ').1 h.2.2,
    fun h => ⟨hc, rfl, (KhovanovB.label_condition_iff c _ _ ℓ ℓ').2 h⟩⟩ ?_ rfl
  rcases Q.isPlanar.circleOf_merge_or_split s c hc with ⟨k1, k2, -⟩ | ⟨k1, k2, -⟩
  · rw [if_pos ⟨k1, k2⟩, if_neg k1]
    rfl
  · rw [if_neg (fun h => h.1 k1), if_pos ⟨k1, k2⟩, if_pos k1]
    rfl

/-- The edge map of Khovanov on an edge is the matrix of its merge or split. -/
theorem edgeIncidence_update {s : Q.State} {c : Q.Crossing} (hc : s c = false)
    (ℓ : Q.Circle s → Bool) (ℓ' : Q.Circle (Function.update s c true) → Bool) :
    KhovanovB.edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff Q c ⟨s, ℓ⟩
        ⟨Function.update s c true, ℓ'⟩ =
      KhovanovB.CubeCommutes.edgeCoeff (Q.circleOf s) (Q.circleOf (Function.update s c true))
        (Q.edgeOf (c, 0)) (Q.edgeOf (c, 2)) KhovanovB.CubeCommutes.mulCoeff
        KhovanovB.CubeCommutes.comulCoeff ℓ ℓ' := by
  have hm : KhovanovB.mulCoeff = KhovanovB.CubeCommutes.mulCoeff := by
    funext a b d
    revert a b d
    decide
  have hΔ : KhovanovB.comulCoeff = KhovanovB.CubeCommutes.comulCoeff := by
    funext a b d
    revert a b d
    decide
  rw [hm, hΔ]
  exact edgeIncidence_update_eq_edgeCoeff Q _ _ hc ℓ ℓ'

end ArcDiagram

end

end BarNatan
