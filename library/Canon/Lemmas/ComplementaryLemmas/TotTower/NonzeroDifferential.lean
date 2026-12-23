/-
A tower of based spaces whose homotopy spectral sequence has a nontrivial second differential.
-/
import Canon.Lemmas.ComplementaryLemmas.TotTower.Homology
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# A nontrivial higher differential

The tower `⋯ = ℝ = ℝ → S¹ = S¹ → point` is the universal covering of the circle, with stages that
repeat. The fundamental group of the circle survives to the second page of its homotopy spectral
sequence, and the second differential of the class of the circle is not trivial: the loop does not
lift to a loop in `ℝ`.
-/

open CategoryTheory Opposite
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.PointedTower

/-- The stages of the tower: a point, the circle, the circle, and then the real line. -/
def coveringStage : ℕ → PointedTop.{0}
  | 0 => ⟨PUnit, PUnit.unit⟩
  | 1 => ⟨UnitAddCircle, 0⟩
  | 2 => ⟨UnitAddCircle, 0⟩
  | _ + 3 => ⟨ℝ, 0⟩

/-- The covering `ℝ → S¹`. -/
def circleCovering : C(ℝ, UnitAddCircle) := ⟨fun x => x, AddCircle.continuous_mk' 1⟩

/-- The maps of the tower: the identities and the covering `ℝ → S¹`. -/
def coveringStageMap : ∀ n, coveringStage (n + 1) ⟶ coveringStage n
  | 0 => ⟨.const _ PUnit.unit, rfl⟩
  | 1 => 𝟙 _
  | 2 => ⟨circleCovering, rfl⟩
  | _ + 3 => 𝟙 _

/-- The tower `⋯ = ℝ = ℝ → S¹ = S¹ → point` of the covering of the circle. -/
def coveringTower : ℕᵒᵖ ⥤ PointedTop.{0} := Functor.ofOpSequence coveringStageMap

/-- The loop that runs once around the circle. -/
def circleLoop : GenLoop (Fin 1) UnitAddCircle 0 :=
  ⟨circleCovering.comp ⟨fun y => y 0, by fun_prop⟩, fun y ⟨i, hi⟩ => by
    obtain rfl := Subsingleton.elim i 0
    change ((y 0 : ℝ) : UnitAddCircle) = 0
    rcases hi with h | h <;> rw [h]
    exacts [rfl, AddCircle.coe_period 1]⟩

/-- The class of the circle in the term `E₂^{0,1}` of the tower. -/
def circleClass : page coveringTower 1 0 1 :=
  ⟨basedHomotopyMap (fiberMap coveringTower (show 0 ≤ 2 by omega) _ (by omega) le_rfl) 1
    (Quotient.mk' (ContinuousMap.MappingFiber.liftGenLoop _ (restriction coveringTower _).2
      circleLoop (.refl _ _))), _, rfl⟩

/-- The loop that runs once around the circle is not homotopic to the image of a loop in `ℝ`. -/
theorem not_homotopic_circleLoop (δ : GenLoop (Fin 1) ℝ 0) :
    ¬ (circleCovering.comp δ.1).HomotopicRel circleLoop.1 (Cube.boundary (Fin 1)) := by
  rintro ⟨H⟩
  have cov : IsCoveringMap circleCovering := AddCircle.isCoveringMap_coe (1 : ℝ)
  let c : C(I, ℝ) := ⟨fun t => t, by fun_prop⟩
  let d : C(I, ℝ) := δ.1.comp ⟨fun t _ => t, by fun_prop⟩
  have hd : d 0 = 0 := δ.2 _ ⟨0, Or.inl rfl⟩
  have h : (circleCovering.comp d).HomotopicRel (circleCovering.comp c) {0, 1} :=
    ⟨{ toFun := fun q => H (q.1, fun _ => q.2)
       continuous_toFun := H.continuous.comp (by fun_prop)
       map_zero_left := fun t => H.apply_zero _
       map_one_left := fun t => H.apply_one _
       prop' := fun t x hx => H.eq_fst t ⟨0, hx⟩ }⟩
  have h₀ : d = cov.liftPath (circleCovering.comp d) 0 (congrArg circleCovering hd) :=
    (cov.eq_liftPath_iff' _).2 ⟨rfl, hd⟩
  have h₁ : c = cov.liftPath (circleCovering.comp c) 0 rfl := (cov.eq_liftPath_iff' _).2 ⟨rfl, rfl⟩
  have e : d 1 = c 1 := by
    rw [h₀, h₁]
    exact cov.liftPath_apply_one_eq_of_homotopicRel h 0 _ rfl
  exact zero_ne_one ((δ.2 _ ⟨0, Or.inr rfl⟩ : d 1 = 0).symm.trans e)

/-- The second differential of the class of the circle is not trivial. -/
theorem differential_circleClass_ne_const :
    (differential coveringTower 1 0 0 circleClass).1 ≠ Quotient.mk' GenLoop.const := by
  intro h
  obtain ⟨y, hy⟩ := (differential_eq_const_iff _ _ _ _ _).1 h
  induction y using Quotient.inductionOn with
  | _ δ =>
    obtain ⟨H⟩ := Quotient.exact hy
    exact not_homotopic_circleLoop ⟨(ContinuousMap.MappingFiber.proj _).comp δ.1, fun y hy =>
      congrArg (ContinuousMap.MappingFiber.proj _) (δ.2 y hy)⟩
        ⟨H.compContinuousMap (ContinuousMap.MappingFiber.proj _)⟩

end ComplementaryLemmas.PointedTower
