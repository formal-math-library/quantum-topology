/-
The weight system of a Lie algebra does not depend on the names of the basis vectors.
-/
import Canon.ChordDiagram.LieWeightSystem

/-!
# Renaming the basis of the weight system

* `ChordDiagram.lieWeightSeries_reindex`: an orthonormal basis indexed by another type gives the
  same weight series.
-/

noncomputable section

namespace ChordDiagram

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {V : Type*} [AddCommGroup V] [Module K V] {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ℕ}

/-- Renaming the elements of the family keeps the state sum. -/
theorem lieStateSum_comp_equiv (g : ι → L) (e : κ ≃ ι) (ρ : L →ₗ⁅K⁆ Module.End K V) :
    lieStateSum (m := m) (fun i => g (e i)) ρ = lieStateSum g ρ := by
  funext w
  classical
  exact Fintype.sum_equiv ((Equiv.refl _).arrowCongr e) _ _ fun σ => rfl

variable [DecidableEq ι] [DecidableEq κ]

/-- **Renaming the basis.**  An orthonormal basis indexed by another type gives the same weight
series. -/
theorem lieWeightSeries_reindex (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L)
    (b : Module.Basis ι K L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (e : ι ≃ κ)
    (hb' : ∀ i j, B (b.reindex e i) (b.reindex e j) = if i = j then 1 else 0)
    (ρ : L →ₗ⁅K⁆ Module.End K V) :
    lieWeightSeries B hB (b.reindex e) hb' ρ m = lieWeightSeries B hB b hb ρ m := by
  have h : lieStateSum (m := m) (b.reindex e) ρ = lieStateSum b ρ := by
    rw [Module.Basis.coe_reindex]
    exact lieStateSum_comp_equiv b e.symm ρ
  have hsys : lieWeightSystem B hB (b.reindex e) hb' ρ m = lieWeightSystem B hB b hb ρ m := by
    refine LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun y => ?_
    show Finsupp.linearCombination K (OnCircles.lift (lieStateSum (b.reindex e) ρ)) y =
      Finsupp.linearCombination K (OnCircles.lift (lieStateSum b ρ)) y
    rw [h]
  refine LinearMap.ext fun x => PowerSeries.ext fun d => ?_
  show PowerSeries.coeff d (PowerSeries.mk fun d => lieWeightSystem B hB _ hb' ρ m (x.term d)) =
    PowerSeries.coeff d (PowerSeries.mk fun d => lieWeightSystem B hB b hb ρ m (x.term d))
  rw [hsys]

end ChordDiagram

end
