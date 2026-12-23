/-
The action of the Deligne torus on the summands of a Hodge decomposition.
-/
import Canon.AlgebraicGeometry.HodgeStructure.DeligneTorus

/-!
# The action of the Deligne torus

* `ComplementaryLemmas.HodgeAction.apply_of_mem`: the action on a summand of the Hodge decomposition.
* `ComplementaryLemmas.HodgeAction.pureOfType_apply`: the action for a structure of one type.
-/

open TensorProduct

namespace ComplementaryLemmas.HodgeAction

variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ]
  [AddCommGroup V] [Module R V]

/-- The Deligne torus acts on each summand of the Hodge decomposition through a character. -/
theorem apply_of_mem (h : HodgeStructure R V) (z : ℂˣ × ℂˣ) {pq : ℤ × ℤ} {x : ℂ ⊗[R] V}
    (hx : x ∈ h.component pq) : (h.hodgeActionC z : Module.End ℂ (ℂ ⊗[R] V)) x =
      (z.1 ^ (-pq.1) * z.2 ^ (-pq.2) : ℂˣ) • x := by
  have h1 : (LinearEquiv.ofBijective (DirectSum.coeLinearMap h.component) h.isInternal).symm x =
      DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) pq ⟨x, hx⟩ :=
    (LinearEquiv.symm_apply_eq _).2 (DirectSum.coeLinearMap_of h.component pq ⟨x, hx⟩).symm
  refine (congrArg (fun y => DirectSum.coeLinearMap h.component (DFinsupp.mapRange.linearEquiv
    (fun pq : ℤ × ℤ => LinearEquiv.smulOfUnit (M := h.component pq)
      (z.1 ^ (-pq.1) * z.2 ^ (-pq.2))) y)) h1).trans ?_
  refine (congrArg (DirectSum.coeLinearMap h.component)
    (DFinsupp.mapRange_single (hf := fun _ => map_zero _))).trans ?_
  exact DirectSum.coeLinearMap_of h.component pq _

/-- The action of the Deligne torus for a Hodge structure of type `(k, k)`. -/
theorem pureOfType_apply (k : ℤ) (z : ℂˣ × ℂˣ) (x : ℂ ⊗[R] V) :
    ((HodgeStructure.pureOfType R V k).hodgeActionC z : Module.End ℂ (ℂ ⊗[R] V)) x =
      (z.1 ^ (-k) * z.2 ^ (-k) : ℂˣ) • x :=
  apply_of_mem _ z (pq := (k, k)) (by simp [HodgeStructure.pureOfType])

end ComplementaryLemmas.HodgeAction
