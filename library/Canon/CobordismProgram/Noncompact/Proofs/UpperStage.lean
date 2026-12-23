import Canon.CobordismProgram.Noncompact.Proofs.Invariance
import Canon.CobordismProgram.Noncompact.Proofs.PointwiseStage

/-!
# Deforming inside the class of the upper cuts

All members of a deformation of a family in the class of the upper cuts are in it, since this
does not depend on the parameter.  So a class contained in it
includes by weak equivalences when its members are decided at single parameters and every family
in the class of the upper cuts deforms into it, keeping the boundary there.

## Main results

* `CobordismProgram.Noncompact.isUpper_member`
* `CobordismProgram.Noncompact.isWeakEquivalence_homOfLE_upperSub`
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (fieldBord)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Noncompact

variable {D : FieldType 2} {m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}

/-- The members of a deformation of a family meeting its upper cuts meet theirs. -/
theorem isUpper_member {x y : StructuredFamily (fieldStructure D) m k b}
    (G : Tower.Deformation x y) (hx : IsUpper x.family) (s : TopologicalSimplex b.len) (r : I) :
    IsUpper (G.member s r).family := by
  let u : C(TopologicalSimplex 1, I) :=
    ⟨fun t ↦ ⟨t.1 1 * r, unitInterval.mul_mem (mem_Icc_of_mem_stdSimplex t.2 1) r.2⟩,
      (((continuous_apply 1).comp continuous_subtype_val).mul continuous_const).subtype_mk _⟩
  have h₀ : IsUpper (atParam (G.family ⦋1⦌ (ContinuousMap.const _ s) u)
      (stdSimplex.vertex 0)).family := by
    rw [G.atParam_family, show u (stdSimplex.vertex 0) = 0 from Subtype.ext (by simp [u]),
      ContinuousMap.const_apply, G.member_zero]
    exact (isUpper_iff_atParam x).1 hx s
  have h₁ := (isUpper_iff_atParam _).1 (isUpper_of_atParam _ _ h₀) (stdSimplex.vertex 1)
  rwa [G.atParam_family, show u (stdSimplex.vertex 1) = r from Subtype.ext (by simp [u]),
    ContinuousMap.const_apply] at h₁

/-- **A class in that of the upper cuts includes by weak equivalences** at a level when it is
decided at single parameters, has Kan levels, and every family in the larger class whose members
over the boundary are in it deforms into it, keeping them there. -/
theorem isWeakEquivalence_homOfLE_upperSub {A : Local.Sub (fieldBord D)} (hle : A ≤ upperSub D)
    {d : Local.Index 2}
    (hA : ∀ {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌), A.Mem x ↔ ∀ s : TopologicalSimplex l,
      A.Mem ((Stage.fieldPullbacks D).pull (ContinuousMap.const (TopologicalSimplex 0) s) x))
    (h : ∀ {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌), (upperSub D).Mem x →
      (∀ s : TopologicalSimplex l, (∃ i, s i = 0) → A.Mem
        ((Stage.fieldPullbacks D).pull (ContinuousMap.const (TopologicalSimplex 0) s) x)) →
      ∃ (y : ((fieldBord D).obj d) _⦋l⦌)
        (G : Tower.Deformation (b := ⦋l⦌) (x : StructuredFamily (fieldStructure D) _ _ _) y),
        (∀ s, (∃ i, s i = 0) → ∀ r, A.Mem (d := d) (l := op ⦋0⦌) (G.member s r)) ∧ A.Mem y) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE hle).app d) :=
  isWeakEquivalence_homOfLE_of_deformations (fun {_ _} x ↦ mem_upperSub_iff x) hle hA
    fun {_} x hx hbd ↦
      have ⟨y, G, hG, hy⟩ := h x hx hbd
      ⟨y, G, fun s r ↦ isUpper_member G hx s r, hG, hy⟩

end CobordismProgram.Noncompact
