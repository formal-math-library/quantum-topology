import Canon.DefectTQFT.AGS.MappingClassAction.LoopAction

/-!
# Induced endomorphisms, one loop class at a time

An element of the free group has at most one monodromy, so the assignment in the definition of an
induced endomorphism can be chosen element by element.

## Main results

* `DefectTQFT.isInducedEndomorphism_iff`: `φ` is induced by `ρ` when it carries a monodromy of
  every element to a monodromy of its image.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] {n : ℕ} {θ : 𝟭 C ≅ 𝟭 C}
  {P : GluingPattern n} {F : BraidedCategory.CoendAlgebra C}
  {ρ : FreeGroup (Fin n) →* FreeGroup (Fin n)}
  {φ : GluingPattern.algebra P F ⟶ GluingPattern.algebra P F}

/-- An endomorphism is induced exactly when it carries a monodromy of every element to a
monodromy of its image. -/
theorem isInducedEndomorphism_iff :
    AGS.IsInducedEndomorphism θ P F ρ φ ↔ ∀ w, ∃ M, AGS.IsCurveMonodromy θ P F w M ∧
      AGS.IsCurveMonodromy θ P F (ρ w) (fun V => M V ≫ φ.hom) := by
  constructor
  · rintro ⟨M, hM, hρ⟩ w
    refine ⟨M w, hM w, ?_⟩
    rw [show (fun V => M w V ≫ φ.hom) = M (ρ w) from funext (hρ w)]
    exact hM (ρ w)
  · intro h
    choose M hM hM' using h
    refine ⟨M, hM, fun w V => ?_⟩
    obtain ⟨u, hu, he⟩ := hM' w
    obtain ⟨u', hu', he'⟩ := hM (ρ w)
    obtain rfl : u = u' := funext fun i => Units.ext ((hu i).trans (hu' i).symm)
    exact (he V).trans (he' V).symm

end DefectTQFT
