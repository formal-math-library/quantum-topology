/-
Isotopies as continuous families of homeomorphisms.
-/
import Canon.Bridge.Proofs.Manifold.Isotopy

/-!
# Isotopies as families

A level-preserving homeomorphism of cylinders is a continuous family of homeomorphisms.

## Main results

* `BordismPresentation.exists_family_of_areIsotopic`: the family.
-/

open scoped unitInterval

namespace BordismPresentation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An isotopy of homeomorphisms is a continuous family of homeomorphisms. -/
theorem exists_family_of_areIsotopic {f g : X ≃ₜ Y} (h : Canon.AreIsotopic f g) :
    ∃ P : I → X ≃ₜ Y, Continuous (fun p : I × X => P p.1 p.2) ∧ P 0 = f ∧ P 1 = g := by
  obtain ⟨F, hF, hF0, hF1⟩ := h
  have hFs : ∀ p, (F.symm p).1 = p.1 := fun p => by
    have := hF (F.symm p)
    rw [F.apply_symm_apply] at this
    exact this.symm
  refine ⟨fun t =>
    { toFun := fun x => (F (t, x)).2
      invFun := fun y => (F.symm (t, y)).2
      left_inv := fun x => by
        show (F.symm (t, (F (t, x)).2)).2 = x
        rw [show (t, (F (t, x)).2) = F (t, x) from Prod.ext (hF (t, x)).symm rfl,
          F.symm_apply_apply]
      right_inv := fun y => by
        show (F (t, (F.symm (t, y)).2)).2 = y
        rw [show (t, (F.symm (t, y)).2) = F.symm (t, y) from Prod.ext (hFs (t, y)).symm rfl,
          F.apply_symm_apply]
      continuous_toFun := continuous_snd.comp (F.continuous.comp
        (continuous_const.prodMk continuous_id))
      continuous_invFun := continuous_snd.comp (F.symm.continuous.comp
        (continuous_const.prodMk continuous_id)) }, continuous_snd.comp F.continuous, ?_, ?_⟩
  · ext x
    exact congrArg Prod.snd (hF0 x)
  · ext x
    exact congrArg Prod.snd (hF1 x)

end BordismPresentation
