/-
Maps of hat homology over the integers reduce when their coefficients do.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.LiftedMap

/-!
# Reduction modulo two of maps of hat homology

## Main result

* `FloerAnalysis.isModTwoReduction_of_inducesOnHomology`: when the coefficients of one map reduce
  to those of another, the maps of hat homology that they induce carry reductions to reductions.
-/

open HeegaardFloer
open scoped Polynomial

namespace FloerAnalysis

variable {G G' : Type*} [Finite G'] {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ}
  {c₂ : G → G → ℤ → ZMod 2} {c₂' : G' → G' → ℤ → ZMod 2} {f : G → G' → ℤ → ℤ}
  {f₂ : G → G' → ℤ → ZMod 2}

/-- **Maps of hat homology whose coefficients reduce** carry reductions to reductions. -/
theorem isModTwoReduction_of_inducesOnHomology (hf : ∀ x y, (f x y 0 : ZMod 2) = f₂ x y 0)
    {m : levelHomology c Flavour.hat.levels →ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels}
    (hm : InducesOnHomology (levelMap f Flavour.hat.levels) m)
    {m₂ : levelHomology c₂ Flavour.hat.levels →ₗ[(ZMod 2)[X]] levelHomology c₂' Flavour.hat.levels}
    (hm₂ : InducesOnHomology (levelMap f₂ Flavour.hat.levels) m₂)
    {a : levelHomology c Flavour.hat.levels} {g : levelHomology c₂ Flavour.hat.levels}
    (h : IsModTwoReduction a g) : IsModTwoReduction (m a) (m₂ g) := by
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩, rfl, hvw, rfl⟩ := h
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
  obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective w
  simp only [LinearEquiv.symm_apply_apply] at hvw
  obtain rfl : w = ContactCurves.CobordismReduction.mapTwo _ v := hvw
  obtain ⟨hfv, e⟩ := hm.2.2 v hv
  obtain ⟨hfw, e₂⟩ := hm₂.2.2 _ hw
  refine ⟨⟨_, hfv⟩, ⟨_, hfw⟩, e.symm, ?_, e₂.symm⟩
  simp only [LinearEquiv.symm_apply_apply]
  exact (FurtherProofs.ContactClass.mapTwo_levelMap_hat hf v).symm

end FloerAnalysis
