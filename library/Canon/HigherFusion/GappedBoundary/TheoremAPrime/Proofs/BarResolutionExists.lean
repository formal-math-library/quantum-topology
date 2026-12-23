/-
Every left and right module over a fusion category have a bar resolution.
-/
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete.Witnesses.ModulePairs
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.TwoModules

/-!
# Bar resolutions exist

A left module in the arrows from `x` to `y` and a right module at the unit over one algebra have a
bar resolution: the left module and the tensor product of the right one with the identity of `y`
lie over one monad, so they glue to a map out of the walking monad with two modules.

* `HigherFusion.FusEmbedding.exists_isBarResolution`
-/

open CategoryTheory Simplicial Opposite HigherCat TensorCat

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C}

/-- **Bar resolutions exist.** Every triple of a fusion category, viewed as an algebra `α` at the
unit, a left module and a right module over `α` has a bar resolution. -/
theorem exists_isBarResolution {Φ : FinTensorCat.{0, 0, 1} ℂ}
    {α : CoherentMap monadShape (C.obj (1 : ℕ))} {x y : (C.obj (1 : ℕ)).Obj}
    {M : CoherentMap leftModuleShape (C.obj (1 : ℕ))}
    {N : CoherentMap rightModuleShape (C.obj (1 : ℕ))}
    (hα : E.IsFusionAlgebra Φ α) (hp : IsModulePair C α x y M N) :
    ∃ B, E.IsBarResolution Φ x y M N B := by
  have hC := E.isPart.1
  obtain ⟨R, h₀, h₁⟩ := FurtherTheory.GappedBoundary.exists_segalPair hC.1
    (ModulePairs.kanComplex_obj hC) N (constDiagram rightModuleShape (C.obj (1 : ℕ)) y)
  obtain ⟨G, hM, hR⟩ := BarResolution.exists_coherent_modules (hC.2 (1 : ℕ)).1.1
    (ModulePairs.kanComplex_obj hC _) M _ (ModulePairs.π₀_monad_eq_of_isModulePair hC hp h₀ h₁).symm
  obtain ⟨B, hB⟩ := ModulePairs.exists_isBarDiagram_of_extension hC hα hp h₀ h₁ hM hR.symm
  exact ⟨B, hα.1, hB⟩

end HigherFusion.FusEmbedding
