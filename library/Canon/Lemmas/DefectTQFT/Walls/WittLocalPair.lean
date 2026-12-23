/-
Witt equivalence gives a pair of categories of local modules.
-/
import Canon.DefectTQFT.Walls.WittEquivalence
import Canon.Lemmas.DefectTQFT.Walls.WittPair

/-!
# Witt equivalent categories as local modules

* `TensorCat.areLocalModulePair_of_isRibbonWittEquivalent`: Witt equivalent modular categories
  are the local modules of two phase algebras of one modular category.
-/

universe u

open CategoryTheory MonoidalCategory Limits
open DefectTQFT DefectTQFT.Walls

namespace TensorCat

/-- Witt equivalent modular categories are the local modules of two algebras in one. -/
theorem areLocalModulePair_of_isRibbonWittEquivalent
    {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θC : 𝟭 C ≅ 𝟭 C}
    {D : Type u} [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] {θD : 𝟭 D ≅ 𝟭 D}
    (h : IsRibbonWittEquivalent ℂ θC θD) : AreLocalModulePair ℂ θC θD := by
  obtain ⟨hC, hD, S, iC, iP, iL, iM, iR, iV, hS, pZ, lZ, G, hG, hI, hDP, hB, hT⟩ := h
  have := hS.toIsFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := S)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := S)
  obtain rfl := DrinfeldCenter.IsInherited.preadditive_eq hI
  obtain rfl := DrinfeldCenter.IsInherited.linear_eq hI
  let G' : C × RevBraided D ⥤ DrinfeldCenter S := G
  let : G'.Monoidal := hG
  obtain ⟨E, _, _, _, _, _, _, _, _, _, _, _, θ, hE, A, B, _, _, _, _, _, _, hA, hB', ⟨fA, sA, fB,
    sB⟩, eA, eB⟩ := exists_localModulePair_of_center hC hD G' hDP hB hT
  exact ⟨E, _, _, _, _, _, _, _, _, _, _, _, θ, hE, A, B, _, _, _, _, _, _,
    LocalMod.twistIso hE.1.2.1 hA, LocalMod.twistIso hE.1.2.1 hB', ⟨fA, sA⟩, ⟨fB, sB⟩,
    fun _ => rfl, fun _ => rfl, eA, eB⟩

end TensorCat
