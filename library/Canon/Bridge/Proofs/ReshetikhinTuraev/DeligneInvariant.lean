import Canon.Bridge.Proofs.ReshetikhinTuraev.TorusBundleInvariant
import Canon.Lemmas.ReshetikhinTuraev.DeligneInvariant

/-!
# The invariant of a Deligne product over the complex numbers

For the Deligne product of two modular categories over `ℂ` every closed oriented 3-manifold has
as invariant the product of its invariants for the factors, the square roots of the dimensions
being multiplied.

## Main results

* `ReshetikhinTuraev.exists_isInvariant_of_isModularDeligneProduct`: the three invariants.
-/

open CategoryTheory MonoidalCategory BordismB
open scoped Manifold ContDiff

universe v₁ u₁ u₂ u₃

noncomputable section

namespace ReshetikhinTuraev

/-- The invariant for a Deligne product of modular categories over `ℂ` is the product of the
invariants for the factors. -/
theorem exists_isInvariant_of_isModularDeligneProduct
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C]
    {D : Type u₂} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D]
    {E : Type u₃} [Category.{v₁} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
    [BraidedCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RightRigidCategory E]
    [Limits.HasFiniteBiproducts E]
    (T : C × D ⥤ E) [T.Monoidal] {θC : 𝟭 C ≅ 𝟭 C} {θD : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}
    (hE : TensorCat.IsModular ℂ θE) (h : TensorCat.IsModularDeligneProduct ℂ T θC θD θE)
    {DC DD : ℂ} (hDC : DC ^ 2 = TensorCat.premodularDim ℂ θC)
    (hDD : DD ^ 2 = TensorCat.premodularDim ℂ θD) (M : ClosedOrientedManifold 3) :
    ∃ zC zD : ℂ, IsInvariant ℂ θC DC M.carrier M.orientation zC ∧
      IsInvariant ℂ θD DD M.carrier M.orientation zD ∧
      IsInvariant ℂ θE (DC * DD) M.carrier M.orientation (zC * zD) := by
  obtain ⟨zC, hzC, -⟩ := existsUnique_isInvariant h.1 hDC M
  obtain ⟨zD, hzD, hzE⟩ := exists_isInvariant_mul_of_isModularDeligneProduct T hE h hDD hzC
  exact ⟨zC, zD, hzC, hzD, hzE⟩

end ReshetikhinTuraev

end
