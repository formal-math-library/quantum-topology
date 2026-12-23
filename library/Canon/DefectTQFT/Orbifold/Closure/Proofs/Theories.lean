/-
The two Reshetikhin–Turaev theories of an orbifold datum and the finiteness of its orbifold.
-/
import Canon.DefectTQFT.Orbifold.CrossingCategory
import Canon.DefectTQFT.Orbifold.ReshetikhinTuraev.Proofs.Existence
import Canon.DefectTQFT.Proofs.RT.AnyUniverse.Theory
import Canon.Lemmas.DefectTQFT.Orbifold.Trace.Nonzero
import Canon.Lemmas.DefectTQFT.RT.IsModular
import Canon.Lemmas.FrobeniusSchur.Bantay

/-!
# The theories on the two sides of a generalised orbifold

For a modular category with a square root of its dimension and a simple special orbifold datum
the square root of the dimension of the category of bimodules with crossings is not zero.  Once
that category is modular with this dimension, both categories have theories, and every orbifold
of a theory has finite-dimensional spaces.

## Main results

* `FieldTheoryResults.Orbifold.sqrtDim_ne_zero`: the square root is not zero.
* `FieldTheoryResults.Orbifold.finite_obj_orbifold`: orbifolds have finite-dimensional spaces.
* `FieldTheoryResults.Orbifold.exists_theories`: both theories exist.
-/

open CategoryTheory MonoidalCategory DefectTQFT

noncomputable section

universe v u u'

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- The square root of the dimension of `C_A` is not zero for a simple datum. -/
theorem sqrtDim_ne_zero (hC : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (D : SpecialOrbifoldDatum k θ) (hD : D.IsSimple) :
    D.sqrtDim r ≠ 0 :=
  have := hC.1.1
  hD.sqrtDim_ne_zero fun h => hC.premodularDim_ne_zero (k := k) (by rw [← hr, h]; simp)

/-- Every orbifold of a theory has finite-dimensional spaces, as they lie inside spaces of the
theory. -/
theorem finite_obj_orbifold (hr : r ^ 2 = TensorCat.premodularDim k θ)
    {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r} (O : OrbifoldRTTheory D Z)
    (S : BordismB.ExtendedSurface) : Module.Finite k (O.obj S) := by
  obtain ⟨τ⟩ := (OrbifoldRTTheory.exists_triangulation_and_dualGraph D).1 S
  have := RT.finite_obj_of_isModular O.isModular hr Z (surfaceWithDualPoints D S τ)
  exact Module.Finite.of_injective (O.incl S τ).hom
    ((ModuleCat.mono_iff_injective _).1 (O.mono_incl S τ))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The categories on both sides have theories once `C_A` is modular with a square root of its
dimension. -/
theorem exists_theories (hC : TensorCat.IsModular k θ) (hr : r ^ 2 = TensorCat.premodularDim k θ)
    {C' : Type u'} [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
    [BraidedCategory C'] [RightRigidCategory C'] {θ' : 𝟭 C' ≅ 𝟭 C'} {r' : k}
    (hC' : TensorCat.IsModular k θ') (hr' : r' ^ 2 = TensorCat.premodularDim k θ') :
    Nonempty (RTTheory k θ r) ∧ Nonempty (RTTheory k θ' r') :=
  ⟨let ⟨Z, _⟩ := RT.exists_rtTheory_of_isModular hC hr; ⟨Z⟩,
    let ⟨Z, _⟩ := RT.exists_rtTheory_of_isModular hC' hr'; ⟨Z⟩⟩

end FieldTheoryResults.Orbifold

end
