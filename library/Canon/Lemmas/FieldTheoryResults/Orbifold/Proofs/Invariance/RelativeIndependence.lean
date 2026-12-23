/-
The value of a glued system rel triangulated ends is that of the triangulated bordism.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Independence
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.Uniqueness
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.RelativeValue

/-!
# Independence rel triangulated ends

A glued system whose free faces are ordered triangulations of the ends has the value of every
triangulated bordism with these ends: the moves give its value to a topological triangulation
with these ends full, and all of those have one value.

## Main results

* `FieldTheoryResults.Orbifold.mem_stateSet_reversed_of_glued`: the value of the triangulations.
-/

open Set Function Manifold
open CategoryTheory MonoidalCategory DefectTQFT TensorCat DGGPR
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r} {hθ : TensorCat.IsModular k θ}

/-- **A glued system rel triangulated ends has the value of every triangulation of the
bordism.** -/
theorem mem_stateSet_reversed_of_glued (hr : r ^ 2 = TensorCat.premodularDim k θ)
    (hfree : IsWeightFree D Z)
    (hpillow : ∀ σ, HasWeightedPillow D hθ.1.2 σ)
    (hball₀₁ : ∀ σ, HasWeightedBall D hθ.1.2 σ {0, 1})
    (hball₁₄ : ∀ σ, HasWeightedBall D hθ.1.2 σ {1, 4})
    (hball₃₄ : ∀ σ, HasWeightedBall D hθ.1.2 σ {3, 4})
    {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
    (t : BordismTriangulation W.toBordismB τ τ')
    {T : TetraSystem W.toBordismB.carrier ((𝓡∂ (2 + 1)).boundary W.toBordismB.carrier)}
    {g : Z.obj (halfDualSurface D S τ) ⟶ Z.obj (halfDualSurface D S' τ')}
    (h : IsGluedValue (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ')
      (V := W.toBordismB) D Z W.weight T g)
    (hends : freeFaces T = endFaces W.toBordismB (reversedEnd τ) (reversedEnd τ')) :
    g ∈ stateSet D Z (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ') W.toBordismB
      W.weight (reversed t.toTriangulation) (reversedSign t.sign) (fun _ _ => PUnit.unit) := by
  obtain ⟨T', ε, ι₀, ι₁, hg, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
    exists_mem_stateSet_rel hθ hr hpillow hball₀₁ hball₁₄ hball₃₄ (reversedEnd τ)
      (reversedEnd τ') h hends
  refine (eq_of_isChangeInvariant_topological
    (isChangeInvariant_stateSet (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ')
      (V := W.toBordismB) (n := W.weight) (hθ := hθ) hr hfree hpillow hball₀₁ hball₁₄ hball₃₄)
    (reversedBordism t) (fun _ _ => PUnit.unit) hg.1 h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    (fun _ _ => PUnit.unit)).subset hg

end FieldTheoryResults.Orbifold

end
