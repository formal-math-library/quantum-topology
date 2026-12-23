/-
The value of a glued system with triangulated ends is that of a triangulation with full ends.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedValue
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.RelativeEnds

/-!
# Values of glued systems rel triangulated ends

When the free faces of a glued system are the triangles of ordered triangulations of the two
ends, the moves give its value to a topological triangulation of the bordism that has these
triangulations as full ends.

## Main results

* `FieldTheoryResults.Orbifold.exists_mem_stateSet_rel`: the triangulation with the value.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D₀ : k}
  {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ D₀} {S₀ S₁ : DecoratedSurface C}
  {V : BordismB S₀.surface S₁.surface} {n : ℤ}

/-- **The value of a glued system rel triangulated ends is that of a triangulation with these
ends full.** -/
theorem exists_mem_stateSet_rel (hθ : TensorCat.IsModular k θ)
    (hD : D₀ ^ 2 = TensorCat.premodularDim k θ)
    (hpillow : ∀ σ, HasWeightedPillow D hθ.1.2 σ)
    (hball₀₁ : ∀ σ, HasWeightedBall D hθ.1.2 σ {0, 1})
    (hball₁₄ : ∀ σ, HasWeightedBall D hθ.1.2 σ {1, 4})
    (hball₃₄ : ∀ σ, HasWeightedBall D hθ.1.2 σ {3, 4})
    (τ : OrderedTriangulation S₀.surface) (τ' : OrderedTriangulation S₁.surface)
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {g : Z.obj S₀ ⟶ Z.obj S₁}
    (h : IsGluedValue D Z n T g) (hends : freeFaces T = endFaces V τ τ') :
    ∃ (S : TriangulationB V.carrier) (ε : S.Simplex 3 → ℤˣ)
      (ι₀ : Fin τ.toTriangulation.numVertices → Fin S.numVertices)
      (ι₁ : Fin τ'.toTriangulation.numVertices → Fin S.numVertices),
      g ∈ stateSet D Z V n S ε (fun _ _ => PUnit.unit) ∧
      StrictMono ι₀ ∧ StrictMono ι₁ ∧
      (∀ s, s.image ι₀ ∈ S.faces ↔ s ∈ τ.toTriangulation.faces) ∧
      (∀ s, s.image ι₁ ∈ S.faces ↔ s ∈ τ'.toTriangulation.faces) ∧
      (∀ a b, ι₀ a ≠ ι₁ b) ∧ (∀ a b, {ι₀ a, ι₁ b} ∉ S.faces) ∧
      (∀ (y : τ.toTriangulation.complex.stdRealization) (y' : S.complex.stdRealization),
        (∀ v, (y' : Fin S.numVertices → ℝ) (ι₀ v) =
          (y : Fin τ.toTriangulation.numVertices → ℝ) v) →
          S.toHomeomorph y' = V.inEnd (τ.toTriangulation.toHomeomorph y)) ∧
      ∀ (y : τ'.toTriangulation.complex.stdRealization) (y' : S.complex.stdRealization),
        (∀ v, (y' : Fin S.numVertices → ℝ) (ι₁ v) =
          (y : Fin τ'.toTriangulation.numVertices → ℝ) v) →
          S.toHomeomorph y' = V.outEnd (τ'.toTriangulation.toHomeomorph y) := by
  obtain ⟨T', S, σ, ⟨hg, hF⟩, hσ, hcover, hfull, hord⟩ := exists_triangulation_rel
    (Φ := fun T₁ => IsGluedValue (V := V) D Z n T₁ g ∧ freeFaces T₁ = freeFaces T)
    (T := T) (o := endOrder V τ τ') (hends ▸ isSimplicialRim_endFaces V τ τ')
    (fun _ h => h.2) (fun _ h => h.1.2.1)
    (fun _ h₁ h₂ => hasMove_glued hθ hD hpillow hball₀₁ hball₁₄ hball₃₄ g _ h₁ h₂) ⟨h, rfl⟩
  obtain ⟨ι₀, ι₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hbd⟩ :=
    exists_fullEnds hσ hcover (hF.trans hends) hfull hord
  exact ⟨S, _, ι₀, ι₁, mem_stateSet_of_simplices hg hbd hσ hcover,
    h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

end FieldTheoryResults.Orbifold

end
