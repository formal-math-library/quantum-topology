/-
The quantum representation of a Reshetikhin–Turaev theory exists and is unique.
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Projective
import Canon.DefectTQFT.RT.Theory

/-!
# Quantum representations

In a symmetric monoidal functor on decorated cobordisms, in particular in every Reshetikhin–Turaev
theory, a surface without marked points has exactly one quantum representation.

## Main results

* `DefectTQFT.MappingCylinder.exists_isCylinderOperator`: operators exist.
* `DefectTQFT.MappingCylinder.existsUnique_isQuantumRepresentation`: the representation.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe v u

namespace DefectTQFT.MappingCylinder

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ u)

include hZ

/-- A diffeomorphism carrying orientation and marked points has an operator, which is invertible
and the only one. -/
theorem exists_isCylinderOperator {S T : DecoratedSurface C}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) :
    ∃ φ : obj S ≅ obj T, IsCylinderOperator map f φ.hom ∧
      ∀ ψ, IsCylinderOperator map f ψ → ψ = φ.hom := by
  obtain ⟨A, hA⟩ := exists_cylinder f hf hm
  have := isIso_map hZ hf hm hA
  refine ⟨asIso (map A), ⟨A, hA, rfl⟩, ?_⟩
  rintro ψ ⟨B, hB, rfl⟩
  exact map_eq_of_isMappingCylinder hZ hB hA

/-- **The quantum representation exists and is unique.** -/
theorem existsUnique_isQuantumRepresentation (S : DecoratedSurface C) (hS : S.marks = ∅) :
    ∃! ρ, IsQuantumRepresentation map S hS ρ := by
  obtain ⟨ρ, hρ⟩ := exists_projectiveHom hZ hS
  refine ⟨ρ, hρ, fun σ hσ => MonoidHom.ext fun c => ?_⟩
  induction c using QuotientGroup.induction_on with
  | H g =>
    let f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier :=
      { toEquiv := g.1.toEquiv, contMDiff_toFun := g.2.1.1.1, contMDiff_invFun := g.2.1.1.2.1 }
    have hfg : f.toHomeomorph = g.1 := Homeomorph.ext fun x => rfl
    obtain ⟨e, ⟨M, hM, he⟩, hρe⟩ := hρ f (hfg ▸ g.2)
    obtain ⟨e', ⟨M', hM', he'⟩, hσe⟩ := hσ f (hfg ▸ g.2)
    have hee : e' = e := LinearEquiv.toLinearMap_injective (congrArg ModuleCat.Hom.hom
      (he'.symm.trans ((map_eq_of_isMappingCylinder hZ hM' hM).trans he)))
    have hg : (⟨f.toHomeomorph, hfg ▸ g.2⟩ : Surface.diffeoGroup S.surface.orientation
        (∅ : Set S.surface.carrier)) = g := Subtype.ext hfg
    rw [hg] at hρe hσe
    rw [hρe, hσe, hee]

end DefectTQFT.MappingCylinder

end
