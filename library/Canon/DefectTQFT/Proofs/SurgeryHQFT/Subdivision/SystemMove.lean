/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Exchange
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.TriangulationValue

/-!
# Exchanges that keep the value of a system

A glued oriented system labelled by a degree of paths has a value: its map divided by the product
over the classes of edges.  A pattern moves systems when the exchange keeps the value.

## Main definitions

* `DefectTQFT.SurgeryHQFT.IsSystemValue`: the value of a system.
* `DefectTQFT.SurgeryHQFT.HasSystemMove`: exchanges that keep the value exist.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR
open scoped Manifold ContDiff

universe w w' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

open TetraSystem

variable {G : Type w'} [Group G] {A : Type u} [Category.{v} A] [Preadditive A]
  [MonoidalCategory A] [MonoidalPreadditive A] [RightRigidCategory A] [PivotalCategoryB A]
  {γ : Grading G A} [RightRigidCategory (γ.component 1).FullSubcategory]
  (c : ∀ g, (γ.component g).FullSubcategory) (N : NeutralBraiding A)
  (hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y)
  {S S' : DecoratedSurface (γ.component 1).FullSubcategory}
  {V : BordismB S.surface S'.surface} {k : Type w} [Field k] [Linear k A]
  {obj : DecoratedSurface (γ.component 1).FullSubcategory → ModuleCat.{w} k}
  (map : ∀ {S T : DecoratedSurface (γ.component 1).FullSubcategory},
    DecoratedCobordism S T → (obj S ⟶ obj T))

/-- `g` is the value of the glued oriented system labelled by a degree of paths: its map divided
by the product over the classes of edges. -/
def IsSystemValue (n : ℤ) (ρ : PathDegree V.carrier G)
    (T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)) (g : obj S ⟶ obj S') : Prop :=
  T.IsOriented V.orientation ∧ T.IsGlued ∧ IsValueData V ((ρ.labelling T).data c N hN) ∧
    ∃ f, ((ρ.labelling T).data c N hN).IsGraphMap map n f ∧
      g = (ρ.classProduct T (colourDim (k := k) c))⁻¹ • f

/-- **A pattern moves systems**: an exchange with the same value exists wherever the pattern
occurs. -/
def HasSystemMove (n : ℤ) (ρ : PathDegree V.carrier G) (P : Finset (Fin 5)) : Prop :=
  ∀ (T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)) (old : Fin 5 → Fin T.card)
    (g : obj S ⟶ obj S'), T.IsPattern P old → IsSystemValue c N hN map n ρ T g →
      ∃ T' new outside, T.Exchange T' P old new outside ∧ IsSystemValue c N hN map n ρ T' g

end DefectTQFT.SurgeryHQFT

end
