/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.RefinedTests
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Nondegenerate

/-!
# Refinements keep vectors

When the vectors of fillings over the point span the space of the reversed surface, a refinement
has the vector of the refined filling, since the elbows do not tell them apart.

## Main results

* `ShortProofs.SurgeryHQFT.act_bridgedVector_refinement_eq`: the vectors.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT DGGPR
open FieldTheoryResults.HQFTUnique
open scoped TensorProduct

universe v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type v} [Field k] {A : Type u}
  [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
  [BraidedCategory A] [RightRigidCategory A]
  {obj : DecoratedSurface A → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface A}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface A, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)
  (hfin : ∀ S : DecoratedSurface A, S.marks = ∅ → Module.Finite k (obj S))

/-- **A refinement has the carried vector of the filling**, when closed connected ones have equal
numbers and the span at the reversed surface is everything. -/
theorem act_bridgedVector_refinement_eq
    (hconn : ∀ (Z : ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat)
      (h : IsEmpty Z.surface.toXManifold.M), ConnectedSpace Z.toFilling.bare.W →
      ∀ ρ : Refinement Z.toFilling,
        (rtExtended PUnit.{1} PUnit.unit hZ hfin).unitIso Z.surface h
          ((rtExtended PUnit.{1} PUnit.unit hZ hfin).act ρ.surfaceIso
            (bridgedVector hZ hfin ρ.toExtended)) =
          (rtExtended PUnit.{1} PUnit.unit hZ hfin).unitIso Z.surface h (bridgedVector hZ hfin Z))
    (M : ExtendedXSurface X x) (htop : bridgedSpan hZ hfin (revSurface M) = ⊤)
    (P : ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat)
    (ρ : Refinement P.toFilling) (a : P.surface.Iso (forgetSurface M)) :
    let V := rtExtended PUnit.{1} PUnit.unit hZ hfin
    V.act (isoTrans ρ.surfaceIso a) (bridgedVector hZ hfin ρ.toExtended) =
      V.act a (bridgedVector hZ hfin P) := by
  intro V
  rw [act_isoTrans, LinearEquiv.trans_apply]
  refine sub_eq_zero.1 ?_
  refine eq_zero_of_capPair (E := rtExtended X x hZ hfin) (N := M) (n := 0) fun z => ?_
  have hz : z ∈ bridgedSpan hZ hfin (revSurface M) := htop ▸ Submodule.mem_top
  exact (LinearMap.map_sub (capPair (rtExtended X x hZ hfin) M 0 z) _ _).trans (sub_eq_zero.2
    (test_bridgedVector_refinement hZ hfin hconn P ρ a (capW M 0) (isEmpty_capW₁ M 0)
      (unionData M (revSurface M) (capUnion M.toXManifold)) hz))

end ShortProofs.SurgeryHQFT

end
