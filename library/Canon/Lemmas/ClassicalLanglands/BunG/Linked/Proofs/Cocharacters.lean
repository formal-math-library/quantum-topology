/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Linked.ChartPoints
import Canon.Lemmas.ClassicalLanglands.BunG.Linked.ConstantTransition
import Canon.Lemmas.ClassicalLanglands.BunG.Linked.Proofs.InducedBundles
import Canon.Lemmas.ClassicalLanglands.BunG.Linked.RootTransition
import Canon.Lemmas.SatakeTheory.Tori.Modification.Proofs.LinkedBundles

/-!
# Every bundle is linked to one from a cocharacter

Every bundle of a split reductive group on a curve is linked to one from the maximal torus, and so
to one that is induced from a given line bundle of degree one along a cocharacter.

## Main definitions

* `ClassicalLanglands.cocharacterBundle`: the bundle induced from a line bundle along a cocharacter.

## Main results

* `ClassicalLanglands.exists_isLinked_torus`
* `ClassicalLanglands.exists_isLinked_cocharacter`
-/

noncomputable section

open TensorProduct CategoryTheory AlgebraicGeometry MonoidalCategory
open HopfAlgebra LanglandsTheory.BunPicard LanglandsStatement ClassicalLanglands.BunG SatakeTheory.Tori
open ClassicalLanglands.Picard (specOver)
open DerivedGeometry (pointsPrecomp)

universe u

namespace ClassicalLanglands

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- Bundles over the ground field with a map are linked. -/
theorem isLinked_of_hom {P Q : SchemeTorsor (hopfGroup k H) (X ⊗ specOver k k)}
    (m : (⟨specOver k k, P⟩ : Bun X (hopfGroup k H)) ⟶ ⟨specOver k k, Q⟩) :
    IsLinked Bun.toBase (⟨specOver k k, P⟩ : Bun X (hopfGroup k H)) ⟨specOver k k, Q⟩ ∧
      IsLinked Bun.toBase (⟨specOver k k, Q⟩ : Bun X (hopfGroup k H)) ⟨specOver k k, P⟩ := by
  have h₁ : Nonempty (specOver k k).left := inferInstanceAs (Nonempty (PrimeSpectrum k))
  have h₂ : PreirreducibleSpace (specOver k k).left :=
    inferInstanceAs (PreirreducibleSpace (PrimeSpectrum k))
  exact ⟨.single ⟨h₁, ⟨specOver k k, Q⟩, h₂, ⟨m⟩, ⟨𝟙 _⟩⟩,
    .single ⟨h₁, ⟨specOver k k, Q⟩, h₂, ⟨𝟙 _⟩, ⟨m⟩⟩⟩

variable {ι M : Type*} {Λ : Type u} [AddCommGroup Λ] [AddCommGroup M] (D : CellDatum k H ι Λ M)

/-- The bundle that is induced from a torsor of the multiplicative group along a cocharacter. -/
def cocharacterBundle [Algebra.FiniteType k H]
    (L : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k ℤ)) (X ⊗ specOver k k)) (y : Λ →+ ℤ) :
    Bun X (hopfGroup k H) :=
  ⟨specOver k k, hopfTorsor ((AddMonoidAlgebra.mapDomainBialgHom k y).comp D.torus) L⟩

variable [IsAlgClosed k] [CharZero k] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] [IsSmoothProjectiveCurve X.hom] [AddMonoid.FG Λ]

/-- **Every bundle on a curve is linked to one that comes from the maximal torus.** -/
theorem exists_isLinked_torus (hH : HopfAlgebra.IsReductive k H)
    (P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver k k)) :
    ∃ F : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k Λ)) (X ⊗ specOver k k),
      IsLinked Bun.toBase (⟨specOver k k, P⟩ : Bun X (hopfGroup k H))
        ⟨specOver k k, hopfTorsor D.torus F⟩ := by
  obtain ⟨C, σ₀, σ₁, h₀, h₁, γ, hγ, t, hg⟩ := exists_points_chart hH D P (toProdPoint X)
  obtain ⟨m⟩ := nonempty_gluedBundle_hom_of_points h₀ h₁ hg
  let z : Points k (AddMonoidAlgebra k Λ) C.toTwoChartCurve.A :=
    Points.ofAlgHom k _ (AddMonoidAlgebra.lift k _ Λ t)
  have : Algebra.FinitePresentation k (AddMonoidAlgebra k Λ) := .of_finiteType.1 inferInstance
  obtain ⟨n⟩ := nonempty_gluedBundle_iso_hopfTorsor D.torus (constantPoint _ C z)
  have hz : pointsPrecomp D.torus (.of k (k ⊗[k] C.toTwoChartCurve.A)) (constantPoint _ C z) =
      constantPoint H C (D.tor t) :=
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ ↦ rfl))
  refine ⟨(gluedModel C (constantPoint _ C z)).E, (isLinked_of_hom m).2.trans
    (Relation.ReflTransGen.trans ?_ (isLinked_of_hom n.hom).1)⟩
  rw [hz, map_mul]
  exact (isLinked_gluedBundle_mul D (D.pointsMap_mem_elementary _ hγ) _).1

/-- **Every bundle on a curve is linked to one that is induced from a given line bundle of degree
one** along a cocharacter. -/
theorem exists_isLinked_cocharacter [Module.Free ℤ Λ] (hH : HopfAlgebra.IsReductive k H)
    (P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver k k))
    {L : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k ℤ)) (X ⊗ specOver k k)}
    (hL : HasFibreDegree (SchemeTorsor.characterLine L) 1) :
    ∃ y : Λ →+ ℤ, IsLinked Bun.toBase (⟨specOver k k, P⟩ : Bun X (hopfGroup k H))
      (cocharacterBundle D L y) := by
  obtain ⟨F, hF⟩ := exists_isLinked_torus D hH P
  obtain ⟨y, hy⟩ := exists_isLinked_hopfTorsor F L hL
  obtain ⟨m⟩ := nonempty_hom_hopfTorsor_comp D.torus (AddMonoidAlgebra.mapDomainBialgHom k y) L
  exact ⟨y, (hF.trans (isLinked_hopfTorsor D.torus hy)).trans (isLinked_of_hom m).2⟩

end ClassicalLanglands
