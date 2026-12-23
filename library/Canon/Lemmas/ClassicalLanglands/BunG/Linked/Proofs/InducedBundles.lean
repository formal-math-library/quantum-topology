/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.CommonMember
import Canon.Lemmas.ClassicalLanglands.BunG.Linked.PointTransition
import Canon.Lemmas.SatakeTheory.Tori.Modification.Proofs.CoordinateClasses

/-!
# Bundles induced along a homomorphism of affine groups

The bundle that is induced from a glued bundle is glued by the image of the transition, and bundles
induced from linked bundles are linked.

## Main definitions

* `SatakeTheory.Tori.toHopfTorsor`: the map to the induced torsor.

## Main results

* `ClassicalLanglands.nonempty_gluedBundle_iso_hopfTorsor`
* `ClassicalLanglands.isLinked_hopfTorsor`
-/

noncomputable section

open TensorProduct CategoryTheory AlgebraicGeometry MonoidalCategory
open ClassicalLanglands HopfAlgebra LanglandsTheory.BunPicard LanglandsStatement
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (groupPoint trivialSection)
open DerivedGeometry (pointsPrecomp)

universe u

attribute [local instance] SatakeTheory.Tori.flat_hopfGroup
  SatakeTheory.Tori.locallyOfFinitePresentation_hopfGroup BorelTorus.isMonHom_algHomEquivSpec

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']

namespace SatakeTheory.Tori

variable [Algebra.FiniteType k H] {Y : Over (Spec (CommRingCat.of k))}

/-- The map to the torsor induced along a homomorphism of affine groups. -/
def toHopfTorsor (π : H →ₐc[k] H') (P : SchemeTorsor (hopfGroup k H') Y) :
    P.tot ⟶ (hopfTorsor π P).tot :=
  haveI : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  toInducedAlong (algHomEquivSpec (π : H →ₐ[k] H')) P

variable (π : H →ₐc[k] H') (P : SchemeTorsor (hopfGroup k H') Y)

@[reassoc]
theorem toHopfTorsor_proj : toHopfTorsor π P ≫ (hopfTorsor π P).proj = P.proj :=
  have : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  toInducedAlong_proj _ _

/-- Points that differ by `g` have images that differ by the image of `g`. -/
theorem lift_toHopfTorsor {A : Type u} [CommRing A] [Algebra k A]
    {p q : (Spec (.of A)).asOver (Spec (.of k)) ⟶ P.tot} {g : Points k H' A}
    (h : CartesianMonoidalCategory.lift p (groupPoint g) ≫ P.act = q) :
    CartesianMonoidalCategory.lift (p ≫ toHopfTorsor π P)
      (groupPoint (pointsPrecomp π (.of k A) g)) ≫ (hopfTorsor π P).act =
        q ≫ toHopfTorsor π P := by
  have : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have e : groupPoint (pointsPrecomp π (.of k A) g) =
      groupPoint g ≫ algHomEquivSpec (π : H →ₐ[k] H') := algHomEquivSpec_comp _ _
  rw [← h, Category.assoc, toHopfTorsor, act_toInducedAlong,
    CartesianMonoidalCategory.comp_lift_assoc, e]
  simp

end SatakeTheory.Tori

namespace ClassicalLanglands

open SatakeTheory.Tori

/-- The bundle induced along a composite is induced in two steps. -/
theorem nonempty_hom_inducedAlong_comp {B : Scheme.{u}} {C S G G₁ G₂ : Over B} [GrpObj G]
    [GrpObj G₁] [GrpObj G₂] {π₁ : G ⟶ G₁} {π₂ : G₁ ⟶ G₂} {ρ : G ⟶ G₂} [IsMonHom π₁] [IsMonHom π₂]
    [IsMonHom ρ] [IsAffineHom G₁.hom] [Flat G₁.hom] [LocallyOfFinitePresentation G₁.hom]
    [IsAffineHom G₂.hom] [Flat G₂.hom] [LocallyOfFinitePresentation G₂.hom] (h : ρ = π₁ ≫ π₂)
    (E : SchemeTorsor G (C ⊗ S)) :
    Nonempty ((⟨S, inducedAlong ρ E⟩ : Bun C G₂) ⟶ ⟨S, inducedAlong π₂ (inducedAlong π₁ E)⟩) := by
  subst h
  obtain ⟨θ, -⟩ := exists_inducedComposite π₁ π₂ E (f := C ◁ 𝟙 S) (whiskerLeft_id _ _)
  exact ⟨⟨𝟙 S, θ⟩⟩

variable {X : Over (Spec (CommRingCat.of k))}

/-- Bundles induced from linked bundles are linked. -/
theorem isLinked_hopfTorsor [Algebra.FiniteType k H] (π : H →ₐc[k] H')
    {a b : Bun X (hopfGroup k H')} (h : IsLinked Bun.toBase a b) :
    IsLinked Bun.toBase (⟨a.base, hopfTorsor π a.torsor⟩ : Bun X (hopfGroup k H))
      ⟨b.base, hopfTorsor π b.torsor⟩ := by
  have : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  refine Relation.ReflTransGen.lift
    (fun a : Bun X (hopfGroup k H') ↦ (⟨a.base, hopfTorsor π a.torsor⟩ : Bun X (hopfGroup k H)))
    ?_ _ _ h
  rintro a b ⟨hb, t, ht, ⟨m⟩, ⟨n⟩⟩
  exact ⟨hb, ⟨t.base, hopfTorsor π t.torsor⟩, ht, ⟨⟨m.base, inducedMapOver _ m.map⟩⟩,
    ⟨⟨n.base, inducedMapOver _ n.map⟩⟩⟩

/-- The bundle induced along a composite is induced in two steps. -/
theorem nonempty_hom_hopfTorsor_comp {H₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
    [Algebra.FiniteType k H] [Algebra.FiniteType k H'] (π : H →ₐc[k] H') (π' : H' →ₐc[k] H₁)
    {S : Over (Spec (CommRingCat.of k))} (L : SchemeTorsor (hopfGroup k H₁) (X ⊗ S)) :
    Nonempty ((⟨S, hopfTorsor (π'.comp π) L⟩ : Bun X (hopfGroup k H)) ⟶
      ⟨S, hopfTorsor π (hopfTorsor π' L)⟩) := by
  have : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have : IsAffineHom (hopfGroup k H').hom := inferInstanceAs (IsAffineHom (Spec.map _))
  refine nonempty_hom_inducedAlong_comp (π₁ := algHomEquivSpec (π' : H' →ₐ[k] H₁))
    (π₂ := algHomEquivSpec (π : H →ₐ[k] H')) ?_ L
  rw [← algHomEquivSpec_comp]
  rfl

variable [IsAlgClosed k] [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k H']
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {R : Type u} [CommRing R] [Algebra k R]

/-- **The bundle induced from a glued bundle is glued** by the image of the transition. -/
theorem nonempty_gluedBundle_iso_hopfTorsor (π : H →ₐc[k] H')
    (g : Points k H' (R ⊗[k] C.toTwoChartCurve.A)) :
    Nonempty (gluedBundle C (pointsPrecomp π (.of k (R ⊗[k] C.toTwoChartCurve.A)) g) ≅
      (⟨_, hopfTorsor π (gluedModel C g).E⟩ : Bun X (hopfGroup k H))) := by
  let M := gluedModel C g
  refine BunG.nonempty_gluedBundle_iso (P := (hopfTorsor π M.E : SchemeTorsor (hopfGroup k H) _))
    (σ₀ := AffineTorsor.point _ (trivialSection (TwoChartTorsor.trivialisation₀ g)) ≫ M.q₀ ≫
      toHopfTorsor π M.E)
    (σ₁ := AffineTorsor.point _ (trivialSection (TwoChartTorsor.trivialisation₁ g)) ≫ M.q₁ ≫
      toHopfTorsor π M.E) ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, toHopfTorsor_proj,
      M.isRealisation.isBaseChange₀.isPullback.w, AffineTorsor.point_trivialSection_proj_assoc]
  · rw [Category.assoc, Category.assoc, toHopfTorsor_proj,
      M.isRealisation.isBaseChange₁.isPullback.w, AffineTorsor.point_trivialSection_proj_assoc]
  · have := lift_toHopfTorsor π M.E
      (M.isRealisation.lift_point_trivialSection (TwoChartTorsor.isTransition_glue g))
    simpa only [Category.assoc] using this

end ClassicalLanglands
