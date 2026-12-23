import Canon.Lemmas.ComplementaryLemmas.SynEtDifferentials.Presheaf
import Canon.Lemmas.ComplementaryLemmas.Syntomic.Sheafification
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.Ring.FilteredColimits

/-!
# The sheaf of relative differentials

The presheaf of relative differentials on the small syntomic-étale site generates a sheaf.
-/

noncomputable section

universe v₁ u₁ u

open CategoryTheory Opposite AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace ComplementaryLemmas.SynEtDifferentials

section

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C) {R : Cᵒᵖ ⥤ RingCat.{u}}
  [HasSheafify J RingCat.{u}] [J.WEqualsLocallyBijective RingCat.{u}]
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Each presheaf of modules over a presheaf of rings has a locally bijective map to a sheaf. -/
theorem exists_isSheaf (P : PresheafOfModules.{u} R) :
    ∃ (M : PresheafOfModules.{u} R) (φ : P ⟶ M), Presheaf.IsSheaf J M.presheaf ∧
      Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R).map φ) ∧
      Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R).map φ) := by
  let S : Sheaf J RingCat.{u} := (presheafToSheaf J RingCat.{u}).obj R
  let α : R ⟶ S.obj := toSheafify J R
  have : Presheaf.IsLocallyInjective J α :=
    inferInstanceAs (Presheaf.IsLocallyInjective J (toSheafify J R))
  have : Presheaf.IsLocallySurjective J α :=
    inferInstanceAs (Presheaf.IsLocallySurjective J (toSheafify J R))
  refine ⟨(PresheafOfModules.restrictScalars α).obj
    ((PresheafOfModules.sheafification α).obj P).val,
    (PresheafOfModules.sheafificationAdjunction α).unit.app P, ?_, ?_, ?_⟩
  · exact ((PresheafOfModules.sheafification α).obj P).isSheaf
  · exact inferInstanceAs (Presheaf.IsLocallyInjective J (toSheafify J P.presheaf))
  · exact inferInstanceAs (Presheaf.IsLocallySurjective J (toSheafify J P.presheaf))

end

variable (X : Scheme.{u}) (p : ℕ)

/-- **The sheaf of relative differentials** exists on the small syntomic-étale site of each scheme:
a sheaf of modules with linear maps from the `Γ(U, Ω_{U/X})`, natural in `U`, that are locally
injective and locally surjective. -/
theorem exists_sheaf :
    ∃ (M : PresheafOfModules.{u} (X.synEtStructurePresheaf p ⋙ forget₂ CommRingCat RingCat))
      (φ : ∀ U : X.SynEt p, U.hom.relativeDifferentials →ₗ[Γ(U.left, ⊤)] M.obj (op U)),
      Presheaf.IsSheaf (X.synEtTopology p) M.presheaf ∧
      (∀ (U V : X.SynEt p) (g : V ⟶ U) (ω : U.hom.relativeDifferentials),
        φ V (pullback g.left (MorphismProperty.Over.w g) ω) = (M.map g.op).hom (φ U ω)) ∧
      (∀ (U : X.SynEt p) (ω : U.hom.relativeDifferentials), φ U ω = 0 →
        ∃ S ∈ X.synEtTopology p U, ∀ (V : X.SynEt p) (g : V ⟶ U), S g →
          pullback g.left (MorphismProperty.Over.w g) ω = 0) ∧
      ∀ (U : X.SynEt p) (m : M.obj (op U)), ∃ S ∈ X.synEtTopology p U,
        ∀ (V : X.SynEt p) (g : V ⟶ U), S g → ∃ ω, φ V ω = (M.map g.op).hom m := by
  obtain ⟨M, φ, hM, h₁, h₂⟩ := exists_isSheaf (X.synEtTopology p) (presheaf X p)
  refine ⟨M, fun U ↦ (φ.app (op U)).hom, hM, fun U V g ω ↦ ?_, fun U ω hω ↦ ?_, fun U m ↦ ?_⟩
  · exact PresheafOfModules.naturality_apply φ g.op ω
  · refine ⟨_, Presheaf.equalizerSieve_mem _ ((PresheafOfModules.toPresheaf _).map φ)
      (show (presheaf X p).presheaf.obj (op U) from ω) 0 (hω.trans (map_zero _).symm),
      fun V g hg ↦ ?_⟩
    exact hg.trans (map_zero _)
  · refine ⟨_, Presheaf.imageSieve_mem _ ((PresheafOfModules.toPresheaf _).map φ)
      (show M.presheaf.obj (op U) from m), fun V g hg ↦ ?_⟩
    obtain ⟨ω, hω⟩ := hg
    exact ⟨ω, hω⟩

end ComplementaryLemmas.SynEtDifferentials
