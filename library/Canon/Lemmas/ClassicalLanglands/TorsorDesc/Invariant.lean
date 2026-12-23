import Canon.ClassicalLanglands.Torsor
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Invariant maps out of a torsor come from the base

The projection of a torsor is an effective epimorphism of schemes and its kernel pair is the
pair of the projection and the action, so a map out of the total space that the group leaves
invariant factors uniquely through the base. This is how functions, characters and maps between
torsors for products of groups descend.

* `AlgebraicGeometry.SchemeTorsor.existsUnique_desc`: the factorisation.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y : Over B} (P : SchemeTorsor G Y)

/-- A map out of a torsor that is invariant under the group factors uniquely through the base. -/
theorem existsUnique_desc {Z : Over B} (f : P.tot ⟶ Z) (hf : P.act ≫ f = fst P.tot G ≫ f) :
    ∃! g : Y ⟶ Z, P.proj ≫ g = f := by
  have := P.flat
  have := P.surjective
  have := P.locallyOfFinitePresentation
  have h : ∀ {T : Scheme.{u}} (g₁ g₂ : T ⟶ P.tot.left),
      g₁ ≫ P.proj.left = g₂ ≫ P.proj.left → g₁ ≫ f.left = g₂ ≫ f.left := by
    intro T g₁ g₂ hg
    have hB : g₂ ≫ P.tot.hom = g₁ ≫ P.tot.hom := by
      rw [← Over.w P.proj, ← Category.assoc, ← hg, Category.assoc]
    let a : Over.mk (g₁ ≫ P.tot.hom) ⟶ P.tot := Over.homMk g₁ rfl
    let b : Over.mk (g₁ ≫ P.tot.hom) ⟶ P.tot := Over.homMk g₂ hB
    have hab : a ≫ P.proj = b ≫ P.proj := Over.OverMorphism.ext hg
    have hm : a ≫ f = b ≫ f := by
      rw [← P.isPullback.lift_fst a b hab, Category.assoc, hf, P.isPullback.lift_snd_assoc]
    exact congrArg CommaMorphism.left hm
  refine ⟨Over.homMk (EffectiveEpi.desc P.proj.left f.left h) ?_, ?_, fun g hg => ?_⟩
  · rw [← cancel_epi P.proj.left, ← Category.assoc, EffectiveEpi.fac, Over.w, Over.w]
  · exact Over.OverMorphism.ext (EffectiveEpi.fac P.proj.left f.left h)
  · refine Over.OverMorphism.ext (EffectiveEpi.uniq P.proj.left f.left h g.left ?_)
    exact congrArg CommaMorphism.left hg

end AlgebraicGeometry.SchemeTorsor
