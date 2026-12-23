import Canon.ClassicalLanglands.Picard.Maps
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Descent of points along faithfully flat maps of algebras

The spectrum of a faithfully flat map of algebras is an effective epimorphism of schemes, so
morphisms from it to a scheme over `k` descend.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace ClassicalLanglands.PicardMapsTests

variable {k : CommRingCat.{u}} {X : Over (Spec k)}

/-- Morphisms to a scheme over `k` descend along the spectrum of a faithfully flat map of
algebras. -/
theorem existsUnique_algSpec_map_comp {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (hf : f.hom.toRingHom.FaithfullyFlat) (y : (algSpec k).obj (op S) ⟶ X)
    (h : ∀ {T : CommAlgCat.{u} k} (a b : S ⟶ T), f ≫ a = f ≫ b →
      (algSpec k).map a.op ≫ y = (algSpec k).map b.op ≫ y) :
    ∃! x : (algSpec k).obj (op R) ⟶ X, (algSpec k).map f.op ≫ x = y := by
  obtain ⟨_, _⟩ : Flat ((algSpec k).map f.op).left ∧ Surjective ((algSpec k).map f.op).left :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom f.hom.toRingHom)).2 hf
  have : QuasiCompact ((algSpec k).map f.op).left := inferInstanceAs (QuasiCompact (Spec.map _))
  have key {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ ((algSpec k).obj (op S)).left)
      (hg : g₁ ≫ ((algSpec k).map f.op).left = g₂ ≫ ((algSpec k).map f.op).left) :
      g₁ ≫ y.left = g₂ ≫ y.left := by
    have h₁ : g₂ ≫ ((algSpec k).obj (op S)).hom = g₁ ≫ ((algSpec k).obj (op S)).hom := by
      rw [← Over.w ((algSpec k).map f.op), ← Category.assoc, ← hg, Category.assoc]
    obtain ⟨l, h₂, h₃⟩ := ((IsPushout.of_hasPushout f f).op.map (algSpec k)).exists_lift
      (Over.homMk g₁ : Over.mk (g₁ ≫ _) ⟶ _) (Over.homMk g₂ h₁) (Over.OverMorphism.ext hg)
    have hy : (l ≫ (algSpec k).map (pushout.inr f f).op) ≫ y =
        (l ≫ (algSpec k).map (pushout.inl f f).op) ≫ y := by
      rw [Category.assoc, Category.assoc, h _ _ pushout.condition]
    rw [h₂, h₃] at hy
    exact congrArg CommaMorphism.left hy
  refine ⟨Over.homMk (EffectiveEpi.desc ((algSpec k).map f.op).left y.left key) ?_,
    Over.OverMorphism.ext (EffectiveEpi.fac _ _ key), ?_⟩
  · rw [← cancel_epi ((algSpec k).map f.op).left, ← Category.assoc, EffectiveEpi.fac, Over.w,
      Over.w]
  · rintro x rfl
    exact Over.OverMorphism.ext (EffectiveEpi.uniq _ _ key _ rfl)

end ClassicalLanglands.PicardMapsTests

end
