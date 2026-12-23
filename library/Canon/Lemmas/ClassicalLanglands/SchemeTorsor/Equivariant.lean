/-
Equivariant maps of torsors.
-/
import Canon.ClassicalLanglands.Torsor
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-!
# Equivariant maps of torsors are cartesian

A map of torsors on one base becomes the identity after base change along an fppf cover, so it is
an isomorphism; hence an equivariant map of torsors over a map of their bases is cartesian.

## Main results

* `AlgebraicGeometry.SchemeTorsor.isIso_hom`: a map of torsors on `Y` is an isomorphism.
* `AlgebraicGeometry.SchemeTorsor.isPullback_of_equivariant`: an equivariant square of torsors is
  cartesian.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' : Over B}

/-- A map of torsors on one base is an isomorphism of total spaces. -/
theorem isIso_hom {P Q : SchemeTorsor G Y} (φ : P ⟶ Q) : IsIso φ.hom := by
  have hbot : IsPullback (P.act ≫ φ.hom) (fst P.tot G) Q.proj P.proj := by
    rw [φ.act_hom, ← φ.hom_proj]
    exact (isPullback_map_fst φ.hom G).paste_horiz Q.isPullback
  have htop : IsPullback P.act (𝟙 (P.tot ⊗ G)) φ.hom (P.act ≫ φ.hom) :=
    IsPullback.of_bot (by rw [Category.id_comp, φ.hom_proj]; exact P.isPullback)
      (Category.id_comp _).symm hbot
  have hcover : (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation :
      MorphismProperty Scheme) (P.act ≫ φ.hom).left :=
    ⟨⟨MorphismProperty.of_isPullback (hbot.map (Over.forget B)).flip P.surjective,
      MorphismProperty.of_isPullback (hbot.map (Over.forget B)).flip P.flat⟩,
      MorphismProperty.of_isPullback (hbot.map (Over.forget B)).flip
        P.locallyOfFinitePresentation⟩
  have : IsIso ((Over.forget B).map φ.hom) :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := MorphismProperty.isomorphisms Scheme)
      (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
      (htop.map (Over.forget B)).flip hcover
      (inferInstanceAs (IsIso ((Over.forget B).map (𝟙 (P.tot ⊗ G)))))
  exact isIso_of_reflects_iso φ.hom (Over.forget B)

/-- Every map of torsors on one base is invertible. -/
instance {P Q : SchemeTorsor G Y} (φ : P ⟶ Q) : IsIso φ :=
  let e : P.tot ≅ Q.tot := @asIso _ _ _ _ φ.hom (isIso_hom φ)
  (isoMk e φ.hom_proj φ.act_hom).isIso_hom

/-- An equivariant map of torsors over a map of their bases makes a cartesian square. -/
theorem isPullback_of_equivariant {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {f : Y' ⟶ Y}
    (q : Q.tot ⟶ P.tot) (hq : q ≫ P.proj = Q.proj ≫ f)
    (ha : Q.act ≫ q = lift (fst _ _ ≫ q) (snd _ _) ≫ P.act) :
    IsPullback q Q.proj P.proj f := by
  let φ : Q ⟶ P.pullback f :=
    { hom := (P.isPullback_pullbackFst f).lift q Q.proj hq
      hom_proj := IsPullback.lift_snd _ _ _ _
      act_hom := by
        apply (P.isPullback_pullbackFst f).hom_ext
        · rw [Category.assoc, IsPullback.lift_fst, ha, Category.assoc, act_pullbackFst,
            comp_lift_assoc]
          simp
        · rw [Category.assoc, IsPullback.lift_snd, Category.assoc, (P.pullback f).act_proj]
          simp [Q.act_proj] }
  exact IsPullback.of_iso_pullback ⟨hq⟩ (@asIso _ _ _ _ φ.hom (isIso_hom φ))
    (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_snd _ _ _ _)

end AlgebraicGeometry.SchemeTorsor
