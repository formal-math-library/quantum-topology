/-
The twist and the ribbon structure of the Karoubi envelope of a ribbon category.
-/
import Canon.Lemmas.CategoryTheory.KaroubiBraided
import Canon.Lemmas.CategoryTheory.KaroubiRigid
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.TensorCat.Ribbon

/-!
# The Karoubi envelope of a ribbon category

An automorphism `θ` of the identity functor of a category `C` gives one of the Karoubi envelope:
its component at `(X, p)` is `θ_X` composed with `p`. When `C` is a braided monoidal category
with right duals and `θ` is a twist, or a ribbon structure, so is this automorphism, for the
monoidal structure, the braiding and the duals of `Karoubi.monoidalCategory`,
`Karoubi.braidedCategory` and `Karoubi.rightRigidCategory`.

* `CategoryTheory.Idempotents.Karoubi.natIsoId`: the automorphism of the identity functor.
* `CategoryTheory.Idempotents.Karoubi.rightAdjointMate_f`: the mate of a morphism of the
  envelope is the mate of the underlying morphism.
* `CategoryTheory.Idempotents.Karoubi.isTwist_natIsoId`,
  `CategoryTheory.Idempotents.Karoubi.isRibbon_natIsoId`: twists give twists and ribbon
  structures give ribbon structures.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.Idempotents.Karoubi

variable {C : Type u} [Category.{v} C]

/-- The automorphism of the identity functor of the Karoubi envelope given by one of the
category: its component at `(X, p)` is `p` followed by the component at `X`. -/
@[simps!]
def natIsoId (θ : 𝟭 C ≅ 𝟭 C) : 𝟭 (Karoubi C) ≅ 𝟭 (Karoubi C) :=
  NatIso.ofComponents
    (fun P =>
      { hom :=
          { f := P.p ≫ θ.hom.app P.X
            comm := by
              have h : P.p ≫ θ.hom.app P.X = θ.hom.app P.X ≫ P.p := θ.hom.naturality P.p
              change P.p ≫ (P.p ≫ θ.hom.app P.X) ≫ P.p = P.p ≫ θ.hom.app P.X
              rw [Category.assoc, ← h, P.idem_assoc, P.idem_assoc] }
        inv :=
          { f := P.p ≫ θ.inv.app P.X
            comm := by
              have h : P.p ≫ θ.inv.app P.X = θ.inv.app P.X ≫ P.p := θ.inv.naturality P.p
              change P.p ≫ (P.p ≫ θ.inv.app P.X) ≫ P.p = P.p ≫ θ.inv.app P.X
              rw [Category.assoc, ← h, P.idem_assoc, P.idem_assoc] }
        hom_inv_id := by
          apply Hom.ext
          have h : P.p ≫ θ.inv.app P.X = θ.inv.app P.X ≫ P.p := θ.inv.naturality P.p
          change (P.p ≫ θ.hom.app P.X) ≫ P.p ≫ θ.inv.app P.X = P.p
          rw [Category.assoc, h, Iso.hom_inv_id_app_assoc]
          exact P.idem
        inv_hom_id := by
          apply Hom.ext
          have h : P.p ≫ θ.hom.app P.X = θ.hom.app P.X ≫ P.p := θ.hom.naturality P.p
          change (P.p ≫ θ.inv.app P.X) ≫ P.p ≫ θ.hom.app P.X = P.p
          rw [Category.assoc, h, Iso.inv_hom_id_app_assoc]
          exact P.idem })
    (fun {P Q} f => by
      apply Hom.ext
      have h : f.f ≫ θ.hom.app Q.X = θ.hom.app P.X ≫ f.f := θ.hom.naturality f.f
      change f.f ≫ Q.p ≫ θ.hom.app Q.X = (P.p ≫ θ.hom.app P.X) ≫ f.f
      rw [comp_p_assoc, Category.assoc, ← h, p_comp_assoc])

variable [MonoidalCategory C]

attribute [local instance] monoidalCategoryStruct monoidalCategory braidedCategory

/-- A twist of a braided category gives a twist of its Karoubi envelope. -/
theorem isTwist_natIsoId [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : TensorCat.IsTwist θ) :
    TensorCat.IsTwist (natIsoId θ) := by
  intro P Q
  apply Hom.ext
  change (P.p ⊗ₘ Q.p) ≫ θ.hom.app (P.X ⊗ Q.X) =
    ((P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom) ≫ ((Q.p ⊗ₘ P.p) ≫ (β_ Q.X P.X).hom) ≫
      ((P.p ≫ θ.hom.app P.X) ⊗ₘ (Q.p ≫ θ.hom.app Q.X))
  rw [h P.X Q.X]
  simp only [Category.assoc, ← BraidedCategory.braiding_naturality_assoc,
    tensorHom_comp_tensorHom_assoc, P.idem, Q.idem]
  rw [← tensorHom_comp_tensorHom P.p Q.p, ← BraidedCategory.braiding_naturality_assoc,
    ← BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom_assoc, P.idem, Q.idem]

variable [RightRigidCategory C]

attribute [local instance] rightRigidCategory

/-- The mate of a morphism of the Karoubi envelope is the mate of its underlying morphism. -/
theorem rightAdjointMate_f {P Q : Karoubi C} (F : P ⟶ Q) :
    (rightAdjointMate F).f = rightAdjointMate F.f := by
  have hp : P.pᘁ ≫ P.pᘁ = P.pᘁ := rightAdjointMate_idem P.idem
  have hF : Q.pᘁ ≫ F.fᘁ ≫ P.pᘁ = F.fᘁ := by
    rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, Category.assoc, comp_p, p_comp]
  let G : (Qᘁ : Karoubi C) ⟶ Pᘁ := ⟨F.fᘁ, hF⟩
  suffices h : rightAdjointMate F = G from congrArg Hom.f h
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := P)
  rw [rightAdjointMate_comp_evaluation]
  apply Hom.ext
  change (Q.pᘁ ⊗ₘ F.f) ≫ (Q.pᘁ ⊗ₘ Q.p) ≫ ε_ Q.X Q.Xᘁ =
    (F.fᘁ ⊗ₘ P.p) ≫ (P.pᘁ ⊗ₘ P.p) ≫ ε_ P.X P.Xᘁ
  rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, comp_p, P.idem,
    rightAdjointMate_idem Q.idem]
  have hl : F.fᘁ ≫ P.pᘁ = F.fᘁ := by rw [← comp_rightAdjointMate, p_comp]
  have hr : Q.pᘁ ≫ F.fᘁ = F.fᘁ := by rw [← comp_rightAdjointMate, comp_p]
  rw [hl, tensorHom_def, tensorHom_def, Category.assoc, Category.assoc,
    ← rightAdjointMate_comp_evaluation, ← rightAdjointMate_comp_evaluation,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hr, hl]

/-- A ribbon structure of a braided category with duals gives a ribbon structure of its Karoubi
envelope. -/
theorem isRibbon_natIsoId [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : TensorCat.IsRibbon θ) :
    TensorCat.IsRibbon (natIsoId θ) := by
  refine ⟨isTwist_natIsoId h.1, fun P => ?_⟩
  apply Hom.ext
  rw [rightAdjointMate_f]
  change rightAdjointMate (P.p ≫ θ.hom.app P.X) = rightAdjointMate P.p ≫ θ.hom.app (P.Xᘁ)
  rw [comp_rightAdjointMate, h.2 P.X]
  exact (θ.hom.naturality (rightAdjointMate P.p)).symm

end CategoryTheory.Idempotents.Karoubi
