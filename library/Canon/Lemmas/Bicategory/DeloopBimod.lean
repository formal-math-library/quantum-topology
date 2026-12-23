/-
The idempotent completion of a delooping in terms of algebras and bimodules.
-/
import Canon.CategoryTheory.Bicategory.IdempotentCompletion.Deloop

/-!
# Separable monads in a delooping are separable algebras

An object of the idempotent completion of `MonoidalDelooping A` is a separable algebra of `A`
and a 1-morphism a bimodule; the 2-morphisms are the bimodule maps and the composite of two
1-morphisms is a split quotient of the tensor product of the bimodules, identifying the two
middle actions.

* `CategoryTheory.Bicategory.SeparableMonad.bimodFunctor P Q`: 1-morphisms as bimodules, an
  equivalence of categories.
* `CategoryTheory.Bicategory.SeparableMonad.exists_algebra_eq`: every separable algebra is the
  algebra of an object (the converse is `isSeparableAlgebra_algebra`).
* `CategoryTheory.Bicategory.SeparableMonad.bimodCompπ`: the projection onto a composite, a
  coequalizer (`bimodCompIsColimit`).
-/

universe v u

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped MonObj

namespace CategoryTheory.Bicategory.SeparableMonad

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- The monad in the delooping of a separable algebra. -/
theorem exists_algebra_eq (R : Mon A) (hR : TensorCat.IsSeparableAlgebra R.X) :
    ∃ P : SeparableMonad (MonoidalDelooping A), P.algebra = R := by
  obtain ⟨s, hs, hl, hr⟩ := hR
  let o : MonoidalDelooping A := MonoidalDelooping.star A
  let p : o ⟶ o := (MonoidalOpposite.mop R.X : Aᴹᵒᵖ)
  let _ : MonObj p :=
    { one := (η[R.X]).mop
      mul := (μ[R.X]).mop
      one_mul := by
        apply Quiver.Hom.unmop_inj
        exact MonObj.mul_one R.X
      mul_one := by
        apply Quiver.Hom.unmop_inj
        exact MonObj.one_mul R.X
      mul_assoc := by
        apply Quiver.Hom.unmop_inj
        exact ((Iso.inv_comp_eq _).2 (MonObj.mul_assoc R.X)).symm }
  refine ⟨{ obj := o, p := p, separable := ⟨{
    sec := s.mop
    sec_mul := by
      apply Quiver.Hom.unmop_inj
      exact hs
    mul_sec_dom := by
      apply Quiver.Hom.unmop_inj
      exact hr.symm
    mul_sec_cod := by
      apply Quiver.Hom.unmop_inj
      exact hl.symm }⟩ }, rfl⟩

variable {P Q : SeparableMonad (MonoidalDelooping A)}

/-- A map of 1-morphisms as a map of bimodules. -/
def bimodHom {M N : MonadBimod P.p Q.p} (φ : M ⟶ N) : bimod M ⟶ bimod N where
  hom := Quiver.Hom.unmop (C := A) φ.hom
  left_act_hom := congrArg Quiver.Hom.unmop φ.commCod
  right_act_hom := congrArg Quiver.Hom.unmop φ.commDom

@[simp]
theorem bimodHom_hom {M N : MonadBimod P.p Q.p} (φ : M ⟶ N) :
    (bimodHom φ).hom = Quiver.Hom.unmop (C := A) φ.hom :=
  rfl

variable (P Q) in
/-- The 1-morphisms `P ⟶ Q` as `Q`-`P`-bimodules. -/
def bimodFunctor : MonadBimod P.p Q.p ⥤ Bimod Q.algebra P.algebra where
  obj M := bimod M
  map φ := bimodHom φ
  map_id _ := Bimod.hom_ext _ _ rfl
  map_comp _ _ := Bimod.hom_ext _ _ rfl

/-- The 1-morphisms are all the bimodules, with all their maps. -/
theorem bimodFunctor_isEquivalence : (bimodFunctor P Q).IsEquivalence where
  faithful := ⟨fun {M N a b} h => MonadBimod.hom_ext
    (Quiver.Hom.unmop_inj (congrArg Bimod.Hom.hom h))⟩
  full := ⟨fun {M N} f =>
    ⟨{ hom := Quiver.Hom.mop (C := A) f.hom
       commDom := by
        apply Quiver.Hom.unmop_inj
        exact f.right_act_hom
       commCod := by
        apply Quiver.Hom.unmop_inj
        exact f.left_act_hom }, Bimod.hom_ext _ _ rfl⟩⟩
  essSurj := ⟨fun Z =>
    ⟨{ X := (MonoidalOpposite.mop Z.X : Aᴹᵒᵖ)
       actDom := Quiver.Hom.mop (C := A) Z.actRight
       one_actDom := by
        apply Quiver.Hom.unmop_inj
        exact (Iso.inv_comp_eq (ρ_ Z.X)).2 (Z.actRight_one.trans (Category.comp_id _).symm)
       mul_actDom := by
        apply Quiver.Hom.unmop_inj
        exact Z.right_assoc
       actCod := Quiver.Hom.mop (C := A) Z.actLeft
       actCod_one := by
        apply Quiver.Hom.unmop_inj
        exact (Iso.inv_comp_eq (λ_ Z.X)).2 (Z.one_actLeft.trans (Category.comp_id _).symm)
       actCod_assoc := by
        apply Quiver.Hom.unmop_inj
        exact Z.left_assoc
       middle_assoc := by
        apply Quiver.Hom.unmop_inj
        exact ((Iso.inv_comp_eq _).2 Z.middle_assoc).symm }, ⟨Iso.refl _⟩⟩⟩

variable [IsIdempotentComplete A] {R : SeparableMonad (MonoidalDelooping A)}

/-- The projection of a tensor product of bimodules onto a composite of 1-morphisms. -/
noncomputable def bimodCompπ (M : P ⟶ Q) (N : Q ⟶ R) :
    (bimod N).X ⊗ (bimod M).X ⟶ (bimod (M ≫ N)).X :=
  Quiver.Hom.unmop (C := A) (IdempotentCompletion.rel M N).π

/-- The section of the projection onto a composite. -/
noncomputable def bimodCompι (M : P ⟶ Q) (N : Q ⟶ R) :
    (bimod (M ≫ N)).X ⟶ (bimod N).X ⊗ (bimod M).X :=
  Quiver.Hom.unmop (C := A) (IdempotentCompletion.rel M N).ι

@[reassoc]
theorem bimodCompι_π (M : P ⟶ Q) (N : Q ⟶ R) :
    bimodCompι M N ≫ bimodCompπ M N = 𝟙 _ :=
  congrArg Quiver.Hom.unmop (IdempotentCompletion.rel M N).ι_π

/-- The projection identifies the middle actions. -/
@[reassoc]
theorem bimodCompπ_balanced (M : P ⟶ Q) (N : Q ⟶ R) :
    (bimod N).actRight ▷ (bimod M).X ≫ bimodCompπ M N =
      (α_ (bimod N).X Q.algebra.X (bimod M).X).hom ≫ (bimod N).X ◁ (bimod M).actLeft ≫
        bimodCompπ M N :=
  (congrArg Quiver.Hom.unmop (IdempotentCompletion.rel M N).balanced).symm

/-- The algebra on the left acts on a composite through the left factor. -/
@[reassoc]
theorem whiskerLeft_bimodCompπ_actLeft (M : P ⟶ Q) (N : Q ⟶ R) :
    R.algebra.X ◁ bimodCompπ M N ≫ (bimod (M ≫ N)).actLeft =
      (α_ R.algebra.X (bimod N).X (bimod M).X).inv ≫ (bimod N).actLeft ▷ (bimod M).X ≫
        bimodCompπ M N :=
  (congrArg Quiver.Hom.unmop (IdempotentCompletion.rel M N).πHom.commCod).symm.trans
    (Category.assoc _ _ _)

/-- The algebra on the right acts on a composite through the right factor. -/
@[reassoc]
theorem bimodCompπ_whiskerRight_actRight (M : P ⟶ Q) (N : Q ⟶ R) :
    bimodCompπ M N ▷ P.algebra.X ≫ (bimod (M ≫ N)).actRight =
      (α_ (bimod N).X (bimod M).X P.algebra.X).hom ≫ (bimod N).X ◁ (bimod M).actRight ≫
        bimodCompπ M N :=
  (congrArg Quiver.Hom.unmop (IdempotentCompletion.rel M N).πHom.commDom).symm.trans
    (Category.assoc _ _ _)

/-- The projection onto a composite is a coequalizer of the middle actions. -/
noncomputable def bimodCompIsColimit (M : P ⟶ Q) (N : Q ⟶ R) :
    IsColimit (Cofork.ofπ (bimodCompπ M N)
      ((bimodCompπ_balanced M N).trans (Category.assoc _ _ _).symm)) :=
  Cofork.IsColimit.mk _ (fun c => bimodCompι M N ≫ c.π)
    (fun c => by
      have hc : (bimod N).actRight ▷ (bimod M).X ≫ c.π =
          (α_ (bimod N).X Q.algebra.X (bimod M).X).hom ≫ (bimod N).X ◁ (bimod M).actLeft ≫ c.π :=
        c.condition.trans (Category.assoc _ _ _)
      have h := relIdem_comp_eq_self Q.sep M.toMonadLMod N.toMonadRMod
        (Z := (MonoidalOpposite.mop c.pt : Aᴹᵒᵖ)) (Quiver.Hom.mop (C := A) c.π) (by
          apply Quiver.Hom.unmop_inj
          exact hc.symm)
      rw [← (IdempotentCompletion.rel M N).π_ι, Category.assoc] at h
      exact congrArg Quiver.Hom.unmop h)
    (fun c m hm => by
      change bimodCompπ M N ≫ m = c.π at hm
      rw [← hm, bimodCompι_π_assoc])

end CategoryTheory.Bicategory.SeparableMonad
