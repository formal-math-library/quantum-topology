/-
A homomorphism of bicategories with an inverse up to pseudonatural equivalence is a biequivalence.
-/
import Canon.CategoryTheory.Bicategory.Biequivalence

/-!
# Homomorphisms with an inverse up to pseudonatural equivalence

* `Bicategory.Equivalence.precompEquivalence`, `Bicategory.Equivalence.postcompEquivalence`:
  composing with an equivalence 1-cell is an equivalence of hom-categories.
* `Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence.isEquivalence_mapFunctor`: a
  homomorphism that is pseudonaturally equivalent to the identity is an equivalence on every
  hom-category.
* `Pseudofunctor.isBiequivalence_of_quasiInverse`: if `H ⋙ F` and `F ⋙ H` are pseudonaturally
  equivalent to the identities, then `H` is a biequivalence.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

namespace CategoryTheory

/-- A functor with a left and a right inverse up to natural isomorphism is an equivalence. -/
theorem Functor.isEquivalence_of_left_right_inverse {C : Type*} [Category C] {D : Type*}
    [Category D] (v : C ⥤ D) (L R : D ⥤ C) (hL : v ⋙ L ≅ 𝟭 C) (hR : R ⋙ v ≅ 𝟭 D) :
    v.IsEquivalence :=
  (CategoryTheory.Equivalence.mk v R
    (hL.symm ≪≫ Functor.isoWhiskerLeft v ((Functor.leftUnitor L).symm ≪≫
      Functor.isoWhiskerRight hR.symm L ≪≫ Functor.associator R v L ≪≫
      Functor.isoWhiskerLeft R hL ≪≫ Functor.rightUnitor R)) hR).isEquivalence_functor

/-- If `u ⋙ v` and `v ⋙ w` are equivalences of categories, then so is `u`. -/
theorem Functor.isEquivalence_of_comp_comp {C₁ C₂ C₃ C₄ : Type*} [Category C₁] [Category C₂]
    [Category C₃] [Category C₄] (u : C₁ ⥤ C₂) (v : C₂ ⥤ C₃) (w : C₃ ⥤ C₄)
    [h₁ : (u ⋙ v).IsEquivalence] [h₂ : (v ⋙ w).IsEquivalence] : u.IsEquivalence := by
  have hv : v.IsEquivalence :=
    v.isEquivalence_of_left_right_inverse (w ⋙ (v ⋙ w).inv) ((u ⋙ v).inv ⋙ u)
      ((Functor.associator v w _).symm ≪≫ (v ⋙ w).asEquivalence.unitIso.symm)
      (Functor.associator _ u v ≪≫ (u ⋙ v).asEquivalence.counitIso)
  exact Functor.isEquivalence_of_comp_right u v

namespace Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- Precomposition with an equivalence 1-cell `e : a ≌ b` is an equivalence of categories
`(b ⟶ c) ≌ (a ⟶ c)`. -/
def Equivalence.precompEquivalence {a b : B} (e : a ≌ b) (c : B) : (b ⟶ c) ≌ (a ⟶ c) :=
  CategoryTheory.Equivalence.mk (precomp c e.hom) (precomp c e.inv)
    ((leftUnitorNatIso b c).symm ≪≫ (precomposing b b c).mapIso e.counit.symm ≪≫
      associatorNatIsoRight e.inv e.hom c)
    ((associatorNatIsoRight e.hom e.inv c).symm ≪≫ (precomposing a a c).mapIso e.unit.symm ≪≫
      leftUnitorNatIso a c)

/-- Postcomposition with an equivalence 1-cell `e : b ≌ c` is an equivalence of categories
`(a ⟶ b) ≌ (a ⟶ c)`. -/
def Equivalence.postcompEquivalence {b c : B} (e : b ≌ c) (a : B) : (a ⟶ b) ≌ (a ⟶ c) :=
  CategoryTheory.Equivalence.mk (postcomp a e.hom) (postcomp a e.inv)
    ((rightUnitorNatIso a b).symm ≪≫ (postcomposing a b b).mapIso e.unit ≪≫
      (associatorNatIsoLeft a e.hom e.inv).symm)
    (associatorNatIsoLeft a e.inv e.hom ≪≫ (postcomposing a c c).mapIso e.counit ≪≫
      rightUnitorNatIso a c)

end Bicategory

namespace Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The naturality cells of a strong transformation `θ : P ⟶ Q`, as a natural isomorphism
between `f ↦ P f ≫ θ_b` and `f ↦ θ_a ≫ Q f`. -/
def StrongTrans.naturalityNatIso {P Q : B ⥤ᵖ C} (θ : StrongTrans P Q) (a b : B) :
    P.mapFunctor a b ⋙ postcomp (P.obj a) (θ.app b) ≅
      Q.mapFunctor a b ⋙ precomp (Q.obj b) (θ.app a) :=
  NatIso.ofComponents (fun f => θ.naturality f) fun η => θ.naturality_naturality η

/-- A homomorphism `P` of a bicategory into itself that is pseudonaturally equivalent to the
identity is an equivalence on every hom-category. -/
theorem StrongTrans.IsPseudonaturalEquivalence.isEquivalence_mapFunctor {P : B ⥤ᵖ B}
    {θ : StrongTrans P (Pseudofunctor.id B)} (hθ : θ.IsPseudonaturalEquivalence) (a b : B) :
    (P.mapFunctor a b).IsEquivalence := by
  obtain ⟨ea, hea⟩ := hθ a
  obtain ⟨eb, heb⟩ := hθ b
  have h₁ : (postcomp (P.obj a) (θ.app b)).IsEquivalence := by
    rw [← heb]
    exact (eb.postcompEquivalence (P.obj a)).isEquivalence_functor
  have h₂ : (precomp b (θ.app a)).IsEquivalence := by
    rw [← hea]
    exact (ea.precompEquivalence b).isEquivalence_functor
  have i : precomp b (θ.app a) ≅ P.mapFunctor a b ⋙ postcomp (P.obj a) (θ.app b) :=
    (θ.naturalityNatIso a b).symm
  have h₃ : (P.mapFunctor a b ⋙ postcomp (P.obj a) (θ.app b)).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ i h₂
  exact Functor.isEquivalence_of_comp_right _ (postcomp (P.obj a) (θ.app b))

/-- A homomorphism `H : B → C` of bicategories with an inverse up to pseudonatural equivalence
(a homomorphism `F : C → B` with `F ∘ H` and `H ∘ F` pseudonaturally equivalent to the
identities) is a biequivalence. -/
theorem isBiequivalence_of_quasiInverse (H : B ⥤ᵖ C) (F : C ⥤ᵖ B)
    (θ : StrongTrans (H.comp F) (Pseudofunctor.id B)) (hθ : θ.IsPseudonaturalEquivalence)
    (θ' : StrongTrans (F.comp H) (Pseudofunctor.id C)) (hθ' : θ'.IsPseudonaturalEquivalence) :
    H.IsBiequivalence := by
  refine ⟨fun c => ?_, fun a b => ?_⟩
  · obtain ⟨e, -⟩ := hθ' c
    exact ⟨F.obj c, ⟨e⟩⟩
  · have h₁ : (H.mapFunctor a b ⋙ F.mapFunctor (H.obj a) (H.obj b)).IsEquivalence :=
      hθ.isEquivalence_mapFunctor a b
    have h₂ : (F.mapFunctor (H.obj a) (H.obj b) ⋙
        H.mapFunctor (F.obj (H.obj a)) (F.obj (H.obj b))).IsEquivalence :=
      hθ'.isEquivalence_mapFunctor (H.obj a) (H.obj b)
    exact Functor.isEquivalence_of_comp_comp _ (F.mapFunctor (H.obj a) (H.obj b))
      (H.mapFunctor (F.obj (H.obj a)) (F.obj (H.obj b)))

end Pseudofunctor

end CategoryTheory
