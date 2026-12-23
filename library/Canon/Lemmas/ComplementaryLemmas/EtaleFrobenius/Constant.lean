import Canon.Lemmas.ComplementaryLemmas.EtaleFrobenius.Square
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The constant formalism

## Main definitions

* `ComplementaryLemmas.ConstantFormalism.formalism`: the same monoidal category for every space, with
  identity functors as inverse images.
-/

universe v₁ u₁ v u

open CategoryTheory

noncomputable section

namespace ComplementaryLemmas.ConstantFormalism

variable (S : Type u) [Category.{v} S] (C : Type u₁) [Category.{v₁} C]

/-- The constant pseudofunctor. -/
def sheaves : Pseudofunctor (LocallyDiscrete Sᵒᵖ) Cat.{v₁, u₁} :=
  LocallyDiscrete.mkPseudofunctor (fun _ => Cat.of C) (fun _ => (𝟭 C).toCatHom)
    (fun _ => Iso.refl _) (fun _ _ => Iso.refl _)
    (by
      intros
      ext K
      change 𝟙 K ≫ 𝟙 K ≫ 𝟙 K ≫ 𝟙 K ≫ 𝟙 K = 𝟙 K
      simp only [Category.id_comp])
    (by
      intros
      ext K
      change 𝟙 K ≫ 𝟙 K ≫ 𝟙 K = 𝟙 K
      simp only [Category.id_comp])
    (by
      intros
      ext K
      change 𝟙 K ≫ 𝟙 K ≫ 𝟙 K = 𝟙 K
      simp only [Category.id_comp])

/-- The constant formalism: the same monoidal category for every space, with identity functors as
inverse images. -/
def formalism [MonoidalCategory C] : PullbackTensorFormalism.{v₁, u₁} S where
  sheaves := sheaves S C
  monoidal _ := inferInstanceAs (MonoidalCategory C)
  inverseImageMonoidal _ := inferInstanceAs (𝟭 C).Monoidal

variable {S C}

theorem mapComp'_app {a b c : LocallyDiscrete Sᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c)
    (h : f ≫ g = k) (K : (sheaves S C).obj a) :
    ((sheaves S C).mapComp' f g k h).hom.toNatTrans.app K = 𝟙 K ∧
      ((sheaves S C).mapComp' f g k h).inv.toNatTrans.app K = 𝟙 K := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact ⟨rfl, rfl⟩

theorem isoMapOfCommSq_app {a b c d : LocallyDiscrete Sᵒᵖ} {t : a ⟶ b} {l : a ⟶ c} {r : b ⟶ d}
    {e : c ⟶ d} (sq : CommSq t l r e) (K : (sheaves S C).obj a) :
    ((sheaves S C).isoMapOfCommSq sq).hom.toNatTrans.app K = 𝟙 K := by
  rw [Pseudofunctor.isoMapOfCommSq_eq _ _ _ rfl, Iso.trans_hom, Cat.Hom₂.comp_app, Iso.symm_hom,
    (mapComp'_app _ _ _ _ K).2]
  exact (Category.id_comp _).trans (mapComp'_app _ _ _ _ K).1

/-- In the constant formalism the comparison of a commutative square is the identity. -/
theorem inverseImageSquare_app [MonoidalCategory C] {X Y : S} {a : X ⟶ X} {b : Y ⟶ Y} {f : Y ⟶ X}
    (h : b ≫ f = f ≫ a) (K : C) : (inverseImageSquare (formalism S C) h).hom.app K = 𝟙 K :=
  isoMapOfCommSq_app ⟨congrArg (fun g => g.op.toLoc) h.symm⟩ K

variable [MonoidalCategory C] {X Y : S}

/-- An automorphism of the identity functor, as an isomorphism `a^* ≅ 𝟭`. -/
def ofAut (α : 𝟭 C ≅ 𝟭 C) (a : X ⟶ X) :
    (formalism S C).inverseImage a ≅ 𝟭 ((formalism S C).Fiber X) :=
  α

/-- The endomorphism of `K` that belongs to an isomorphism `a^* ≅ 𝟭`. -/
def endo {a : X ⟶ X} (φ : (formalism S C).inverseImage a ≅ 𝟭 ((formalism S C).Fiber X)) (K : C) :
    K ⟶ K :=
  φ.hom.app K

theorem isMonoidal_ofAut (α : 𝟭 C ≅ 𝟭 C) (h : α.hom.IsMonoidal) (a : X ⟶ X) :
    (ofAut α a).hom.IsMonoidal :=
  h

/-- An automorphism of the identity functor is compatible with inverse images. -/
theorem map_ofAut (α : 𝟭 C ≅ 𝟭 C) {a : X ⟶ X} {b : Y ⟶ Y} {f : Y ⟶ X} (h : b ≫ f = f ≫ a)
    (K : (formalism S C).Fiber X) :
    ((formalism S C).inverseImage f).map ((ofAut α a).hom.app K) =
      (inverseImageSquare (formalism S C) h).hom.app K ≫
        (ofAut α b).hom.app (((formalism S C).inverseImage f).obj K) :=
  ((congrArg (· ≫ (ofAut α b).hom.app (((formalism S C).inverseImage f).obj K))
    (inverseImageSquare_app h K)).trans (Category.id_comp _)).symm

end ComplementaryLemmas.ConstantFormalism
