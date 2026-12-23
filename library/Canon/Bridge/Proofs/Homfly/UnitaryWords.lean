/-
Functors out of the skein category with coupons with unitary structure isomorphisms.
-/
import Canon.Homfly.CouponSkein
import Canon.Other.Proofs.Lemmas.Category.Unitary.Functor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Unitary structure isomorphisms

An object of the skein category with coupons is a word, the tensor product of its letters.  Every
braided functor out of it into a unitary category is therefore isomorphic to one that sends a
word to the tensor product of the images of its letters, and whose structure isomorphisms are
composites of associators and unitors, hence unitary.

## Main results

* `Homfly.CouponSkeinCategory.exists_unitary_copy`: the isomorphic functor.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal TangleB

noncomputable section

universe v u

namespace Homfly.CouponSkeinCategory

variable {N : ℕ} {x s : ℂˣ} {U : Type u} [Category.{v} U] [MonoidalCategory U] [BraidedCategory U]
  (K : CouponSkeinCategory ℂ N x s ⥤ U) [K.Braided]

/-- The tensor product of the images of the letters of a word. -/
def wordImage : List Bool → U
  | [] => 𝟙_ U
  | a :: u => K.obj (obj x s [a]) ⊗ wordImage u

/-- The image of a word is the tensor product of the images of its letters. -/
def wordImageIso : ∀ u : List Bool, K.obj (obj x s u) ≅ wordImage K u
  | [] => (Functor.Monoidal.εIso K).symm
  | a :: u => (Functor.Monoidal.μIso K (obj x s [a]) (obj x s u)).symm ≪≫
      whiskerLeftIso _ (wordImageIso u)

/-- **A copy with unitary structure.**  Every braided functor into a unitary category is
isomorphic to a braided functor whose structure isomorphisms are unitary. -/
theorem exists_unitary_copy [Abelian U] [Linear ℂ U] (S : Canon.UnitaryStructure U) :
    ∃ (L : CouponSkeinCategory ℂ N x s ⥤ U) (_ : L.Braided) (_ : K ≅ L),
      S.IsUnitaryHom (ε L) ∧ ∀ X Y, S.IsUnitaryHom (μ L X Y) := by
  let φ : ∀ X : CouponSkeinCategory ℂ N x s, K.obj X ≅ wordImage K X.as.obj :=
    fun X => wordImageIso K X.as.obj
  let L := K.copyObj _ φ
  let i : K ≅ L := K.isoCopyObj _ φ
  let _ : L.Monoidal := Functor.Monoidal.transport i
  have hb : ∀ X Y, μ L X Y ≫ L.map (β_ X Y).hom = (β_ (L.obj X) (L.obj Y)).hom ≫ μ L Y X := by
    intro X Y
    rw [Functor.Monoidal.transport_μ, Functor.Monoidal.transport_μ, Category.assoc,
      Category.assoc, ← i.hom.naturality, ← BraidedCategory.braiding_naturality_assoc,
      Functor.LaxBraided.braided_assoc]
  let _ : L.Braided := { braided := hb }
  refine ⟨L, inferInstance, i, ?_, ?_⟩
  · rw [Functor.Monoidal.transport_ε]
    show S.IsUnitaryHom (ε K ≫ (Functor.Monoidal.εIso K).inv)
    rw [← Functor.Monoidal.εIso_hom, Iso.hom_inv_id]
    exact Canon.MonoidalUnitaryStructure.isUnitaryHom_id _
  · have hlam : ∀ A : U, S.IsUnitaryHom (λ_ A).hom := fun A => by
      constructor <;> simp [S.dagger_leftUnitor]
    have hα : ∀ A B C : U, S.IsUnitaryHom (α_ A B C).hom := fun A B C => by
      constructor <;> simp [S.dagger_associator]
    have hnil : ∀ (Y : CouponSkeinCategory ℂ N x s) {V : U} (f : K.obj Y ≅ V),
        (ε K ⊗ₘ f.inv) ≫ μ K (𝟙_ _) Y ≫ K.map (λ_ Y).hom ≫ f.hom = (λ_ V).hom := by
      intro Y V f
      rw [tensorHom_def', Category.assoc, ← Functor.LaxMonoidal.left_unitality_assoc,
        leftUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    have hcons : ∀ (P Q R : CouponSkeinCategory ℂ N x s) {V W T : U} (f : K.obj Q ≅ V)
        (g : K.obj R ≅ W) (h : K.obj (Q ⊗ R) ≅ T),
        ((K.obj P ◁ f.inv ≫ μ K P Q) ⊗ₘ g.inv) ≫ μ K (P ⊗ Q) R ≫ K.map (α_ P Q R).hom ≫
            δ K P (Q ⊗ R) ≫ K.obj P ◁ h.hom =
          (α_ _ _ _).hom ≫ K.obj P ◁ ((f.inv ⊗ₘ g.inv) ≫ μ K Q R ≫ h.hom) := by
      intro P Q R V W T f g h
      have hl : (K.obj P ◁ f.inv ≫ μ K P Q) ⊗ₘ g.inv =
          ((K.obj P ◁ f.inv) ⊗ₘ g.inv) ≫ μ K P Q ▷ K.obj R := by
        simp [← tensorHom_id, tensorHom_comp_tensorHom]
      rw [hl, Category.assoc]
      simp only [Functor.LaxMonoidal.associativity_assoc, Functor.Monoidal.μ_δ_assoc]
      rw [← id_tensorHom, associator_naturality_assoc, id_tensorHom]
      simp only [MonoidalCategory.whiskerLeft_comp]
    -- the structure isomorphisms at two words, by induction on the first
    have hc : ∀ u w : List Bool, S.IsUnitaryHom
        (((wordImageIso K u).inv ⊗ₘ (wordImageIso K w).inv) ≫
          μ K (obj x s u) (obj x s w) ≫ (wordImageIso K (u ++ w)).hom) := by
      intro u
      induction u with
      | nil =>
        intro w
        have h := hnil (obj x s w) (wordImageIso K w)
        rw [show K.map (λ_ (obj x s w)).hom = 𝟙 (K.obj (obj x s w)) from K.map_id _] at h
        erw [Category.id_comp] at h
        exact (show S.IsUnitaryHom _ from h ▸ hlam (wordImage K w))
      | cons a u ih =>
        intro w
        have h := hcons (obj x s [a]) (obj x s u) (obj x s w) (wordImageIso K u)
          (wordImageIso K w) (wordImageIso K (u ++ w))
        rw [show K.map (α_ (obj x s [a]) (obj x s u) (obj x s w)).hom =
          𝟙 (K.obj (obj x s (a :: (u ++ w)))) from K.map_id _] at h
        erw [Category.id_comp] at h
        exact (show S.IsUnitaryHom _ from h ▸ (hα _ _ _).comp ((ih w).whiskerLeft _))
    intro X Y
    rw [Functor.Monoidal.transport_μ]
    exact hc X.as.obj Y.as.obj

end Homfly.CouponSkeinCategory
