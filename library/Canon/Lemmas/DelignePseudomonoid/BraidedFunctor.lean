/-
Braided functors into the braided monoidal category given by the cells of a pseudomonoid.
-/
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory
import Canon.Lemmas.DelignePseudomonoid.Extension
import Canon.Lemmas.DelignePseudomonoid.ObjectNaturality
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Braided functors into the category of a pseudomonoid

Let the identity of `A` be a braided monoidal equivalence for the structure which cells in
`LinCat^ss_k` give to `A`.

* `DeligneSymMonBicat.isBraidedEquivalenceOf_of_braided`: so is every `k`-linear braided monoidal
  equivalence from a braided monoidal category to `A`.
* `DeligneSymMonBicat.monoidalLinear_of_isBraidedEquivalenceOf`: the tensor product of `A` is
  `k`-bilinear.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory Functor
open scoped CategoryTheory.Prod TensorProduct

namespace CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u} k)
  {A : FinSemisimpleLinCat.{w, v, u} k}

/-- The product of morphisms under a 1-cell `A ⊗ A → A` is linear in the second variable. -/
theorem mulHom_smul_right (m : V.monoidal.tensorObj A A ⟶ A) (a : k) {x x' y y' : A}
    (f : x ⟶ x') (g : y ⟶ y') : V.mulHom m f (a • g) = a • V.mulHom m f g := by
  obtain ⟨b, hb⟩ := (V.box.isDeligneProduct A A).exists_homEquiv x x' y y'
  have h := calc V.box.pureHom f (a • g) = b (f ⊗ₜ[k] (a • g)) := (hb f (a • g)).symm
    _ = a • b (f ⊗ₜ[k] g) := by rw [TensorProduct.tmul_smul, _root_.map_smul]
    _ = a • V.box.pureHom f g := congrArg (a • ·) (hb f g)
  exact (congrArg m.functor.map h).trans (m.functor.map_smul a _)

variable {m : V.monoidal.tensorObj A A ⟶ A} {e : V.monoidal.tensorUnit.unit ⟶ A}
  {α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
    V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m}
  {l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A}
  {r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A}
  {c : m ≅ V.symmetric.braiding.bApp A A ≫ m} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier]

/-- When the identity of `A` is a braided monoidal equivalence for the structure given by cells,
so is every `k`-linear braided monoidal equivalence to `A`. -/
theorem isBraidedEquivalenceOf_of_braided {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] (E : C ≌ A) [E.functor.Braided]
    [E.functor.Additive] [E.functor.Linear k]
    (h : V.IsBraidedEquivalenceOf m e α l r c (CategoryTheory.Equivalence.refl (C := A.carrier))) :
    V.IsBraidedEquivalenceOf m e α l r c E := by
  obtain ⟨-, -, τ, ε, hnat, hassoc, hleft, hright, hbraid⟩ := h
  dsimp only [CategoryTheory.Equivalence.refl, Functor.id_obj, Functor.id_map]
    at τ ε hnat hassoc hleft hright hbraid
  have hnatR : ∀ (X : A) {Y Y' : A} (g : Y ⟶ Y'),
      (τ X Y).hom ≫ V.mulHom m (𝟙 X) g = X ◁ g ≫ (τ X Y').hom := fun X Y Y' g => by
    rw [← hnat, id_tensorHom]
  have hnatL : ∀ {X X' : A} (f : X ⟶ X') (Y : A),
      (τ X Y).hom ≫ V.mulHom m f (𝟙 Y) = f ▷ Y ≫ (τ X' Y).hom := fun f Y => by
    rw [← hnat, tensorHom_id]
  refine ⟨inferInstance, inferInstance, fun X Y => (Monoidal.μIso E.functor X Y).symm ≪≫ τ _ _,
    (Monoidal.εIso E.functor).symm ≪≫ ε, fun f g => ?_, fun X Y W => ?_, fun X => ?_,
    fun X => ?_, fun X Y => ?_⟩ <;>
  simp only [Iso.trans_hom, Iso.symm_hom, Monoidal.μIso_inv, Monoidal.εIso_inv, Category.assoc,
    mulHom_id_comp, mulHom_comp_id]
  · rw [← hnat, OplaxMonoidal.δ_natural_assoc]
  · rw [reassoc_of% hnatR, reassoc_of% hnatL, ← hassoc,
      reassoc_of% OplaxMonoidal.associativity E.functor X Y W]
  · rw [reassoc_of% hnatL, ← hleft, OplaxMonoidal.left_unitality_hom]
  · rw [reassoc_of% hnatR, ← hright, OplaxMonoidal.right_unitality_hom]
  · rw [← hbraid, ← cancel_epi (LaxMonoidal.μ E.functor X Y), ← Category.assoc,
      Functor.LaxBraided.braided, Category.assoc, Monoidal.μ_δ_assoc, Monoidal.μ_δ_assoc]

/-- When the identity of `A` is a braided monoidal equivalence for the structure given by cells,
the tensor product of `A` is `k`-bilinear. -/
theorem monoidalLinear_of_isBraidedEquivalenceOf
    (h : V.IsBraidedEquivalenceOf m e α l r c (CategoryTheory.Equivalence.refl (C := A.carrier))) :
    ∃ _ : MonoidalPreadditive A.carrier, MonoidalLinear k A.carrier := by
  obtain ⟨-, -, τ, -, hnat, -⟩ := h
  dsimp only [CategoryTheory.Equivalence.refl, Functor.id_obj, Functor.id_map] at τ hnat
  have key : ∀ {X X' Y Y' : A} (f : X ⟶ X') (g : Y ⟶ Y'),
      f ⊗ₘ g = (τ X Y).hom ≫ V.mulHom m f g ≫ (τ X' Y').inv := fun f g => by
    rw [← reassoc_of% hnat f g, Iso.hom_inv_id, Category.comp_id]
  have hr : ∀ (X : A) {Y Z : A} (f g : Y ⟶ Z), X ◁ (f + g) = X ◁ f + X ◁ g := fun X _ _ f g => by
    have h : V.mulHom m (𝟙 X) (f + g) = V.mulHom m (𝟙 X) f + V.mulHom m (𝟙 X) g :=
      (congrArg m.functor.map (V.box.pureHom_add_right _ f g)).trans m.functor.map_add
    simp only [← id_tensorHom, key, h, Preadditive.add_comp, Preadditive.comp_add]
  have hl : ∀ (X : A) {Y Z : A} (f g : Y ⟶ Z), (f + g) ▷ X = f ▷ X + g ▷ X := fun X _ _ f g => by
    have h : V.mulHom m (f + g) (𝟙 X) = V.mulHom m f (𝟙 X) + V.mulHom m g (𝟙 X) :=
      (congrArg m.functor.map (V.box.pureHom_add_left f g _)).trans m.functor.map_add
    simp only [← tensorHom_id, key, h, Preadditive.add_comp, Preadditive.comp_add]
  have hadd : MonoidalPreadditive A.carrier :=
    ⟨fun {X Y Z} => by simpa using hr X (0 : Y ⟶ Z) 0,
      fun {X Y Z} => by simpa using hl X (0 : Y ⟶ Z) 0, fun f g => hr _ f g, fun f g => hl _ f g⟩
  refine ⟨hadd, ⟨fun X _ _ a f => ?_, fun a _ _ f X => ?_⟩⟩
  · simp only [← id_tensorHom, key, mulHom_smul_right, Linear.smul_comp, Linear.comp_smul]
  · have h : V.mulHom m (a • f) (𝟙 X) = a • V.mulHom m f (𝟙 X) :=
      (congrArg m.functor.map (V.pureHom_smul_swap a f (𝟙 X))).trans (V.mulHom_smul_right m a f _)
    simp only [← tensorHom_id, key, h, Linear.smul_comp, Linear.comp_smul]

end CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
