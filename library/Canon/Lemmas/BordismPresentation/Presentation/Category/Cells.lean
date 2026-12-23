/-
The cells of a pseudomonoid of linear categories as cells of a braided category.
-/
import Canon.Lemmas.DelignePseudomonoid.CategoryOfPseudomonoid

/-!
# The cells of the category made of a pseudomonoid

Let cells `m`, `e`, `α`, `l`, `r`, `c` on an object `A` of `LinCat^ss_k` make the identity of `A` a
braided monoidal equivalence from a braided monoidal structure on `A`.

* `CategoryOfModularObject.cells`: these cells, as cells of that braided category.
* `CategoryOfModularObject.monoidalPreadditive`, `CategoryOfModularObject.monoidalLinear`: the
  tensor product is bilinear.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory
open scoped CategoryTheory.Prod

namespace BordismPresentation

namespace CategoryOfModularObject

open FinSemisimpleLinCat DeligneSymMonBicat

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  {m : V.monoidal.tensorObj A A ⟶ A} {e : V.monoidal.tensorUnit.unit ⟶ A}
  {α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
    V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m}
  {l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A}
  {r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A}
  {c : m ≅ V.symmetric.braiding.bApp A A ≫ m}
  (hE : V.IsBraidedEquivalenceOf m e α l r c (CategoryTheory.Equivalence.refl (C := A.carrier)))

/-- The cells, as cells of the braided category which they make. -/
noncomputable def cells : V.BraidedCells A := by
  let τ : ∀ x y : A.carrier, x ⊗ y ≅ V.mulObj m x y := hE.choose_spec.choose_spec.choose
  let ε : 𝟙_ A.carrier ≅ e.functor.obj V.unitObj := hE.choose_spec.choose_spec.choose_spec.choose
  have h := hE.choose_spec.choose_spec.choose_spec.choose_spec
  exact
    { m := m, e := e, α := α, l := l, r := r, c := c, μ := τ, ν := ε
      μ_natural := fun f g => h.1 f g
      assoc_pure := fun x y z => by
        rw [V.appIso_assoc_eq m α x y z]
        congr 2
        refine Iso.ext ?_
        have h' : (α_ x y z).hom ≫ (τ x (y ⊗ z)).hom ≫ V.mulHom m (𝟙 x) (τ y z).hom =
            (τ (x ⊗ y) z).hom ≫ V.mulHom m (τ x y).hom (𝟙 z) ≫ (V.assocObj m α x y z).hom :=
          h.2.1 x y z
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, pureIso, Iso.refl_hom]
        erw [h']
        rw [Iso.inv_hom_id_assoc]
        erw [← Category.assoc, ← V.mulHom_comp, Iso.inv_hom_id, Category.id_comp, V.mulHom_id,
          Category.id_comp]
      leftUnit_pure := fun x => by
        rw [V.appIso_leftUnit_eq m e l x]
        congr 2
        refine Iso.ext ?_
        have h' : (λ_ x).hom = (τ (𝟙_ A.carrier) x).hom ≫ V.mulHom m ε.hom (𝟙 x) ≫
            (V.leftUnitObj m e l x).hom := h.2.2.1 x
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, pureIso, Iso.refl_hom, h',
          Iso.inv_hom_id_assoc]
        erw [← Category.assoc, ← V.mulHom_comp, Iso.inv_hom_id, Category.id_comp, V.mulHom_id,
          Category.id_comp]
      rightUnit_pure := fun x => by
        rw [V.appIso_rightUnit_eq m e r x]
        congr 2
        refine Iso.ext ?_
        have h' : (ρ_ x).hom = (τ x (𝟙_ A.carrier)).hom ≫ V.mulHom m (𝟙 x) ε.hom ≫
            (V.rightUnitObj m e r x).hom := h.2.2.2.1 x
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, pureIso, Iso.refl_hom, h',
          Iso.inv_hom_id_assoc]
        erw [← Category.assoc, ← V.mulHom_comp, Iso.inv_hom_id, Category.id_comp, V.mulHom_id,
          Category.id_comp]
      braid_pure := fun x y => by
        rw [V.appIso_braid_eq m c x y]
        have h' : (β_ x y).hom ≫ (τ y x).hom = (τ x y).hom ≫ (V.braidObj m c x y).hom :=
          h.2.2.2.2 x y
        refine Iso.ext ?_
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
        rw [reassoc_of% h', Iso.inv_hom_id_assoc] }

/-- The tensor product of morphisms is the value of the multiplication, read through the
comparison. -/
theorem tensorHom_eq {x x' y y' : A.carrier} (f : x ⟶ x') (g : y ⟶ y') :
    f ⊗ₘ g =
      ((cells hE).μ x y).hom ≫ (cells hE).mulMap f g ≫ ((cells hE).μ x' y').inv := by
  rw [(cells hE).mulMap_eq]
  simp

include hE in
/-- The tensor product is additive in each variable. -/
theorem monoidalPreadditive : MonoidalPreadditive A.carrier where
  whiskerLeft_zero {x y z} := by
    rw [← id_tensorHom, tensorHom_eq hE]
    have : (cells hE).mulMap (𝟙 x) (0 : y ⟶ z) = 0 := by
      change (cells hE).m.functor.map (V.box.pureHom (𝟙 x) (0 : y ⟶ z)) = 0
      obtain ⟨t, ht⟩ := (V.box.isDeligneProduct A A).exists_homEquiv x x y z
      rw [show V.box.pureHom (𝟙 x) (0 : y ⟶ z) = 0 from
        (ht (𝟙 x) 0).symm.trans (by rw [TensorProduct.tmul_zero, map_zero]), Functor.map_zero]
    simp [this]
  zero_whiskerRight {x y z} := by
    rw [← tensorHom_id, tensorHom_eq hE]
    have : (cells hE).mulMap (0 : y ⟶ z) (𝟙 x) = 0 := by
      change (cells hE).m.functor.map (V.box.pureHom (0 : y ⟶ z) (𝟙 x)) = 0
      rw [V.box.pureHom_zero_left, Functor.map_zero]
    simp [this]
  whiskerLeft_add {x y z} f g := by
    simp only [← id_tensorHom, tensorHom_eq hE, DeligneSymMonBicat.BraidedCells.mulMap,
      V.box.pureHom_add_right, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
  add_whiskerRight {x y z} f g := by
    simp only [← tensorHom_id, tensorHom_eq hE, DeligneSymMonBicat.BraidedCells.mulMap,
      V.box.pureHom_add_left, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

include hE in
/-- The tensor product is linear in each variable. -/
theorem monoidalLinear :
    @MonoidalLinear k _ A.carrier _ _ _ _ (monoidalPreadditive hE) := by
  have := monoidalPreadditive hE
  refine ⟨fun x {y z} r f => ?_, fun r {y z} f x => ?_⟩
  · obtain ⟨t, ht⟩ := (V.box.isDeligneProduct A A).exists_homEquiv x x y z
    have h1 : V.box.pureHom (𝟙 x) (r • f) = r • V.box.pureHom (𝟙 x) f := by
      exact (ht (𝟙 x) (r • f)).symm.trans (by rw [TensorProduct.tmul_smul, map_smul, ht])
    simp only [← id_tensorHom, tensorHom_eq hE, DeligneSymMonBicat.BraidedCells.mulMap, h1,
      Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
  · obtain ⟨t, ht⟩ := (V.box.isDeligneProduct A A).exists_homEquiv y z x x
    have h1 : V.box.pureHom (r • f) (𝟙 x) = r • V.box.pureHom f (𝟙 x) := by
      exact (ht (r • f) (𝟙 x)).symm.trans (by rw [← TensorProduct.smul_tmul', map_smul, ht])
    simp only [← tensorHom_id, tensorHom_eq hE, DeligneSymMonBicat.BraidedCells.mulMap, h1,
      Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

end CategoryOfModularObject

end BordismPresentation
