import Canon.BraidedDualizability.Base.Proofs.Bimodule
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.Middle
import Canon.PrTensor.ExternalProduct

/-!
# Products of bimodule categories exist

A product of the other part of the library is described by pairs acting componentwise on a Deligne–Kelly
product of the underlying categories. Such data present an external product in the sense of
`PrTensor.BimodCatB.ExternalProduct`, and they exist for any two bimodule categories over any
presentations of the products of the acting tensor categories.

## Main definitions and results

* `BraidedDualizability.externalProductOfComponentwise`: componentwise actions with
  componentwise middle associator present an external product.
* `BraidedDualizability.exists_externalProduct`: any two bimodule categories have one.
-/

universe u

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

open Functor.OplaxMonoidal

open Canon.Bridge.PrTensorCells

variable {k : Type u} [Field k] {A₁ A₂ A B₁ B₂ B : PrTensor.TensCat k}
  {M : PrTensor.BimodCatB A₁ B₁} {N : PrTensor.BimodCatB A₂ B₂}
  {TA : PrTensor.TensCat.Product A₁ A₂ A} {TB : PrTensor.TensCat.Product B₁ B₂ B}
  {P : PrTensor.BimodCatB A B}

/-- Componentwise actions of pairs on a Deligne–Kelly product, with componentwise middle
associator, present an external product. -/
def externalProductOfComponentwise (box : M.carrier × N.carrier ⥤ P.carrier)
    (h : PrTensor.IsDeligneKellyProduct k (Functor.curry.obj box))
    (L : Canon.ComponentwiseLeft TA.functor box) (R : Canon.ComponentwiseRight TB.functor box)
    (hLR : ∀ p m n q, (L.iso p m n).hom ⊵ᵣ TB.functor.obj q ≫ (R.iso _ _ q).hom ≫
        box.map ((TensorCat.BimoduleCategory.middleAssocIso p.1 m q.1).hom ×ₘ
          (TensorCat.BimoduleCategory.middleAssocIso p.2 n q.2).hom) =
      (TensorCat.BimoduleCategory.middleAssocIso (TA.functor.obj p) (box.obj (m, n))
          (TB.functor.obj q)).hom ≫
        TA.functor.obj p ⊴ₗ (R.iso m n q).hom ≫ (L.iso p _ _).hom) :
    PrTensor.BimodCatB.ExternalProduct M N TA TB P where
  functor := Functor.curry.obj box
  isDeligneKellyProduct := h
  leftIso a₁ a₂ m n := (L.iso (a₁, a₂) m n).symm
  rightIso m n b₁ b₂ := (R.iso m n (b₁, b₂)).symm
  leftIso_naturality {a₁ a₁' a₂ a₂' m m' n n'} f₁ f₂ g g' := by
    change box.map ((f₁ ⊙ₗₘ g) ×ₘ 𝟙 (a₂ ⊙ₗ n)) ≫
        box.map (𝟙 (a₁' ⊙ₗ m') ×ₘ (f₂ ⊙ₗₘ g')) ≫ (L.iso (a₁', a₂') m' n').inv =
      (L.iso (a₁, a₂) m n).inv ≫ (TA.functor.map (f₁ ×ₘ f₂) ⊙ₗₘ
        (box.map (g ×ₘ 𝟙 n) ≫ box.map (𝟙 m' ×ₘ g')))
    rw [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.eq_inv_comp, ← Category.assoc,
      Iso.comp_inv_eq]
    simpa using (L.naturality (f₁ ×ₘ f₂) g g').symm
  rightIso_naturality {m m' n n' b₁ b₁' b₂ b₂'} g g' f₁ f₂ := by
    change box.map ((g ⊙ᵣₘ f₁) ×ₘ 𝟙 (n ⊙ᵣ b₂)) ≫
        box.map (𝟙 (m' ⊙ᵣ b₁') ×ₘ (g' ⊙ᵣₘ f₂)) ≫ (R.iso m' n' (b₁', b₂')).inv =
      (R.iso m n (b₁, b₂)).inv ≫
        ((box.map (g ×ₘ 𝟙 n) ≫ box.map (𝟙 m' ×ₘ g')) ⊙ᵣₘ TB.functor.map (f₁ ×ₘ f₂))
    rw [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.eq_inv_comp, ← Category.assoc,
      Iso.comp_inv_eq]
    simpa using (R.naturality g g' (f₁ ×ₘ f₂)).symm
  leftIso_associativity a₁ a₁' a₂ a₂' m n := by
    change box.map ((αₗ a₁ a₁' m).hom ×ₘ 𝟙 ((a₂ ⊗ a₂') ⊙ₗ n)) ≫
        box.map (𝟙 (a₁ ⊙ₗ a₁' ⊙ₗ m) ×ₘ (αₗ a₂ a₂' n).hom) ≫
          (L.iso (a₁, a₂) (a₁' ⊙ₗ m) (a₂' ⊙ₗ n)).inv ≫
            TA.functor.obj (a₁, a₂) ⊴ₗ (L.iso (a₁', a₂') m n).inv =
      (L.iso (a₁ ⊗ a₁', a₂ ⊗ a₂') m n).inv ≫
        δ TA.functor (a₁, a₂) (a₁', a₂') ⊵ₗ box.obj (m, n) ≫ (αₗ _ _ _).hom
    rw [Iso.eq_inv_comp, ← Functor.map_comp_assoc]
    have ha := L.assoc (a₁, a₂) (a₁', a₂') m n
    simp only [prod_comp, Category.comp_id, Category.id_comp]
    erw [reassoc_of% ha]
    simp [← MonoidalLeftAction.actionHomRight_comp]
  leftIso_unitality m n := by
    change (L.iso (𝟙_ _, 𝟙_ _) m n).inv ≫
        η TA.functor ⊵ₗ box.obj (m, n) ≫ (λₗ (box.obj (m, n))).hom =
      box.map ((λₗ m).hom ×ₘ 𝟙 (𝟙_ A₂.carrier ⊙ₗ n)) ≫ box.map (𝟙 m ×ₘ (λₗ n).hom)
    rw [Iso.inv_comp_eq, ← Functor.map_comp]
    simpa using (L.unit m n).symm
  rightIso_associativity m n b₁ b₁' b₂ b₂' := by
    change box.map ((αᵣ m b₁ b₁').hom ×ₘ 𝟙 (n ⊙ᵣ (b₂ ⊗ b₂'))) ≫
        box.map (𝟙 ((m ⊙ᵣ b₁) ⊙ᵣ b₁') ×ₘ (αᵣ n b₂ b₂').hom) ≫
          (R.iso (m ⊙ᵣ b₁) (n ⊙ᵣ b₂) (b₁', b₂')).inv ≫
            (R.iso m n (b₁, b₂)).inv ⊵ᵣ TB.functor.obj (b₁', b₂') =
      (R.iso m n (b₁ ⊗ b₁', b₂ ⊗ b₂')).inv ≫
        box.obj (m, n) ⊴ᵣ δ TB.functor (b₁, b₂) (b₁', b₂') ≫ (αᵣ _ _ _).hom
    rw [Iso.eq_inv_comp, ← Functor.map_comp_assoc]
    have ha := R.assoc m n (b₁, b₂) (b₁', b₂')
    simp only [prod_comp, Category.comp_id, Category.id_comp]
    erw [reassoc_of% ha]
    simp [← MonoidalRightAction.comp_actionHomLeft]
  rightIso_unitality m n := by
    change (R.iso m n (𝟙_ _, 𝟙_ _)).inv ≫
        box.obj (m, n) ⊴ᵣ η TB.functor ≫ (ρᵣ (box.obj (m, n))).hom =
      box.map ((ρᵣ m).hom ×ₘ 𝟙 (n ⊙ᵣ 𝟙_ B₂.carrier)) ≫ box.map (𝟙 m ×ₘ (ρᵣ n).hom)
    rw [Iso.inv_comp_eq, ← Functor.map_comp]
    simpa using (R.unit m n).symm
  middle a₁ a₂ m n b₁ b₂ := by
    change box.map ((TensorCat.BimoduleCategory.middleAssocIso a₁ m b₁).hom ×ₘ
          𝟙 ((a₂ ⊙ₗ n) ⊙ᵣ b₂)) ≫
        box.map (𝟙 (a₁ ⊙ₗ m ⊙ᵣ b₁) ×ₘ
            (TensorCat.BimoduleCategory.middleAssocIso a₂ n b₂).hom) ≫
          (L.iso (a₁, a₂) (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)).inv ≫
            TA.functor.obj (a₁, a₂) ⊴ₗ (R.iso m n (b₁, b₂)).inv =
      (R.iso (a₁ ⊙ₗ m) (a₂ ⊙ₗ n) (b₁, b₂)).inv ≫
        (L.iso (a₁, a₂) m n).inv ⊵ᵣ TB.functor.obj (b₁, b₂) ≫
          (TensorCat.BimoduleCategory.middleAssocIso (TA.functor.obj (a₁, a₂)) (box.obj (m, n))
            (TB.functor.obj (b₁, b₂))).hom
    rw [Iso.eq_inv_comp, ← Functor.map_comp_assoc,
      ← cancel_epi ((L.iso (a₁, a₂) m n).hom ⊵ᵣ TB.functor.obj (b₁, b₂))]
    have hm := hLR (a₁, a₂) m n (b₁, b₂)
    simp only [prod_comp, Category.comp_id, Category.id_comp]
    erw [reassoc_of% hm]
    simp [← MonoidalRightAction.comp_actionHomLeft_assoc,
      ← MonoidalLeftAction.actionHomRight_comp]

attribute [local instance] bimoduleCategory

variable (M N TA TB) in
/-- Any two bimodule categories have an external product, over any presentations of the products
of the tensor categories that act on them. -/
theorem exists_externalProduct :
    ∃ P : PrTensor.BimodCatB A B,
      Nonempty (PrTensor.BimodCatB.ExternalProduct M N TA TB P) := by
  let π : Canon.TensorCatProduct (tens A₁) (tens A₂) (tens A) :=
    { box := TA.functor
      isDeligneKellyProduct := isDeligneKellyProduct_iff.1 TA.isDeligneKellyProduct }
  let π₁ : Canon.TensorCatProduct (tens B₁) (tens B₂) (tens B) :=
    { box := TB.functor
      isDeligneKellyProduct := isDeligneKellyProduct_iff.1 TB.isDeligneKellyProduct }
  obtain ⟨Z, box, h⟩ := (bimod M).toPresentableLinearCategory.exists_deligneKellyProduct
    (bimod N).toPresentableLinearCategory
  obtain ⟨a, hl, hl', ι, hι, hι₂, hι₀⟩ := π.exists_action h
    (bimod M).isCocontinuousLinear_left (bimod M).isCocontinuousLinear_left'
    (bimod N).isCocontinuousLinear_left (bimod N).isCocontinuousLinear_left'
  let := a
  obtain ⟨r, hr, hr', κ, hκ, hκ₂, hκ₀⟩ := π₁.exists_rightAction h
    (bimod M).isCocontinuousLinear_right (bimod M).isCocontinuousLinear_right'
    (bimod N).isCocontinuousLinear_right (bimod N).isCocontinuousLinear_right'
  let := r
  let L : Canon.ComponentwiseLeft π.box box :=
    { iso := fun p m n => ι p (m, n)
      naturality := fun {p p'} f {m m'} g {n n'} g' =>
        hι f (y := (m, n)) (y' := (m', n')) (g ×ₘ g')
      assoc := fun p p' m n => hι₂ p p' (m, n)
      unit := fun m n => hι₀ (m, n) }
  let R : Canon.ComponentwiseRight π₁.box box :=
    { iso := κ, naturality := hκ, assoc := hκ₂, unit := hκ₀ }
  obtain ⟨b, hmid⟩ := L.exists_bimoduleCategory R h hl hl' hr hr'
  let Z' : Canon.TensorCatBimodule (tens A) (tens B) :=
    { toPresentableLinearCategory := Z
      leftAction := a
      rightAction := r
      bimodule := b
      preservesColimits_left := fun p => (hl p).preservesColimits
      preservesColimits_left' := fun z => (hl' z).preservesColimits
      preservesColimits_right := fun q => (hr q).preservesColimits
      preservesColimits_right' := fun z => (hr' z).preservesColimits }
  exact ⟨bimodBack Z',
    ⟨externalProductOfComponentwise box (isDeligneKellyProduct_iff.2 h) L R hmid⟩⟩

end BraidedDualizability
