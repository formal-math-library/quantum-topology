/-
Commuting fusion subcategories and the direct product braiding.
-/
import Canon.Lemmas.DeligneProduct.Subcategory
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.DeligneProduct.Generation
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.Lemmas.TensorCat.Subcategory
import Canon.Lemmas.TensorCat.TensorFactorScalar

/-!
# Two commuting subcategories that generate a braided fusion category

Let `K` and `L` be fusion subcategories of a braided fusion category `C`.  When every object of `K`
centralizes every object of `L`, the only simple object in both is the unit, and `K` and `L`
generate `C`, then `C` is the direct product of `K` and `L` as a braided category.  This is
Proposition 7.7 of Müger, *From subfactors to categories and topology II*; its proof explains what a
braided functor on a direct product is.

* `isDeligneProduct_and_isProdBraided`: the functor `(X, Y) ↦ X ⊗ Y` on `K × L` exhibits `C` as the
  Deligne product and is braided for the direct product braiding.
* `exists_iso_tensor`: every simple object of `C` is a product of an object of `K` and one of `L`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple TensorCat

namespace Checks.CommutingSubcategories

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k in
/-- A non-zero morphism into a tensor product has a non-zero component into the product of a simple
summand of the first factor and a simple summand of the second. -/
theorem exists_comp_tensorHom_ne_zero {S A B : C}
    (DA : Decomposition (fun a : SimpleClass C => a.out) A)
    (DB : Decomposition (fun a : SimpleClass C => a.out) B) {f : S ⟶ A ⊗ B} (hf : f ≠ 0) :
    ∃ i j, f ≫ (DA.π i ⊗ₘ DB.π j) ≠ 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  by_contra h
  push Not at h
  refine hf ?_
  calc f = f ≫ (𝟙 A ⊗ₘ 𝟙 B) := by simp
    _ = ∑ i, ∑ j, (f ≫ (DA.π i ⊗ₘ DB.π j)) ≫ (DA.ι i ⊗ₘ DB.ι j) := by
        rw [← DA.total, ← DB.total, sum_tensor, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tensor_sum, Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, tensorHom_comp_tensorHom]
    _ = 0 := by simp [h]

variable [IsAlgClosed k] (K L : ObjectProperty C) [IsFusionSubcategory k K]
  [IsFusionSubcategory k L] (h0 : ∀ S : C, Simple S → K S → L S → Nonempty (S ≅ 𝟙_ C))

include k h0

/-- The tensor product of morphisms between objects of `K` and between objects of `L` is bijective
when `K` and `L` have only the unit in common. -/
theorem bijective_tensorHomLinear [MonoidalPreadditive C] [MonoidalLinear k C] {X X' Y Y' : C}
    (hX : K X) (hX' : K X') (hY : L Y) (hY' : L Y') :
    Function.Bijective (tensorHomLinear k X X' Y Y') := by
  let _ := IsMultitensor.rigidCategory k C
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X :=
    IsLocallyFinite.exists_eq_smul_id_of_simple k
  have hK : IsThickMonoidal K := IsFusionSubcategory.isThickMonoidal k K
  have hL : IsThickMonoidal L := IsFusionSubcategory.isThickMonoidal k L
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  obtain ⟨e1⟩ : Nonempty ((SimpleClass.mk (𝟙_ C)).out ≅ 𝟙_ C) :=
    SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  refine tensorHomLinear_bijective_of_objectProperty SimpleClass.homOrthogonal_out
    (fun i => hsplit i.out inferInstance) SimpleClass.id_out_ne_zero e1
    (fun Z => nonempty_decomposition_out k Z) K L (fun i hi hi' => ?_) X X' Y Y' X'ᘁ Yᘁ
    (ObjectProperty.prop_tensor (IsThickMonoidal.prop_rightDual_of_split k K hsplit hX') hX)
    (ObjectProperty.prop_tensor hY' (IsThickMonoidal.prop_rightDual_of_split k L hsplit hY))
  obtain ⟨e⟩ := h0 i.out inferInstance hi hi'
  exact SimpleClass.eq_of_nonempty_out_iso ⟨e ≪≫ e1.symm⟩

/-- A simple object with a non-zero morphism to the product of an object of `K` and an object of `L`
is itself such a product. -/
theorem exists_iso_tensor_of_ne_zero {S A B : C} [Simple S] (hA : K A) (hB : L B) {f : S ⟶ A ⊗ B}
    (hf : f ≠ 0) : ∃ Y W : C, K Y ∧ L W ∧ Nonempty (S ≅ Y ⊗ W) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨DA⟩ := nonempty_decomposition_out k A
  obtain ⟨DB⟩ := nonempty_decomposition_out k B
  obtain ⟨i, j, hij⟩ := exists_comp_tensorHom_ne_zero k DA DB hf
  have hY : K (DA.idx i).out := K.prop_of_retract ⟨DA.ι i, DA.π i, DA.ι_π i⟩ hA
  have hW : L (DB.idx j).out := L.prop_of_retract ⟨DB.ι j, DB.π j, DB.ι_π j⟩ hB
  refine ⟨_, _, hY, hW, ?_⟩
  obtain ⟨r, hr⟩ := IsSemisimpleObject.exists_retraction
    (exists_bicone_simple k ((DA.idx i).out ⊗ (DB.idx j).out)) hij
  -- the endomorphisms of the product are scalars
  obtain ⟨c, hc⟩ := exists_eq_smul_id_tensor_of_surjective
    (bijective_tensorHomLinear k K L h0 hY hY hW hW).2
    (IsLocallyFinite.exists_eq_smul_id_of_simple k _ inferInstance)
    (IsLocallyFinite.exists_eq_smul_id_of_simple k _ inferInstance)
    (r ≫ f ≫ (DA.π i ⊗ₘ DB.π j))
  have hr0 : r ≠ 0 := fun h => id_nonzero S (by rw [← hr, h, comp_zero])
  have h1 : c • r = r := by
    have h := congrArg (· ≫ r) hc
    simp only [Category.assoc] at h hr
    rwa [hr, Category.comp_id, Linear.smul_comp, Category.id_comp, eq_comm] at h
  have hc1 : c = 1 := by
    have h := sub_eq_zero.2 h1
    rw [← one_smul k r, smul_smul, mul_one, ← sub_smul, smul_eq_zero, sub_eq_zero] at h
    exact h.resolve_right hr0
  exact ⟨⟨f ≫ (DA.π i ⊗ₘ DB.π j), r, hr, by rw [hc, hc1, one_smul]⟩⟩

variable [BraidedCategory C]

/-- The objects all of whose simple constituents are products of an object of `K` and an object of
`L` form a fusion subcategory. -/
theorem isThickMonoidal_products : IsThickMonoidal fun Z : C =>
    ∀ (S : C) (_ : Simple S) (f : S ⟶ Z), f ≠ 0 → ∃ Y W : C, K Y ∧ L W ∧ Nonempty (S ≅ Y ⊗ W) := by
  have := IsLocallyFinite.hasKernels k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  refine { prop_unit := fun S _ f hf => ?_, prop_tensor := fun A B hA hB S _ f hf => ?_,
           of_retract := fun {X Y} r hY S hS f hf => hY S hS (f ≫ r.i) fun h => hf ?_,
           prop_biprod := fun {X Y} b hb hX hY S hS f hf => ?_ }
  · have := isIso_of_hom_simple hf
    exact ⟨𝟙_ C, 𝟙_ C, K.prop_unit, L.prop_unit, ⟨asIso f ≪≫ (λ_ (𝟙_ C)).symm⟩⟩
  · obtain ⟨DA⟩ := nonempty_decomposition_out k A
    obtain ⟨DB⟩ := nonempty_decomposition_out k B
    obtain ⟨i, j, hij⟩ := exists_comp_tensorHom_ne_zero k DA DB hf
    have hι : ∀ {Z : C} (D : Decomposition (fun a : SimpleClass C => a.out) Z) (l : Fin D.n),
        D.ι l ≠ 0 := fun D l h => SimpleClass.id_out_ne_zero (D.idx l) (by
      rw [← D.ι_π l, h, zero_comp])
    obtain ⟨Y, W, hY, hW, ⟨e⟩⟩ := hA _ inferInstance (DA.ι i) (hι DA i)
    obtain ⟨Y', W', hY', hW', ⟨e'⟩⟩ := hB _ inferInstance (DB.ι j) (hι DB j)
    have := isIso_tensorμ Y W Y' W'
    refine exists_iso_tensor_of_ne_zero k K L h0 (K.prop_tensor hY hY') (L.prop_tensor hW hW')
      (f := (f ≫ (DA.π i ⊗ₘ DB.π j)) ≫ (e.hom ⊗ₘ e'.hom) ≫ tensorμ Y W Y' W') fun h => hij ?_
    rwa [← Category.assoc, ← zero_comp (f := tensorμ Y W Y' W'), cancel_mono,
      ← zero_comp (f := e.hom ⊗ₘ e'.hom), cancel_mono] at h
  · rw [← Category.comp_id f, ← r.retract, ← Category.assoc, h, zero_comp]
  · by_cases h1 : f ≫ b.fst = 0
    · refine hY S hS (f ≫ b.snd) fun h2 => hf (hb.isLimit.hom_ext ?_)
      rintro ⟨_ | _⟩
      · exact h1.trans zero_comp.symm
      · exact h2.trans zero_comp.symm
    · exact hX S hS _ h1

/-- When `K` and `L` generate `C` and have only the unit in common, every simple object of `C` is a
product of an object of `K` and an object of `L`. -/
theorem exists_iso_tensor (hgen : fusionClosure k (K ⊔ L) = ⊤) (S : C) [Simple S] :
    ∃ Y W : C, K Y ∧ L W ∧ Nonempty (S ≅ Y ⊗ W) := by
  have hS : fusionClosure k (K ⊔ L) S := by rw [hgen]; trivial
  have := IsLocallyFinite.hasKernels k C
  refine hS _ (IsThickMonoidal.isFusionSubcategory k _ (h := isThickMonoidal_products k K L h0))
    (fun Z hZ T _ f hf => ?_) S inferInstance (𝟙 S) (id_nonzero S)
  obtain ⟨r, hr⟩ := IsSemisimpleObject.exists_retraction (exists_bicone_simple k Z) hf
  rcases hZ with hZ | hZ
  · exact ⟨T, 𝟙_ C, K.prop_of_retract ⟨f, r, hr⟩ hZ, L.prop_unit, ⟨(ρ_ T).symm⟩⟩
  · exact ⟨𝟙_ C, T, K.prop_unit, L.prop_of_retract ⟨f, r, hr⟩ hZ, ⟨(λ_ T).symm⟩⟩

/-- **Müger's Proposition 7.7.**  If the fusion subcategories `K` and `L` of a braided fusion
category `C` commute, have only the unit in common and generate `C`, then `(X, Y) ↦ X ⊗ Y` exhibits
`C` as the product `K ⊠ L` and is braided for the direct product braiding. -/
theorem isDeligneProduct_and_isProdBraided (hKL : L ≤ centralizer K)
    (hgen : fusionClosure k (K ⊔ L) = ⊤) :
    IsDeligneProduct k (K.ι.prod L.ι ⋙ tensor C) ∧ IsProdBraided (K.ι.prod L.ι ⋙ tensor C) := by
  refine ⟨⟨?_, fun X X' Y Y' => ?_, fun Z => ?_⟩, isProdBraided_prod_comp_tensor K.ι L.ι fun X Y =>
    (hKL _ Y.property X.obj X.property).symm⟩
  · obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    exact Abelian.hasFiniteBiproducts
  · have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
    have := IsMultitensor.monoidalLinear (k := k) (C := C)
    exact ⟨(TensorProduct.congr (InducedCategory.homLinearEquiv (R := k))
      (InducedCategory.homLinearEquiv (R := k))).trans (LinearEquiv.ofBijective _
        (bijective_tensorHomLinear k K L h0 X.property X'.property Y.property Y'.property)),
      fun f g => rfl⟩
  · have := IsMultitensor.monoidalLinear (k := k) (C := C)
    exact exists_biproduct_tensor_of_objectProperty (fun Z => nonempty_decomposition_out k Z) K L
      (fun a => exists_iso_tensor k K L h0 hgen a.out) Z

end Checks.CommutingSubcategories
