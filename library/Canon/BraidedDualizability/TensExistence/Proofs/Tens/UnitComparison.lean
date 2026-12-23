/-
The unit comparisons are natural in functors out of vector spaces.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Exchange
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.ProductFunctor

/-!
# Unit comparisons and functors out of vector spaces

For a monoidal functor `w` out of vector spaces into `A`, the comparisons of products with
vector spaces commute with the labels of `A` restricted along `w` on either side.

* `BraidedDualizability.TensBridge.LabelData.leftUnitComparison_restrictLeft`,
  `leftUnitComparison_restrictRight`, `rightUnitComparison_restrictLeft`,
  `rightUnitComparison_restrictRight`.
-/

universe w v u

open CategoryTheory MonoidalCategory PrTensor

namespace BraidedDualizability.TensBridge.LabelData

variable {k : Type u} [Field k] {H : Type w} [Category.{v} H] [MonoidalCategory H]
  (L : LabelData k H) {A : TensCat k}

/-- The left comparison commutes with restriction on the left along `w`. -/
theorem leftUnitComparison_restrictLeft (w : (BrTensCat.vect k).toTensCat.carrier ⥤ A.carrier)
    [mw : w.Monoidal] (hw : IsCocontinuousLinear k w)
    (UV : TensCat.Product (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat
      (BrTensCat.vect k).toTensCat)
    (UA : TensCat.Product (BrTensCat.vect k).toTensCat A A) :
    (L.leftUnitComparison UV).hom ≫ L.hom (restrictLeft w hw (BimodCatB.regular A)) =
      L.hom (restrictLeft w hw (BimodCatB.regular A)) ≫ (L.leftUnitComparison UA).hom := by
  obtain ⟨G, mG, i, hG, hi⟩ :=
    exists_productFunctor UV UA (𝟭 (BrTensCat.vect k).toTensCat.carrier) (isCocontinuousLinear_id k)
      w hw
  obtain ⟨φ, hφ⟩ : ∃ φ : G ≅ w, NatTrans.IsMonoidal φ.hom :=
    @exists_iso_isMonoidal_of_vect _ _ A G w mG mw hG hw
  obtain ⟨e⟩ := nonempty_externalProduct_restrictLeft (BimodCatB.ExternalProduct.regular UA) UV
    (F₁ := 𝟭 (BrTensCat.vect k).toTensCat.carrier) (isCocontinuousLinear_id k) hw hG i
  exact L.leftUnitComparison_natural ((L.hom_restrictLeft_id _ _).trans (L.hom_regular _)) e
    ((L.hom_eq_iff _ _).2 (nonempty_equivalence_restrictLeft φ ⟨Bicategory.Equivalence.id _⟩))

/-- The left comparison commutes with restriction on the right along `w`. -/
theorem leftUnitComparison_restrictRight (w : (BrTensCat.vect k).toTensCat.carrier ⥤ A.carrier)
    [mw : w.Monoidal] (hw : IsCocontinuousLinear k w)
    (UV : TensCat.Product (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat
      (BrTensCat.vect k).toTensCat)
    (UA : TensCat.Product (BrTensCat.vect k).toTensCat A A) :
    (L.leftUnitComparison UA).hom ≫ L.hom (restrictRight w hw (BimodCatB.regular A)) =
      L.hom (restrictRight w hw (BimodCatB.regular A)) ≫ (L.leftUnitComparison UV).hom := by
  obtain ⟨G, mG, i, hG, hi⟩ :=
    exists_productFunctor UV UA (𝟭 (BrTensCat.vect k).toTensCat.carrier) (isCocontinuousLinear_id k)
      w hw
  obtain ⟨φ, hφ⟩ : ∃ φ : G ≅ w, NatTrans.IsMonoidal φ.hom :=
    @exists_iso_isMonoidal_of_vect _ _ A G w mG mw hG hw
  obtain ⟨e⟩ := nonempty_externalProduct_restrictRight (BimodCatB.ExternalProduct.regular UA) UV
    (F₁ := 𝟭 (BrTensCat.vect k).toTensCat.carrier) (isCocontinuousLinear_id k) hw hG i
  exact L.leftUnitComparison_natural ((L.hom_restrictRight_id _ _).trans (L.hom_regular _)) e
    ((L.hom_eq_iff _ _).2 (nonempty_equivalence_restrictRight φ ⟨Bicategory.Equivalence.id _⟩))

/-- The right comparison commutes with restriction on the left along `w`. -/
theorem rightUnitComparison_restrictLeft (w : (BrTensCat.vect k).toTensCat.carrier ⥤ A.carrier)
    [mw : w.Monoidal] (hw : IsCocontinuousLinear k w)
    (UV : TensCat.Product (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat
      (BrTensCat.vect k).toTensCat)
    (UA : TensCat.Product A (BrTensCat.vect k).toTensCat A) :
    (L.rightUnitComparison UV).hom ≫ L.hom (restrictLeft w hw (BimodCatB.regular A)) =
      L.hom (restrictLeft w hw (BimodCatB.regular A)) ≫ (L.rightUnitComparison UA).hom := by
  obtain ⟨G, mG, i, hG, hi⟩ :=
    exists_productFunctor UV UA w hw (𝟭 (BrTensCat.vect k).toTensCat.carrier)
      (isCocontinuousLinear_id k)
  obtain ⟨φ, hφ⟩ : ∃ φ : G ≅ w, NatTrans.IsMonoidal φ.hom :=
    @exists_iso_isMonoidal_of_vect _ _ A G w mG mw hG hw
  obtain ⟨e⟩ := nonempty_externalProduct_restrictLeft (BimodCatB.ExternalProduct.regular UA) UV
    hw (F₂ := 𝟭 (BrTensCat.vect k).toTensCat.carrier) (isCocontinuousLinear_id k) hG i
  exact L.rightUnitComparison_natural ((L.hom_restrictLeft_id _ _).trans (L.hom_regular _)) e
    ((L.hom_eq_iff _ _).2 (nonempty_equivalence_restrictLeft φ ⟨Bicategory.Equivalence.id _⟩))

/-- The right comparison commutes with restriction on the right along `w`. -/
theorem rightUnitComparison_restrictRight (w : (BrTensCat.vect k).toTensCat.carrier ⥤ A.carrier)
    [mw : w.Monoidal] (hw : IsCocontinuousLinear k w)
    (UV : TensCat.Product (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat
      (BrTensCat.vect k).toTensCat)
    (UA : TensCat.Product A (BrTensCat.vect k).toTensCat A) :
    (L.rightUnitComparison UA).hom ≫ L.hom (restrictRight w hw (BimodCatB.regular A)) =
      L.hom (restrictRight w hw (BimodCatB.regular A)) ≫ (L.rightUnitComparison UV).hom := by
  obtain ⟨G, mG, i, hG, hi⟩ :=
    exists_productFunctor UV UA w hw (𝟭 (BrTensCat.vect k).toTensCat.carrier)
      (isCocontinuousLinear_id k)
  obtain ⟨φ, hφ⟩ : ∃ φ : G ≅ w, NatTrans.IsMonoidal φ.hom :=
    @exists_iso_isMonoidal_of_vect _ _ A G w mG mw hG hw
  obtain ⟨e⟩ := nonempty_externalProduct_restrictRight (BimodCatB.ExternalProduct.regular UA) UV
    hw (F₂ := 𝟭 (BrTensCat.vect k).toTensCat.carrier) (isCocontinuousLinear_id k) hG i
  exact L.rightUnitComparison_natural ((L.hom_restrictRight_id _ _).trans (L.hom_regular _)) e
    ((L.hom_eq_iff _ _).2 (nonempty_equivalence_restrictRight φ ⟨Bicategory.Equivalence.id _⟩))

end BraidedDualizability.TensBridge.LabelData
