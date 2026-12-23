/-
Charts of a product with an affine scheme.
-/
import Canon.ClassicalLanglands.Torsor
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.OpenPair
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points

/-!
# Affine charts of the product with an affine scheme

A map `ι : Spec A → X` over `k` gives the map `Spec (R ⊗ A) → X × Spec R`, the base change of `ι`
along the projection. Two charts forming an open pair with affine intersection give an open pair
of the product, whose intersection is the spectrum of the tensor product.

## Main definitions

* `AlgebraicGeometry.prodChart`: the chart of the product.

## Main results

* `AlgebraicGeometry.isPullback_prodChart`: it is the base change of the chart.
* `AlgebraicGeometry.isOpenPair_prodChart`, `AlgebraicGeometry.isPullback_prodChart_inter`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open BeilinsonDrinfeldGrassmannian
open scoped TensorProduct

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {A A₀ A₁ : Type u} [CommRing A] [Algebra k A] [CommRing A₀] [Algebra k A₀] [CommRing A₁]
  [Algebra k A₁]

/-- The map `Spec (R ⊗ A) ⟶ X × Spec R` of a chart `Spec A ⟶ X`. -/
def prodChart (ι : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X) (R : Type u) [CommRing R]
    [Algebra k R] :
    (Spec (.of (R ⊗[k] A))).asOver (Spec (.of k)) ⟶ X ⊗ (Spec (.of R)).asOver (Spec (.of k)) :=
  lift (algHomEquivSpec Algebra.TensorProduct.includeRight ≫ ι)
    (algHomEquivSpec Algebra.TensorProduct.includeLeft)

variable (ι : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X)
  (ι₀ : (Spec (.of A₀)).asOver (Spec (.of k)) ⟶ X)
  (ι₁ : (Spec (.of A₁)).asOver (Spec (.of k)) ⟶ X)
  (R : Type u) [CommRing R] [Algebra k R]

/-- The chart over the curve. -/
@[reassoc (attr := simp)]
theorem prodChart_fst :
    prodChart ι R ≫ fst _ _ = algHomEquivSpec Algebra.TensorProduct.includeRight ≫ ι :=
  lift_fst _ _

/-- The chart over the parameter. -/
@[reassoc (attr := simp)]
theorem prodChart_snd :
    prodChart ι R ≫ snd _ _ = algHomEquivSpec Algebra.TensorProduct.includeLeft :=
  lift_snd _ _

/-- The chart of the product is the base change of the chart. -/
theorem isPullback_prodChart :
    IsPullback (prodChart ι R) (algHomEquivSpec Algebra.TensorProduct.includeRight)
      (fst X ((Spec (.of R)).asOver (Spec (.of k)))) ι :=
  (isPullback_map_fst ι ((Spec (.of R)).asOver (Spec (.of k)))).of_iso'
    (specTensorIso R A ≪≫ β_ _ _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by apply CartesianMonoidalCategory.hom_ext <;> simp)
    (by simp) (by simp) (by simp)

variable {ι ι₀ ι₁} {R}

/-- Charts of the product are natural in the chart and the parameter. -/
theorem algHomEquivSpec_map_prodChart {R' : Type u} [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
    {g : A₀ →ₐ[k] A} (h : algHomEquivSpec g ≫ ι₀ = ι) :
    algHomEquivSpec (Algebra.TensorProduct.map f g) ≫ prodChart ι₀ R =
      prodChart ι R' ≫ (X ◁ algHomEquivSpec f) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, prodChart_fst, whiskerLeft_fst, prodChart_fst, ← h,
      ← Category.assoc, ← Category.assoc, ← algHomEquivSpec_comp, ← algHomEquivSpec_comp,
      Algebra.TensorProduct.map_comp_includeRight]
  · rw [Category.assoc, Category.assoc, prodChart_snd, whiskerLeft_snd, prodChart_snd_assoc,
      ← algHomEquivSpec_comp, ← algHomEquivSpec_comp, Algebra.TensorProduct.map_comp_includeLeft]

variable (R)

/-- An open pair of charts gives one on the product. -/
theorem isOpenPair_prodChart (h : IsOpenPair ι₀ ι₁) :
    IsOpenPair (prodChart ι₀ R) (prodChart ι₁ R) :=
  h.of_isPullback (isPullback_prodChart ι₀ R) (isPullback_prodChart ι₁ R)

/-- The charts of the product meet in the chart of the intersection. -/
theorem isPullback_prodChart_inter {i₀ : A₀ →ₐ[k] A} {i₁ : A₁ →ₐ[k] A}
    (hD : IsPullback (algHomEquivSpec i₀) (algHomEquivSpec i₁) ι₀ ι₁) :
    IsPullback (algHomEquivSpec (Algebra.TensorProduct.map (AlgHom.id k R) i₀))
      (algHomEquivSpec (Algebra.TensorProduct.map (AlgHom.id k R) i₁))
      (prodChart ι₀ R) (prodChart ι₁ R) := by
  have e₀ : algHomEquivSpec (Algebra.TensorProduct.map (AlgHom.id k R) i₀) ≫ prodChart ι₀ R =
      prodChart (algHomEquivSpec i₀ ≫ ι₀) R := by
    rw [algHomEquivSpec_map_prodChart _ rfl, algHomEquivSpec_id, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  have e₁ : algHomEquivSpec (Algebra.TensorProduct.map (AlgHom.id k R) i₁) ≫ prodChart ι₁ R =
      prodChart (algHomEquivSpec i₁ ≫ ι₁) R := by
    rw [algHomEquivSpec_map_prodChart _ rfl, algHomEquivSpec_id, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  have hA : IsPullback (algHomEquivSpec (Algebra.TensorProduct.map (AlgHom.id k R) i₀))
      (algHomEquivSpec Algebra.TensorProduct.includeRight)
      (algHomEquivSpec Algebra.TensorProduct.includeRight) (algHomEquivSpec i₀) :=
    IsPullback.of_right (by rw [e₀]; exact isPullback_prodChart (algHomEquivSpec i₀ ≫ ι₀) R)
      (by rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp,
        Algebra.TensorProduct.map_comp_includeRight])
      (isPullback_prodChart ι₀ R)
  refine IsPullback.of_bot ?_ (by rw [e₀, e₁, hD.w]) (isPullback_prodChart ι₁ R)
  rw [prodChart_fst, ← algHomEquivSpec_comp, Algebra.TensorProduct.map_comp_includeRight,
    algHomEquivSpec_comp]
  exact hA.paste_vert hD

end AlgebraicGeometry
