/-
Points of affine schemes over an affine base with values in affine schemes.
-/
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Affine points of affine schemes over a ring

Maps `Spec T → Spec A` over `Spec k` are the `k`-algebra maps `A → T`, compatibly with
composition and products; for a Hopf algebra `H` the product of points is convolution.

## Main definitions

* `AlgebraicGeometry.algHomEquivSpec`: algebra maps as maps of spectra over the base.
* `AlgebraicGeometry.specTensorIso`: the product of two affine schemes.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory WithConv Limits
open scoped TensorProduct
open scoped MonObj

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k] {A B C T : Type u} [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] [CommRing C] [Algebra k C] [CommRing T] [Algebra k T]

/-- Algebra maps `A → T` are the maps `Spec T → Spec A` over `Spec k`. -/
def algHomEquivSpec : (A →ₐ[k] T) ≃
    ((Spec (.of T)).asOver (Spec (.of k)) ⟶ (Spec (.of A)).asOver (Spec (.of k))) where
  toFun f := (Spec.map (CommRingCat.ofHom f.toRingHom)).asOver _
  invFun f := ⟨(Spec.preimage f.left).hom, by
    suffices CommRingCat.ofHom (algebraMap k A) ≫ Spec.preimage f.left =
      CommRingCat.ofHom (algebraMap k T) from fun r ↦ congr($this r)
    apply Spec.map_injective
    refine (Spec.map_comp _ _).trans ((congrArg (· ≫ _) (Spec.map_preimage _)).trans ?_)
    exact Over.w f⟩
  left_inv f := by
    apply AlgHom.coe_ringHom_injective
    simp
  right_inv f := Over.OverMorphism.ext (Spec.map_preimage _)

/-- The map of spectra of an algebra map. -/
theorem algHomEquivSpec_left (f : A →ₐ[k] T) :
    (algHomEquivSpec f).left = Spec.map (CommRingCat.ofHom f.toRingHom) :=
  rfl

/-- The identity corresponds to the identity. -/
@[simp]
theorem algHomEquivSpec_id : algHomEquivSpec (AlgHom.id k A) = 𝟙 _ :=
  Over.OverMorphism.ext (Spec.map_id _)

/-- Composition of algebra maps is composition in the other order. -/
@[reassoc]
theorem algHomEquivSpec_comp (g : B →ₐ[k] T) (f : A →ₐ[k] B) :
    algHomEquivSpec (g.comp f) = algHomEquivSpec g ≫ algHomEquivSpec f :=
  Over.OverMorphism.ext (Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom))

/-- The map from the spectrum of a tensor product to the product of the spectra. -/
def specTensorHom (A B : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] :
    (Spec (.of (A ⊗[k] B))).asOver (Spec (.of k)) ⟶
      (Spec (.of A)).asOver (Spec (.of k)) ⊗ (Spec (.of B)).asOver (Spec (.of k)) :=
  lift (algHomEquivSpec Algebra.TensorProduct.includeLeft)
    (algHomEquivSpec Algebra.TensorProduct.includeRight)

/-- On schemes it is the inverse of the comparison for fibre products of spectra. -/
theorem specTensorHom_left :
    (specTensorHom (k := k) A B).left = (pullbackSpecIso k A B).inv := by
  apply pullback.hom_ext
  · exact (congrArg (·.left) (lift_fst (algHomEquivSpec (Algebra.TensorProduct.includeLeft :
      A →ₐ[k] A ⊗[k] B)) _)).trans (pullbackSpecIso_inv_fst k A B).symm
  · exact (congrArg (·.left) (lift_snd (algHomEquivSpec (Algebra.TensorProduct.includeLeft :
      A →ₐ[k] A ⊗[k] B)) (algHomEquivSpec Algebra.TensorProduct.includeRight))).trans
        (pullbackSpecIso_inv_snd k A B).symm

instance isIso_specTensorHom : IsIso (specTensorHom (k := k) A B) := by
  have : IsIso ((Over.forget _).map (specTensorHom (k := k) A B)) := by
    rw [Over.forget_map, specTensorHom_left]
    exact Iso.isIso_inv _
  exact isIso_of_reflects_iso _ (Over.forget _)

/-- **The product of two affine schemes is the spectrum of the tensor product.** -/
def specTensorIso (A B : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] :
    (Spec (.of (A ⊗[k] B))).asOver (Spec (.of k)) ≅
      (Spec (.of A)).asOver (Spec (.of k)) ⊗ (Spec (.of B)).asOver (Spec (.of k)) :=
  asIso (specTensorHom A B)

/-- The projection of the tensor product to the first factor. -/
@[reassoc (attr := simp)]
theorem specTensorIso_hom_fst :
    (specTensorIso (k := k) A B).hom ≫ fst _ _ =
      algHomEquivSpec Algebra.TensorProduct.includeLeft :=
  lift_fst _ _

/-- The projection of the tensor product to the second factor. -/
@[reassoc (attr := simp)]
theorem specTensorIso_hom_snd :
    (specTensorIso (k := k) A B).hom ≫ snd _ _ =
      algHomEquivSpec Algebra.TensorProduct.includeRight :=
  lift_snd _ _

/-- The first factor through the inverse comparison. -/
@[reassoc (attr := simp)]
theorem specTensorIso_inv_includeLeft :
    (specTensorIso (k := k) A B).inv ≫ algHomEquivSpec Algebra.TensorProduct.includeLeft =
      fst _ _ := by
  rw [← specTensorIso_hom_fst, Iso.inv_hom_id_assoc]

/-- The second factor through the inverse comparison. -/
@[reassoc (attr := simp)]
theorem specTensorIso_inv_includeRight :
    (specTensorIso (k := k) A B).inv ≫ algHomEquivSpec Algebra.TensorProduct.includeRight =
      snd _ _ := by
  rw [← specTensorIso_hom_snd, Iso.inv_hom_id_assoc]

/-- A pair of affine points as a point of the tensor product. -/
theorem algHomEquivSpec_lift_comp_specTensorIso (x : A →ₐ[k] T) (y : B →ₐ[k] T) :
    algHomEquivSpec (Algebra.TensorProduct.lift x y fun _ _ ↦ Commute.all _ _) ≫
      (specTensorIso A B).hom = lift (algHomEquivSpec x) (algHomEquivSpec y) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, specTensorIso_hom_fst, lift_fst, ← algHomEquivSpec_comp]
    congr 1
    ext a
    simp
  · rw [Category.assoc, specTensorIso_hom_snd, lift_snd, ← algHomEquivSpec_comp]
    congr 1
    ext a
    simp

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The unit point. -/
theorem algHomEquivSpec_one :
    algHomEquivSpec (1 : WithConv (H →ₐ[k] T)).ofConv =
      (1 : (Spec (.of T)).asOver (Spec (.of k)) ⟶ (Spec (.of H)).asOver (Spec (.of k))) :=
  map_one (Spec.mapMulEquiv (R := k) (S := H) (T := T))

/-- The product of points is convolution. -/
theorem algHomEquivSpec_mul (g g' : WithConv (H →ₐ[k] T)) :
    algHomEquivSpec (g * g').ofConv =
      algHomEquivSpec g.ofConv * algHomEquivSpec g'.ofConv :=
  map_mul (Spec.mapMulEquiv (R := k) (S := H) (T := T)) g g'

end AlgebraicGeometry
