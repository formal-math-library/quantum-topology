import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.Monoidal

/-!
# Pairings of chain complexes

A chain map `X ⊗ Y ⟶ Z` is the same as a family of bilinear maps on homogeneous elements with
the Leibniz rule.

## Main definitions

* `FieldTheoryResults.BlobAction.pairing`: the bilinear map of a chain map out of a tensor product.
* `FieldTheoryResults.BlobAction.pairingHom`: the chain map of bilinear maps with the Leibniz rule.

## Main results

* `FieldTheoryResults.BlobAction.pairing_leibniz`.
-/

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

universe u

noncomputable section

namespace FieldTheoryResults.BlobAction

variable {R : Type u} [CommRing R] {X Y Z : ChainComplex (ModuleCat.{u} R) ℕ}

/-- The bilinear map on homogeneous elements of a chain map out of a tensor product. -/
def pairing (f : X ⊗ Y ⟶ Z) {p q n : ℕ} (h : p + q = n) : X.X p →ₗ[R] Y.X q →ₗ[R] Z.X n :=
  (TensorProduct.mk R (X.X p) (Y.X q)).compr₂
    ((f.f n).hom ∘ₗ (HomologicalComplex.ιTensorObj X Y p q n h).hom)

/-- The value of the pairing. -/
theorem pairing_apply (f : X ⊗ Y ⟶ Z) {p q n : ℕ} (h : p + q = n) (x : X.X p) (y : Y.X q) :
    pairing f h x y = f.f n ((HomologicalComplex.ιTensorObj X Y p q n h).hom (x ⊗ₜ y)) := rfl

/-- Chain maps out of a tensor product are equal if their pairings are. -/
theorem pairing_ext {f g : X ⊗ Y ⟶ Z}
    (H : ∀ {p q n : ℕ} (h : p + q = n) x y, pairing f h x y = pairing g h x y) : f = g := by
  ext n : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  exact fun x y => H h x y

/-- The differential of the tensor product on one summand. -/
theorem ι_tensor_d {p q n m : ℕ} (h : p + q = n) (hm : m + 1 = n) :
    HomologicalComplex.ιTensorObj X Y p q n h ≫ (X ⊗ Y).d n m =
      (if hp : p - 1 + q = m then
        (X.d p (p - 1) ▷ Y.X q) ≫ HomologicalComplex.ιTensorObj X Y (p - 1) q m hp else 0) +
      ((-1 : ℤ) ^ p) • (if hq : p + (q - 1) = m then
        (X.X p ◁ Y.d q (q - 1)) ≫ HomologicalComplex.ιTensorObj X Y p (q - 1) m hq else 0) := by
  refine (congrArg (_ ≫ ·) (HomologicalComplex.mapBifunctor.d_eq X Y (curriedTensor _)
    (.down ℕ) n m)).trans ?_
  rw [Preadditive.comp_add, HomologicalComplex.mapBifunctor.ι_D₁,
    HomologicalComplex.mapBifunctor.ι_D₂]
  congr 1
  · rcases p with _ | p
    · rw [HomologicalComplex.mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by simp),
        dif_neg (by omega)]
    · rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _
        (show (ComplexShape.down ℕ).Rel (p + 1) p from rfl) _ _
          (show p + q = m by omega), dif_pos (show p + 1 - 1 + q = m by omega)]
      exact one_smul _ _
  · rcases q with _ | q
    · rw [HomologicalComplex.mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ (by simp),
        dif_neg (by omega), smul_zero]
    · rw [HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ _
        (show (ComplexShape.down ℕ).Rel (q + 1) q from rfl) _
          (show p + q = m by omega), dif_pos (show p + (q + 1 - 1) = m by omega)]
      show ((-1 : ℤˣ) ^ p) • _ = _
      rw [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      rfl

/-- A pairing obeys the Leibniz rule. -/
theorem pairing_leibniz (f : X ⊗ Y ⟶ Z) {p q n m : ℕ} (h : p + q = n) (hm : m + 1 = n)
    (x : X.X p) (y : Y.X q) :
    (Z.d n m).hom (pairing f h x y) =
      (if hp : p - 1 + q = m then pairing f hp ((X.d p (p - 1)).hom x) y else 0) +
        (-1 : R) ^ p •
          (if hq : p + (q - 1) = m then pairing f hq x ((Y.d q (q - 1)).hom y) else 0) := by
  have e := congr(ModuleCat.Hom.hom ($(f.comm n m))
    ((HomologicalComplex.ιTensorObj X Y p q n h).hom (x ⊗ₜ y)))
  refine e.trans ?_
  have e2 := congr((f.f m).hom (ModuleCat.Hom.hom $(ι_tensor_d (X := X) (Y := Y) h hm) (x ⊗ₜ y)))
  refine e2.trans ?_
  rw [ModuleCat.hom_add, ModuleCat.hom_zsmul, LinearMap.add_apply, LinearMap.smul_apply, map_add,
    map_zsmul]
  congr 1
  · split_ifs
    · rfl
    · simp
  · rw [← Int.cast_smul_eq_zsmul R]
    congr 1
    · push_cast; rfl
    · split_ifs
      · rfl
      · simp

/-- The chain map of bilinear maps that obey the Leibniz rule. -/
def pairingHom (φ : ∀ {p q n : ℕ}, p + q = n → X.X p →ₗ[R] Y.X q →ₗ[R] Z.X n)
    (hφ : ∀ {p q n m : ℕ} (h : p + q = n) (_ : m + 1 = n) (x : X.X p) (y : Y.X q),
      (Z.d n m).hom (φ h x y) =
        (if hp : p - 1 + q = m then φ hp ((X.d p (p - 1)).hom x) y else 0) +
          (-1 : R) ^ p • (if hq : p + (q - 1) = m then φ hq x ((Y.d q (q - 1)).hom y) else 0)) :
    X ⊗ Y ⟶ Z where
  f n := HomologicalComplex.mapBifunctorDesc fun p q (h : p + q = n) =>
    ModuleCat.ofHom (TensorProduct.lift (φ h))
  comm' n m hnm := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    replace hnm : m + 1 = n := hnm
    rw [← Category.assoc, HomologicalComplex.ι_mapBifunctorDesc]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [show HomologicalComplex.ιMapBifunctor X Y (curriedTensor _) (.down ℕ) p q n h ≫
      (X ⊗ Y).d n m = _ from ι_tensor_d (X := X) (Y := Y) h hnm]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    refine (hφ h hnm x y).trans ?_
    have key : ∀ {p q : ℕ} (h : p + q = m) (x : X.X p) (y : Y.X q),
        (HomologicalComplex.mapBifunctorDesc (A := Z.X m) fun p q (h : p + q = m) =>
            ModuleCat.ofHom (TensorProduct.lift (φ h))).hom
          ((HomologicalComplex.ιTensorObj X Y p q m h).hom (x ⊗ₜ y)) = φ h x y := fun h x y => by
      exact congr(ModuleCat.Hom.hom $(HomologicalComplex.ι_mapBifunctorDesc
        (K₁ := X) (K₂ := Y) (F := curriedTensor (ModuleCat.{u} R)) (c := ComplexShape.down ℕ)
        (A := Z.X m) (fun p q (h : p + q = m) => ModuleCat.ofHom (TensorProduct.lift (φ h)))
        _ _ h) (x ⊗ₜ[R] y))
    simp only [Preadditive.add_comp, Preadditive.zsmul_comp, ModuleCat.hom_add,
      ModuleCat.hom_zsmul, LinearMap.add_apply, LinearMap.smul_apply]
    congr 1
    · split_ifs with hp
      · exact (key hp _ _).symm
      · simp
    · rw [← Int.cast_smul_eq_zsmul R]
      congr 1
      · push_cast; rfl
      · split_ifs with hq
        · exact (key hq _ _).symm
        · simp

/-- The pairing of the chain map of bilinear maps. -/
theorem pairing_pairingHom (φ : ∀ {p q n : ℕ}, p + q = n → X.X p →ₗ[R] Y.X q →ₗ[R] Z.X n) (hφ)
    {p q n : ℕ} (h : p + q = n) (x : X.X p) (y : Y.X q) :
    pairing (pairingHom φ hφ) h x y = φ h x y :=
  congr(ModuleCat.Hom.hom $(HomologicalComplex.ι_mapBifunctorDesc (K₁ := X) (K₂ := Y)
    (F := curriedTensor (ModuleCat.{u} R)) (c := ComplexShape.down ℕ) (A := Z.X n)
    (fun p q (h : p + q = n) => ModuleCat.ofHom (TensorProduct.lift (φ h))) _ _ h) (x ⊗ₜ[R] y))

/-- The pairing of a composite. -/
theorem pairing_comp {Z' : ChainComplex (ModuleCat.{u} R) ℕ} (f : X ⊗ Y ⟶ Z) (g : Z ⟶ Z')
    {p q n : ℕ} (h : p + q = n) (x : X.X p) (y : Y.X q) :
    pairing (f ≫ g) h x y = g.f n (pairing f h x y) := rfl

/-- The pairing after a tensor product of chain maps. -/
theorem pairing_tensorHom {X' Y' : ChainComplex (ModuleCat.{u} R) ℕ} (a : X' ⟶ X) (b : Y' ⟶ Y)
    (f : X ⊗ Y ⟶ Z) {p q n : ℕ} (h : p + q = n) (x : X'.X p) (y : Y'.X q) :
    pairing ((a ⊗ₘ b) ≫ f) h x y = pairing f h (a.f p x) (b.f q y) := by
  have e := congr((f.f n).hom (ModuleCat.Hom.hom $(HomologicalComplex.ι_mapBifunctorMap a b
    (curriedTensor (ModuleCat.{u} R)) (.down ℕ) p q n h) (x ⊗ₜ y)))
  exact e

/-- The pairing after a left whiskering. -/
theorem pairing_whiskerLeft {Y' : ChainComplex (ModuleCat.{u} R) ℕ} (b : Y' ⟶ Y)
    (f : X ⊗ Y ⟶ Z) {p q n : ℕ} (h : p + q = n) (x : X.X p) (y : Y'.X q) :
    pairing (X ◁ b ≫ f) h x y = pairing f h x (b.f q y) := by
  rw [← id_tensorHom, pairing_tensorHom]
  rfl

end FieldTheoryResults.BlobAction

end
