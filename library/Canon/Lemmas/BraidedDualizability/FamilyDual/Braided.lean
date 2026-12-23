/-
Families of vector spaces as braided tensor categories, their products and the central algebras
given by exterior tensor products.
-/
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.Lemmas.BraidedDualizability.FamilyDual.Products
import Canon.PrTensor.Central

/-!
# Families of vector spaces as braided tensor categories

* `FamilyDual.famBr k S`: the families indexed by `S`, with the pointwise symmetry.
* `FamilyDual.famBrProduct`, `FamilyDual.famBrUnitRight`, `FamilyDual.famBrUnitLeft`: their
  products.
* `FamilyDual.famAlgebra P`: a braided cocontinuous bilinear functor `P` to families, from
  braided tensor categories the second of which is symmetric, as a central algebra, with the
  symmetry as half-braiding.
* `FamilyDual.famAlg f g`, `FamilyDual.famAlgRight f`, `FamilyDual.famAlgLeft g`: the families
  indexed by `K` as central algebras along maps `f : K → S` and `g : K → T` of index types.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory MonoidalCategory PrTensor Functor.LaxMonoidal

universe u

attribute [local instance] famPreadditive famLinear

/-- The braided tensor category of families of vector spaces indexed by `S`. -/
@[reducible]
noncomputable def famBr (k : Type u) [Field k] (S : Type u) : BrTensCat k where
  carrier := Fam k S
  isPrTensor := isPrTensor_fam

variable {k : Type u} [Field k] {R S T K : Type u}

/-- The double braidings of families are trivial. -/
theorem braiding_braiding_fam (X Y : Fam k S) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  funext fun s => SymmetricCategory.symmetry (X s) (Y s)

/-- The exterior tensor product is braided. -/
theorem isProdBraided_famTensor (p : R → S) (q : R → T) :
    TensorCat.IsProdBraided (famTensor (k := k) p q) := fun X X' Y Y' => funext fun r =>
  (TensorCat.tensor_braiding_iff (C := ModuleCat.{u} k)).2 SymmetricCategory.symmetry
    (X (p r)) (X' (p r)) (Y (q r)) (Y' (q r))

/-- The product with vector spaces on the right is braided. -/
theorem isProdBraided_famTensorRight (p : R → S) :
    TensorCat.IsProdBraided (famTensorRight (k := k) p) := fun X X' Y Y' => funext fun r =>
  (TensorCat.tensor_braiding_iff (C := ModuleCat.{u} k)).2 SymmetricCategory.symmetry
    (X (p r)) (X' (p r)) Y Y'

/-- The product with vector spaces on the left is braided. -/
theorem isProdBraided_famTensorLeft (q : R → T) :
    TensorCat.IsProdBraided (famTensorLeft (k := k) q) := fun X X' Y Y' => funext fun r =>
  (TensorCat.tensor_braiding_iff (C := ModuleCat.{u} k)).2 SymmetricCategory.symmetry
    X X' (Y (q r)) (Y' (q r))

/-- The families indexed by `R ≅ S × T` as a product of braided tensor categories. -/
@[reducible]
noncomputable def famBrProduct (e : R ≃ S × T) :
    BrTensCat.Product (famBr k S) (famBr k T) (famBr k R) where
  functor := famTensor (fun r => (e r).1) fun r => (e r).2
  monoidal := (inferInstance : (famTensor (fun r => (e r).1) fun r => (e r).2).Monoidal)
  isProdBraided := isProdBraided_famTensor _ _
  isDeligneKellyProduct := isDeligneKellyProduct_famTensor e

/-- The families indexed by `S` as a braided product with the vector spaces. -/
@[reducible]
noncomputable def famBrUnitRight (k : Type u) [Field k] (S : Type u) :
    BrTensCat.Product (famBr k S) (BrTensCat.vect k) (famBr k S) where
  functor := famTensorRight fun s => s
  monoidal := (inferInstance : (famTensorRight (k := k) fun s : S => s).Monoidal)
  isProdBraided := isProdBraided_famTensorRight _
  isDeligneKellyProduct := isDeligneKellyProduct_famTensorRight

/-- The families indexed by `S` as a braided product of the vector spaces with them. -/
@[reducible]
noncomputable def famBrUnitLeft (k : Type u) [Field k] (S : Type u) :
    BrTensCat.Product (BrTensCat.vect k) (famBr k S) (famBr k S) where
  functor := famTensorLeft fun s => s
  monoidal := (inferInstance : (famTensorLeft (k := k) fun s : S => s).Monoidal)
  isProdBraided := isProdBraided_famTensorLeft _
  isDeligneKellyProduct := isDeligneKellyProduct_famTensorLeft

/-- The product with vector spaces on the right is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_famTensorRight (p : R → S) :
    IsCocontinuousBilinear k (Functor.curry.obj (famTensorRight (k := k) p)) :=
  ⟨fun x => isCocontinuousLinear_of_eval fun r =>
      IsCocontinuousLinear.of_iso (F := tensorLeft (x (p r)))
        (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
          (Category.comp_id _).trans (Category.id_comp _).symm)
        ⟨inferInstance, inferInstance, inferInstance⟩,
    fun y => isCocontinuousLinear_of_eval fun r =>
      (isCocontinuousLinear_comp_tensorRight (isCocontinuousLinear_eval (p r)) y).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
          (Category.comp_id _).trans (Category.id_comp _).symm)⟩

/-- The product with vector spaces on the left is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_famTensorLeft (q : R → T) :
    IsCocontinuousBilinear k (Functor.curry.obj (famTensorLeft (k := k) q)) :=
  ⟨fun x => isCocontinuousLinear_of_eval fun r =>
      (isCocontinuousLinear_comp_tensorLeft (isCocontinuousLinear_eval (q r)) x).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
          (Category.comp_id _).trans (Category.id_comp _).symm),
    fun y => isCocontinuousLinear_of_eval fun r =>
      IsCocontinuousLinear.of_iso (F := tensorRight (y (q r)))
        (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
          (Category.comp_id _).trans (Category.id_comp _).symm)
        ⟨inferInstance, inferInstance,
          (isPrTensor_moduleCat k).preservesColimits_tensorRight (y (q r))⟩⟩

section Algebra

variable {A B : BrTensCat k} (P : A.carrier × B.carrier ⥤ Fam k K) [P.Monoidal]

/-- A braided functor to families is braided into the Drinfeld centre also for the reversed
braiding of its second, symmetric, variable. -/
theorem isProdBraided_comp_ofBraided (hP : TensorCat.IsProdBraided P)
    (hB : ∀ x y : B.carrier, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y)) :
    @TensorCat.IsProdBraided A.carrier _ _ _ B.carrier _ _ (reverseBraiding B.carrier)
      (Center (Fam k K)) _ _ _ (P ⋙ Center.ofBraided (Fam k K)) inferInstance := by
  let := PrTensorLemmas.ofBraidedBraided (Fam k K)
  intro x x' y y'
  have h : (β_ y' y).inv = (β_ y y').hom :=
    (cancel_epi (β_ y' y).hom).1 (by rw [Iso.hom_inv_id, hB])
  have := TensorCat.comp_braided_braiding P (Center.ofBraided (Fam k K)) hP x x' y y'
  rw [← h] at this
  exact this

/-- The families as a central algebra by a braided cocontinuous bilinear functor into them. -/
@[reducible]
noncomputable def famAlgebra (hP : TensorCat.IsProdBraided P)
    (hB : ∀ x y : B.carrier, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y))
    (hc : IsCocontinuousBilinear k (Functor.curry.obj P)) : CentralAlg A B where
  toTensCat := famTens k K
  functor := P ⋙ Center.ofBraided (Fam k K)
  monoidal := (inferInstance : (P ⋙ Center.ofBraided (Fam k K)).Monoidal)
  isProdBraided := isProdBraided_comp_ofBraided P hP hB
  isCocontinuousBilinear := hc

end Algebra

/-- The families indexed by `K` as a central algebra along maps `f` and `g` of index types. -/
@[reducible]
noncomputable def famAlg (f : K → S) (g : K → T) : CentralAlg (famBr k S) (famBr k T) :=
  famAlgebra (A := famBr k S) (B := famBr k T) (famTensor f g) (isProdBraided_famTensor f g)
    braiding_braiding_fam (isCocontinuousBilinear_famTensor f g)

/-- The families indexed by `K` as a central algebra to the vector spaces along `f`. -/
@[reducible]
noncomputable def famAlgRight (f : K → S) : CentralAlg (famBr k S) (BrTensCat.vect k) :=
  @famAlgebra k _ K (famBr k S) (BrTensCat.vect k) (famTensorRight f)
    (inferInstance : (famTensorRight (k := k) f).Monoidal)
    (isProdBraided_famTensorRight f) (SymmetricCategory.symmetry (C := ModuleCat.{u} k))
    (isCocontinuousBilinear_famTensorRight f)

/-- The families indexed by `K` as a central algebra from the vector spaces along `g`. -/
@[reducible]
noncomputable def famAlgLeft (g : K → T) : CentralAlg (BrTensCat.vect k) (famBr k T) :=
  @famAlgebra k _ K (BrTensCat.vect k) (famBr k T) (famTensorLeft g)
    (inferInstance : (famTensorLeft (k := k) g).Monoidal)
    (isProdBraided_famTensorLeft g) braiding_braiding_fam
    (isCocontinuousBilinear_famTensorLeft g)

end BraidedDualizability.FamilyDual
