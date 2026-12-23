import Canon.Lemmas.DeligneProduct.TensorHom
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The tensor product functor on a pair of full subcategories

Let `C` be a monoidal linear category over a field `k` in which every object is a finite direct
sum of members of a Hom-orthogonal family `S` of nonzero objects with scalar endomorphisms
(split simple objects), the unit object being one of them.  Let `K` and `L` be classes of
objects, closed under direct summands, whose only common member of the family is the unit.
For the functor `(X, Y) ↦ X ⊗ Y` from the product of the full subcategories on `K` and `L`
to `C` this file proves, over Mathlib alone:

* `CategoryTheory.exists_homEquiv_tensor_of_objectProperty`: the tensor product of morphisms
  is a linear isomorphism `(X ⟶ X') ⊗ (Y ⟶ Y') ≃ (X ⊗ Y ⟶ X' ⊗ Y')`, provided `K` and `L`
  contain suitable right duals and tensor products;
* `CategoryTheory.exists_biproduct_tensor_of_objectProperty`: every object of `C` is a finite
  direct sum of objects `X ⊗ Y`, provided every member of the family is one.

These are the two clauses by which Müger's factorization theorems say that `C` is the product
of the two subcategories.
-/

namespace CategoryTheory

open MonoidalCategory TensorProduct Limits Semisimple

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {I : Type w} {S : I → C}

/-- Let every object be a finite direct sum of members of a Hom-orthogonal family `S` of
nonzero objects with scalar endomorphisms, with `S i₀` the unit object, and let `K` and `L` be
classes of objects closed under retracts whose only common member of the family is `S i₀`.
If `X'd` is a right dual of `X'` with `X'd ⊗ X` in `K` and `Yd` is a right dual of `Y` with
`Y' ⊗ Yd` in `L`, the tensor product of morphisms is a bijection from
`(X ⟶ X') ⊗ (Y ⟶ Y')` onto the morphisms `X ⊗ Y ⟶ X' ⊗ Y'`. -/
theorem tensorHomLinear_bijective_of_objectProperty
    (o : HomOrthogonal S) (hs : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i))
    (h0 : ∀ i, 𝟙 (S i) ≠ 0) {i₀ : I} (e : S i₀ ≅ 𝟙_ C)
    (hdec : ∀ Z : C, Nonempty (Decomposition S Z))
    (K L : ObjectProperty C) [K.IsStableUnderRetracts] [L.IsStableUnderRetracts]
    (hKL : ∀ i, K (S i) → L (S i) → i = i₀)
    (X X' Y Y' X'd Yd : C) [ExactPairing X' X'd] [ExactPairing Y Yd]
    (hA : K (X'd ⊗ X)) (hB : L (Y' ⊗ Yd)) :
    Function.Bijective (tensorHomLinear k X X' Y Y') := by
  obtain ⟨DA⟩ := hdec (X'd ⊗ X)
  obtain ⟨DB⟩ := hdec (Y' ⊗ Yd)
  refine tensorHomLinear_bijective_of_decomposition X X' Y Y' X'd Yd o hs h0 e DA DB
    fun j j' hjj => hKL _ ?_ ?_
  · exact K.prop_of_retract ⟨DA.ι j, DA.π j, DA.ι_π j⟩ hA
  · rw [hjj]
    exact L.prop_of_retract ⟨DB.ι j', DB.π j', DB.ι_π j'⟩ hB

/-- **The tensor product functor is an isomorphism on tensor products of morphism spaces.**
In the situation of `tensorHomLinear_bijective_of_objectProperty`, suppose that for all `X`,
`X'` in `K` some right dual `X'd` of `X'` has `X'd ⊗ X` in `K`, and that for all `Y`, `Y'` in
`L` some right dual `Yd` of `Y` has `Y' ⊗ Yd` in `L`.  Then the functor `(X, Y) ↦ X ⊗ Y` on
the product of the full subcategories on `K` and `L` induces linear isomorphisms
`(X ⟶ X') ⊗ (Y ⟶ Y') ≃ (X ⊗ Y ⟶ X' ⊗ Y')`. -/
theorem exists_homEquiv_tensor_of_objectProperty
    (o : HomOrthogonal S) (hs : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i))
    (h0 : ∀ i, 𝟙 (S i) ≠ 0) {i₀ : I} (e : S i₀ ≅ 𝟙_ C)
    (hdec : ∀ Z : C, Nonempty (Decomposition S Z))
    (K L : ObjectProperty C) [K.IsStableUnderRetracts] [L.IsStableUnderRetracts]
    (hKL : ∀ i, K (S i) → L (S i) → i = i₀)
    (hK : ∀ X X' : C, K X → K X' → ∃ X'd : C, Nonempty (ExactPairing X' X'd) ∧ K (X'd ⊗ X))
    (hL : ∀ Y Y' : C, L Y → L Y' → ∃ Yd : C, Nonempty (ExactPairing Y Yd) ∧ L (Y' ⊗ Yd))
    (X X' : K.FullSubcategory) (Y Y' : L.FullSubcategory) :
    ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k]
        (((K.ι.prod L.ι) ⋙ tensor C).obj (X, Y) ⟶ ((K.ι.prod L.ι) ⋙ tensor C).obj (X', Y')),
      ∀ (f : X ⟶ X') (g : Y ⟶ Y'),
        e (f ⊗ₜ[k] g) = ((K.ι.prod L.ι) ⋙ tensor C).map (Prod.mkHom f g) := by
  obtain ⟨X'd, ⟨pX⟩, hA⟩ := hK X.obj X'.obj X.property X'.property
  obtain ⟨Yd, ⟨pY⟩, hB⟩ := hL Y.obj Y'.obj Y.property Y'.property
  have hbij := tensorHomLinear_bijective_of_objectProperty o hs h0 e hdec K L hKL
    X.obj X'.obj Y.obj Y'.obj X'd Yd hA hB
  refine ⟨(TensorProduct.congr (InducedCategory.homLinearEquiv (R := k))
    (InducedCategory.homLinearEquiv (R := k))).trans
      (LinearEquiv.ofBijective (tensorHomLinear k X.obj X'.obj Y.obj Y'.obj) hbij), fun f g => ?_⟩
  rfl

omit [MonoidalPreadditive C] in
/-- **Every object is a direct sum of tensor products.**  If every object of `C` is a finite
direct sum of members of a family `S`, and every member of the family is isomorphic to
`X ⊗ Y` for some `X` in `K` and `Y` in `L`, then every object of `C` is a finite direct sum
of values of the functor `(X, Y) ↦ X ⊗ Y` on the product of the full subcategories on `K`
and `L`. -/
theorem exists_biproduct_tensor_of_objectProperty
    (hdec : ∀ Z : C, Nonempty (Decomposition S Z)) (K L : ObjectProperty C)
    (hgen : ∀ i, ∃ X Y : C, K X ∧ L Y ∧ Nonempty (S i ≅ X ⊗ Y)) (Z : C) :
    ∃ (n : ℕ) (X : Fin n → K.FullSubcategory) (Y : Fin n → L.FullSubcategory)
      (b : Bicone fun i => ((K.ι.prod L.ι) ⋙ tensor C).obj (X i, Y i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z) := by
  classical
  obtain ⟨D⟩ := hdec Z
  choose X Y hX hY φ using hgen
  let b : Bicone fun j : Fin D.n =>
      ((K.ι.prod L.ι) ⋙ tensor C).obj ((⟨X (D.idx j), hX _⟩ : K.FullSubcategory),
        (⟨Y (D.idx j), hY _⟩ : L.FullSubcategory)) :=
    { pt := Z
      π := fun j => D.π j ≫ (φ (D.idx j)).some.hom
      ι := fun j => (φ (D.idx j)).some.inv ≫ D.ι j
      ι_π := fun j j' => by
        by_cases hj : j = j'
        · subst hj
          rw [dif_pos rfl, eqToHom_refl, Category.assoc, ← Category.assoc (D.ι j), D.ι_π,
            Category.id_comp, Iso.inv_hom_id]
        · rw [dif_neg hj, Category.assoc, ← Category.assoc (D.ι j), D.ι_π_ne j j' hj,
            zero_comp, comp_zero] }
  refine ⟨D.n, fun j => ⟨X (D.idx j), hX _⟩, fun j => ⟨Y (D.idx j), hY _⟩, b,
    ⟨isBilimitOfTotal b ?_⟩, ⟨Iso.refl _⟩⟩
  simp only [b, Category.assoc, Iso.hom_inv_id_assoc]
  exact D.total

end CategoryTheory
