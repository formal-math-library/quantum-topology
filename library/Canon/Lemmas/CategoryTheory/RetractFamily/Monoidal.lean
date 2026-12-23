/-
The monoidal equivalence between two linear monoidal categories, each generated under finite
direct sums and retracts by a family of objects closed under the tensor product, that is
induced by an isomorphism between the full subcategories on the two families respecting the
tensor products.
-/
import Canon.Lemmas.CategoryTheory.RetractFamily.Functor
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The monoidal equivalence induced by an isomorphism of generating families

* `CategoryTheory.MonoidalFamily C mul one`: a family of objects of a monoidal category,
  indexed by a set with a binary operation `mul` and an element `one`, with isomorphisms
  `obj m ⊗ obj n ≅ obj (mul m n)` and `𝟙 ≅ obj one`. Tensor products of morphisms between
  members, the associators and the unitors of members become morphisms between members:
  `tensorHom`, `assoc`, `leftUnit`, `rightUnit`.
* `CategoryTheory.MonoidalFamilyHom k P P'`: a linear functor between the full subcategories
  on two such families, with the same index set and operation, that respects these four.
* `RetractPres.tensor`, `RetractPres.unit`: presentations of tensor products and of the unit
  object; tensor products, associators and unitors of corresponding objects correspond.
* `MonoidalFamilyHom.exists_monoidal_equivalence`: if both families generate their
  categories under finite direct sums and retracts and the maps are bijective, there is a linear monoidal equivalence
  between the categories that carries each member of the first family to the member of the
  second with the same index, up to isomorphism.
-/

namespace CategoryTheory

open MonoidalCategory Limits

universe w v u v' u' uM

/-- A family of objects of a monoidal category that is closed under the tensor product up to
given isomorphisms: the index set has a binary operation `mul` and an element `one`, with
isomorphisms `obj m ⊗ obj n ≅ obj (mul m n)` and `𝟙 ≅ obj one`. Nothing is asked of the
operation or of the isomorphisms. -/
structure MonoidalFamily (C : Type u) [Category.{v} C] [MonoidalCategory C] {M : Type uM}
    (mul : M → M → M) (one : M) where
  /-- The member with a given index. -/
  obj : M → C
  /-- The tensor product of two members is a member. -/
  μ : ∀ m n, obj m ⊗ obj n ≅ obj (mul m n)
  /-- The unit object is a member. -/
  ε : 𝟙_ C ≅ obj one

namespace MonoidalFamily

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type uM} {mul : M → M → M}
  {one : M} (P : MonoidalFamily C mul one)

/-- The tensor product of two morphisms between members, as a morphism between members. -/
def tensorHom {m m' n n' : M} (f : P.obj m ⟶ P.obj m') (g : P.obj n ⟶ P.obj n') :
    P.obj (mul m n) ⟶ P.obj (mul m' n') :=
  (P.μ m n).inv ≫ (f ⊗ₘ g) ≫ (P.μ m' n').hom

/-- The associator of three members, as a morphism between members. -/
def assoc (m n l : M) : P.obj (mul (mul m n) l) ⟶ P.obj (mul m (mul n l)) :=
  (P.μ (mul m n) l).inv ≫ (P.μ m n).inv ▷ P.obj l ≫ (α_ (P.obj m) (P.obj n) (P.obj l)).hom ≫
    P.obj m ◁ (P.μ n l).hom ≫ (P.μ m (mul n l)).hom

/-- The left unitor of a member, as a morphism between members. -/
def leftUnit (m : M) : P.obj (mul one m) ⟶ P.obj m :=
  (P.μ one m).inv ≫ P.ε.inv ▷ P.obj m ≫ (λ_ (P.obj m)).hom

/-- The right unitor of a member, as a morphism between members. -/
def rightUnit (m : M) : P.obj (mul m one) ⟶ P.obj m :=
  (P.μ m one).inv ≫ P.obj m ◁ P.ε.inv ≫ (ρ_ (P.obj m)).hom

end MonoidalFamily

/-- A linear functor between the full subcategories on two families of objects closed under the
tensor product, in two linear monoidal categories: a functor of the full subcategories
that respects tensor products of morphisms, associators and unitors. -/
structure MonoidalFamilyHom (k : Type w) [CommRing k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] {C' : Type u'} [Category.{v'} C']
    [Preadditive C'] [Linear k C'] [MonoidalCategory C'] {M : Type uM} {mul : M → M → M}
    {one : M} (P : MonoidalFamily C mul one) (P' : MonoidalFamily C' mul one)
    extends FamilyHom k P.obj P'.obj where
  map_tensorHom : ∀ {m m' n n' : M} (f : P.obj m ⟶ P.obj m') (g : P.obj n ⟶ P.obj n'),
    hom _ _ (P.tensorHom f g) = P'.tensorHom (hom _ _ f) (hom _ _ g)
  map_assoc : ∀ m n l, hom _ _ (P.assoc m n l) = P'.assoc m n l
  map_leftUnit : ∀ m, hom _ _ (P.leftUnit m) = P'.leftUnit m
  map_rightUnit : ∀ m, hom _ _ (P.rightUnit m) = P'.rightUnit m

section Tensor

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {M : Type uM} {mul : M → M → M} {one : M}
  (P : MonoidalFamily C mul one) {I J K I₂ J₂ : Type} [Fintype I] [Fintype J] [Fintype K]
  [Fintype I₂] [Fintype J₂] {d : I → M} {e : J → M} {c : K → M} {d₂ : I₂ → M} {e₂ : J₂ → M}
  {Y Z W Y₂ Z₂ : C}

namespace RetractPres

/-- The tensor product of two presentations: the summands are indexed by the pairs of
summands, the pair `(i, j)` carrying the member with index `mul (d i) (e j)`. -/
def tensor (p : RetractPres P.obj d Y) (q : RetractPres P.obj e Z) :
    RetractPres P.obj (fun x : I × J => mul (d x.1) (e x.2)) (Y ⊗ Z) where
  s x := (p.s x.1 ⊗ₘ q.s x.2) ≫ (P.μ (d x.1) (e x.2)).hom
  r x := (P.μ (d x.1) (e x.2)).inv ≫ (p.r x.1 ⊗ₘ q.r x.2)
  sum_s_r := by
    have h1 : ∀ x : I × J, ((p.s x.1 ⊗ₘ q.s x.2) ≫ (P.μ (d x.1) (e x.2)).hom) ≫
        (P.μ (d x.1) (e x.2)).inv ≫ (p.r x.1 ⊗ₘ q.r x.2) =
        (p.s x.1 ≫ p.r x.1) ⊗ₘ (q.s x.2 ≫ q.r x.2) := by
      intro x
      rw [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom]
    simp only [h1]
    rw [Fintype.sum_prod_type]
    simp only [← tensor_sum]
    rw [← sum_tensor, p.sum_s_r, q.sum_s_r, id_tensorHom_id]

/-- The presentation of the unit object by the member with index `one`. -/
def unit : RetractPres P.obj (fun _ : Unit => one) (𝟙_ C) where
  s _ := P.ε.hom
  r _ := P.ε.inv
  sum_s_r := by simp

/-- The matrix of a tensor product of morphisms is formed by the tensor products of the
entries. -/
theorem entry_tensor (p : RetractPres P.obj d Y) (q : RetractPres P.obj e Z)
    (p₂ : RetractPres P.obj d₂ Y₂) (q₂ : RetractPres P.obj e₂ Z₂) (f : Y ⟶ Z) (g : Y₂ ⟶ Z₂)
    (x : I × I₂) (y : J × J₂) :
    (p.tensor P p₂).entry (q.tensor P q₂) (f ⊗ₘ g) x y =
      P.tensorHom (p.entry q f x.1 y.1) (p₂.entry q₂ g x.2 y.2) := by
  simp only [entry, tensor, MonoidalFamily.tensorHom, Category.assoc,
    tensorHom_comp_tensorHom_assoc]

/-- The matrix of an associator: its entries are the associators of the members followed by
the tensor products of the entries of the three idempotent matrices. -/
theorem entry_associator (p : RetractPres P.obj d Y) (q : RetractPres P.obj e Z)
    (h : RetractPres P.obj c W) (x : (I × J) × K) (y : I × (J × K)) :
    ((p.tensor P q).tensor P h).entry (p.tensor P (q.tensor P h)) (α_ Y Z W).hom x y =
      P.assoc (d x.1.1) (e x.1.2) (c x.2) ≫
        P.tensorHom (p.entry p (𝟙 Y) x.1.1 y.1)
          (P.tensorHom (q.entry q (𝟙 Z) x.1.2 y.2.1) (h.entry h (𝟙 W) x.2 y.2.2)) := by
  have h1 : ((P.μ (d x.1.1) (e x.1.2)).inv ≫ (p.r x.1.1 ⊗ₘ q.r x.1.2)) ⊗ₘ h.r x.2 =
      (P.μ (d x.1.1) (e x.1.2)).inv ▷ P.obj (c x.2) ≫
        ((p.r x.1.1 ⊗ₘ q.r x.1.2) ⊗ₘ h.r x.2) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have h2 : p.s y.1 ⊗ₘ ((q.s y.2.1 ⊗ₘ h.s y.2.2) ≫ (P.μ (e y.2.1) (c y.2.2)).hom) =
      (p.s y.1 ⊗ₘ (q.s y.2.1 ⊗ₘ h.s y.2.2)) ≫
        P.obj (d y.1) ◁ (P.μ (e y.2.1) (c y.2.2)).hom := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have h3 : P.obj (d x.1.1) ◁ (P.μ (e x.1.2) (c x.2)).hom ≫
      (P.μ (d x.1.1) (mul (e x.1.2) (c x.2))).hom ≫
      (P.μ (d x.1.1) (mul (e x.1.2) (c x.2))).inv ≫
      ((p.r x.1.1 ≫ p.s y.1) ⊗ₘ ((P.μ (e x.1.2) (c x.2)).inv ≫
        ((q.r x.1.2 ≫ q.s y.2.1) ⊗ₘ (h.r x.2 ≫ h.s y.2.2)) ≫
          (P.μ (e y.2.1) (c y.2.2)).hom)) =
      ((p.r x.1.1 ≫ p.s y.1) ⊗ₘ ((q.r x.1.2 ≫ q.s y.2.1) ⊗ₘ (h.r x.2 ≫ h.s y.2.2))) ≫
        P.obj (d y.1) ◁ (P.μ (e y.2.1) (c y.2.2)).hom := by
    rw [Iso.hom_inv_id_assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      Iso.hom_inv_id_assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  simp only [entry, tensor, MonoidalFamily.assoc, MonoidalFamily.tensorHom, Category.assoc,
    Category.id_comp]
  rw [h1, h2]
  simp only [Category.assoc]
  rw [associator_naturality_assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
    reassoc_of% h3]

/-- The matrix of a left unitor. -/
theorem entry_leftUnitor (p : RetractPres P.obj d Y) (x : Unit × I) (j : I) :
    ((unit P).tensor P p).entry p (λ_ Y).hom x j =
      P.leftUnit (d x.2) ≫ p.entry p (𝟙 Y) x.2 j := by
  have h1 : P.ε.inv ⊗ₘ p.r x.2 = P.ε.inv ▷ P.obj (d x.2) ≫ 𝟙_ C ◁ p.r x.2 := tensorHom_def _ _
  simp only [entry, tensor, unit, MonoidalFamily.leftUnit, Category.assoc, Category.id_comp]
  rw [h1]
  simp only [Category.assoc, leftUnitor_naturality_assoc]

/-- The matrix of a right unitor. -/
theorem entry_rightUnitor (p : RetractPres P.obj d Y) (x : I × Unit) (j : I) :
    (p.tensor P (unit P)).entry p (ρ_ Y).hom x j =
      P.rightUnit (d x.1) ≫ p.entry p (𝟙 Y) x.1 j := by
  have h1 : p.r x.1 ⊗ₘ P.ε.inv = P.obj (d x.1) ◁ P.ε.inv ≫ p.r x.1 ▷ 𝟙_ C := tensorHom_def' _ _
  simp only [entry, tensor, unit, MonoidalFamily.rightUnit, Category.assoc, Category.id_comp]
  rw [h1]
  simp only [Category.assoc, rightUnitor_naturality_assoc]

end RetractPres

end Tensor

namespace MonoidalFamilyHom

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] {C' : Type u'} [Category.{v'} C']
  [Preadditive C'] [Linear k C'] [MonoidalCategory C'] [MonoidalPreadditive C']
  {M : Type uM} {mul : M → M → M} {one : M} {P : MonoidalFamily C mul one}
  {P' : MonoidalFamily C' mul one} (Φ : MonoidalFamilyHom k P P')
  {I J K I₂ J₂ : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype I₂] [Fintype J₂]
  {d : I → M} {e : J → M} {c : K → M} {d₂ : I₂ → M} {e₂ : J₂ → M}
  {Y Z W Y₂ Z₂ : C} {Y' Z' W' Y₂' Z₂' : C'}
  {p : RetractPres P.obj d Y} {q : RetractPres P.obj e Z} {h : RetractPres P.obj c W}
  {p' : RetractPres P'.obj d Y'} {q' : RetractPres P'.obj e Z'} {h' : RetractPres P'.obj c W'}
  {p₂ : RetractPres P.obj d₂ Y₂} {q₂ : RetractPres P.obj e₂ Z₂}
  {p₂' : RetractPres P'.obj d₂ Y₂'} {q₂' : RetractPres P'.obj e₂ Z₂'}

/-- Tensor products of corresponding morphisms correspond. -/
theorem rel_tensor {f : Y ⟶ Z} {f' : Y' ⟶ Z'} {g : Y₂ ⟶ Z₂} {g' : Y₂' ⟶ Z₂'}
    (hf : Φ.Rel p q p' q' f f') (hg : Φ.Rel p₂ q₂ p₂' q₂' g g') :
    Φ.Rel (p.tensor P p₂) (q.tensor P q₂) (p'.tensor P' p₂') (q'.tensor P' q₂') (f ⊗ₘ g)
      (f' ⊗ₘ g') := by
  intro x y
  rw [RetractPres.entry_tensor, RetractPres.entry_tensor, Φ.map_tensorHom, hf x.1 y.1,
    hg x.2 y.2]

/-- The identities of tensor products of objects with matched presentations correspond. -/
theorem rel_tensor_id (hp : Φ.Rel p p p' p' (𝟙 Y) (𝟙 Y'))
    (hp₂ : Φ.Rel p₂ p₂ p₂' p₂' (𝟙 Y₂) (𝟙 Y₂')) :
    Φ.Rel (p.tensor P p₂) (p.tensor P p₂) (p'.tensor P' p₂') (p'.tensor P' p₂') (𝟙 (Y ⊗ Y₂))
      (𝟙 (Y' ⊗ Y₂')) := by
  have h1 := Φ.rel_tensor hp hp₂
  rwa [id_tensorHom_id, id_tensorHom_id] at h1

/-- Right whiskerings of corresponding morphisms correspond. -/
theorem rel_whiskerRight {f : Y ⟶ Z} {f' : Y' ⟶ Z'} (hf : Φ.Rel p q p' q' f f')
    (hp₂ : Φ.Rel p₂ p₂ p₂' p₂' (𝟙 Y₂) (𝟙 Y₂')) :
    Φ.Rel (p.tensor P p₂) (q.tensor P p₂) (p'.tensor P' p₂') (q'.tensor P' p₂') (f ▷ Y₂)
      (f' ▷ Y₂') := by
  have h1 := Φ.rel_tensor hf hp₂
  rwa [tensorHom_id, tensorHom_id] at h1

/-- Left whiskerings of corresponding morphisms correspond. -/
theorem rel_whiskerLeft (hp₂ : Φ.Rel p₂ p₂ p₂' p₂' (𝟙 Y₂) (𝟙 Y₂')) {f : Y ⟶ Z} {f' : Y' ⟶ Z'}
    (hf : Φ.Rel p q p' q' f f') :
    Φ.Rel (p₂.tensor P p) (p₂.tensor P q) (p₂'.tensor P' p') (p₂'.tensor P' q') (Y₂ ◁ f)
      (Y₂' ◁ f') := by
  have h1 := Φ.rel_tensor hp₂ hf
  rwa [id_tensorHom, id_tensorHom] at h1

omit [MonoidalPreadditive C] [MonoidalPreadditive C'] in
/-- The identities of the unit objects correspond. -/
theorem rel_unit :
    Φ.Rel (RetractPres.unit P) (RetractPres.unit P) (RetractPres.unit P') (RetractPres.unit P')
      (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C')) := by
  intro i j
  simp only [RetractPres.entry, RetractPres.unit, Category.id_comp, Iso.inv_hom_id]
  exact Φ.map_id one

/-- The associators of objects with matched presentations correspond. -/
theorem rel_associator (hp : Φ.Rel p p p' p' (𝟙 Y) (𝟙 Y')) (hq : Φ.Rel q q q' q' (𝟙 Z) (𝟙 Z'))
    (hh : Φ.Rel h h h' h' (𝟙 W) (𝟙 W')) :
    Φ.Rel ((p.tensor P q).tensor P h) (p.tensor P (q.tensor P h))
      ((p'.tensor P' q').tensor P' h') (p'.tensor P' (q'.tensor P' h')) (α_ Y Z W).hom
      (α_ Y' Z' W').hom := by
  intro x y
  rw [RetractPres.entry_associator, RetractPres.entry_associator, Φ.map_comp, Φ.map_assoc,
    Φ.map_tensorHom, Φ.map_tensorHom, hp x.1.1 y.1, hq x.1.2 y.2.1, hh x.2 y.2.2]

/-- The left unitors of objects with matched presentations correspond. -/
theorem rel_leftUnitor (hp : Φ.Rel p p p' p' (𝟙 Y) (𝟙 Y')) :
    Φ.Rel ((RetractPres.unit P).tensor P p) p ((RetractPres.unit P').tensor P' p') p'
      (λ_ Y).hom (λ_ Y').hom := by
  intro x j
  rw [RetractPres.entry_leftUnitor, RetractPres.entry_leftUnitor, Φ.map_comp, Φ.map_leftUnit,
    hp x.2 j]

/-- The right unitors of objects with matched presentations correspond. -/
theorem rel_rightUnitor (hp : Φ.Rel p p p' p' (𝟙 Y) (𝟙 Y')) :
    Φ.Rel (p.tensor P (RetractPres.unit P)) p (p'.tensor P' (RetractPres.unit P')) p'
      (ρ_ Y).hom (ρ_ Y').hom := by
  intro x j
  rw [RetractPres.entry_rightUnitor, RetractPres.entry_rightUnitor, Φ.map_comp,
    Φ.map_rightUnit, hp x.1 j]

section Functor

variable (g : RetractPres.Generates P.obj) [HasFiniteBiproducts C'] [IsIdempotentComplete C']

/-- The comparison of the tensor product of the images of two objects under the transfer
functor with the image of their tensor product. -/
noncomputable def transferFunctorμ (Y Z : C) :
    (Φ.transferFunctor g).obj Y ⊗ (Φ.transferFunctor g).obj Z ≅
      (Φ.transferFunctor g).obj (Y ⊗ Z) :=
  FamilyHom.transferIso
    (Φ.rel_tensor_id (Φ.toFamilyHom.rel_id g Y) (Φ.toFamilyHom.rel_id g Z))
    (Φ.toFamilyHom.rel_id g (Y ⊗ Z)) (Iso.refl (Y ⊗ Z))

/-- The comparison of tensor products corresponds to the identity. -/
theorem rel_transferFunctorμ (Y Z : C) :
    Φ.Rel ((g.pres Y).tensor P (g.pres Z)) (g.pres (Y ⊗ Z))
      ((Φ.transferPres g Y).tensor P' (Φ.transferPres g Z)) (Φ.transferPres g (Y ⊗ Z))
      (𝟙 (Y ⊗ Z)) (Φ.transferFunctorμ g Y Z).hom :=
  FamilyHom.rel_transferIso_hom
    (Φ.rel_tensor_id (Φ.toFamilyHom.rel_id g Y) (Φ.toFamilyHom.rel_id g Z))
    (Φ.toFamilyHom.rel_id g (Y ⊗ Z)) (Iso.refl (Y ⊗ Z))

/-- The comparison of the unit object with the image of the unit object under the transfer
functor. -/
noncomputable def transferFunctorε : 𝟙_ C' ≅ (Φ.transferFunctor g).obj (𝟙_ C) :=
  FamilyHom.transferIso Φ.rel_unit (Φ.toFamilyHom.rel_id g (𝟙_ C)) (Iso.refl (𝟙_ C))

omit [MonoidalPreadditive C] [MonoidalPreadditive C'] in
/-- The comparison of unit objects corresponds to the identity. -/
theorem rel_transferFunctorε :
    Φ.Rel (RetractPres.unit P) (g.pres (𝟙_ C)) (RetractPres.unit P') (Φ.transferPres g (𝟙_ C))
      (𝟙 (𝟙_ C)) (Φ.transferFunctorε g).hom :=
  FamilyHom.rel_transferIso_hom Φ.rel_unit (Φ.toFamilyHom.rel_id g (𝟙_ C))
    (Iso.refl (𝟙_ C))

/-- The monoidal structure of the transfer functor induced by a linear functor, respecting the
tensor products, between the full subcategories on two families closed under the tensor
product. -/
noncomputable def transferFunctorCoreMonoidal : (Φ.transferFunctor g).CoreMonoidal where
  εIso := Φ.transferFunctorε g
  μIso := Φ.transferFunctorμ g
  μIso_hom_natural_left {X Y} f X' := by
    have h1 := (Φ.rel_whiskerRight (Φ.toFamilyHom.rel_transferFunctor_map g f)
      (Φ.toFamilyHom.rel_id g X')).comp (Φ.rel_transferFunctorμ g Y X')
    have h2 := (Φ.rel_transferFunctorμ g X X').comp
      (Φ.toFamilyHom.rel_transferFunctor_map g (f ▷ X'))
    rw [Category.comp_id] at h1
    rw [Category.id_comp] at h2
    exact h1.unique h2
  μIso_hom_natural_right {X Y} X' f := by
    have h1 := (Φ.rel_whiskerLeft (Φ.toFamilyHom.rel_id g X')
      (Φ.toFamilyHom.rel_transferFunctor_map g f)).comp (Φ.rel_transferFunctorμ g X' Y)
    have h2 := (Φ.rel_transferFunctorμ g X' X).comp
      (Φ.toFamilyHom.rel_transferFunctor_map g (X' ◁ f))
    rw [Category.comp_id] at h1
    rw [Category.id_comp] at h2
    exact h1.unique h2
  associativity X Y Z := by
    have h1 := (Φ.rel_whiskerRight (Φ.rel_transferFunctorμ g X Y)
      (Φ.toFamilyHom.rel_id g Z)).comp ((Φ.rel_transferFunctorμ g (X ⊗ Y) Z).comp
      (Φ.toFamilyHom.rel_transferFunctor_map g (α_ X Y Z).hom))
    have h2 := (Φ.rel_associator (Φ.toFamilyHom.rel_id g X) (Φ.toFamilyHom.rel_id g Y)
      (Φ.toFamilyHom.rel_id g Z)).comp
      ((Φ.rel_whiskerLeft (Φ.toFamilyHom.rel_id g X) (Φ.rel_transferFunctorμ g Y Z)).comp
        (Φ.rel_transferFunctorμ g X (Y ⊗ Z)))
    rw [id_whiskerRight, Category.id_comp, Category.id_comp] at h1
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.comp_id] at h2
    exact h1.unique h2
  left_unitality X := by
    have h1 := Φ.rel_leftUnitor (Φ.toFamilyHom.rel_id g X)
    have h2 := (Φ.rel_whiskerRight (Φ.rel_transferFunctorε g)
      (Φ.toFamilyHom.rel_id g X)).comp ((Φ.rel_transferFunctorμ g (𝟙_ C) X).comp
      (Φ.toFamilyHom.rel_transferFunctor_map g (λ_ X).hom))
    rw [id_whiskerRight, Category.id_comp, Category.id_comp] at h2
    exact h1.unique h2
  right_unitality X := by
    have h1 := Φ.rel_rightUnitor (Φ.toFamilyHom.rel_id g X)
    have h2 := (Φ.rel_whiskerLeft (Φ.toFamilyHom.rel_id g X)
      (Φ.rel_transferFunctorε g)).comp ((Φ.rel_transferFunctorμ g X (𝟙_ C)).comp
      (Φ.toFamilyHom.rel_transferFunctor_map g (ρ_ X).hom))
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp] at h2
    exact h1.unique h2

end Functor

include Φ in
/-- Two linear monoidal categories with finite direct sums and split idempotents, each
generated under finite direct sums and retracts by a family of objects closed under the tensor
product, are equivalent when the full subcategories on the two families are isomorphic
compatibly with the tensor products: there is a linear monoidal equivalence carrying each
member of the first family to the member of the second with the same index, up to
isomorphism. -/
theorem exists_monoidal_equivalence [HasFiniteBiproducts C] [IsIdempotentComplete C]
    [HasFiniteBiproducts C'] [IsIdempotentComplete C'] (g : RetractPres.Generates P.obj)
    (g' : RetractPres.Generates P'.obj) (hΦ : ∀ m n, Function.Bijective (Φ.hom m n)) :
    ∃ (F : C ⥤ C') (_ : F.Monoidal) (_ : F.Additive), F.Linear k ∧ F.IsEquivalence ∧
      ∀ m, Nonempty (F.obj (P.obj m) ≅ P'.obj m) :=
  ⟨Φ.transferFunctor g, (Φ.transferFunctorCoreMonoidal g).toMonoidal, inferInstance,
    inferInstance, Φ.toFamilyHom.transferFunctor_isEquivalence g hΦ g',
    Φ.toFamilyHom.nonempty_transferFunctor_obj_iso g⟩

end MonoidalFamilyHom

end CategoryTheory
