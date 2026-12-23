/-
Objects presented as retracts of finite direct sums of members of a family of objects, the
matrix of a morphism between presented objects, and the transfer of morphisms along a
functor between the full subcategories on two families.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Retracts of sums of members of a family, and the transfer of morphisms

Let `P : M → C` be a family of objects of a preadditive category.

* `CategoryTheory.RetractPres P d Y`: a presentation of `Y` as a retract of the direct sum of
  the members `P (d i)`, given by morphisms `s i : Y ⟶ P (d i)` and `r i : P (d i) ⟶ Y` with
  `∑ i, s i ≫ r i = 𝟙 Y`. No direct sum has to exist.
* `RetractPres.entry p q f i j = p.r i ≫ f ≫ q.s j`: the matrix of a morphism between
  presented objects; a morphism is determined by its matrix, and matrices multiply.
* `CategoryTheory.FamilyHom k P P'`: linear maps `(P m ⟶ P n) → (P' m ⟶ P' n)` that
  respect identities and composition, for two families with the same index set in two
  linear categories.
* `FamilyHom.Rel`: two morphisms between presented objects with the same index data
  correspond when the maps carry the matrix of one to the matrix of the other;
  `FamilyHom.transfer` is the correspondent of a morphism, which exists and is unique when
  the presentations are matched, that is when the identities correspond.
-/

namespace CategoryTheory

universe w v u v' u' uM

section Pres

variable {C : Type u} [Category.{v} C] [Preadditive C] {M : Type uM}

/-- A presentation of the object `Y` as a retract of the direct sum of the members `P (d i)`
of the family `P`: morphisms `s i` from `Y` and `r i` to `Y` with `∑ i, s i ≫ r i = 𝟙 Y`. -/
structure RetractPres (P : M → C) {I : Type} [Fintype I] (d : I → M) (Y : C) where
  /-- The component of the inclusion of `Y` at the summand `i`. -/
  s : ∀ i, Y ⟶ P (d i)
  /-- The component of the retraction onto `Y` at the summand `i`. -/
  r : ∀ i, P (d i) ⟶ Y
  sum_s_r : ∑ i, s i ≫ r i = 𝟙 Y

namespace RetractPres

variable {P : M → C} {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {d : I → M} {e : J → M}
  {c : K → M} {Y Z W : C}

/-- The matrix of a morphism between presented objects: the entry at the summands `i` and
`j`. -/
def entry (p : RetractPres P d Y) (q : RetractPres P e Z) (f : Y ⟶ Z) (i : I) (j : J) :
    P (d i) ⟶ P (e j) :=
  p.r i ≫ f ≫ q.s j

/-- A morphism between presented objects is recovered from its matrix. -/
theorem eq_sum_entry (p : RetractPres P d Y) (q : RetractPres P e Z) (f : Y ⟶ Z) :
    f = ∑ i, ∑ j, p.s i ≫ p.entry q f i j ≫ q.r j := by
  have h1 : ∀ i, ∑ j, p.s i ≫ p.entry q f i j ≫ q.r j = (p.s i ≫ p.r i) ≫ f := by
    intro i
    have h2 : ∀ j, p.s i ≫ p.entry q f i j ≫ q.r j = ((p.s i ≫ p.r i) ≫ f) ≫ q.s j ≫ q.r j := by
      intro j
      simp only [entry, Category.assoc]
    simp only [h2]
    rw [← Preadditive.comp_sum, q.sum_s_r, Category.comp_id]
  simp only [h1]
  rw [← Preadditive.sum_comp, p.sum_s_r, Category.id_comp]

/-- Morphisms between presented objects with the same matrix are equal. -/
theorem ext_entry (p : RetractPres P d Y) (q : RetractPres P e Z) {f g : Y ⟶ Z}
    (h : ∀ i j, p.entry q f i j = p.entry q g i j) : f = g := by
  rw [p.eq_sum_entry q f, p.eq_sum_entry q g]
  simp only [h]

/-- The matrix of a composite is the product of the matrices. -/
theorem entry_comp (p : RetractPres P d Y) (q : RetractPres P e Z) (h : RetractPres P c W)
    (f : Y ⟶ Z) (g : Z ⟶ W) (i : I) (l : K) :
    p.entry h (f ≫ g) i l = ∑ j, p.entry q f i j ≫ q.entry h g j l := by
  have h1 : ∀ j, p.entry q f i j ≫ q.entry h g j l =
      (p.r i ≫ f) ≫ (q.s j ≫ q.r j) ≫ g ≫ h.s l := by
    intro j
    simp only [entry, Category.assoc]
  simp only [h1]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, q.sum_s_r, Category.id_comp]
  simp only [entry, Category.assoc]

/-- The matrix of a sum is the sum of the matrices. -/
theorem entry_add (p : RetractPres P d Y) (q : RetractPres P e Z) (f g : Y ⟶ Z) (i : I)
    (j : J) : p.entry q (f + g) i j = p.entry q f i j + p.entry q g i j := by
  simp only [entry, Preadditive.add_comp, Preadditive.comp_add]

/-- The presentation of a member of the family by itself. -/
def single (P : M → C) (m : M) : RetractPres P (fun _ : Unit => m) (P m) where
  s _ := 𝟙 (P m)
  r _ := 𝟙 (P m)
  sum_s_r := by simp

/-- The matrix of a morphism between members of the family, each presented by itself, is the
morphism. -/
theorem entry_single {m n : M} (f : P m ⟶ P n) (i j : Unit) :
    (single P m).entry (single P n) f i j = f := by
  simp [entry, single]

end RetractPres

end Pres

section Linear

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] {M : Type uM}

/-- The matrix of a scalar multiple is the scalar multiple of the matrix. -/
theorem RetractPres.entry_smul {P : M → C} {I J : Type} [Fintype I] [Fintype J] {d : I → M}
    {e : J → M} {Y Z : C} (p : RetractPres P d Y) (q : RetractPres P e Z) (a : k) (f : Y ⟶ Z)
    (i : I) (j : J) : p.entry q (a • f) i j = a • p.entry q f i j := by
  simp only [RetractPres.entry, Linear.smul_comp, Linear.comp_smul]

/-- A linear functor between the full subcategories on two families of objects with the same
index set, the identity on the indices: linear maps of the morphism spaces that respect
identities and composition. -/
structure FamilyHom (P : M → C) (P' : M → C') where
  /-- The map of the morphism spaces. -/
  hom : ∀ m n, (P m ⟶ P n) →ₗ[k] (P' m ⟶ P' n)
  map_id : ∀ m, hom m m (𝟙 (P m)) = 𝟙 (P' m)
  map_comp : ∀ {m n l} (f : P m ⟶ P n) (g : P n ⟶ P l),
    hom m l (f ≫ g) = hom m n f ≫ hom n l g

end Linear

namespace FamilyHom

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] {M : Type uM}
  {P : M → C} {P' : M → C'} (Φ : FamilyHom k P P')

/-- The inverse of a functor between the full subcategories on two families whose maps of
morphism spaces are bijective. -/
noncomputable def symm (hΦ : ∀ m n, Function.Bijective (Φ.hom m n)) : FamilyHom k P' P where
  hom m n := (LinearEquiv.ofBijective (Φ.hom m n) (hΦ m n)).symm
  map_id m := (hΦ m m).1 <|
    ((LinearEquiv.ofBijective _ (hΦ m m)).apply_symm_apply _).trans (Φ.map_id m).symm
  map_comp {m n l} f g := (hΦ m l).1 <| by
    rw [Φ.map_comp]
    exact ((LinearEquiv.ofBijective _ (hΦ m l)).apply_symm_apply _).trans
      (congrArg₂ (· ≫ ·) ((LinearEquiv.ofBijective _ (hΦ m n)).apply_symm_apply f)
        ((LinearEquiv.ofBijective _ (hΦ n l)).apply_symm_apply g)).symm

/-- The inverse functor is undone by the functor on morphisms. -/
theorem hom_symm_hom_apply (hΦ : ∀ m n, Function.Bijective (Φ.hom m n)) {m n : M}
    (f : P' m ⟶ P' n) : Φ.hom m n ((Φ.symm hΦ).hom m n f) = f :=
  (LinearEquiv.ofBijective _ (hΦ m n)).apply_symm_apply f

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {d : I → M} {e : J → M} {c : K → M}
  {Y Z W : C} {Y' Z' W' : C'}

/-- Two morphisms between presented objects, in two categories and with the same index data,
correspond when the maps of morphism spaces carry the matrix of the first to the matrix
of the second. -/
def Rel (p : RetractPres P d Y) (q : RetractPres P e Z) (p' : RetractPres P' d Y')
    (q' : RetractPres P' e Z') (f : Y ⟶ Z) (f' : Y' ⟶ Z') : Prop :=
  ∀ i j, Φ.hom _ _ (p.entry q f i j) = p'.entry q' f' i j

/-- The morphism of the second category whose matrix is the image of the matrix of a morphism
of the first. -/
def transfer (p : RetractPres P d Y) (q : RetractPres P e Z) (p' : RetractPres P' d Y')
    (q' : RetractPres P' e Z') (f : Y ⟶ Z) : Y' ⟶ Z' :=
  ∑ i, ∑ j, p'.s i ≫ Φ.hom _ _ (p.entry q f i j) ≫ q'.r j

variable {Φ} {p : RetractPres P d Y} {q : RetractPres P e Z} {h : RetractPres P c W}
  {p' : RetractPres P' d Y'} {q' : RetractPres P' e Z'} {h' : RetractPres P' c W'}

/-- A morphism has at most one correspondent. -/
theorem Rel.unique {f : Y ⟶ Z} {f' f'' : Y' ⟶ Z'} (hf : Φ.Rel p q p' q' f f')
    (hf' : Φ.Rel p q p' q' f f'') : f' = f'' :=
  p'.ext_entry q' fun i j => (hf i j).symm.trans (hf' i j)

/-- Composites of corresponding morphisms correspond. -/
theorem Rel.comp {f : Y ⟶ Z} {f' : Y' ⟶ Z'} {g : Z ⟶ W} {g' : Z' ⟶ W'}
    (hf : Φ.Rel p q p' q' f f') (hg : Φ.Rel q h q' h' g g') :
    Φ.Rel p h p' h' (f ≫ g) (f' ≫ g') := by
  intro i l
  rw [p.entry_comp q h, p'.entry_comp q' h', map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Φ.map_comp, hf i j, hg j l]

/-- Sums of corresponding morphisms correspond. -/
theorem Rel.add {f g : Y ⟶ Z} {f' g' : Y' ⟶ Z'} (hf : Φ.Rel p q p' q' f f')
    (hg : Φ.Rel p q p' q' g g') : Φ.Rel p q p' q' (f + g) (f' + g') := by
  intro i j
  rw [RetractPres.entry_add, RetractPres.entry_add, map_add, hf i j, hg i j]

/-- Multiples of corresponding morphisms correspond. -/
theorem Rel.smul (a : k) {f : Y ⟶ Z} {f' : Y' ⟶ Z'} (hf : Φ.Rel p q p' q' f f') :
    Φ.Rel p q p' q' (a • f) (a • f') := by
  intro i j
  rw [RetractPres.entry_smul, RetractPres.entry_smul, map_smul, hf i j]

/-- Morphisms that correspond under the inverse functor correspond. -/
theorem Rel.of_symm {hΦ : ∀ m n, Function.Bijective (Φ.hom m n)} {f : Y ⟶ Z} {f' : Y' ⟶ Z'}
    (hf : (Φ.symm hΦ).Rel p' q' p q f' f) : Φ.Rel p q p' q' f f' := by
  intro i j
  rw [← hf i j]
  exact Φ.hom_symm_hom_apply hΦ _

/-- A morphism corresponds to its transfer, when the identities of the source and of the
target correspond. -/
theorem rel_transfer (hp : Φ.Rel p p p' p' (𝟙 Y) (𝟙 Y')) (hq : Φ.Rel q q q' q' (𝟙 Z) (𝟙 Z'))
    (f : Y ⟶ Z) : Φ.Rel p q p' q' f (Φ.transfer p q p' q' f) := by
  intro i j
  have h1 : p'.entry q' (Φ.transfer p q p' q' f) i j =
      ∑ a, ∑ b, p'.entry p' (𝟙 Y') i a ≫ Φ.hom _ _ (p.entry q f a b) ≫
        q'.entry q' (𝟙 Z') b j := by
    simp only [RetractPres.entry, transfer, Preadditive.sum_comp, Preadditive.comp_sum,
      Category.assoc, Category.id_comp]
  have h2 : p.entry q f i j =
      ∑ a, ∑ b, p.entry p (𝟙 Y) i a ≫ p.entry q f a b ≫ q.entry q (𝟙 Z) b j := by
    have h3 : ∀ a, ∑ b, p.entry p (𝟙 Y) i a ≫ p.entry q f a b ≫ q.entry q (𝟙 Z) b j =
        p.entry p (𝟙 Y) i a ≫ p.entry q (f ≫ 𝟙 Z) a j := by
      intro a
      rw [p.entry_comp q q f (𝟙 Z) a j, Preadditive.comp_sum]
    simp only [h3]
    rw [← p.entry_comp p q (𝟙 Y) (f ≫ 𝟙 Z) i j, Category.comp_id, Category.id_comp]
  rw [h1, h2, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Φ.map_comp, Φ.map_comp, hp i a, hq b j]

/-- The correspondent of a morphism is its transfer. -/
theorem Rel.eq_transfer {f : Y ⟶ Z} {f' : Y' ⟶ Z'} (hf : Φ.Rel p q p' q' f f')
    (hp : Φ.Rel p p p' p' (𝟙 Y) (𝟙 Y')) (hq : Φ.Rel q q q' q' (𝟙 Z) (𝟙 Z')) :
    f' = Φ.transfer p q p' q' f :=
  hf.unique (rel_transfer hp hq f)

/-- The correspondent of a morphism determines it, when the maps are injective. -/
theorem Rel.injective (hΦ : ∀ m n, Function.Injective (Φ.hom m n)) {f g : Y ⟶ Z} {f' : Y' ⟶ Z'}
    (hf : Φ.Rel p q p' q' f f') (hg : Φ.Rel p q p' q' g f') : f = g :=
  p.ext_entry q fun i j => hΦ _ _ ((hf i j).trans (hg i j).symm)

/-- The transfer of an isomorphism between presented objects is an isomorphism. -/
def transferIso (hp : Φ.Rel p p p' p' (𝟙 Y) (𝟙 Y')) (hq : Φ.Rel q q q' q' (𝟙 Z) (𝟙 Z'))
    (φ : Y ≅ Z) : Y' ≅ Z' where
  hom := Φ.transfer p q p' q' φ.hom
  inv := Φ.transfer q p q' p' φ.inv
  hom_inv_id := by
    have h1 := (rel_transfer hp hq φ.hom).comp (rel_transfer hq hp φ.inv)
    rw [Iso.hom_inv_id] at h1
    exact h1.unique hp
  inv_hom_id := by
    have h1 := (rel_transfer hq hp φ.inv).comp (rel_transfer hp hq φ.hom)
    rw [Iso.inv_hom_id] at h1
    exact h1.unique hq

/-- The transfer of an isomorphism corresponds to it. -/
theorem rel_transferIso_hom (hp : Φ.Rel p p p' p' (𝟙 Y) (𝟙 Y'))
    (hq : Φ.Rel q q q' q' (𝟙 Z) (𝟙 Z')) (φ : Y ≅ Z) :
    Φ.Rel p q p' q' φ.hom (transferIso hp hq φ).hom :=
  rel_transfer hp hq φ.hom

end FamilyHom

end CategoryTheory
