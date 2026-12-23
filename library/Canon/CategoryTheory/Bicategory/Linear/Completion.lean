/-
The additive completion of a bicategory and the tensor product of the additive completion of a
monoidal category.
-/
import Canon.CategoryTheory.Bicategory.LocalIdempotentCompletion
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Completions of a bicategory with preadditive categories of 1-morphisms

Let `B` be a bicategory whose categories of 1-morphisms are preadditive, with additive whiskering
(`WhiskeringAdditive`).  Its additive completion has the objects of `B`; a 1-morphism is a finite
family of 1-morphisms of `B`, read as a formal direct sum, and a 2-morphism is a matrix of
2-morphisms.  The composite of two families is the family of the composites over the pairs of
indices (`matHComp`), the identity is the family with the one member `𝟙 a` (`matId`), and
horizontal composition of matrices is entry by entry.  For the one-object bicategory of a
monoidal preadditive category `C` this gives the tensor product of `Mat_ C`.

The idempotent completion is `LocalIdempotentCompletion B`; its categories of 1-morphisms are
preadditive when those of `B` are.

## Main definitions

* `CategoryTheory.Bicategory.WhiskeringAdditive`: whiskering is additive on 2-morphisms.
* `CategoryTheory.Bicategory.LocalMat`: the additive completion of a bicategory.
* `CategoryTheory.AdditiveCompletion`: the additive completion of a preadditive category.
* `CategoryTheory.Mat_.monoidalCategory`: the tensor product of the additive completion of a
  monoidal preadditive category.

## See more

* M. Müger, *From subfactors to categories and topology I*, Section 2.
-/

universe w v u

open CategoryTheory Bicategory Limits

namespace CategoryTheory

namespace Mat_

/-- Summing against a row of the identity matrix picks one term. -/
theorem sum_id_comp {C : Type*} [Category C] [Preadditive C] (M : Mat_ C) {Z : C} (i : M.ι)
    (g : ∀ j, M.X j ⟶ Z) : ∑ j, (𝟙 M : Mat_.Hom M M) i j ≫ g j = g i := by
  classical
  simp only [id_apply, dite_comp, zero_comp, Finset.sum_dite_eq, Finset.mem_univ, ↓reduceIte,
      eqToHom_refl, Category.id_comp]

/-- Summing against a column of the identity matrix picks one term. -/
theorem sum_comp_id {C : Type*} [Category C] [Preadditive C] (M : Mat_ C) {Z : C} (k : M.ι)
    (f : ∀ j, Z ⟶ M.X j) : ∑ j, f j ≫ (𝟙 M : Mat_.Hom M M) j k = f k := by
  classical
  simp only [id_apply, comp_dite, comp_zero, Finset.sum_dite_eq', Finset.mem_univ, ↓reduceIte,
      eqToHom_refl, Category.comp_id]

/-- `sum_comp_id`, followed by a morphism. -/
theorem sum_comp_id_assoc {C : Type*} [Category C] [Preadditive C] (M : Mat_ C) {Z Z' : C}
    (k : M.ι) (f : ∀ j, Z ⟶ M.X j) (h : M.X k ⟶ Z') :
    ∑ j, f j ≫ (𝟙 M : Mat_.Hom M M) j k ≫ h = f k ≫ h := by
  simp only [← Category.assoc, ← Preadditive.sum_comp, sum_comp_id]

end Mat_

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

variable [∀ a b : B, Preadditive (a ⟶ b)]

open Idempotents LocalIdempotentCompletion in
/-- The 2-morphisms of the idempotent completion are added in the Karoubi envelopes. -/
instance LocalIdempotentCompletion.preadditive (a b : LocalIdempotentCompletion B) :
    Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (Karoubi (as a ⟶ as b)))

/-- Whiskering in a bicategory with preadditive categories of 1-morphisms is *additive* when, for
every 1-morphism, whiskering by it on the left and on the right respects the addition of
2-morphisms.

See more: muger-subfactors-categories-i p.6
See more: muger-subfactors-categories-i p.5 -/
class WhiskeringAdditive (B : Type u) [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] :
    Prop where
  /-- Whiskering on the left is additive. -/
  whiskerLeft_add {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h) :
    f ◁ (η + θ) = f ◁ η + f ◁ θ
  /-- Whiskering on the right is additive. -/
  add_whiskerRight {a b c : B} {f g : a ⟶ b} (η θ : f ⟶ g) (h : b ⟶ c) :
    (η + θ) ▷ h = η ▷ h + θ ▷ h

/-- The composite of two finite families of 1-morphisms `F : a ⟶ b` and `G : b ⟶ c`, read as
formal direct sums: the family of the composites `F.X i ≫ G.X j` over the pairs `(i, j)`.

See more: muger-subfactors-categories-i p.6
See more: muger-subfactors-categories-i p.5
Convention: composition is diagrammatic, and a pair lists the index of the first family first. -/
abbrev matHComp {a b c : B} (F : Mat_ (a ⟶ b)) (G : Mat_ (b ⟶ c)) : Mat_ (a ⟶ c) where
  ι := F.ι × G.ι
  X x := F.X x.1 ≫ G.X x.2

/-- The identity 1-morphism of the object `a` in the additive completion: the family with the
one member `𝟙 a`.

See more: muger-subfactors-categories-i p.6
See more: muger-subfactors-categories-i p.5 -/
abbrev matId (a : B) : Mat_ (a ⟶ a) where
  ι := Unit
  X _ := 𝟙 a

section MatPlumbing

variable [WhiskeringAdditive B] {a b c : B}

/-- Horizontal composition is additive in its first argument. -/
theorem sum_hcomp₂ {ι : Type*} (s : Finset ι) {f f' : a ⟶ b} {g g' : b ⟶ c} (η : ι → (f ⟶ f'))
    (θ : g ⟶ g') : ∑ i ∈ s, hcomp₂ (η i) θ = hcomp₂ (∑ i ∈ s, η i) θ := by
  have := map_sum (AddMonoidHom.mk' (fun η : f ⟶ f' => η ▷ g)
    fun η η' => WhiskeringAdditive.add_whiskerRight η η' g) η s
  simp only [AddMonoidHom.mk'_apply] at this
  simp only [hcomp₂, this, Preadditive.sum_comp]

/-- Horizontal composition is additive in its second argument. -/
theorem hcomp₂_sum {ι : Type*} (s : Finset ι) {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f')
    (θ : ι → (g ⟶ g')) : ∑ i ∈ s, hcomp₂ η (θ i) = hcomp₂ η (∑ i ∈ s, θ i) := by
  have := map_sum (AddMonoidHom.mk' (fun θ : g ⟶ g' => f' ◁ θ)
    fun θ θ' => WhiskeringAdditive.whiskerLeft_add f' θ θ') θ s
  simp only [AddMonoidHom.mk'_apply] at this
  simp only [hcomp₂, this, Preadditive.comp_sum]

/-- The horizontal composite of zero with a 2-morphism is zero. -/
@[simp]
theorem zero_hcomp₂ {f f' : a ⟶ b} {g g' : b ⟶ c} (θ : g ⟶ g') :
    hcomp₂ (0 : f ⟶ f') θ = 0 := by
  simpa only [Finset.sum_const_zero, Finset.sum_const, Finset.card_empty,
      zero_nsmul] using (sum_hcomp₂ (∅ : Finset Unit) (fun _ => (0 : f ⟶ f')) θ).symm

/-- The horizontal composite of a 2-morphism with zero is zero. -/
@[simp]
theorem hcomp₂_zero {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') :
    hcomp₂ η (0 : g ⟶ g') = 0 := by
  simpa only [Finset.sum_const_zero, Finset.sum_const, Finset.card_empty,
      zero_nsmul] using (hcomp₂_sum (∅ : Finset Unit) η (fun _ => (0 : g ⟶ g'))).symm

/-- The entries of the identity matrix of a composite family are horizontal composites. -/
theorem matHComp_id_apply (F : Mat_ (a ⟶ b)) (G : Mat_ (b ⟶ c)) (x y : F.ι × G.ι) :
    (𝟙 (matHComp F G) : Mat_.Hom _ _) x y =
      hcomp₂ ((𝟙 F : Mat_.Hom F F) x.1 y.1) ((𝟙 G : Mat_.Hom G G) x.2 y.2) := by
  classical
  obtain ⟨i, j⟩ := x
  obtain ⟨i', j'⟩ := y
  by_cases hi : i = i'
  · subst hi
    by_cases hj : j = j'
    · subst hj
      simp only [Mat_.id_apply_self, hcomp₂_id]
    · rw [Mat_.id_apply_of_ne _ _ _ (by simp only [ne_eq, Prod.mk.injEq, hj, and_false,
        not_false_eq_true]), Mat_.id_apply_of_ne _ _ _ hj]
      exact (hcomp₂_zero _).symm
  · rw [Mat_.id_apply_of_ne _ _ _ (by simp only [ne_eq, Prod.mk.injEq, hi, false_and,
      not_false_eq_true]), Mat_.id_apply_of_ne _ _ _ hi]
    exact (zero_hcomp₂ _).symm

omit [WhiskeringAdditive B] in
/-- The entry of the identity matrix of the identity family. -/
theorem matId_id_apply (a : B) (u u' : Unit) :
    (𝟙 (matId a) : Mat_.Hom _ _) u u' = 𝟙 (𝟙 a) := by
  cases u; cases u'; exact Mat_.id_apply_self _ _

end MatPlumbing

/-- The objects of the additive completion of `B`: they are the objects of `B`. -/
def LocalMatObj (B : Type u) : Type u := B

namespace LocalMat

/-- The object of `B` that an object of the additive completion of `B` is. -/
def as (a : LocalMatObj B) : B := a

variable [WhiskeringAdditive B] {a b c d e : B}

noncomputable section

/-- Whiskering a matrix on the left by a family: the entries are horizontal composites with
the entries of the identity matrix. -/
def whiskerLeftMat (F : Mat_ (a ⟶ b)) {G G' : Mat_ (b ⟶ c)} (ψ : G ⟶ G') :
    matHComp F G ⟶ matHComp F G' :=
  fun x y => hcomp₂ ((𝟙 F : Mat_.Hom F F) x.1 y.1) (ψ x.2 y.2)

/-- Whiskering a matrix on the right by a family. -/
def whiskerRightMat {F F' : Mat_ (a ⟶ b)} (φ : F ⟶ F') (G : Mat_ (b ⟶ c)) :
    matHComp F G ⟶ matHComp F' G :=
  fun x y => hcomp₂ (φ x.1 y.1) ((𝟙 G : Mat_.Hom G G) x.2 y.2)

/-- The associator of the additive completion: the associators of `B` on the diagonal. -/
def associatorHom (F : Mat_ (a ⟶ b)) (G : Mat_ (b ⟶ c)) (H : Mat_ (c ⟶ d)) :
    matHComp (matHComp F G) H ⟶ matHComp F (matHComp G H) :=
  fun x y => hcomp₂ (hcomp₂ ((𝟙 F : Mat_.Hom F F) x.1.1 y.1)
    ((𝟙 G : Mat_.Hom G G) x.1.2 y.2.1)) ((𝟙 H : Mat_.Hom H H) x.2 y.2.2) ≫
    (α_ (F.X y.1) (G.X y.2.1) (H.X y.2.2)).hom

/-- The inverse of the associator of the additive completion. -/
def associatorInv (F : Mat_ (a ⟶ b)) (G : Mat_ (b ⟶ c)) (H : Mat_ (c ⟶ d)) :
    matHComp F (matHComp G H) ⟶ matHComp (matHComp F G) H :=
  fun x y => hcomp₂ ((𝟙 F : Mat_.Hom F F) x.1 y.1.1)
    (hcomp₂ ((𝟙 G : Mat_.Hom G G) x.2.1 y.1.2) ((𝟙 H : Mat_.Hom H H) x.2.2 y.2)) ≫
    (α_ (F.X y.1.1) (G.X y.1.2) (H.X y.2)).inv

/-- The left unitor of the additive completion: the left unitors of `B` on the diagonal. -/
def leftUnitorHom (G : Mat_ (a ⟶ b)) : matHComp (matId a) G ⟶ G :=
  fun x y => (λ_ (G.X x.2)).hom ≫ (𝟙 G : Mat_.Hom G G) x.2 y

/-- The inverse of the left unitor of the additive completion. -/
def leftUnitorInv (G : Mat_ (a ⟶ b)) : G ⟶ matHComp (matId a) G :=
  fun y x => (𝟙 G : Mat_.Hom G G) y x.2 ≫ (λ_ (G.X x.2)).inv

/-- The right unitor of the additive completion: the right unitors of `B` on the diagonal. -/
def rightUnitorHom (F : Mat_ (a ⟶ b)) : matHComp F (matId b) ⟶ F :=
  fun x y => (ρ_ (F.X x.1)).hom ≫ (𝟙 F : Mat_.Hom F F) x.1 y

/-- The inverse of the right unitor of the additive completion. -/
def rightUnitorInv (F : Mat_ (a ⟶ b)) : F ⟶ matHComp F (matId b) :=
  fun y x => (𝟙 F : Mat_.Hom F F) y x.1 ≫ (ρ_ (F.X x.1)).inv

end

local macro "mat_simp" : tactic => `(tactic| (
  simp only [Mat_.comp_apply, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
    whiskerLeftMat, whiskerRightMat, associatorHom, associatorInv, leftUnitorHom,
    leftUnitorInv, rightUnitorHom, rightUnitorInv, matHComp_id_apply, matId_id_apply,
    hcomp₂_comp_hcomp₂, hcomp₂_comp_hcomp₂_assoc, associator_hom_hcomp₂,
    associator_hom_hcomp₂_assoc, associator_inv_hcomp₂, associator_inv_hcomp₂_assoc,
    associator_hom_whiskerRight_hcomp₂, associator_hom_whiskerRight_hcomp₂_assoc,
    whiskerLeft_associator_hom_hcomp₂, whiskerLeft_associator_hom_hcomp₂_assoc,
    hcomp₂_comp_left (η' := (α_ _ _ _).hom), hcomp₂_comp_right (θ' := (α_ _ _ _).hom),
    id_hcomp₂, hcomp₂_id_unit, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Iso.inv_hom_id, Category.id_comp, Category.comp_id, Mat_.id_apply_self, hcomp₂_id,
    triangle_hcomp₂, triangle_hcomp₂_assoc] <;>
  simp only [← Preadditive.sum_comp, ← Preadditive.comp_sum, Fintype.sum_prod_type, sum_hcomp₂,
    hcomp₂_sum, Mat_.sum_id_comp, Mat_.sum_comp_id, Mat_.sum_comp_id_assoc, Category.assoc,
    matHComp_id_apply, matId_id_apply, Finset.univ_unique, Finset.sum_singleton, pentagon]))

section Laws

variable (F F' F'' : Mat_ (a ⟶ b)) (G G' G'' : Mat_ (b ⟶ c)) (H H' : Mat_ (c ⟶ d))
  (K : Mat_ (d ⟶ e))

/-- The associator followed by its inverse is the identity. -/
theorem associator_hom_inv : associatorHom F G H ≫ associatorInv F G H = 𝟙 _ := by
  ext x y; mat_simp

/-- The inverse of the associator followed by it is the identity. -/
theorem associator_inv_hom : associatorInv F G H ≫ associatorHom F G H = 𝟙 _ := by
  ext x y; mat_simp

/-- The left unitor followed by its inverse is the identity. -/
theorem leftUnitor_hom_inv : leftUnitorHom G ≫ leftUnitorInv G = 𝟙 _ := by ext x y; mat_simp

omit [WhiskeringAdditive B] in
/-- The inverse of the left unitor followed by it is the identity. -/
theorem leftUnitor_inv_hom : leftUnitorInv G ≫ leftUnitorHom G = 𝟙 _ := by ext x y; mat_simp

/-- The right unitor followed by its inverse is the identity. -/
theorem rightUnitor_hom_inv : rightUnitorHom F ≫ rightUnitorInv F = 𝟙 _ := by ext x y; mat_simp

omit [WhiskeringAdditive B] in
/-- The inverse of the right unitor followed by it is the identity. -/
theorem rightUnitor_inv_hom : rightUnitorInv F ≫ rightUnitorHom F = 𝟙 _ := by ext x y; mat_simp

/-- Left whiskering of an identity matrix is the identity. -/
theorem whiskerLeftMat_id : whiskerLeftMat F (𝟙 G) = 𝟙 _ := by ext x y; mat_simp

/-- Left whiskering respects products of matrices. -/
theorem whiskerLeftMat_comp (ψ : G ⟶ G') (ψ' : G' ⟶ G'') :
    whiskerLeftMat F (ψ ≫ ψ') = whiskerLeftMat F ψ ≫ whiskerLeftMat F ψ' := by ext x y; mat_simp

omit [WhiskeringAdditive B] in
/-- Left whiskering by the identity family is conjugation by the left unitors. -/
theorem id_whiskerLeftMat (ψ : F ⟶ F') :
    whiskerLeftMat (matId a) ψ = leftUnitorHom F ≫ ψ ≫ leftUnitorInv F' := by ext x y; mat_simp

/-- Left whiskering by a composite family. -/
theorem comp_whiskerLeftMat (χ : H ⟶ H') :
    whiskerLeftMat (matHComp F G) χ =
      associatorHom F G H ≫ whiskerLeftMat F (whiskerLeftMat G χ) ≫ associatorInv F G H' := by
  ext x y; mat_simp

/-- Right whiskering of an identity matrix is the identity. -/
theorem id_whiskerRightMat : whiskerRightMat (𝟙 F) G = 𝟙 _ := by ext x y; mat_simp

/-- Right whiskering respects products of matrices. -/
theorem comp_whiskerRightMat (φ : F ⟶ F') (φ' : F' ⟶ F'') :
    whiskerRightMat (φ ≫ φ') G = whiskerRightMat φ G ≫ whiskerRightMat φ' G := by
  ext x y; mat_simp

omit [WhiskeringAdditive B] in
/-- Right whiskering by the identity family is conjugation by the right unitors. -/
theorem whiskerRightMat_id (φ : F ⟶ F') :
    whiskerRightMat φ (matId b) = rightUnitorHom F ≫ φ ≫ rightUnitorInv F' := by
  ext x y; mat_simp

/-- Right whiskering by a composite family. -/
theorem whiskerRightMat_comp (φ : F ⟶ F') :
    whiskerRightMat φ (matHComp G H) =
      associatorInv F G H ≫ whiskerRightMat (whiskerRightMat φ G) H ≫ associatorHom F' G H := by
  ext x y; mat_simp

/-- Left and right whiskering commute up to the associators. -/
theorem whisker_assocMat (ψ : G ⟶ G') :
    whiskerRightMat (whiskerLeftMat F ψ) H =
      associatorHom F G H ≫ whiskerLeftMat F (whiskerRightMat ψ H) ≫ associatorInv F G' H := by
  ext x y; mat_simp

/-- The interchange law for matrices. -/
theorem whisker_exchangeMat (φ : F ⟶ F') (ψ : G ⟶ G') :
    whiskerLeftMat F ψ ≫ whiskerRightMat φ G' = whiskerRightMat φ G ≫ whiskerLeftMat F' ψ := by
  ext x y; mat_simp

/-- The pentagon identity of the additive completion. -/
theorem pentagonMat :
    whiskerRightMat (associatorHom F G H) K ≫ associatorHom F (matHComp G H) K ≫
        whiskerLeftMat F (associatorHom G H K) =
      associatorHom (matHComp F G) H K ≫ associatorHom F G (matHComp H K) := by
  ext x y; mat_simp

/-- The triangle identity of the additive completion. -/
theorem triangleMat :
    associatorHom F (matId b) G ≫ whiskerLeftMat F (leftUnitorHom G) =
      whiskerRightMat (rightUnitorHom F) G := by
  ext x y; mat_simp

end Laws

end LocalMat

open LocalMat in
/-- The *additive completion* of a bicategory `B` with additive whiskering: the bicategory with
the objects of `B` in which a 1-morphism from `a` to `b` is a finite family of 1-morphisms of
`B` from `a` to `b`, a formal direct sum, and a 2-morphism between two families is a matrix of
2-morphisms of `B`, composed by matrix multiplication.  The identity of `a` is `matId a`,
composition is `matHComp`, and whiskering, associators and unitors have those of `B` as entries.

See more: muger-subfactors-categories-i p.6
See more: muger-subfactors-categories-i p.5
Convention: composition is diagrammatic; a matrix is indexed as in Mathlib's `Mat_`, source index first, so its entry at `(i, i')` is the source's entry in row `i'` and column `i`. -/
noncomputable instance LocalMat [WhiskeringAdditive B] : Bicategory (LocalMatObj B) where
  Hom a b := Mat_ (as a ⟶ as b)
  id a := matId (as a)
  comp F G := matHComp F G
  homCategory _ _ := inferInstance
  whiskerLeft F _ _ ψ := whiskerLeftMat F ψ
  whiskerRight φ G := whiskerRightMat φ G
  associator F G H := ⟨associatorHom F G H, associatorInv F G H, associator_hom_inv F G H,
    associator_inv_hom F G H⟩
  leftUnitor G := ⟨leftUnitorHom G, leftUnitorInv G, leftUnitor_hom_inv G, leftUnitor_inv_hom G⟩
  rightUnitor F := ⟨rightUnitorHom F, rightUnitorInv F, rightUnitor_hom_inv F,
    rightUnitor_inv_hom F⟩
  whiskerLeft_id := whiskerLeftMat_id
  whiskerLeft_comp F _ _ _ := whiskerLeftMat_comp F _ _ _
  id_whiskerLeft := id_whiskerLeftMat _ _
  comp_whiskerLeft F G _ _ := comp_whiskerLeftMat F G _ _
  id_whiskerRight := id_whiskerRightMat
  comp_whiskerRight φ φ' G := comp_whiskerRightMat _ _ _ G φ φ'
  whiskerRight_id := whiskerRightMat_id _ _
  whiskerRight_comp φ G H := whiskerRightMat_comp _ _ G H φ
  whisker_assoc F _ _ ψ H := whisker_assocMat F _ _ H ψ
  whisker_exchange := whisker_exchangeMat _ _ _ _
  pentagon := pentagonMat
  triangle := triangleMat

namespace LocalMat

variable [WhiskeringAdditive B]

/-- The 2-morphisms of the additive completion are added entrywise. -/
instance preadditive (a b : LocalMatObj B) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (Mat_ (as a ⟶ as b)))

/-- Every finite family of parallel 1-morphisms of the additive completion has a direct sum. -/
instance hasFiniteBiproducts (a b : LocalMatObj B) : HasFiniteBiproducts (a ⟶ b) :=
  inferInstanceAs (HasFiniteBiproducts (Mat_ (as a ⟶ as b)))

end LocalMat

end Bicategory

section AdditiveCompletion

/-- The *additive completion* `A^(+)` of a preadditive category `A`, which is Mathlib's category
`Mat_ A`: an object is a finite family of objects of `A`, a morphism from one family to another is
a matrix of morphisms of `A`, one from each member of the first to each member of the second, and
composition is the matrix product.  It is preadditive for the entrywise sum and has finite
biproducts, given by disjoint unions of families, the empty family being a zero object, so that it
is additive; `Mat_.embedding A` includes `A` as the families with one member.  When `A` is a
monoidal category whose tensor product is additive in each variable, so is `A^(+)`, by
`Mat_.monoidalCategory`.

See more: standard textbooks
Convention: finite families indexed by finite types stand for finite lists; a matrix is indexed source first, as in `Mat_`. -/
abbrev AdditiveCompletion (A : Type u) [Category.{v} A] [Preadditive A] := Mat_ A

end AdditiveCompletion

section MonoidalMat

open Bicategory MonoidalCategory

variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The categories of 1-morphisms of the one-object bicategory of a preadditive monoidal category
are preadditive.  A local instance where it is used, as both types are Mathlib's. -/
@[instance_reducible]
def MonoidalSingleObj.homPreadditive (a b : MonoidalSingleObj C) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive C)

attribute [local instance] MonoidalSingleObj.homPreadditive

variable [MonoidalPreadditive C]

/-- Whiskering is additive in the one-object bicategory of a monoidal preadditive category. -/
instance MonoidalSingleObj.whiskeringAdditive : WhiskeringAdditive (MonoidalSingleObj C) where
  whiskerLeft_add f _ _ η θ := MonoidalPreadditive.whiskerLeft_add (X := f) (f := η) (g := θ)
  add_whiskerRight η θ h := MonoidalPreadditive.add_whiskerRight (f := η) (g := θ) (X := h)

/-- The monoidal structure on the additive completion `AdditiveCompletion C`, that is `Mat_ C`,
of a preadditive category `C` that is monoidal with a tensor product additive in each variable.
It is the composition of the additive completion of the one-object bicategory of `C`: the tensor
product of two families is the family of the tensor products over the pairs of indices, that of
two matrices is their Kronecker product, and the unit is the family with the one member `𝟙_ C`.

See more: standard textbooks
Convention: finite families indexed by finite types stand for finite lists, the pairs of indices for the lexicographically ordered pairs; matrices are indexed source first, as in `Mat_`. -/
noncomputable instance Mat_.monoidalCategory : MonoidalCategory (Mat_ C) :=
  inferInstanceAs (MonoidalCategory
    (EndMonoidal (show LocalMatObj (MonoidalSingleObj C) from MonoidalSingleObj.star C)))

end MonoidalMat

end CategoryTheory
