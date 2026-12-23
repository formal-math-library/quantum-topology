/-
Indecomposable objects of completed categories of 1-morphisms.
-/
import Canon.Lemmas.Bicategory.Graded
import Canon.Lemmas.Bicategory.GradedDecategorification

/-!
# Indecomposable objects of completed categories

Lemmas on indecomposable objects, for the tests of the sets `[Ḃ]` of classes of indecomposable
1-morphisms of a graded bicategory.

* `CategoryTheory.indecomposable_of_forall_idempotent`: an object with nonzero identity whose
  only idempotent endomorphisms are zero and the identity is indecomposable;
* `CategoryTheory.indecomposable_karoubi_embedding`: the summand cut out by a primitive
  idempotent is indecomposable in the completed category;
* `CategoryTheory.not_indecomposable_karoubi_of_subsingleton`: without nonzero morphisms there
  are no indecomposable objects;
* `CategoryTheory.Indecomposable.map_of_inverse`: an additive functor that is invertible up to
  isomorphism on objects preserves indecomposable objects;
* `Shifted.karIdShift`, `Shifted.karIdShiftCancel`: the identity 1-morphisms with a grading
  shift in the completed categories; composing with them shifts an object, and the shifts by
  `n` and by `-n` undo each other;
* `zeroGrading`: the one-object bicategory of the zero ring, graded.
-/

namespace CategoryTheory

open Limits Idempotents

universe v u v' u'

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- An object of a preadditive category with binary biproducts whose identity is not zero and
whose only idempotent endomorphisms are zero and the identity is indecomposable. -/
theorem indecomposable_of_forall_idempotent {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] (X : C) (h1 : 𝟙 X ≠ 0)
    (h : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) : Indecomposable X := by
  refine ⟨fun hX => h1 (hX.eq_of_src _ _), fun Y Z i => ?_⟩
  have hp : ∃ p : Y ⊞ Z ⟶ Y ⊞ Z, p = biprod.fst ≫ biprod.inl := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ := hp
  have hpp : p ≫ p = p := by rw [hp]; simp
  have hY : 𝟙 Y = biprod.inl ≫ p ≫ biprod.fst := by rw [hp]; simp
  have hZ : biprod.inr ≫ p ≫ biprod.snd = (0 : Z ⟶ Z) := by rw [hp]; simp
  have he : (i.hom ≫ p ≫ i.inv) ≫ (i.hom ≫ p ≫ i.inv) = i.hom ≫ p ≫ i.inv := by
    simp [reassoc_of% hpp]
  have key : p = i.inv ≫ (i.hom ≫ p ≫ i.inv) ≫ i.hom := by simp
  rcases h _ he with h0 | h1'
  · left
    rw [IsZero.iff_id_eq_zero, hY, key, h0]
    simp
  · right
    rw [IsZero.iff_id_eq_zero, ← hZ, key, h1']
    simp

/-- The summand of an object `F` of a preadditive category cut out by a nonzero idempotent `e`
that dominates no idempotent other than zero and itself is an indecomposable object of the
category completed by formal finite direct sums and images of idempotents. -/
theorem indecomposable_karoubi_embedding {C : Type u} [Category.{v} C] [Preadditive C] {F : C}
    (e : F ⟶ F) (he : e ≫ e = e) (h1 : e ≠ 0)
    (h : ∀ g : F ⟶ F, g ≫ g = g → e ≫ g ≫ e = g → g = 0 ∨ g = e) :
    Indecomposable (⟨(Mat_.embedding C).obj F, (Mat_.embedding C).map e, by
      rw [← Functor.map_comp, he]⟩ : Karoubi (Mat_ C)) := by
  refine indecomposable_of_forall_idempotent _ (fun h0 => h1 ?_) fun φ hφ => ?_
  · rw [Karoubi.hom_eq_zero_iff, Karoubi.id_f] at h0
    exact (Mat_.embedding C).map_injective (h0.trans ((Mat_.embedding C).map_zero F F).symm)
  · obtain ⟨g, hg⟩ := (Mat_.embedding C).map_surjective φ.f
    have hgg : g ≫ g = g := by
      apply (Mat_.embedding C).map_injective
      rw [Functor.map_comp, hg, ← Karoubi.comp_f, hφ]
    have hge : e ≫ g ≫ e = g := by
      apply (Mat_.embedding C).map_injective
      rw [Functor.map_comp, Functor.map_comp, hg]
      exact φ.comm
    rcases h g hgg hge with rfl | rfl
    · left
      rw [Karoubi.hom_eq_zero_iff, ← hg, Functor.map_zero]
    · right
      rw [Karoubi.hom_ext_iff, ← hg, Karoubi.id_f]

/-- In a preadditive category all of whose groups of morphisms are trivial, no object of the
category completed by formal finite direct sums and images of idempotents is indecomposable. -/
theorem not_indecomposable_karoubi_of_subsingleton {C : Type u} [Category.{v} C] [Preadditive C]
    [∀ X Y : C, Subsingleton (X ⟶ Y)] (P : Karoubi (Mat_ C)) : ¬Indecomposable P := fun h =>
  h.1 ((IsZero.iff_id_eq_zero P).2 (Karoubi.hom_ext _ _
    (funext fun _ => funext fun _ => Subsingleton.elim _ _)))

/-- An additive functor with an additive inverse up to isomorphism on objects carries
indecomposable objects to indecomposable objects. -/
theorem Indecomposable.map_of_inverse {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasFiniteBiproducts D] (F : C ⥤ D) (G : D ⥤ C) [F.Additive] [G.Additive]
    (hGF : ∀ X : C, Nonempty (G.obj (F.obj X) ≅ X))
    (hFG : ∀ Y : D, Nonempty (F.obj (G.obj Y) ≅ Y)) {X : C} (hX : Indecomposable X) :
    Indecomposable (F.obj X) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts G
  refine ⟨fun hz => hX.1 ((G.map_isZero hz).of_iso (hGF X).some.symm), fun Y Z i => ?_⟩
  have j : X ≅ G.obj Y ⊞ G.obj Z := (hGF X).some.symm ≪≫ G.mapIso i ≪≫ G.mapBiprod Y Z
  exact (hX.2 _ _ j).imp (fun h => (F.map_isZero h).of_iso (hFG Y).some.symm)
    fun h => (F.map_isZero h).of_iso (hFG Z).some.symm

end CategoryTheory

namespace CategoryTheory.Bicategory

open Bicategory Idempotents KTheory Limits

universe w v u

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

namespace Shifted

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The identity 1-morphism of `a` with grading shift `n`, as an object of the completed
category of shifted 1-morphisms. -/
noncomputable def karIdShift (a : Shifted B) (n : ℤ) : Karoubi (Mat_ (a ⟶ a)) :=
  karOfIdem (idShift a n) (𝟙 _) (Category.id_comp _)

/-- The composite of the identities shifted by `m` and by `n` is the identity shifted by
`m + n`. -/
noncomputable def karIdShiftComp (a : Shifted B) (m n : ℤ) :
    karComp (karIdShift a m) (karIdShift a n) ≅ karIdShift a (m + n) :=
  karOfIdemComp _ _ _ _ _ _ ≪≫ karOfIdemIso _ _ (idShiftAdd a m n).hom (idShiftAdd a m n).inv
    (by rw [Iso.hom_inv_id, hcomp₂_idB]) (Iso.inv_hom_id _)

/-- Shifting an object of the completed category by `n` and then by `m` gives it back when
`m + n = 0`. -/
noncomputable def karIdShiftCancel {a b : Shifted B} (P : Karoubi (Mat_ (a ⟶ b))) {m n : ℤ}
    (h : m + n = 0) : karComp (karIdShift a m) (karComp (karIdShift a n) P) ≅ P :=
  (karAssoc _ _ _).symm ≪≫
    (karCompRight a P).mapIso (karIdShiftComp a m n ≪≫ eqToIso (by
      rw [h]
      simp [karIdShift, karOfIdem, karOne, matOfMap_id, idShift_zero])) ≪≫ karLeftUnitor P

end Shifted

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory

universe u

/-- The one-object bicategory of the zero ring, graded in the only possible way: every
homogeneous part of its group of 2-morphisms is zero. -/
@[instance_reducible]
def zeroGrading : Grading (RingBicat PUnit.{u + 1}) where
  deg _ _ _ := ⊥
  isInternal _ _ :=
    ⟨fun _ _ _ => DFinsupp.ext fun _ => Subsingleton.elim _ _,
      fun _ => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩⟩
  id_mem _ := Subsingleton.elim (α := PUnit) _ _
  comp_mem _ _ := Subsingleton.elim (α := PUnit) _ _
  whiskerLeft_mem _ _ _ _ _ _ := Subsingleton.elim (α := PUnit) _ _
  whiskerRight_mem _ _ := Subsingleton.elim (α := PUnit) _ _
  associator_hom_mem _ _ _ := Subsingleton.elim (α := PUnit) _ _
  leftUnitor_hom_mem _ := Subsingleton.elim (α := PUnit) _ _
  rightUnitor_hom_mem _ := Subsingleton.elim (α := PUnit) _ _

end CategoryTheory.Bicategory
