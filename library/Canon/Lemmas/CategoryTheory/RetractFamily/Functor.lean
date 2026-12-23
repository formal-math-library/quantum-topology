/-
The equivalence between two linear categories, each generated under finite direct sums and
retracts by a family of objects, that is induced by an isomorphism between the full
subcategories on the two families.
-/
import Canon.Lemmas.CategoryTheory.RetractFamily.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The equivalence induced by an isomorphism of generating families

Let `P : M → C` and `P' : M → C'` be families of objects of two linear categories and `Φ` a
linear functor between the full subcategories on them (`CategoryTheory.FamilyHom`).

* `FamilyHom.exists_matched`: if `C'` has finite direct sums and split idempotents, a
  presentation of an object of `C` as a retract of a sum of members of `P` has a counterpart
  in `C'`: an object with a presentation over `P'` with the same index data whose idempotent
  matrix is the image of the first.
* `RetractPres.Generates P`: every object is a retract of a finite direct sum of members.
* `FamilyHom.transferFunctor Φ g : C ⥤ C'`: an object goes to the counterpart of its
  chosen presentation and a morphism to the morphism with the image matrix. It is additive,
  linear, full and faithful when the maps of `Φ` are bijective, and then an equivalence when
  `P'` generates `C'` and `C` has finite direct sums and split idempotents too
  (`FamilyHom.transferFunctor_isEquivalence`).
-/

namespace CategoryTheory

open Limits

universe w v u v' u' uM

namespace FamilyHom

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] {M : Type uM}
  {P : M → C} {P' : M → C'} (Φ : FamilyHom k P P')

/-- A presentation of an object of the first category has a counterpart in the second, when
the second has finite direct sums and split idempotents: an object with a presentation over
the second family, with the same index data, such that the identities correspond. -/
theorem exists_matched [HasFiniteBiproducts C'] [IsIdempotentComplete C'] {I : Type}
    [Fintype I] {d : I → M} {Y : C} (p : RetractPres P d Y) :
    ∃ (Y' : C') (p' : RetractPres P' d Y'), Φ.Rel p p p' p' (𝟙 Y) (𝟙 Y') := by
  classical
  let m : ∀ i j, P' (d i) ⟶ P' (d j) := fun i j => Φ.hom _ _ (p.r i ≫ p.s j)
  have hm : ∀ i l, ∑ j, m i j ≫ m j l = m i l := by
    intro i l
    have h1 : ∀ j, m i j ≫ m j l = Φ.hom _ _ ((p.r i ≫ p.s j) ≫ p.r j ≫ p.s l) := fun j =>
      (Φ.map_comp _ _).symm
    simp only [h1]
    rw [← map_sum]
    have h2 : ∀ j, (p.r i ≫ p.s j) ≫ p.r j ≫ p.s l = p.r i ≫ (p.s j ≫ p.r j) ≫ p.s l := by
      intro j
      simp only [Category.assoc]
    simp only [h2]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, p.sum_s_r, Category.id_comp]
  let B : C' := ⨁ fun i => P' (d i)
  let E : B ⟶ B := biproduct.matrix m
  have hE : ∀ i j, biproduct.ι (fun i => P' (d i)) i ≫ E ≫ biproduct.π (fun i => P' (d i)) j =
      m i j := fun i j => biproduct.matrix_components m i j
  have hEE : E ≫ E = E := by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun l => ?_
    have h1 : E ≫ E = ∑ j, (E ≫ biproduct.π (fun i => P' (d i)) j) ≫
        biproduct.ι (fun i => P' (d i)) j ≫ E := by
      have h2 : ∀ j, (E ≫ biproduct.π (fun i => P' (d i)) j) ≫
          biproduct.ι (fun i => P' (d i)) j ≫ E =
          E ≫ (biproduct.π (fun i => P' (d i)) j ≫ biproduct.ι (fun i => P' (d i)) j) ≫ E := by
        intro j
        simp only [Category.assoc]
      simp only [h2]
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total, Category.id_comp]
    have h3 : biproduct.ι (fun i => P' (d i)) i ≫ (E ≫ E) ≫ biproduct.π (fun i => P' (d i)) l =
        ∑ j, m i j ≫ m j l := by
      rw [h1]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hE i j, ← hE j l]
      simp only [Category.assoc]
    have h4 : biproduct.ι (fun i => P' (d i)) i ≫ (E ≫ E) ≫ biproduct.π (fun i => P' (d i)) l =
        biproduct.ι (fun i => P' (d i)) i ≫ E ≫ biproduct.π (fun i => P' (d i)) l := by
      rw [h3, hm i l, hE i l]
    simpa only [Category.assoc] using h4
  obtain ⟨Y', incl, proj, h1, h2⟩ := IsIdempotentComplete.idempotents_split B E hEE
  refine ⟨Y', ⟨fun i => incl ≫ biproduct.π (fun i => P' (d i)) i,
    fun i => biproduct.ι (fun i => P' (d i)) i ≫ proj, ?_⟩, fun i j => ?_⟩
  · have h3 : ∀ i, (incl ≫ biproduct.π (fun i => P' (d i)) i) ≫
        biproduct.ι (fun i => P' (d i)) i ≫ proj =
        incl ≫ (biproduct.π (fun i => P' (d i)) i ≫ biproduct.ι (fun i => P' (d i)) i) ≫
          proj := by
      intro i
      simp only [Category.assoc]
    simp only [h3]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total, Category.id_comp, h1]
  · simp only [RetractPres.entry, Category.id_comp, Category.assoc]
    change m i j = _
    rw [← hE i j, ← h2]
    simp only [Category.assoc]

end FamilyHom

/-- The family `P` generates the category under finite direct sums and retracts: every object
has a presentation as a retract of a finite direct sum of members of `P`. -/
def RetractPres.Generates {C : Type u} [Category.{v} C] [Preadditive C] {M : Type uM}
    (P : M → C) : Prop :=
  ∀ Y : C, ∃ (n : ℕ) (d : Fin n → M), Nonempty (RetractPres P d Y)

namespace RetractPres.Generates

variable {C : Type u} [Category.{v} C] [Preadditive C] {M : Type uM} {P : M → C}
  (g : RetractPres.Generates P)

/-- The number of summands of the chosen presentation of an object. -/
noncomputable def card (Y : C) : ℕ :=
  (g Y).choose

/-- The members of the family in the chosen presentation of an object. -/
noncomputable def deg (Y : C) : Fin (g.card Y) → M :=
  (g Y).choose_spec.choose

/-- The chosen presentation of an object. -/
noncomputable def pres (Y : C) : RetractPres P (g.deg Y) Y :=
  (g Y).choose_spec.choose_spec.some

end RetractPres.Generates

namespace FamilyHom

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] {M : Type uM}
  {P : M → C} {P' : M → C'} (Φ : FamilyHom k P P') (g : RetractPres.Generates P)

section Functor

variable [HasFiniteBiproducts C'] [IsIdempotentComplete C']

/-- The object of the second category that is the counterpart of the chosen presentation of
an object of the first. -/
noncomputable def transferObj (Y : C) : C' :=
  (Φ.exists_matched (g.pres Y)).choose

/-- The presentation of the counterpart of an object. -/
noncomputable def transferPres (Y : C) : RetractPres P' (g.deg Y) (Φ.transferObj g Y) :=
  (Φ.exists_matched (g.pres Y)).choose_spec.choose

/-- The identity of an object corresponds to the identity of its counterpart. -/
theorem rel_id (Y : C) :
    Φ.Rel (g.pres Y) (g.pres Y) (Φ.transferPres g Y) (Φ.transferPres g Y) (𝟙 Y)
      (𝟙 (Φ.transferObj g Y)) :=
  (Φ.exists_matched (g.pres Y)).choose_spec.choose_spec

/-- The functor between two linear categories induced by a linear functor between the full
subcategories on two families, the first of which generates its category: an object goes to
the counterpart of its chosen presentation, a morphism to the morphism whose matrix is the
image of its matrix. -/
noncomputable def transferFunctor : C ⥤ C' where
  obj Y := Φ.transferObj g Y
  map {Y Z} f :=
    Φ.transfer (g.pres Y) (g.pres Z) (Φ.transferPres g Y) (Φ.transferPres g Z) f
  map_id Y := (Rel.eq_transfer (Φ.rel_id g Y) (Φ.rel_id g Y) (Φ.rel_id g Y)).symm
  map_comp {X Y Z} f f' :=
    (Rel.eq_transfer ((rel_transfer (Φ.rel_id g X) (Φ.rel_id g Y) f).comp
      (rel_transfer (Φ.rel_id g Y) (Φ.rel_id g Z) f')) (Φ.rel_id g X) (Φ.rel_id g Z)).symm

/-- A morphism corresponds to its image under the transfer functor. -/
theorem rel_transferFunctor_map {Y Z : C} (f : Y ⟶ Z) :
    Φ.Rel (g.pres Y) (g.pres Z) (Φ.transferPres g Y) (Φ.transferPres g Z) f
      ((Φ.transferFunctor g).map f) :=
  rel_transfer (Φ.rel_id g Y) (Φ.rel_id g Z) f

/-- The transfer functor is additive. -/
instance transferFunctor_additive : (Φ.transferFunctor g).Additive where
  map_add {_ _ f f'} :=
    (Φ.rel_transferFunctor_map g (f + f')).unique
      ((Φ.rel_transferFunctor_map g f).add (Φ.rel_transferFunctor_map g f'))

/-- The transfer functor is linear. -/
instance transferFunctor_linear : (Φ.transferFunctor g).Linear k where
  map_smul {_ _} f a :=
    (Φ.rel_transferFunctor_map g (a • f)).unique ((Φ.rel_transferFunctor_map g f).smul a)

/-- The transfer functor is faithful when the maps of morphism spaces are injective. -/
theorem transferFunctor_faithful (hΦ : ∀ m n, Function.Injective (Φ.hom m n)) :
    (Φ.transferFunctor g).Faithful where
  map_injective {_ _ f f'} h :=
    (Φ.rel_transferFunctor_map g f).injective hΦ (h ▸ Φ.rel_transferFunctor_map g f')

/-- The transfer functor is full when the maps of morphism spaces are bijective. -/
theorem transferFunctor_full (hΦ : ∀ m n, Function.Bijective (Φ.hom m n)) :
    (Φ.transferFunctor g).Full where
  map_surjective {Y Z} f' := by
    have hY : (Φ.symm hΦ).Rel (Φ.transferPres g Y) (Φ.transferPres g Y) (g.pres Y) (g.pres Y)
        (𝟙 (Φ.transferObj g Y)) (𝟙 Y) := fun i j =>
      (hΦ _ _).1 ((Φ.hom_symm_hom_apply hΦ _).trans (Φ.rel_id g Y i j).symm)
    have hZ : (Φ.symm hΦ).Rel (Φ.transferPres g Z) (Φ.transferPres g Z) (g.pres Z) (g.pres Z)
        (𝟙 (Φ.transferObj g Z)) (𝟙 Z) := fun i j =>
      (hΦ _ _).1 ((Φ.hom_symm_hom_apply hΦ _).trans (Φ.rel_id g Z i j).symm)
    exact ⟨(Φ.symm hΦ).transfer (Φ.transferPres g Y) (Φ.transferPres g Z) (g.pres Y) (g.pres Z) f',
      (Φ.rel_transferFunctor_map g _).unique (Rel.of_symm (rel_transfer hY hZ f'))⟩

/-- The transfer functor carries an object with an arbitrary presentation to an object
isomorphic to any object of the second category with a matched presentation. -/
noncomputable def transferFunctorObjIso {I : Type} [Fintype I] {d : I → M} {Y : C}
    (p : RetractPres P d Y) {Y' : C'} (p' : RetractPres P' d Y')
    (hp : Φ.Rel p p p' p' (𝟙 Y) (𝟙 Y')) : (Φ.transferFunctor g).obj Y ≅ Y' :=
  transferIso (Φ.rel_id g Y) hp (Iso.refl Y)

/-- The transfer functor sends a member of the first family to an object isomorphic to the
member of the second family with the same index. -/
theorem nonempty_transferFunctor_obj_iso (m : M) :
    Nonempty ((Φ.transferFunctor g).obj (P m) ≅ P' m) := by
  refine ⟨Φ.transferFunctorObjIso g (RetractPres.single P m) (RetractPres.single P' m)
    fun i j => ?_⟩
  rw [RetractPres.entry_single, RetractPres.entry_single, Φ.map_id]

end Functor

variable [HasFiniteBiproducts C] [IsIdempotentComplete C] [HasFiniteBiproducts C']
  [IsIdempotentComplete C']

/-- The transfer functor is essentially surjective when the maps of morphism spaces are bijective
and the second family generates the second category. -/
theorem transferFunctor_essSurj (hΦ : ∀ m n, Function.Bijective (Φ.hom m n))
    (g' : RetractPres.Generates P') : (Φ.transferFunctor g).EssSurj where
  mem_essImage Y' := by
    obtain ⟨Y, p, hp⟩ := (Φ.symm hΦ).exists_matched (g'.pres Y')
    exact ⟨Y, ⟨Φ.transferFunctorObjIso g p (g'.pres Y') (Rel.of_symm hp)⟩⟩

/-- The transfer functor is an equivalence when the maps of morphism spaces are bijective and
both families generate their categories. -/
theorem transferFunctor_isEquivalence (hΦ : ∀ m n, Function.Bijective (Φ.hom m n))
    (g' : RetractPres.Generates P') : (Φ.transferFunctor g).IsEquivalence :=
  haveI := Φ.transferFunctor_essSurj g hΦ g'
  haveI := Φ.transferFunctor_faithful g fun m n => (hΦ m n).1
  haveI := Φ.transferFunctor_full g hΦ
  { }

end FamilyHom

end CategoryTheory
