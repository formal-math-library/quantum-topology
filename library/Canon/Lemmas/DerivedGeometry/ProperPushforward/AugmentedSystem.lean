import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Finset.Insert
import Mathlib.CategoryTheory.NatIso

/-!
# Systems on finite subsets from augmented systems on the nonempty ones

A functor on the nonempty finite subsets of a set with a cocone map from one object extends to a
functor on all finite subsets with that object at the empty set.  All transition maps from `s` to
`insert j s` of the extension become invertible under a functor when those of the functor and the
map to the component of `{j}` do.

## Main definitions and results

* `CategoryTheory.FinsetComplex.augmentedSystem`: the extension, with its components;
* `CategoryTheory.FinsetComplex.isIso_map_augmentedSystem_map_insert`: the criterion.
-/

universe w v u

noncomputable section

namespace CategoryTheory.FinsetComplex

variable {κ : Type w} {C : Type u} [Category.{v} C] (F : {s : Finset κ // s.Nonempty} ⥤ C)
  {E : C} (ε : (Functor.const _).obj E ⟶ F)

open scoped Classical in
/-- The object at a finite subset. -/
def augmentedObj (E : C) (s : Finset κ) : C :=
  if h : s.Nonempty then F.obj ⟨s, h⟩ else E

/-- The object at a nonempty subset is that of the functor. -/
def augmentedObjIso (E : C) (s : {s : Finset κ // s.Nonempty}) :
    augmentedObj F E s.1 ≅ F.obj s :=
  eqToIso (dif_pos s.2)

/-- The object at the empty subset is the augmentation. -/
def augmentedObjIsoEmpty (E : C) (s : Finset κ) (h : ¬s.Nonempty) : augmentedObj F E s ≅ E :=
  eqToIso (dif_neg h)

open scoped Classical in
/-- The map for an inclusion. -/
def augmentedMap {s t : Finset κ} (h : s ≤ t) : augmentedObj F E s ⟶ augmentedObj F E t :=
  if hs : s.Nonempty then
    (augmentedObjIso F E ⟨s, hs⟩).hom ≫
      F.map (homOfLE (show (⟨s, hs⟩ : {s : Finset κ // s.Nonempty}) ≤ ⟨t, hs.mono h⟩ from h)) ≫
        (augmentedObjIso F E ⟨t, hs.mono h⟩).inv
  else if ht : t.Nonempty then
    (augmentedObjIsoEmpty F E s hs).hom ≫ ε.app ⟨t, ht⟩ ≫ (augmentedObjIso F E ⟨t, ht⟩).inv
  else (augmentedObjIsoEmpty F E s hs).hom ≫ (augmentedObjIsoEmpty F E t ht).inv

theorem augmentedMap_of_nonempty (s t : {s : Finset κ // s.Nonempty}) (h : s ≤ t) :
    augmentedMap F ε (show s.1 ≤ t.1 from h) =
      (augmentedObjIso F E s).hom ≫ F.map (homOfLE h) ≫ (augmentedObjIso F E t).inv :=
  dif_pos s.2

theorem augmentedMap_of_empty {s : Finset κ} (hs : ¬s.Nonempty) (t : {s : Finset κ // s.Nonempty})
    (h : s ≤ t.1) :
    augmentedMap F ε h = (augmentedObjIsoEmpty F E s hs).hom ≫ ε.app t ≫
      (augmentedObjIso F E t).inv :=
  (dif_neg hs).trans (dif_pos t.2)

/-- **The system on all finite subsets.** -/
def augmentedSystem : Finset κ ⥤ C where
  obj := augmentedObj F E
  map h := augmentedMap F ε (leOfHom h)
  map_id s := by
    by_cases hs : s.Nonempty
    · rw [augmentedMap_of_nonempty F ε ⟨s, hs⟩ ⟨s, hs⟩ le_rfl,
        show homOfLE (le_refl (⟨s, hs⟩ : {s : Finset κ // s.Nonempty})) = 𝟙 _ from rfl, F.map_id,
        Category.id_comp, Iso.hom_inv_id]
    · simp [augmentedMap, hs]
  map_comp {s t r} h h' := by
    by_cases hs : s.Nonempty
    · let S : {s : Finset κ // s.Nonempty} := ⟨s, hs⟩
      let T : {s : Finset κ // s.Nonempty} := ⟨t, hs.mono (leOfHom h)⟩
      let R : {s : Finset κ // s.Nonempty} := ⟨r, T.2.mono (leOfHom h')⟩
      rw [augmentedMap_of_nonempty F ε S T (leOfHom h), augmentedMap_of_nonempty F ε T R (leOfHom h'),
        augmentedMap_of_nonempty F ε S R ((leOfHom h).trans (leOfHom h'))]
      simp [← F.map_comp_assoc]
    · by_cases ht : t.Nonempty
      · let T : {s : Finset κ // s.Nonempty} := ⟨t, ht⟩
        let R : {s : Finset κ // s.Nonempty} := ⟨r, T.2.mono (leOfHom h')⟩
        rw [augmentedMap_of_empty F ε hs T (leOfHom h), augmentedMap_of_nonempty F ε T R (leOfHom h'),
          augmentedMap_of_empty F ε hs R ((leOfHom h).trans (leOfHom h'))]
        have := ε.naturality (homOfLE (show T ≤ R from leOfHom h'))
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at this
        simp [this]
      · by_cases hr : r.Nonempty
        · let R : {s : Finset κ // s.Nonempty} := ⟨r, hr⟩
          rw [augmentedMap_of_empty F ε hs R ((leOfHom h).trans (leOfHom h')),
            augmentedMap_of_empty F ε ht R (leOfHom h')]
          simp [augmentedMap, hs, ht]
        · simp [augmentedMap, hs, ht, hr]

/-- **All maps `s ⟶ insert j s` are invertible** after a functor when those of the functor on the
nonempty subsets are and the map to the component of `{j}` is. -/
theorem isIso_map_augmentedSystem_map_insert [DecidableEq κ] {C' : Type*} [Category* C']
    (Φ : C ⥤ C') (j : κ) [IsIso (Φ.map (ε.app ⟨{j}, Finset.singleton_nonempty j⟩))]
    (hF : ∀ s : {s : Finset κ // s.Nonempty}, IsIso (Φ.map (F.map (homOfLE
      (show s ≤ (⟨insert j s.1, Finset.insert_nonempty j s.1⟩ : {s : Finset κ // s.Nonempty})
        from Finset.subset_insert j s.1)))))
    (s : Finset κ) :
    IsIso (Φ.map ((augmentedSystem F ε).map (homOfLE (Finset.subset_insert j s)))) := by
  show IsIso (Φ.map (augmentedMap F ε (Finset.subset_insert j s)))
  by_cases hs : s.Nonempty
  · rw [augmentedMap_of_nonempty F ε ⟨s, hs⟩ ⟨_, Finset.insert_nonempty j s⟩
      (Finset.subset_insert j s), Φ.map_comp, Φ.map_comp]
    have := hF ⟨s, hs⟩
    infer_instance
  · have key : ∀ (t : Finset κ) (_ : t = {j}) (h : s ≤ t),
        IsIso (Φ.map (augmentedMap F ε h)) := by
      rintro _ rfl h
      rw [augmentedMap_of_empty F ε hs ⟨{j}, Finset.singleton_nonempty j⟩ h, Φ.map_comp,
        Φ.map_comp]
      infer_instance
    exact key _ (by rw [Finset.not_nonempty_iff_eq_empty.1 hs]; rfl) _

end CategoryTheory.FinsetComplex

end
