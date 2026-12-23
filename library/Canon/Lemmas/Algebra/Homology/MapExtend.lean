import Mathlib.Algebra.Homology.Embedding.Extend

/-!
# Extension along an embedding of complex shapes commutes with additive functors

For an additive functor `F` and an embedding of complex shapes, applying `F` termwise and
extending by zero can be done in either order, naturally in the complex.

## Main results

* `HomologicalComplex.mapExtendIso`
* `HomologicalComplex.mapExtendIso_hom_naturality`
-/

universe u₁ u₂ v v'

open CategoryTheory Limits

noncomputable section

namespace HomologicalComplex

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [HasZeroObject C] {D : Type u₂}
  [Category.{v'} D] [Preadditive D] [HasZeroObject D] (F : C ⥤ D) [F.Additive]
  {κ κ' : Type*} {c : ComplexShape κ} {c' : ComplexShape κ'} (K : HomologicalComplex C c)
  (e : c.Embedding c')

open Classical in
/-- The component of `mapExtendIso`. -/
def mapExtendXIso (i' : κ') :
    ((F.mapHomologicalComplex c').obj (K.extend e)).X i' ≅
      (((F.mapHomologicalComplex c).obj K).extend e).X i' :=
  if h : ∃ i, e.f i = i' then
    F.mapIso (K.extendXIso e h.choose_spec) ≪≫
      (extendXIso ((F.mapHomologicalComplex c).obj K) e h.choose_spec).symm
  else
    (F.map_isZero (K.isZero_extend_X e i' (fun i hi ↦ h ⟨i, hi⟩))).iso
      (isZero_extend_X _ e i' (fun i hi ↦ h ⟨i, hi⟩))

lemma mapExtendXIso_eq {i' : κ'} {i : κ} (h : e.f i = i') :
    mapExtendXIso F K e i' = F.mapIso (K.extendXIso e h) ≪≫
      (extendXIso ((F.mapHomologicalComplex c).obj K) e h).symm := by
  have h' : ∃ i, e.f i = i' := ⟨i, h⟩
  obtain rfl : h'.choose = i := e.injective_f (h'.choose_spec.trans h.symm)
  simp only [mapExtendXIso, h', ↓reduceDIte]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- An additive functor commutes with the extension of complexes along an embedding. -/
def mapExtendIso : (F.mapHomologicalComplex c').obj (K.extend e) ≅
    ((F.mapHomologicalComplex c).obj K).extend e :=
  Hom.isoOfComponents (mapExtendXIso F K e) fun i' j' _ ↦ by
    by_cases hi : ∃ i, e.f i = i'
    · by_cases hj : ∃ j, e.f j = j'
      · obtain ⟨i, hi⟩ := hi
        obtain ⟨j, hj⟩ := hj
        rw [mapExtendXIso_eq F K e hi, mapExtendXIso_eq F K e hj]
        rw [Functor.mapHomologicalComplex_obj_d, K.extend_d_eq e hi hj, extend_d_eq _ e hi hj]
        rw [Functor.map_comp, Functor.map_comp]
        change (F.map (K.extendXIso e hi).hom ≫
            (extendXIso ((F.mapHomologicalComplex c).obj K) e hi).inv) ≫
          (extendXIso ((F.mapHomologicalComplex c).obj K) e hi).hom ≫ F.map (K.d i j) ≫
            (extendXIso ((F.mapHomologicalComplex c).obj K) e hj).inv =
          (F.map (K.extendXIso e hi).hom ≫ F.map (K.d i j) ≫ F.map (K.extendXIso e hj).inv) ≫
            F.map (K.extendXIso e hj).hom ≫
              (extendXIso ((F.mapHomologicalComplex c).obj K) e hj).inv
        simp [Iso.map_inv_hom_id_assoc]
      · exact (isZero_extend_X _ e j' (fun j h ↦ hj ⟨j, h⟩)).eq_of_tgt _ _
    · exact (F.map_isZero (K.isZero_extend_X e i' (fun i h ↦ hi ⟨i, h⟩))).eq_of_src _ _

variable {K} {L : HomologicalComplex C c}

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- `mapExtendIso` is natural in the complex. -/
lemma mapExtendIso_hom_naturality (φ : K ⟶ L) :
    (F.mapHomologicalComplex c').map (extendMap φ e) ≫ (mapExtendIso F L e).hom =
      (mapExtendIso F K e).hom ≫ extendMap ((F.mapHomologicalComplex c).map φ) e := by
  ext i'
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi
    change F.map ((extendMap φ e).f i') ≫ (mapExtendXIso F L e i').hom =
      (mapExtendXIso F K e i').hom ≫ (extendMap ((F.mapHomologicalComplex c).map φ) e).f i'
    rw [mapExtendXIso_eq F L e hi, mapExtendXIso_eq F K e hi, extendMap_f φ e hi,
      extendMap_f _ e hi]
    change F.map ((K.extendXIso e hi).hom ≫ φ.f i ≫ (L.extendXIso e hi).inv) ≫
        F.map (L.extendXIso e hi).hom ≫
          (extendXIso ((F.mapHomologicalComplex c).obj L) e hi).inv =
      (F.map (K.extendXIso e hi).hom ≫
          (extendXIso ((F.mapHomologicalComplex c).obj K) e hi).inv) ≫
        (extendXIso ((F.mapHomologicalComplex c).obj K) e hi).hom ≫ F.map (φ.f i) ≫
          (extendXIso ((F.mapHomologicalComplex c).obj L) e hi).inv
    simp [Iso.map_inv_hom_id_assoc]
  · exact (F.map_isZero (K.isZero_extend_X e i' fun i h ↦ hi ⟨i, h⟩)).eq_of_src _ _

end HomologicalComplex
