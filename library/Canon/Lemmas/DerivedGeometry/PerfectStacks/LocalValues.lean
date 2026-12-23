import Canon.Lemmas.CategoryTheory.Monoidal.ReflectiveUnit
import Canon.Lemmas.DerivedGeometry.PerfectStacks.SectionRing

/-!
# Sheaves pushed forward from a chart and their values on it

Let a monoidal functor `l` with a right adjoint invert `e : 𝟙 ⟶ A`, and let the unit of the
adjunction be invertible at the objects `A ⊗ F`, as for restriction to an affine open and the
pushforward `A` of its structure sheaf.  Then maps `𝟙 ⟶ A ⊗ F` are maps `l 𝟙 ⟶ l F`, an
endomorphism of `A` becoming the scalar it has on the unit.  Let `l` factor up to isomorphism
through an additive category by a fully faithful functor, as restriction does through modules.
Then zero values and torsion pass from that category to the objects `A ⊗ F`.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main results

* `DerivedGeometry.PerfectStacks.isZero_tensor_iff_isZero_value`: zero values.
* `DerivedGeometry.PerfectStacks.exists_whiskerRight_eq_zero_of_value`: torsion.
* `DerivedGeometry.PerfectStacks.eq_zero_of_sections`: sections detect maps out of the unit.
-/

open CategoryTheory Category Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

universe v v' v'' u u' u''

noncomputable section

namespace DerivedGeometry.PerfectStacks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {B : Type u'} [Category.{v'} B]
  [MonoidalCategory B] (l : C ⥤ B) [l.Monoidal] {A : C} (e : 𝟙_ C ⟶ A) [IsIso (l.map e)]

/-- A monoidal functor inverts `e ▷ F` with `e`. -/
instance isIso_map_whiskerRight (F : C) : IsIso (l.map (e ▷ F)) := by
  rw [Functor.Monoidal.map_whiskerRight]
  infer_instance

/-- The value of a map into `A ⊗ F`. -/
def localValue {F : C} (x : 𝟙_ C ⟶ A ⊗ F) : l.obj (𝟙_ C) ⟶ l.obj F :=
  l.map x ≫ inv (l.map (e ▷ F)) ≫ l.map (λ_ F).hom

/-- The value of a map followed by an endomorphism of `A` is multiplied by the scalar of the
endomorphism on the unit. -/
theorem localValue_comp_whiskerRight {F : C} (x : 𝟙_ C ⟶ A ⊗ F) (φ : A ⟶ A) :
    localValue l e (x ≫ φ ▷ F) = (l.map (e ≫ φ) ≫ inv (l.map e)) ≫ localValue l e x := by
  let s : l.obj (𝟙_ C) ⟶ l.obj (𝟙_ C) := l.map (e ≫ φ) ≫ inv (l.map e)
  let act : ∀ Y : B, Y ⟶ Y :=
    fun Y => (λ_ Y).inv ≫ (ε l ≫ s ≫ η l) ▷ Y ≫ (λ_ Y).hom
  have hcomm : ∀ {Y : B} (v : l.obj (𝟙_ C) ⟶ Y), v ≫ act Y = s ≫ v := fun {Y} v => by
    have h : ∀ (t : 𝟙_ B ⟶ 𝟙_ B) (v₀ : 𝟙_ B ⟶ Y),
        v₀ ≫ (λ_ Y).inv ≫ t ▷ Y ≫ (λ_ Y).hom = t ≫ v₀ := fun t v₀ => by
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality,
        unitors_inv_equal, unitors_equal, ← rightUnitor_inv_naturality_assoc]
      simp
    rw [← cancel_epi (ε l), ← Category.assoc, h]
    simp
  have hact : inv (l.map (e ▷ F)) ≫ l.map (λ_ F).hom ≫ act (l.obj F) =
      l.map (φ ▷ F) ≫ inv (l.map (e ▷ F)) ≫ l.map (λ_ F).hom := by
    rw [← cancel_epi (l.map (e ▷ F)), IsIso.hom_inv_id_assoc, ← l.map_comp_assoc,
      ← comp_whiskerRight]
    have hs : l.map (e ≫ φ) = s ≫ l.map e := by simp [s]
    rw [Functor.Monoidal.map_whiskerRight, hs, comp_whiskerRight]
    have hl : l.map (λ_ F).hom = δ l (𝟙_ C) F ≫ η l ▷ l.obj F ≫ (λ_ (l.obj F)).hom := by simp
    have hlift : inv (l.map (e ▷ F)) = δ l A F ≫ inv (l.map e) ▷ l.obj F ≫ μ l (𝟙_ C) F := by
      refine IsIso.inv_eq_of_hom_inv_id ?_
      rw [Functor.Monoidal.map_whiskerRight, Category.assoc, Category.assoc,
        Functor.Monoidal.μ_δ_assoc, ← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight,
        Category.id_comp, Functor.Monoidal.δ_μ]
    rw [hlift, hl]
    simp only [act, comp_whiskerRight, Category.assoc, Functor.Monoidal.μ_δ_assoc,
      Iso.hom_inv_id_assoc]
    simp only [← comp_whiskerRight_assoc, Functor.Monoidal.η_ε_assoc]
    rw [IsIso.hom_inv_id_assoc]
  calc localValue l e (x ≫ φ ▷ F)
      = l.map x ≫ inv (l.map (e ▷ F)) ≫ l.map (λ_ F).hom ≫ act (l.obj F) := by
        rw [hact, localValue, l.map_comp, Category.assoc]
    _ = localValue l e x ≫ act (l.obj F) := by simp [localValue]
    _ = s ≫ localValue l e x := hcomm _

variable {r : B ⥤ C} (adj : l ⊣ r)

include adj in
/-- Where the unit is invertible the values determine the maps, and every map is a value. -/
theorem bijective_localValue {F : C} (hF : IsIso (adj.unit.app (A ⊗ F))) :
    Function.Bijective (localValue l e : (𝟙_ C ⟶ A ⊗ F) → _) :=
  ((asIso (l.map (e ▷ F))).symm ≪≫ l.mapIso (λ_ F)).homToEquiv.bijective.comp
    (adj.bijective_map_of_local (𝟙_ C))

variable [Preadditive C] {T : Type u''} [Category.{v''} T] [Preadditive T] {P : C ⥤ T}
  [P.PreservesZeroMorphisms] {E : T ⥤ B} [E.Full] [E.Faithful] (i : P ⋙ E ≅ l)

omit [E.Full] [E.Faithful] in
/-- The value of the zero map. -/
lemma localValue_zero (F : C) :
    localValue l e (0 : 𝟙_ C ⟶ A ⊗ F) = i.inv.app _ ≫ E.map 0 ≫ i.hom.app F := by
  have h : l.map (0 : 𝟙_ C ⟶ F) = i.inv.app _ ≫ E.map 0 ≫ i.hom.app F := by
    rw [← P.map_zero]
    exact (NatIso.naturality_1 i _).symm
  rw [← h, localValue, ← zero_comp (f := e ▷ F), l.map_comp, Category.assoc,
    IsIso.hom_inv_id_assoc, ← l.map_comp, zero_comp]

include l e adj i in
/-- `A ⊗ F` vanishes exactly when the value of `F` does. -/
theorem isZero_tensor_iff_isZero_value {F : C} (hF : IsIso (adj.unit.app (A ⊗ F))) :
    IsZero (A ⊗ F) ↔ IsZero (P.obj F) := by
  let j : P.obj F ≅ P.obj (A ⊗ F) := E.preimageIso (i.app F ≪≫ l.mapIso (λ_ F).symm ≪≫
    asIso (l.map (e ▷ F)) ≪≫ (i.app (A ⊗ F)).symm)
  refine ⟨fun h => (P.map_isZero h).of_iso j, fun h => (IsZero.iff_id_eq_zero _).2 ?_⟩
  refine (adj.bijective_map_of_local (A ⊗ F)).1 ?_
  change l.map _ = l.map _
  rw [← NatIso.naturality_1 i, ← NatIso.naturality_1 i, Functor.comp_map, Functor.comp_map,
    (h.of_iso j.symm).eq_of_tgt (P.map (𝟙 _)) (P.map 0)]

include adj i in
omit [E.Faithful] in
/-- A map into `A ⊗ F` is killed by one of some endomorphisms of `A` when its value is killed by
one of their scalars. -/
theorem exists_whiskerRight_eq_zero_of_value {F : C} (hF : IsIso (adj.unit.app (A ⊗ F)))
    {ι : Type*} (φ : ι → (A ⟶ A)) (s : ι → (P.obj (𝟙_ C) ⟶ P.obj (𝟙_ C)))
    (hs : ∀ j, P.map (e ≫ φ j) = s j ≫ P.map e)
    (h : ∀ v : P.obj (𝟙_ C) ⟶ P.obj F, ∃ j, s j ≫ v = 0)
    (x : 𝟙_ C ⟶ A ⊗ F) : ∃ j, x ≫ φ j ▷ F = 0 := by
  let v := E.preimage (i.hom.app _ ≫ localValue l e x ≫ i.inv.app F)
  have hv : E.map v = i.hom.app _ ≫ localValue l e x ≫ i.inv.app F := E.map_preimage _
  have hv' : localValue l e x = i.inv.app _ ≫ E.map v ≫ i.hom.app F := by simp [hv]
  obtain ⟨j, hj⟩ := h v
  have hl : l.map (e ≫ φ j) = (i.inv.app _ ≫ E.map (s j) ≫ i.hom.app _) ≫ l.map e := by
    rw [← NatIso.naturality_1 i, Functor.comp_map, hs, E.map_comp]
    simp [← i.hom.naturality]
  refine ⟨j, (bijective_localValue l e adj hF).1 ?_⟩
  rw [localValue_comp_whiskerRight, localValue_zero l e i, hl, hv']
  simp [← hj]

include e adj i in
omit [E.Full] in
/-- If `A ⊗ F` has no sections, no nonzero map goes from the value of the unit to that of `F`. -/
theorem eq_zero_of_sections {F : C} (hF : IsIso (adj.unit.app (A ⊗ F)))
    (h : ∀ x : 𝟙_ C ⟶ A ⊗ F, x = 0) (v : P.obj (𝟙_ C) ⟶ P.obj F) : v = 0 := by
  obtain ⟨x, hx⟩ := (bijective_localValue l e adj hF).2 (i.inv.app _ ≫ E.map v ≫ i.hom.app F)
  rw [h x, localValue_zero l e i, cancel_epi, cancel_mono] at hx
  exact E.map_injective hx.symm

end DerivedGeometry.PerfectStacks

end
