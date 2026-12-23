import Mathlib.CategoryTheory.Center.Basic
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# t-structures on the part where a natural transformation acts by minus one

A natural endomorphism of the identity of a triangulated category with a t-structure acts on the
truncations of an object as on the object, if it acts by minus one. So the objects on which it acts
by minus one have a t-structure.

## Main results

* `CategoryTheory.Triangulated.TStructure.exists_triangle_of_negated`
* `CategoryTheory.Triangulated.TStructure.exists_of_negated`
-/

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated.TStructure

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- A natural endomorphism that acts on an object by minus one does so on its truncations. -/
theorem eq_neg_id_of_distTriang (t : TStructure D) (c : CatCenter D) {X A Y : D} (hX : t.IsLE X 0)
    (hY : t.IsGE Y 0) {f : X ⟶ A} {g : A ⟶ Y} {δ : Y ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g δ ∈ distTriang D) (hA : c.app A = -𝟙 A) :
    c.app X = -𝟙 X ∧ c.app Y = -𝟙 Y := by
  constructor <;> rw [eq_neg_iff_add_eq_zero]
  · have h : (c.app X + 𝟙 X) ≫ f = 0 := by
      have h := c.naturality f
      simp only [hA] at h
      simp [Preadditive.add_comp, ← h]
    obtain ⟨b, hb⟩ : ∃ b : X ⟶ Y⟦(-1 : ℤ)⟧, c.app X + 𝟙 X = b ≫ _ :=
      Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) _ h
    have := t.isGE_shift Y 0 (-1) 1
    exact hb.trans ((congrArg (· ≫ _) (t.zero b 0 1)).trans zero_comp)
  · have h : g ≫ (c.app Y + 𝟙 Y) = 0 := by
      have h := c.naturality g
      simp only [hA] at h
      simp [Preadditive.comp_add, h]
    obtain ⟨b, hb⟩ : ∃ b : X⟦(1 : ℤ)⟧ ⟶ Y, c.app Y + 𝟙 Y = δ ≫ b :=
      Triangle.yoneda_exact₃ _ hT _ h
    have := t.isLE_shift X 0 1 (-1)
    exact hb.trans ((congrArg (δ ≫ ·) (t.zero b (-1) 0)).trans comp_zero)

/-- Triangles with a middle term on which a natural endomorphism acts by minus one come from this
part. -/
theorem exists_triangle_of_negated (t : TStructure D) (c : CatCenter D) (E : C ⥤ D) [E.CommShift ℤ]
    [E.IsTriangulated] [E.Full] [E.Faithful] (hE : ∀ A, c.app (E.obj A) = -𝟙 (E.obj A))
    (hc : ∀ N, c.app N = -𝟙 N → ∃ A, Nonempty (E.obj A ≅ N)) {A : C} {X Y : D} (hX : t.IsLE X 0)
    (hY : t.IsGE Y 0) {f : X ⟶ E.obj A} {g : E.obj A ⟶ Y} {δ : Y ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g δ ∈ distTriang D) :
    ∃ (X' Y' : C) (_ : E.obj X' ≅ X) (j : E.obj Y' ≅ Y) (f' : X' ⟶ A) (g' : A ⟶ Y')
      (δ' : Y' ⟶ X'⟦(1 : ℤ)⟧), Triangle.mk f' g' δ' ∈ distTriang C ∧ E.map g' ≫ j.hom = g := by
  obtain ⟨h1, h2⟩ := eq_neg_id_of_distTriang t c hX hY hT (hE A)
  obtain ⟨X', ⟨i⟩⟩ := hc X h1
  obtain ⟨Y', ⟨j⟩⟩ := hc Y h2
  refine ⟨X', Y', i, j, E.preimage (i.hom ≫ f), E.preimage (g ≫ j.inv),
    E.preimage (j.hom ≫ δ ≫ i.inv⟦(1 : ℤ)⟧' ≫ (E.commShiftIso (1 : ℤ)).inv.app X'), ?_, by simp⟩
  refine (E.map_distinguished_iff _).1 (isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ i (Iso.refl _) j ?_ ?_ ?_))
  · exact (Category.comp_id _).trans (E.map_preimage _)
  · change E.map (E.preimage _) ≫ j.hom = 𝟙 _ ≫ g
    simp
  · change (E.map (E.preimage _) ≫ (E.commShiftIso (1 : ℤ)).hom.app X') ≫ i.hom⟦(1 : ℤ)⟧' =
      j.hom ≫ δ
    simp [← Functor.map_comp]

/-- **The part where a natural endomorphism acts by minus one** has a t-structure. -/
theorem exists_of_negated (t : TStructure D) (c : CatCenter D) (E : C ⥤ D) [E.CommShift ℤ]
    [E.IsTriangulated] [E.Full] [E.Faithful] (hE : ∀ A, c.app (E.obj A) = -𝟙 (E.obj A))
    (hc : ∀ N, c.app N = -𝟙 N → ∃ A, Nonempty (E.obj A ≅ N)) :
    ∃ t' : TStructure C, ∀ n A,
      (t'.le n A ↔ t.le n (E.obj A)) ∧ (t'.ge n A ↔ t.ge n (E.obj A)) := by
  refine ⟨{
    le n := (t.le n).inverseImage E
    ge n := (t.ge n).inverseImage E
    le_isClosedUnderIsomorphisms n := inferInstance
    ge_isClosedUnderIsomorphisms n := inferInstance
    le_shift n a n' h A hA := (t.le n').prop_of_iso ((E.commShiftIso a).symm.app A)
      (t.le_shift n a n' h _ hA)
    ge_shift n a n' h A hA := (t.ge n').prop_of_iso ((E.commShiftIso a).symm.app A)
      (t.ge_shift n a n' h _ hA)
    zero' A B f hA hB := E.map_injective ((t.zero' _ hA hB).trans (E.map_zero _ _).symm)
    le_zero_le A hA := t.le_zero_le _ hA
    ge_one_le A hA := t.ge_one_le _ hA
    exists_triangle_zero_one A := ?_ }, fun n A => ⟨Iff.rfl, Iff.rfl⟩⟩
  obtain ⟨X, Y, hX, hY, f, g, δ, hT⟩ := t.exists_triangle_zero_one (E.obj A)
  obtain ⟨X', Y', i, j, f', g', δ', h, -⟩ :=
    exists_triangle_of_negated t c E hE hc ⟨hX⟩ ⟨t.ge_antitone zero_le_one _ hY⟩ hT
  exact ⟨X', Y', (t.le 0).prop_of_iso i.symm hX, (t.ge 1).prop_of_iso j.symm hY, f', g', δ', h⟩

end CategoryTheory.Triangulated.TStructure
