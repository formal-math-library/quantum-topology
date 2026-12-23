/-
Summands of the values of an exact functor at compact objects.
-/
import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Summands of the values of compact objects

The summands of the values of an exact functor at compact objects form a thick subcategory, if the
functor is full on compact objects.

## Main results

* `CategoryTheory.Triangulated.exists_retract_of_thick`
-/

universe w v v' u u'

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated CompactThick

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCoproducts.{w} C]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] {c : C ⥤ B} [c.CommShift ℤ]
  [c.IsTriangulated]

/-- **Summands of values at compact objects form a thick subcategory.** -/
theorem exists_retract_of_thick
    (hc : ∀ F G, factorsFiniteSums.{w} C F → factorsFiniteSums.{w} C G →
      Function.Surjective (c.map : (G ⟶ F) → (c.obj G ⟶ c.obj F))) {N M : B}
    (hN : ∃ K, factorsFiniteSums.{w} C K ∧ Nonempty (Retract N (c.obj K)))
    (hM : ∀ (Φ : ObjectProperty B) [Φ.IsTriangulated] [Φ.IsStableUnderRetracts], Φ N → Φ M) :
    ∃ K, factorsFiniteSums.{w} C K ∧ Nonempty (Retract M (c.obj K)) := by
  let P := factorsFiniteSums.{w} C
  let Φ : ObjectProperty B := fun M => ∃ K, P K ∧ Nonempty (Retract M (c.obj K))
  have h0 : Φ.IsStableUnderRetracts := ⟨fun r ⟨K, hK, ⟨s⟩⟩ => ⟨K, hK, ⟨r.trans s⟩⟩⟩
  have h1 : Φ.IsStableUnderShift ℤ := ⟨fun n => ⟨fun M ⟨K, hK, ⟨r⟩⟩ => ⟨K⟦n⟧, P.le_shift n _ hK,
    ⟨(r.map (shiftFunctor B n)).trans (.ofIso ((c.commShiftIso n).app K).symm)⟩⟩⟩⟩
  have h2 : Φ.ContainsZero := by
    obtain ⟨Z, hZ, hZ'⟩ := P.exists_prop_of_containsZero
    exact ⟨c.obj Z, c.map_isZero hZ, Z, hZ', ⟨.refl _⟩⟩
  have h3 : Φ.IsTriangulatedClosed₂ := by
    refine ⟨fun T hT ⟨K₁, hK₁, ⟨r₁⟩⟩ ⟨K₃, hK₃, ⟨r₃⟩⟩ => Φ.le_isoClosure _ ?_⟩
    obtain ⟨g, hg⟩ := hc (K₁⟦(1 : ℤ)⟧) K₃ (P.le_shift 1 _ hK₁) hK₃
      (r₃.r ≫ T.mor₃ ≫ r₁.i⟦(1 : ℤ)⟧' ≫ (c.commShiftIso (1 : ℤ)).inv.app K₁)
    obtain ⟨K₂, f, f', h⟩ := distinguished_cocone_triangle₂ g
    have h4 : r₃.r ≫ T.mor₃ ≫ r₁.i⟦(1 : ℤ)⟧' = c.map g ≫ (c.commShiftIso (1 : ℤ)).hom.app K₁ := by
      rw [hg, assoc, assoc, assoc, Iso.inv_hom_id_app]
      exact congrArg (r₃.r ≫ T.mor₃ ≫ ·) (comp_id _).symm
    have h5 : Triangle.mk (c.map f) (c.map f') (r₃.r ≫ T.mor₃ ≫ r₁.i⟦(1 : ℤ)⟧' ) ∈ distTriang B :=
      h4 ▸ c.map_distinguished _ h
    obtain ⟨i, hi, hi'⟩ : ∃ i : T.obj₂ ⟶ c.obj K₂, T.mor₁ ≫ i = r₁.i ≫ c.map f ∧
        T.mor₂ ≫ r₃.i = i ≫ c.map f' :=
      complete_distinguished_triangle_morphism₂ T _ hT h5 r₁.i r₃.i (r₃.retract_assoc _).symm
    obtain ⟨p, hp, hp'⟩ : ∃ p : c.obj K₂ ⟶ T.obj₂, c.map f ≫ p = r₁.r ≫ T.mor₁ ∧
        c.map f' ≫ r₃.r = p ≫ T.mor₂ := by
      refine complete_distinguished_triangle_morphism₂ _ T h5 hT r₁.r r₃.r ?_
      change (r₃.r ≫ T.mor₃ ≫ r₁.i⟦(1 : ℤ)⟧' ) ≫ r₁.r⟦(1 : ℤ)⟧' = r₃.r ≫ T.mor₃
      rw [assoc, assoc, ← Functor.map_comp, r₁.retract, Functor.map_id, comp_id]
    have h6 := isIso₂_of_isIso₁₃ (⟨𝟙 _, i ≫ p, 𝟙 _,
      by rw [reassoc_of% hi, hp, r₁.retract_assoc, id_comp],
      by rw [assoc, ← hp', ← reassoc_of% hi', r₃.retract], by simp⟩ : T ⟶ T) hT hT
      inferInstance inferInstance
    have h7 : IsIso (i ≫ p) := h6
    exact ⟨K₂, P.ext_of_isTriangulatedClosed₂ _ h hK₁ hK₃,
      ⟨{ i := i, r := p ≫ inv (i ≫ p), retract := by rw [← assoc, IsIso.hom_inv_id] }⟩⟩
  have h4 : Φ.IsTriangulated := { }
  exact hM Φ hN

end CategoryTheory.Triangulated
