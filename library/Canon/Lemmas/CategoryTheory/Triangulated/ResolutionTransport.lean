import Canon.Lemmas.CategoryTheory.Triangulated.AdjointResolutions
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Resolutions along an equivalence

An equivalence of triangulated categories that respects the degrees carries resolutions and
coresolutions to resolutions and coresolutions. Resolutions restrict to triangulated subcategories
that contain the resolving objects.

## Main results

* `CategoryTheory.Triangulated.HasResolutions.restrict`
* `CategoryTheory.Triangulated.HasResolutions.of_equivalence`
* `CategoryTheory.Triangulated.HasCoresolutions.of_equivalence`
-/

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated

/-- Two objects of a distinguished triangle may be replaced by isomorphic ones. -/
theorem mk_mem_distTriang_of_iso {B : Type*} [Category* B] [Preadditive B] [HasZeroObject B]
    [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] {T : Triangle B}
    (hT : T ∈ distTriang B) {X₁ X₂ : B} (e₁ : X₁ ≅ T.obj₁) (e₂ : X₂ ≅ T.obj₂) :
    Triangle.mk (e₁.hom ≫ T.mor₁ ≫ e₂.inv) (e₂.hom ≫ T.mor₂) (T.mor₃ ≫ e₁.inv⟦(1 : ℤ)⟧' ) ∈
      distTriang B :=
  isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ e₁ e₂ (Iso.refl _)
    ((assoc _ _ _).trans (congrArg _ ((assoc _ _ _).trans
      ((congrArg _ e₂.inv_hom_id).trans (comp_id _)))))
    (comp_id _)
    ((assoc _ _ _).trans ((congrArg _ (((shiftFunctor B (1 : ℤ)).mapIso e₁).inv_hom_id)).trans
      ((comp_id _).trans (id_comp _).symm))))

/-- Resolutions restrict to triangulated subcategories that contain the resolving objects. -/
theorem HasResolutions.restrict {B : Type*} [Category* B] [Preadditive B] [HasZeroObject B]
    [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] {t : TStructure B}
    {V R Q : ObjectProperty B} [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
    (h : HasResolutions t V R) (hQ : Q ≤ R) (hV : V ≤ Q) : HasResolutions t V Q := by
  intro M n hM hn
  obtain ⟨P, M', f, g, w, hP, -, hn', hT⟩ := h (hQ _ hM) hn
  exact ⟨P, M', f, g, w, hP,
    Q.ext_of_isTriangulatedClosed₃ _ hT (Q.le_shift _ _ (hV _ hP)) hM, hn', hT⟩

variable {B B' : Type*} [Category* B] [Category* B'] [Preadditive B] [Preadditive B']
  [HasZeroObject B] [HasZeroObject B'] [HasShift B ℤ] [HasShift B' ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [∀ n : ℤ, (shiftFunctor B' n).Additive]
  [Pretriangulated B] [Pretriangulated B'] {t : TStructure B} {t' : TStructure B'}
  (E : B ⥤ B') [E.CommShift ℤ] [E.IsTriangulated] [E.IsEquivalence]

/-- Resolutions along an equivalence. -/
theorem HasResolutions.of_equivalence {V R : ObjectProperty B'} [V.IsClosedUnderIsomorphisms]
    [R.IsClosedUnderIsomorphisms] (ht : ∀ M n, t'.le n (E.obj M) ↔ t.le n M)
    (h : HasResolutions t' V R) : HasResolutions t (V.inverseImage E) (R.inverseImage E) := by
  intro M n hM hn
  let adj : E ⊣ E.inv := E.asEquivalence.toAdjunction
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  let ε (X : B') : E.obj (E.inv.obj X) ≅ X := E.asEquivalence.counitIso.app X
  obtain ⟨P, M', f, g, w, hP, hM', hn', hT⟩ := h hM ((ht _ _).2 hn)
  exact ⟨E.inv.obj P, E.inv.obj M', _, _, _, V.prop_of_iso (ε P).symm hP,
    R.prop_of_iso (ε M').symm hM', (ht _ _).1 ((t'.le _).prop_of_iso (ε M').symm hn'),
    mk_mem_distTriang_of_iso (E.inv.map_distinguished _ hT) ((E.inv.commShiftIso (-n)).symm.app P)
      (E.asEquivalence.unitIso.app M)⟩

/-- Coresolutions along an equivalence. -/
theorem HasCoresolutions.of_equivalence {V : ObjectProperty B'} [V.IsClosedUnderIsomorphisms]
    (ht : ∀ M n, t'.ge n (E.obj M) ↔ t.ge n M) {b : ℤ} {M : B}
    (h : HasCoresolutions t' V b (E.obj M)) : HasCoresolutions t (V.inverseImage E) b M := by
  intro m
  let adj : E ⊣ E.inv := E.asEquivalence.toAdjunction
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  let ε (X : B') : E.obj (E.inv.obj X) ≅ X := E.asEquivalence.counitIso.app X
  obtain ⟨F, Q, f, g, w, hF, hQ, hT⟩ := h m
  refine ⟨E.inv.obj F, E.inv.obj Q, _, _, _, (ht _ _).1 ((t'.ge _).prop_of_iso (ε F).symm hF),
    fun Φ _ _ _ hΦ ↦ ?_, mk_mem_distTriang_of_iso (E.inv.map_distinguished _ hT) (Iso.refl _)
      (E.asEquivalence.unitIso.app M)⟩
  have : (Φ.inverseImage E.inv).IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦
    Φ.ext_of_isTriangulatedClosed₂ _ (E.inv.map_distinguished T hT) h₁ h₃
  exact hQ (Φ.inverseImage E.inv) fun P hP i hi ↦ Φ.prop_of_iso
    ((E.inv.commShiftIso i).symm.app P) (hΦ _ (V.prop_of_iso (ε P).symm hP) i hi)

end CategoryTheory.Triangulated
