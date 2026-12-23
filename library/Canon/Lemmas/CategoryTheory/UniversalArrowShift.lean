import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Universal arrows and translations

A functor commuting with translations carries the translates of universal arrows to universal
arrows.  In a square of such functors, with no compatibility asked of its isomorphism, the
translates of an arrow that the square keeps universal are kept universal as soon as some functor
detects isomorphisms of translates of the pushed target and makes the pushed arrow invertible
after some class.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo.shift`: translates of universal arrows.
* `CategoryTheory.Functor.IsUniversalArrowTo.map_shift`: kept translates.
-/

namespace CategoryTheory.Functor.IsUniversalArrowTo

open Category

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [HasShift C ℤ] [HasShift D ℤ] {G : D ⥤ C} [G.CommShift ℤ]

/-- The translate of a universal arrow is universal. -/
theorem shift {M : C} {N : D} {η : M ⟶ G.obj N} (hη : G.IsUniversalArrowTo η) (n : ℤ) :
    G.IsUniversalArrowTo (η⟦n⟧' ≫ (G.commShiftIso n).inv.app N) :=
  (map_equivalence_iff (K := shiftFunctor C n) (U := shiftFunctor D n)
    (G.commShiftIso n).symm η).2 hη

variable [HasShift C' ℤ] [HasShift D' ℤ] {G' : D' ⥤ C'} [G'.CommShift ℤ] {v : C ⥤ C'} {u : D ⥤ D'}
  [v.CommShift ℤ] [u.CommShift ℤ] {E : Type*} [Category* E] [HasShift E ℤ] (K : C' ⥤ E)
  [K.CommShift ℤ]

/-- **The translates of a kept universal arrow are kept universal**: `g` is a class along which
the pushed arrow is invertible, and `G' ⋙ K` detects isomorphisms of the translates of its
target. -/
theorem map_shift (e : G ⋙ v ≅ u ⋙ G') {M : C} {N : D} {η : M ⟶ G.obj N}
    (hη : G.IsUniversalArrowTo η) (hξ : G'.IsUniversalArrowTo (v.map η ≫ e.hom.app N)) {O : E}
    (g : O ⟶ K.obj (v.obj M)) [IsIso (g ≫ K.map (v.map η ≫ e.hom.app N))] (n : ℤ)
    (hK : ∀ ρ : (u.obj N)⟦n⟧ ⟶ (u.obj N)⟦n⟧, IsIso (K.map (G'.map ρ)) → IsIso ρ)
    {N₁ : D} {η₁ : M⟦n⟧ ⟶ G.obj N₁} (hη₁ : G.IsUniversalArrowTo η₁) :
    G'.IsUniversalArrowTo (v.map η₁ ≫ e.hom.app N₁) := by
  -- it is enough to treat the translate of `η`
  obtain ⟨θ, hθ⟩ := (hη.shift n _).2 η₁
  obtain ⟨θ', hθ'⟩ := (hη₁ _).2 (η⟦n⟧' ≫ (G.commShiftIso n).inv.app N)
  simp only at hθ hθ'
  have : IsIso θ := ⟨θ', (hη.shift n _).1 (by
      simp only [Functor.map_comp, Functor.map_id, comp_id]
      rw [← assoc, hθ, hθ']), (hη₁ _).1 (by
      simp only [Functor.map_comp, Functor.map_id, comp_id]
      rw [← assoc, hθ', hθ])⟩
  have he := e.hom.naturality θ
  simp only [Functor.comp_map] at he
  rw [← hθ, v.map_comp, assoc, he, ← assoc]
  refine (postcomp_iff _ _).2 ?_
  -- it is the translate of the pushed arrow up to an isomorphism of the values
  let ξ := v.map η ≫ e.hom.app N
  let φ : v.obj (M⟦n⟧) ≅ (v.obj M)⟦n⟧ := (v.commShiftIso n).app M
  let ψ : G'.obj ((u.obj N)⟦n⟧) ≅ G'.obj (u.obj (N⟦n⟧)) :=
    (G'.commShiftIso n).app (u.obj N) ≪≫ (shiftFunctor C' n).mapIso (e.app N).symm ≪≫
      ((v.commShiftIso n).app (G.obj N)).symm ≪≫ v.mapIso ((G.commShiftIso n).app N).symm ≪≫
      e.app (N⟦n⟧)
  let ξn := ξ⟦n⟧' ≫ (G'.commShiftIso n).inv.app (u.obj N)
  have h : v.map (η⟦n⟧' ≫ (G.commShiftIso n).inv.app N) ≫ e.hom.app (N⟦n⟧) =
      φ.hom ≫ ξn ≫ ψ.hom := by
    have hv := (v.commShiftIso n).hom.naturality η
    simp only [Functor.comp_map] at hv
    simp only [φ, ψ, ξn, ξ, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
      Functor.mapIso_hom, assoc, Iso.inv_hom_id_app_assoc, Functor.map_comp,
      Functor.comp_obj]
    rw [← reassoc_of% hv, ← Functor.map_comp_assoc _ (e.hom.app N), Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id]
    simp
  rw [h, precomp_iff]
  -- that isomorphism of values comes from one of the targets
  obtain ⟨ρ, hρ⟩ := (hξ.shift n _).2 (ξn ≫ ψ.hom)
  simp only at hρ
  rw [← hρ]
  suffices IsIso ρ from (postcomp_iff _ _).2 (hξ.shift n)
  let c : u.obj (N⟦n⟧) ≅ (u.obj N)⟦n⟧ := (u.commShiftIso n).app N
  suffices IsIso (ρ ≫ c.hom) from IsIso.of_isIso_comp_right ρ c.hom
  refine hK _ ?_
  let gn := g⟦n⟧' ≫ (K.commShiftIso n).inv.app (v.obj M)
  have hgn : gn ≫ K.map ξn = (g ≫ K.map ξ)⟦n⟧' ≫ (K.commShiftIso n).inv.app _ ≫
      K.map ((G'.commShiftIso n).inv.app (u.obj N)) := by
    have hK' := (K.commShiftIso n).inv.naturality ξ
    simp only [Functor.comp_map] at hK'
    simp only [gn, ξn, Functor.map_comp, Functor.comp_obj, assoc]
    exact congrArg (_ ≫ ·) ((assoc _ _ _).symm.trans ((congrArg (· ≫ _) hK'.symm).trans
      (assoc _ _ _)))
  have : IsIso (gn ≫ K.map ξn) := by rw [hgn]; infer_instance
  have e₁ : (gn ≫ K.map ξn) ≫ K.map ψ.hom = (gn ≫ K.map ξn) ≫ K.map (G'.map ρ) := by
    refine (assoc _ _ _).trans (Eq.trans ?_ (assoc _ _ _).symm)
    rw [← K.map_comp, ← K.map_comp, ← hρ]
  have : IsIso (K.map (G'.map ρ)) := by
    rw [← (cancel_epi (gn ≫ K.map ξn)).1 e₁]
    infer_instance
  rw [G'.map_comp, K.map_comp]
  infer_instance

end CategoryTheory.Functor.IsUniversalArrowTo
