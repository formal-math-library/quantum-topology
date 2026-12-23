import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting

/-!
# Compact generators from a universal arrow to a conservative functor

Let `L : C ⥤ D` be an additive functor commuting with shifts and `η : U ⟶ L.obj W` an arrow through
which the maps out of `U` to values of `L` factor uniquely.  If `U` is compact and `L` preserves
coproducts then `W` is compact, and if the shifts of `U` detect zero objects and `L` is conservative
then those of `W` do.

## Main results

* `CategoryTheory.Triangulated.factorsFiniteSums_shift_of_universal`: compactness;
* `CategoryTheory.Triangulated.isZero_of_universal`: detection of zero objects.
-/

universe w v v' u u'

namespace CategoryTheory.Triangulated

open Category Limits CompactThick

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasShift D ℤ]
  (L : C ⥤ D) [L.CommShift ℤ] {W : C} {U : D} (η : U ⟶ L.obj W)
  (hη : ∀ b, Function.Bijective fun f : W ⟶ b => η ≫ L.map f)

include hη

omit [Preadditive C] [Preadditive D] in
/-- The shifts of a universal arrow are universal. -/
theorem bijective_shift_comp_map (n : ℤ) (b : C) :
    Function.Bijective fun f : W⟦n⟧ ⟶ b =>
      η⟦n⟧' ≫ (L.commShiftIso n).inv.app W ≫ L.map f := by
  let e : (b⟦-n⟧)⟦n⟧ ≅ b := (shiftFunctorCompIsoId C (-n) n (neg_add_cancel n)).app b
  let σ : (W ⟶ b⟦-n⟧) → (W⟦n⟧ ⟶ b) := fun g => g⟦n⟧' ≫ e.hom
  have hσ : σ.Bijective :=
    (Iso.homCongr (Iso.refl (W⟦n⟧)) e).bijective.comp
      ⟨(shiftFunctor C n).map_injective, (shiftFunctor C n).map_surjective⟩ |>
      (congrArg Function.Bijective (funext fun g => by simp [σ])).mp
  let τ : (U ⟶ L.obj (b⟦-n⟧)) → (U⟦n⟧ ⟶ L.obj b) := fun h =>
    h⟦n⟧' ≫ (L.commShiftIso n).inv.app (b⟦-n⟧) ≫ L.map e.hom
  have hτ : τ.Bijective :=
    (Iso.homCongr (Iso.refl (U⟦n⟧))
      (((L.commShiftIso n).app (b⟦-n⟧)).symm ≪≫ L.mapIso e)).bijective.comp
      ⟨(shiftFunctor D n).map_injective, (shiftFunctor D n).map_surjective⟩ |>
      (congrArg Function.Bijective (funext fun g => by simp [τ])).mp
  refine (Function.Bijective.of_comp_iff _ hσ).1 ?_
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp (hτ.comp (hη (b⟦-n⟧)))
  simp [σ, τ]

variable [L.Additive]

/-- **Compactness.** -/
theorem factorsFiniteSums_shift_of_universal [HasCoproducts.{w} D]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) L] {n : ℤ}
    (hU : factorsFiniteSums.{w} D (U⟦n⟧)) : factorsFiniteSums.{w} C (W⟦n⟧) := fun J Y _ f => by
  obtain ⟨s, hs⟩ := exists_finset_comp_map_sigmaRestrict L Y hU
    (η⟦n⟧' ≫ (L.commShiftIso n).inv.app W ≫ L.map f)
  refine ⟨s, (bijective_shift_comp_map L η hη n _).1 ?_⟩
  simpa using hs

/-- **Detection of zero objects.** -/
theorem isZero_of_universal [L.ReflectsIsomorphisms]
    (hU : ∀ y : D, (∀ (n : ℤ) (g : U⟦n⟧ ⟶ y), g = 0) → IsZero y) {b : C}
    (h : ∀ (n : ℤ) (f : W⟦n⟧ ⟶ b), f = 0) : IsZero b := by
  have hb : IsZero (L.obj b) := hU _ fun n g => by
    obtain ⟨f, rfl⟩ := (bijective_shift_comp_map L η hη n b).2 g
    simp [h n f]
  have : IsIso (L.map (0 : b ⟶ b)) := ⟨0, hb.eq_of_src _ _, hb.eq_of_src _ _⟩
  have : IsIso (0 : b ⟶ b) := isIso_of_reflects_iso _ L
  exact (IsZero.iff_id_eq_zero b).2 ((cancel_epi (0 : b ⟶ b)).1 (by simp))

end CategoryTheory.Triangulated
