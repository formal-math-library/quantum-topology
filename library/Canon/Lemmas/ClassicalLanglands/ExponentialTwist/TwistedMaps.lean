import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.Cohomology

/-!
# Maps from exponential modules

The functions have no maps to a complex without cohomology.  So the exponential module of a function
has no maps to a complex whose twist by the inverse exponential has no cohomology.

## Main result

* `SatakeTheory.eq_zero_of_isZero_push_twist`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry DerivedCategory
open ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsSatake

namespace SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} {Y : SmoothVariety k} (d : ℕ)
  [SmoothOfRelativeDimension d Y.obj.hom] {K : Hol.{w} Y} {m : ℤ}

include d

/-- The functions have no maps to complexes without cohomology. -/
theorem eq_zero_of_isZero_push (hK : IsZero ((P.holPush (toPoint Y)).obj K))
    (f : (⟨(singleFunctor _ 0).obj (structureModule Y.obj),
      holonomicComplexes_single _ isHolonomicDModule_structureModule⟩ : Hol.{w} Y)⟦m⟧ ⟶ K) :
    f = 0 := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  obtain ⟨a⟩ := nonempty_shift_pull_toPoint_adjunction_push I Y d
  obtain ⟨W, ⟨i⟩⟩ := exists_structureModule_iso_pull_pull I (𝟙 Y) d (-(2 * d : ℤ) - m)
  obtain ⟨j⟩ := I.operations.pull_id Y
  let i' := (shiftFunctor (Hol.{w} Y) m).mapIso (i ≪≫ (shiftFunctor _ _).mapIso (j.app _)) ≪≫
      (shiftFunctorAdd' _ _ m (-(2 * d : ℤ)) (sub_add_cancel _ m)).symm.app _
  have h : i'.inv ≫ f = 0 := (a.homEquiv _ _).injective (hK.eq_of_tgt _ _)
  rw [← i'.hom_inv_id_assoc f, h, comp_zero]

/-- **The exponential module has no maps** to a complex whose twist has no cohomology. -/
theorem eq_zero_of_isZero_push_twist (E : ExponentialTwists P) {F : Γ(Y.obj.left, ⊤)}
    (hK : IsZero ((P.holPush (toPoint Y)).obj ((E.twist Y F).obj K)))
    (f : ((singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf Y.obj)) 0).obj
      (exponentialModule (-F)))⟦m⟧ ⟶ K.obj) : f = 0 := by
  let O : Hol.{w} Y := ⟨_, holonomicComplexes_single _ isHolonomicDModule_structureModule⟩
  obtain ⟨e⟩ := E.functions (-F) O ⟨Iso.refl _⟩
  have h := E.constant Y 0
  rw [show pullFunction (toPoint Y) 0 = 0 from map_zero _] at h
  let i : (E.twist Y F).obj ((E.twist Y (-F)).obj O) ≅ O :=
    (((E.add Y (-F) F).some ≪≫ eqToIso (by rw [neg_add_cancel]) ≪≫ h.some)).app O
  let α : (E.twist Y F).obj (((E.twist Y (-F)).obj O)⟦m⟧) ≅ O⟦m⟧ :=
    ((E.twist Y F).commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso i
  let β : (((E.twist Y (-F)).obj O)⟦m⟧).obj ≅ ((singleFunctor (SheafOfModules.{u}
      (differentialOperatorSheaf Y.obj)) 0).obj (exponentialModule (-F)))⟦m⟧ :=
    ((holonomicComplexes Y.obj).ι.commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso e
  let g : ((E.twist Y (-F)).obj O)⟦m⟧ ⟶ K := ObjectProperty.homMk (β.hom ≫ f)
  have hg : g = 0 := (E.twist Y F).map_injective (by
    rw [← α.hom_inv_id_assoc ((E.twist Y F).map g),
      eq_zero_of_isZero_push d hK (α.inv ≫ (E.twist Y F).map g), comp_zero,
      Functor.map_zero])
  exact (cancel_epi β.hom).1 ((congrArg (fun g => g.hom) hg).trans comp_zero.symm)

end SatakeTheory

end
