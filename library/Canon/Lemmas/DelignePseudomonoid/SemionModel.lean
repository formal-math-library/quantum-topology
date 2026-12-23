/-
The semion category as an object of the bicategory of finite semisimple linear categories.
-/
import Canon.CategoryTheory.Bicategory.Linear.DeligneStructure
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.SemisimpleCategory

/-!
# The semion category in `LinCat^ss_ℂ`

* `FinSemisimpleLinCat.semionObj`: the semion category as an object of `LinCat^ss_ℂ`.
* `TensorCat.VecG.semionConjTwist`: the twist `-i` of the semion, the inverse of the twist `i`.
* `TensorCat.VecG.semion_no_equivalence_twist_conjTwist`: no linear self-equivalence of the
  semion category carries the twist `-i` to the twist `i`.
-/

noncomputable section

open CategoryTheory MonoidalCategory groupCohomology groupCohomology.mulAbelianCocycles₃

namespace TensorCat.VecG

/-- The semion category is finite semisimple. -/
theorem isFiniteSemisimpleCategory_semion :
    IsFiniteSemisimpleCategory (VecG ℂ (toCocycle semion)) ℂ :=
  { toIsSemisimpleCategory := isSemisimpleCategory _
    finiteDimensional_hom := finite_hom
    finite_simpleClasses := (finite_simpleClasses_iff _).2 inferInstance }

/-- The non-trivial character of the group with two elements. -/
def semionSignChar : Multiplicative (ZMod 2) →* ℂˣ where
  toFun g := if g = genTwo then -1 else 1
  map_one' := if_neg one_ne_genTwo
  map_mul' a b := by
    rcases eq_one_or_eq_genTwo a with rfl | rfl <;> rcases eq_one_or_eq_genTwo b with rfl | rfl <;>
      simp [one_ne_genTwo, genTwo_mul_genTwo]

/-- The twist of the semion category which is `-i` on the semion. -/
def semionConjTwist : 𝟭 (VecG ℂ (toCocycle semion)) ≅ 𝟭 (VecG ℂ (toCocycle semion)) :=
  twist semion ≪≫ charAut (toCocycle semion) semionSignChar

/-- `-i` is a twist of the semion category. -/
theorem isTwist_semionConjTwist : IsTwist semionConjTwist :=
  (isRibbon_twist_trans_charAut semion semionSignChar fun g => by
    rcases eq_one_or_eq_genTwo g with rfl | rfl <;> simp [semionSignChar, one_ne_genTwo]).1

/-- The entries of the twist `-i`. -/
theorem mat_semionConjTwist (X : VecG ℂ (toCocycle semion)) (a b : X.ι) :
    mat (X := X) (Y := X) (semionConjTwist.hom.app X) a b =
      if a = b then (if X.deg a = genTwo then -Complex.I else 1) else 0 := by
  rw [semionConjTwist, Iso.trans_hom, NatTrans.comp_app, twist_hom_app, charAut_hom_app,
    mono_comp_mono]
  refine (mat_mono_apply _ _ _ a b).trans ?_
  simp only [Equiv.trans_apply, Equiv.refl_apply]
  by_cases h : a = b
  · subst h
    rcases eq_one_or_eq_genTwo (X.deg a) with hd | hd <;>
      simp [hd, semion_braid, semionSignChar, one_ne_genTwo, imagUnit]
  · simp [h]

/-- The twist `-i` is inverse to the twist `i`. -/
theorem twist_comp_semionConjTwist (X : VecG ℂ (toCocycle semion)) :
    (twist semion).hom.app X ≫ semionConjTwist.hom.app X = 𝟙 X := by
  apply hom_ext
  intro a b
  rw [twist_hom_app]
  refine (mat_mono_comp (X := X) (Y := X) (Z := X) _ _ _ _ a b).trans ?_
  simp only [Equiv.refl_apply]
  erw [mat_semionConjTwist X a b]
  refine Eq.trans ?_ (mat_id_apply X a b).symm
  by_cases h : a = b
  · subst h
    rcases eq_one_or_eq_genTwo (X.deg a) with hd | hd <;>
      simp [hd, semion_braid, one_ne_genTwo, imagUnit]
  · simp [h]

/-- No linear self-equivalence of the semion category carries the twist `-i` to the twist `i`. -/
theorem semion_no_equivalence_twist_conjTwist
    (F : VecG ℂ (toCocycle semion) ⥤ VecG ℂ (toCocycle semion)) [F.IsEquivalence]
    [F.Additive] [F.Linear ℂ]
    (h : ∀ X, F.map (semionConjTwist.hom.app X) = (twist semion).hom.app (F.obj X)) : False := by
  let j := single ℂ (toCocycle semion) genTwo
  let X := F.objPreimage j
  let e : F.obj X ≅ j := F.objObjPreimageIso j
  have hj : (twist semion).hom.app j = Complex.I • 𝟙 j := by
    apply hom_ext
    intro a b
    obtain rfl : a = b := rfl
    refine (mat_twist_hom_app semion j a a).trans ?_
    refine Eq.trans ?_ (congrArg (Complex.I * ·) (mat_id_apply_self j a)).symm
    simp [j, semion_braid, imagUnit]
  have hEX : (twist semion).hom.app (F.obj X) = Complex.I • 𝟙 (F.obj X) := by
    rw [← cancel_mono e.hom]
    refine ((twist semion).hom.naturality e.hom).symm.trans ?_
    change e.hom ≫ (twist semion).hom.app j = _
    rw [hj, Linear.comp_smul, Category.comp_id]
    exact ((congrArg (Complex.I • ·) (Category.id_comp e.hom)).symm.trans
      (Linear.smul_comp _ _ _ _ _ _).symm)
  have hX : semionConjTwist.hom.app X = Complex.I • 𝟙 X :=
    F.map_injective ((h X).trans (hEX.trans ((F.map_smul _ _).trans (congrArg (Complex.I • ·) (F.map_id X))).symm))
  have hs : Simple X := by
    have : Simple j := single_simple genTwo
    have : Simple (F.obj X) := Simple.of_iso e
    exact F.simple_of_simple_obj X
  obtain ⟨a, -⟩ := @exists_iso_single_of_simple ℂ _ _ _ (toCocycle semion) X hs
  have hm : (if a = a then (if X.deg a = genTwo then -Complex.I else 1) else 0) = Complex.I :=
    (mat_semionConjTwist X a a).symm.trans ((congrArg (fun f => mat (X := X) (Y := X) f a a) hX).trans
      ((congrArg (Complex.I * ·) (mat_id_apply_self X a)).trans (mul_one _)))
  rcases eq_one_or_eq_genTwo (X.deg a) with hd | hd <;>
    simp [hd, one_ne_genTwo, Complex.ext_iff] at hm
  norm_num at hm

end TensorCat.VecG

namespace CategoryTheory.FinSemisimpleLinCat

open TensorCat TensorCat.VecG

/-- The semion category, as a finite semisimple `ℂ`-linear category. -/
abbrev semionObj : FinSemisimpleLinCat.{0, 0, 1} ℂ :=
  { carrier := VecG ℂ (toCocycle semion)
    homFinite := ⟨fun X Y => finite_hom X Y⟩
    finiteSemisimple := isFiniteSemisimpleCategory_semion }

end CategoryTheory.FinSemisimpleLinCat
