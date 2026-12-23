import Mathlib.Algebra.Homology.TotalComplexShift

/-!
# The total complex commutes with the shift in the first direction

The isomorphisms `HomologicalComplex₂.totalShift₁Iso` make the total complex functor on bicomplexes
indexed by the integers commute with the shifts.

## Main results

* `HomologicalComplex₂.totalFunctorCommShift`
-/

noncomputable section

open CategoryTheory Limits ComplexShape

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [∀ K : HomologicalComplex₂ C (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

/-- The total complex of a shifted bicomplex, naturally. -/
def totalFunctorShiftIso (x : ℤ) :
    shiftFunctor (CochainComplex (CochainComplex C ℤ) ℤ) x ⋙
        totalFunctor C (up ℤ) (up ℤ) (up ℤ) ≅
      totalFunctor C (up ℤ) (up ℤ) (up ℤ) ⋙ shiftFunctor (CochainComplex C ℤ) x :=
  NatIso.ofComponents (fun K => totalShift₁Iso K x) fun φ => totalShift₁Iso_hom_naturality φ x

set_option backward.isDefEq.respectTransparency false in
/-- The total complex functor commutes with shifts; not a global instance, activate it locally
with `attribute [local instance]`. -/
@[implicit_reducible]
def totalFunctorCommShift :
    (totalFunctor C (up ℤ) (up ℤ) (up ℤ)).CommShift ℤ where
  commShiftIso := totalFunctorShiftIso
  commShiftIso_zero := by
    ext (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) n : 4
    refine total.hom_ext _ fun a b h => ?_
    simp only [totalFunctorShiftIso, NatIso.ofComponents_hom_app, Functor.CommShift.isoZero_hom_app,
      HomologicalComplex.comp_f, totalFunctor_map]
    erw [ιTotal_map_assoc, ι_totalShift₁Iso_hom_f K 0 a b n h a (by omega) n (by omega)]
    simp [CochainComplex.shiftFunctorZero_hom_app_f, CochainComplex.shiftFunctorZero_inv_app_f,
      shiftFunctor₁XXIso, HomologicalComplex.XIsoOfEq, HomologicalComplex.eqToHom_f]
  commShiftIso_add x y := by
    ext (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) n : 4
    refine total.hom_ext _ fun a b h => ?_
    change a + b = n at h
    simp [totalFunctorShiftIso, ι_totalShift₁Iso_hom_f K (x + y) a b n h _ rfl _ rfl]
    rw [ι_totalShift₁Iso_hom_f_assoc ((shiftFunctor₁ C x).obj K) y a b n h _ rfl _ rfl]
    dsimp
    simp only [Category.id_comp]
    rw [ι_totalShift₁Iso_hom_f_assoc K x (a + y) b (n + y) (show a + y + b = n + y by omega)
      (a + (x + y)) (by omega) (n + (x + y)) (by omega)]
    simp [CochainComplex.shiftFunctorAdd_hom_app_f, CochainComplex.shiftFunctorAdd_inv_app_f,
      shiftFunctor₁XXIso, HomologicalComplex.XIsoOfEq, HomologicalComplex.eqToHom_f]


end HomologicalComplex₂
