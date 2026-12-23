import Canon.Bridge.Proofs.DerivedGeometry.ModuleCompact
import Canon.Bridge.Proofs.DerivedGeometry.ModulePresentable
import Canon.Bridge.Proofs.DerivedGeometry.ModuleShift
import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.UnitShiftsDetect
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftDetection
import Canon.Lemmas.DerivedGeometry.VectRigid.Proofs.CompactSmall
import Canon.Lemmas.InfinityCat.Proofs.ClosurePresentable
import Canon.Lemmas.InfinityCat.Proofs.CompactHomotopyObjects

/-!
# The unit is a compact generator of the modules over a semifree algebra

In the homotopy category of modules over a semifree algebra the shift by `n` of a module is the
module shifted by `n`.  So a module without maps from the shifts of the unit is zero, and a
module that is compact in the homotopy category is a retract up to homotopy of a finite one.

See more: Lurie, *Higher algebra*, Proposition 7.2.4.2.

## Main results

* `DerivedGeometry.nonempty_shift_int_iso`
* `DerivedGeometry.isZero_of_forall_shift_unit_hom_eq_zero`
* `DerivedGeometry.isRetractOfFinite_of_factorsFiniteSums`
-/

universe u

open CategoryTheory Opposite Simplicial Limits Pretriangulated SSet InfinityCat InfinityFoundations
open CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace DerivedGeometry

open DGModule (homClass)

section Add

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Two shifts of a module are its shift by the sum. -/
theorem nonempty_shift_add_iso (M : SemifreeModule R.1.obj) (n m : ℤ) :
    Nonempty (hoObj (moduleObject R ((M.shift n).shift m)) ≅
      hoObj (moduleObject R (M.shift (n + m)))) := by
  obtain ⟨i, r, hri, hir⟩ := SemifreeModule.exists_shiftCycles M n
  obtain ⟨i', r', hri', hir'⟩ := SemifreeModule.exists_shiftCycles (M.shift n) m
  obtain ⟨i'', r'', hri'', hir''⟩ := SemifreeModule.exists_shiftCycles M (n + m)
  have hii' := DGModule.comp_mem_homCycles (show -m + -n = -(n + m) by omega) i.2 i'.2
  have hrr' := DGModule.comp_mem_homCycles (show n + m = n + m from rfl) r'.2 r.2
  refine nonempty_iso_of_homClass
    ⟨r''.1.comp (i.1.comp i'.1), DGModule.comp_mem_homCycles (by omega) r''.2 hii'⟩
    ⟨(r'.1.comp r.1).comp i''.1, DGModule.comp_mem_homCycles (by omega) hrr' i''.2⟩ ?_ ?_
  · exact (DGModule.homComp_homClass _ _ _).trans (congrArg homClass (Subtype.ext
      (AddMonoidHom.ext fun x => (congrArg (fun y => r'.1 (r.1 y)) (hir'' (i.1 (i'.1 x)))).trans
        ((congrArg r'.1 (hri (i'.1 x))).trans (hri' x)))))
  · exact (DGModule.homComp_homClass _ _ _).trans (congrArg homClass (Subtype.ext
      (AddMonoidHom.ext fun x => (congrArg (fun y => r''.1 (i.1 y)) (hir' (r.1 (i''.1 x)))).trans
        ((congrArg r''.1 (hir (i''.1 x))).trans (hri'' x)))))

end Add

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  [HasShift (hoFunctor.obj (moduleCategory R)) ℤ]
  (φ : SuspensionIso (moduleCategory R) (shiftFunctor (hoFunctor.obj (moduleCategory R)) (1 : ℤ)))

include φ

/-- **The shift by an integer is the shifted module.** -/
theorem nonempty_shift_int_iso (M : SemifreeModule R.1.obj) (n : ℤ) :
    Nonempty ((hoObj (moduleObject R M))⟦n⟧ ≅ hoObj (moduleObject R (M.shift n))) := by
  induction n using Int.induction_on with
  | zero =>
    obtain ⟨a⟩ := nonempty_shift_shift_iso (R := R) M (add_zero (0 : ℤ))
    obtain ⟨b⟩ := nonempty_shift_add_iso (R := R) M 0 0
    exact ⟨(shiftFunctorZero _ ℤ).app _ ≪≫ a.symm ≪≫ b ≪≫
      eqToIso (by rw [add_zero])⟩
  | succ i hi =>
    obtain ⟨e⟩ := hi
    obtain ⟨a⟩ := nonempty_shift_one_iso φ (M.shift i)
    obtain ⟨b⟩ := nonempty_shift_add_iso (R := R) M i 1
    exact ⟨(shiftFunctorAdd _ (i : ℤ) 1).app _ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso e ≪≫ a ≪≫ b⟩
  | pred i hi =>
    obtain ⟨e⟩ := hi
    obtain ⟨a⟩ := nonempty_shift_neg_one_iso φ (M.shift (-(i : ℤ)))
    obtain ⟨b⟩ := nonempty_shift_add_iso (R := R) M (-(i : ℤ)) (-1)
    exact ⟨(shiftFunctorAdd' _ (-(i : ℤ)) (-1) (-(i : ℤ) - 1) (by omega)).app _ ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso e ≪≫ a ≪≫ b ≪≫ eqToIso (by rw [← sub_eq_add_neg])⟩

variable [HasZeroObject (hoFunctor.obj (moduleCategory R))]
  [Preadditive (hoFunctor.obj (moduleCategory R))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (moduleCategory R)) n).Additive]
  [Pretriangulated (hoFunctor.obj (moduleCategory R))]

omit [HasZeroObject (hoFunctor.obj (moduleCategory R))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (moduleCategory R)) n).Additive]
  [Pretriangulated (hoFunctor.obj (moduleCategory R))] in
/-- A module without nonzero maps from the shifts of the unit is zero. -/
theorem isZero_of_forall_shift_unit_hom_eq_zero {Y : hoFunctor.obj (moduleCategory R)}
    (h : ∀ (n : ℤ) (f : (hoObj (moduleObject R (SemifreeModule.unit R.1.obj)))⟦n⟧ ⟶ Y), f = 0) :
    IsZero Y :=
  isZero_of_forall_unitShift_hom_eq_zero fun n f => by
    obtain ⟨e⟩ := nonempty_shift_int_iso φ (SemifreeModule.unit R.1.obj) n
    exact (cancel_epi e.hom).1 ((h n (e.hom ≫ f)).trans comp_zero.symm)

variable [CategoryTheory.IsTriangulated (hoFunctor.obj (moduleCategory R))]

/-- A module that is compact in the homotopy category is a retract up to homotopy of a finite
semifree module. -/
theorem isRetractOfFinite_of_factorsFiniteSums
    (hdist : ∀ T : Triangle (hoFunctor.obj (moduleCategory R)),
      T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    (M : SemifreeModule R.1.obj)
    (hM : factorsFiniteSums.{u} _ (hoObj (moduleObject R M))) : M.IsRetractOfFinite := by
  have := quasicategory_moduleCategory R
  let _ : Algebra ℚ k := DivisionRing.toRatAlgebra
  have hC : SSet.IsCocomplete.{u} (moduleCategory R) :=
    fun K hK p => moduleCategory_exists_isColimitCocone R K hK p
  have : Small.{u} (Set.range fun n : ℤ =>
      moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) := small_range _
  have hcg := isCompactlyGenerated_of_detecting hC (exists_small_homSpace_moduleCategory R)
    (Set.range fun n : ℤ => moduleObject R ((SemifreeModule.unit R.1.obj).shift n))
    (fun g ⟨n, hn⟩ => hn ▸ isCardinalCompact_shift_unit R n) (detectsInvertible_unitShifts R)
  exact (isSmall_of_isCardinalCompact hC
    ((hcg.isCardinalCompact_iff_factorsFiniteSums (isStableCategory_moduleCategory R) φ hdist
      _).2 hM)).isRetractOfFinite

end DerivedGeometry

end
