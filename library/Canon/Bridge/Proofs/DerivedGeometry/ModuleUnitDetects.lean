import Canon.Bridge.Proofs.DerivedGeometry.ModuleCompact
import Canon.Bridge.Proofs.DerivedGeometry.ModuleShift
import Canon.Bridge.Proofs.DerivedGeometry.ModuleStable
import Canon.Lemmas.DerivedGeometry.DGModule.Cells
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftDetection
import Canon.Lemmas.InfinityCat.Stable.GenerationOrthogonal

/-!
# The unit detects zero modules

In the homotopy category of modules over a semifree algebra the shifts of the unit are the
objects of its shifted modules, which detect invertible edges.  So a module receiving only zero
morphisms from the shifts of the unit is zero: the unit is a generator of the triangulated
category of modules, as is needed for Brown representability over an affine base.

## Main results

* `DerivedGeometry.nonempty_shift_unitObject_iso`: the shifts of the unit.
* `DerivedGeometry.isZero_of_forall_hom_unitObject`: the detection.
-/

universe u

open CategoryTheory Opposite Simplicial Limits SSet InfinityCat InfinityFoundations

noncomputable section

namespace DerivedGeometry

open DGModule (homClass homCycleOfHom)

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Modules on one generator of the same degree without differential are isomorphic in the
homotopy category. -/
theorem nonempty_iso_of_one_generator (M N : SemifreeModule R.1.obj) [Subsingleton M.basis]
    [Subsingleton N.basis] (a : M.basis → N.basis) (b : N.basis → M.basis)
    (hM : ∀ i, M.differential i = 0) (hN : ∀ j, N.differential j = 0)
    (hd : ∀ i, N.degree (a i) = M.degree i) (hd' : ∀ j, M.degree (b j) = N.degree j) :
    Nonempty (hoObj (moduleObject R M) ≅ hoObj (moduleObject R N)) := by
  let g := SemifreeModule.mapBasis (M := M) (M' := N) a hd fun i => by
    rw [hN, hM]
    exact Finsupp.mapDomain_zero.symm
  let g' := SemifreeModule.mapBasis (M := N) (M' := M) b hd' fun j => by
    rw [hN, hM]
    exact Finsupp.mapDomain_zero.symm
  have h : g ≫ g' = 𝟙 _ := M.hom_ext fun i =>
    ((congrArg g'.toLinearMap (SemifreeModule.mapBasis_gen (M := M) (M' := N) a hd _ i)).trans
      (SemifreeModule.mapBasis_gen (M := N) (M' := M) b hd' _ (a i))).trans
        (congrArg (fun c => (M.gen c).val) (Subsingleton.elim _ i))
  have h' : g' ≫ g = 𝟙 _ := N.hom_ext fun j =>
    ((congrArg g.toLinearMap (SemifreeModule.mapBasis_gen (M := N) (M' := M) b hd' _ j)).trans
      (SemifreeModule.mapBasis_gen (M := M) (M' := N) a hd _ (b j))).trans
        (congrArg (fun c => (N.gen c).val) (Subsingleton.elim _ j))
  exact nonempty_iso_of_homClass (homCycleOfHom g) (homCycleOfHom g')
    ((DGModule.homComp_homClass _ _ _).trans (congrArg homClass (Subtype.ext
      (AddMonoidHom.ext fun x => congrArg (fun m => m.toLinearMap x) h))))
    ((DGModule.homComp_homClass _ _ _).trans (congrArg homClass (Subtype.ext
      (AddMonoidHom.ext fun x => congrArg (fun m => m.toLinearMap x) h'))))

variable [HasShift (hoFunctor.obj (moduleCategory R)) ℤ]
  (φ : SuspensionIso (moduleCategory R) (shiftFunctor (hoFunctor.obj (moduleCategory R)) (1 : ℤ)))

include φ

/-- **The shifts of the unit are the objects of the shifted unit.** -/
theorem nonempty_shift_unitObject_iso (n : ℤ) :
    Nonempty ((hoObj (unitObject R))⟦n⟧ ≅
      hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))) := by
  let U : ℤ → SemifreeModule R.1.obj := fun n => (SemifreeModule.unit R.1.obj).shift n
  have hd : ∀ n i, (U n).differential i = 0 := fun n i => by
    show (n.negOnePow : ℤ) • (SemifreeModule.unit R.1.obj).suspend n 0 = 0
    rw [map_zero, smul_zero]
  have step : ∀ m : ℤ, Nonempty ((hoObj (moduleObject R (U m)))⟦(1 : ℤ)⟧ ≅
      hoObj (moduleObject R (U (m + 1)))) := fun m => by
    obtain ⟨i⟩ := nonempty_shift_one_iso φ (U m)
    have : Subsingleton ((U m).shift 1).basis := inferInstanceAs (Subsingleton PUnit)
    have : Subsingleton (U (m + 1)).basis := inferInstanceAs (Subsingleton PUnit)
    obtain ⟨j⟩ := nonempty_iso_of_one_generator (R := R) ((U m).shift 1) (U (m + 1)) id id
      (fun i => (congrArg (fun x => ((1 : ℤ).negOnePow : ℤ) • (U m).suspend 1 x) (hd m i)).trans
        (by rw [map_zero, smul_zero]; rfl))
      (hd _) (fun _ => (add_assoc _ _ _).symm) fun _ => add_assoc _ _ _
    exact ⟨i ≪≫ j⟩
  induction n using Int.induction_on with
  | zero =>
    refine ⟨(shiftFunctorZero _ ℤ).app _ ≪≫ eqToIso (congrArg hoObj ?_)⟩
    rw [shift_zero_unit]
    rfl
  | succ i hi =>
    obtain ⟨a⟩ := hi
    obtain ⟨b⟩ := step i
    exact ⟨(shiftFunctorAdd' _ (i : ℤ) 1 _ rfl).app _ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso a ≪≫ b⟩
  | pred i hi =>
    obtain ⟨a⟩ := hi
    obtain ⟨b⟩ := step (-(i : ℤ) - 1)
    rw [sub_add_cancel] at b
    exact ⟨(shiftFunctorAdd' _ (-(i : ℤ)) (-1) _ (sub_eq_add_neg _ _).symm).app _ ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso (a ≪≫ b.symm) ≪≫
        (shiftFunctorCompIsoId _ (1 : ℤ) (-1 : ℤ) (by omega)).app _⟩

variable [Preadditive (hoFunctor.obj (moduleCategory R))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (moduleCategory R)) n).Additive]

/-- **A module receiving only zero morphisms from the shifts of the unit is zero.** -/
theorem isZero_of_forall_hom_unitObject (Z : hoFunctor.obj (moduleCategory R))
    (hZ : ∀ (n : ℤ) (f : (hoObj (unitObject R))⟦n⟧ ⟶ Z), f = 0) : IsZero Z := by
  have := quasicategory_moduleCategory R
  obtain ⟨z, rfl⟩ : ∃ z, hoObj z = Z := Truncated.HomotopyCategory.mk_surjective Z
  refine isZero_of_forall_hom_eq_zero_of_detectsInvertible φ (isStableCategory_moduleCategory R)
    (detectsInvertible_unitShifts R) ?_
  rintro _ ⟨m, rfl⟩ n f
  obtain ⟨e⟩ := nonempty_shift_unitObject_iso φ m
  refine (cancel_epi ((shiftFunctorAdd' _ m n (m + n) rfl).app (hoObj (unitObject R)) ≪≫
    (shiftFunctor _ n).mapIso e).hom).1 ?_
  rw [comp_zero]
  exact hZ _ _

end DerivedGeometry
