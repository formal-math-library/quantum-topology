import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyHomology
import Canon.Lemmas.DerivedGeometry.DGModule.Restriction
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.DerivedGeometry.QCohStable
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.InfinityCat.SectionsTStructure
import Canon.Lemmas.FurtherNotions.PerfectStacks.ModulesGenerated
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.ConnectiveFibres

/-!
# Suspensions of quasi-coherent sheaves

Pullback of quasi-coherent sheaves keeps small colimits, and so suspensions; so does the value at a
dg point.  The value of the structure sheaf is the ring of the dg point, whose suspension has no
homology in degree zero.  So the structure sheaf is no suspension of itself unless the rings of all
dg points are zero.

See more: Lurie, *Higher algebra*, Section 1.1.2.

## Main results

* `DerivedGeometry.SheafSuspensions.isSuspension_underlyingPullback`: pullbacks of suspensions.
* `DerivedGeometry.SheafSuspensions.not_isSuspension_structureSheaf`: the structure sheaf.
* `DerivedGeometry.SheafSuspensions.not_isSuspension_point`: the structure sheaf of the point.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open DerivedGeometry.Prestack

namespace DerivedGeometry.SheafSuspensions

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The modules over a semifree algebra are presentable. -/
theorem exists_isPresentable_modules (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h := by
  obtain ⟨hq, hco, hsm, S, hS⟩ :=
    (FurtherNotions.PerfectModules.compactlyGenerated_modTensorCategory R).1
  exact ⟨hq, hco, hsm, _, S, Cardinal.isRegular_aleph0, hS⟩

/-- Quasi-coherent sheaves are stable, and their small colimits are taken at the dg points. -/
theorem qcoh_stable_colimits (Y : Prestack k) :
    IsStableCategory (QCoh Y : SSet.{u + 1}) ∧
      ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
        (d : K ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1})) (z : (QCoh Y : SSet.{u + 1}) _⦋0⦌),
        ι₁ ≫ d = SSet.const z → (InfinityCat.IsColimitCocone d z ↔
          ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
            InfinityCat.IsColimitCocone (d ≫ underlyingEvaluation Y y)
              ((underlyingEvaluation Y y).app _ z)) := by
  have := quasicategory_dgAlgebra k
  have h := qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_modules
    (fun R => FurtherNotions.PerfectModules.isStableCategory_moduleCategory R) (fun R S φ => by
      obtain ⟨F, F₁, G, hF, -, hF₁, -, h⟩ := exists_transport_restriction (R := R) (S := S) φ
      exact ⟨F, F₁, G, hF, hF₁, h⟩) Y
  exact ⟨h.1, h.2.2⟩

variable {X Y : Prestack k} {F G : (QCoh Y : SSet.{u + 1}) _⦋0⦌}

/-- **The pullback of a suspension is a suspension of the pullback.** -/
theorem isSuspension_underlyingPullback (f : X ⟶ Y)
    (h : InfinityCat.IsSuspension (QCoh Y : SSet.{u + 1}) F G) :
    InfinityCat.IsSuspension (QCoh X : SSet.{u + 1}) ((underlyingPullback f).app _ F)
      ((underlyingPullback f).app _ G) := by
  have := quasicategory_dgAlgebra k
  have hX := (qcoh_stable_colimits X).1
  have := hX.quasicategory
  have := (qcoh_stable_colimits Y).1.quasicategory
  have hf : SSet.PreservesSmallColimits.{u} (underlyingPullback f) :=
    preservesSmallColimits_underlyingPullback (isCoCartesianFamily_moduleFamilyProj k) f
      fun Z => (qcoh_stable_colimits Z).2
  exact isSuspension_map ((preservesSmallColimits_iff _).1 hf (Λ[2, 0] : SSet.{u + 1})
    fun n => inferInstance)
    (fun _ => isZeroVertex_app_of_preservesSmallColimits hf hX.exists_zero) h

/-- The value of a suspension at a dg point is a suspension of the value. -/
theorem isSuspension_underlyingEvaluation (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (h : InfinityCat.IsSuspension (QCoh Y : SSet.{u + 1}) F G) :
    InfinityCat.IsSuspension (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1})
      ((underlyingEvaluation Y y).app _ F) ((underlyingEvaluation Y y).app _ G) := by
  obtain ⟨hY, hcol⟩ := qcoh_stable_colimits Y
  have := hY.quasicategory
  have hst : IsStableCategory
      (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1}) := by
    obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra Y).app _ y = algebraVertex R :=
      ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
    exact hR ▸ FurtherNotions.PerfectModules.isStableCategory_moduleCategory R
  have := hst.quasicategory
  have hf : SSet.PreservesSmallColimits.{u} (underlyingEvaluation Y y) :=
    (preservesSmallColimits_iff _).2 fun K hK d z hd => (hcol K hK d z hd.1).1 hd y
  exact isSuspension_map ((preservesSmallColimits_iff _).1 hf (Λ[2, 0] : SSet.{u + 1})
    fun n => inferInstance)
    (fun _ => isZeroVertex_app_of_preservesSmallColimits hf hst.exists_zero) h

/-- The homology of a suspension is the one of the module in one degree less. -/
theorem homologyVanishes_iff_of_isSuspension {v : (DGAlgebra k) _⦋0⦌}
    {a b : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌}
    (h : InfinityCat.IsSuspension (underlying (modProj v) : SSet.{u + 1}) a b) (n : ℤ) :
    (∀ i, ((tupleOf b.1.1).obj i).toDGModule.HomologyVanishes (n + 1)) ↔
      ∀ i, ((tupleOf a.1.1).obj i).toDGModule.HomologyVanishes n := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  have := (FurtherNotions.PerfectModules.isStableCategory_moduleCategory R).quasicategory
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject (R := R) a
  obtain ⟨e⟩ := nonempty_iso_of_isSuspension h (FurtherNotions.PerfectModules.isSuspension_shift M)
  have key : ∀ (P : SemifreeModule R.1.obj) (m : ℤ),
      (∀ i, ((tupleOf (moduleObject R P).1.1).obj i).toDGModule.HomologyVanishes m) ↔
        P.toDGModule.HomologyVanishes m := fun _ _ =>
    ⟨fun h => h (0 : Fin 1), fun h _ => h⟩
  rw [key]
  have hs := (SatakeTheory.Tori.homologyVanishes_shiftModule_iff (M := M) 1 (n + 1)).trans
    (by rw [add_sub_cancel_right])
  refine Iff.trans ⟨fun hb => ?_, fun hM => ?_⟩ hs
  · exact (key _ _).1 (forall_tupleOf_of_retract e.symm.retract
      (fun P => P.HomologyVanishes (n + 1)) (fun g h hgh hN => hN.of_maps g h hgh) hb)
  · exact forall_tupleOf_of_retract e.retract
      (fun P => P.HomologyVanishes (n + 1)) (fun g h hgh hN => hN.of_maps g h hgh) ((key _ _).2 hM)

/-- **The structure sheaf is no suspension of itself** if the ring of some dg point is not zero. -/
theorem not_isSuspension_structureSheaf {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    [Nontrivial R.1.zeroHomology] {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) :
    ¬ InfinityCat.IsSuspension (QCoh Y : SSet.{u + 1}) (structureSheaf Y) (structureSheaf Y) := by
  intro h
  have hv := (homologyVanishes_iff_of_isSuspension (isSuspension_underlyingEvaluation y h) (-1)).2
    (homologyVanishes_structureSheaf_of_neg Y y (by norm_num))
  change ∀ i, ((tupleOf ((evaluation Y y).app _
    (structureSheaf Y).1).1).obj i).toDGModule.HomologyVanishes 0 at hv
  rw [tupleOf_structureSheaf, hy] at hv
  obtain ⟨b, hb, hb1⟩ := (SemifreeModule.homologyVanishes_unit_iff 0).1 (hv (0 : Fin 1)) 1
    (SetLike.one_mem_graded _) (DGAlgCat.d_unit _)
  exact one_ne_zero (α := R.1.zeroHomology)
    ((Ideal.Quotient.eq_zero_iff_mem (I := CommDGAlgCat.zeroBoundaries R.1)).2 ⟨b, hb, hb1⟩)

/-- Over a ring that is not zero the structure sheaf of the point is no suspension of itself. -/
theorem not_isSuspension_point [Nontrivial k] :
    ¬ InfinityCat.IsSuspension (QCoh (point k) : SSet.{u + 1}) (structureSheaf (point k))
      (structureSheaf (point k)) := by
  have : Nontrivial (groundSemifree k).1.zeroHomology :=
    Ideal.Quotient.nontrivial_iff.2 fun h => by
      obtain ⟨b, hb, hb'⟩ := (Ideal.eq_top_iff_one _).1 h
      rw [eq_zero_of_mem_groundDeg k (by norm_num) hb, map_zero] at hb'
      exact one_ne_zero (α := k) hb'.symm
  exact not_isSuspension_structureSheaf (R := groundSemifree k)
    (y := ⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)),
      algebraVertex (groundSemifree k)), rfl⟩) rfl

end DerivedGeometry.SheafSuspensions
