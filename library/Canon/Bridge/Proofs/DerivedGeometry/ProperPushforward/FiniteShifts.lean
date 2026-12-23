import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.BoundedBelowFinite
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.ValueAlongEdge
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.ValueHomologyExact
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology

/-!
# Finiteness of homology, read on shifts

Suspension moves finite generation of homology by one degree, so the homology in degree `-q` of
the value of a sheaf at a dg point is finitely generated when that of its shift by `q` in degree
zero is.

## Main results

* `DerivedGeometry.hasFiniteHomology_iff_of_isSuspension`: suspension;
* `DerivedGeometry.Prestack.hasFiniteHomology_valueTuple_of_finite_shift`: shifts of sheaves.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityFoundations

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

omit [CharZero k] in
/-- The entries of the tuple of an object are its one module. -/
theorem forall_hasFiniteHomology_tupleOf_iff (x : (moduleCategory R) _⦋0⦌) (n : ℤ) :
    (∀ a, ((tupleOf ((moduleCategoryIncl R).app _ x)).obj a).toDGModule.HasFiniteHomology n) ↔
      (moduleOf R x).toDGModule.HasFiniteHomology n := by
  rw [tupleOf_moduleCategoryIncl R x]
  exact ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

/-- Isomorphic objects have finitely generated homology in the same degrees. -/
theorem hasFiniteHomology_moduleOf_of_iso {x y : (moduleCategory R) _⦋0⦌} (e : hoObj x ≅ hoObj y)
    {n : ℤ} (h : (moduleOf R x).toDGModule.HasFiniteHomology n) :
    (moduleOf R y).toDGModule.HasFiniteHomology n :=
  (forall_hasFiniteHomology_tupleOf_iff y n).1 (forall_tupleOf_of_retract (v := algebraVertex R)
    (x := y) (y := x) ⟨e.inv, e.hom, e.inv_hom_id⟩ (fun M => M.HasFiniteHomology n)
    (fun g h hgh hN => hN.of_maps g h hgh) ((forall_hasFiniteHomology_tupleOf_iff x n).2 h))

variable [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)]

/-- **Suspension shifts finite generation of homology by one.** -/
theorem hasFiniteHomology_iff_of_isSuspension {x y : (moduleCategory R) _⦋0⦌}
    (h : InfinityCat.IsSuspension (moduleCategory R) x y) (n : ℤ) :
    (moduleOf R y).toDGModule.HasFiniteHomology n ↔
      (moduleOf R x).toDGModule.HasFiniteHomology (n - 1) := by
  have := quasicategory_moduleCategory R
  have : IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf (algebraVertex R)).1) := ‹_›
  obtain ⟨L, rfl⟩ := exists_eq_moduleObject x
  let Z : SemifreeModule R.1.obj :=
    SemifreeModule.sigma fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj)
  have : IsEmpty Z.basis := ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
  obtain ⟨K, P, i, q, hb, e, r, hq, -, hr⟩ :=
    SemifreeModule.exists_cylinder_quotient (N := Z) (0 : L.toDGModule ⟶ Z.toDGModule)
  obtain ⟨z, h₀₁, hpo, h₀₀, h₁₀, h₁₁⟩ := exists_nullPushout_quotient hq
  have hK := h₁₀ ▸ isZeroVertex_moduleObject_of_quasiIso hr
  have hs := isSuspension_of_square z h₀₁ hK hpo
  rw [h₁₁, h₀₀] at hs
  obtain ⟨j⟩ := nonempty_iso_of_isSuspension h hs
  have hK' : ∀ m, ∀ a, ((tupleOf ((moduleCategoryIncl R).app _
      (z.app _ (unitSquareVertex 1 0)))).obj a).toDGModule.HasFiniteHomology m := fun m =>
    (forall_hasFiniteHomology_tupleOf_iff _ m).2
      ((isZeroVertex_moduleCategory_iff _).1 hK m).hasFiniteHomology
  refine ⟨fun hy => ?_, fun hx => hasFiniteHomology_moduleOf_of_iso j.symm ?_⟩
  · have hP := hasFiniteHomology_moduleOf_of_iso j hy
    have := hasFiniteHomology_source_of_isPushoutSquare_fibre (v := algebraVertex R) (z := z)
      h₀₁ hpo (n := n - 1) (hK' _) ((forall_hasFiniteHomology_tupleOf_iff _ _).2 (by
        rw [sub_add_cancel]; exact h₁₁ ▸ hP))
    exact h₀₀ ▸ (forall_hasFiniteHomology_tupleOf_iff _ _).1 this
  · have := hasFiniteHomology_of_isPushoutSquare_fibre (v := algebraVertex R) (z := z) h₀₁ hpo
      (n := n) ((forall_hasFiniteHomology_tupleOf_iff _ _).2 (h₀₀.symm ▸ hx)) (hK' n)
    exact h₁₁ ▸ (forall_hasFiniteHomology_tupleOf_iff _ _).1 this

namespace Prestack

variable {Y : Prestack k} [HasShift (hoFunctor.obj (QCoh Y : SSet.{u + 1})) ℤ]
  (φ : SuspensionIso (QCoh Y : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj (QCoh Y : SSet.{u + 1})) (1 : ℤ)))
  {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)

include φ hR

/-- Shifts of sheaves shift finite generation of the homology of their values. -/
theorem hasFiniteHomology_pointValue_shift_iff (n : ℤ) :
    ∀ (X : hoFunctor.obj (QCoh Y : SSet.{u + 1})) (m : ℤ),
      (moduleOf R ((pointValue hR).app _ (X⟦n⟧).as.as)).toDGModule.HasFiniteHomology m ↔
        (moduleOf R ((pointValue hR).app _ X.as.as)).toDGModule.HasFiniteHomology (m - n) := by
  have hC := isStableCategory_qcoh Y
  have := hC.quasicategory
  have := quasicategory_moduleCategory R
  have hcol := preservesSmallColimits_pointValue hR
  have hG : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) (pointValue hR) :=
    (preservesSmallColimits_iff _).1 hcol _ fun _ => inferInstance
  let v : hoFunctor.obj (QCoh Y : SSet.{u + 1}) → ℤ → Prop := fun X m =>
    (moduleOf R ((pointValue hR).app _ X.as.as)).toDGModule.HasFiniteHomology m
  have hiso : ∀ {X Y' : hoFunctor.obj (QCoh Y : SSet.{u + 1})}, (X ≅ Y') → ∀ m, v X m ↔ v Y' m :=
    fun e m => by
    let e' := (hoFunctor.map (pointValue hR)).toFunctor.mapIso e
    exact ⟨hasFiniteHomology_moduleOf_of_iso e', hasFiniteHomology_moduleOf_of_iso e'.symm⟩
  have hone : ∀ X m, v (X⟦(1 : ℤ)⟧) m ↔ v X (m - 1) := fun X m => by
    obtain ⟨z, hz⟩ := InfinityCat.exists_isSuspension hC X.as.as
    obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension φ hz
    exact (hiso e m).trans (hasFiniteHomology_iff_of_isSuspension (isSuspension_map hG
      (fun _ hx => isZeroVertex_app_of_preservesSmallColimits hcol
        (isStableCategory_moduleCategory R).exists_zero hx) hz) m)
  change ∀ X m, v (X⟦n⟧) m ↔ v X (m - n)
  induction n using Int.induction_on with
  | zero =>
    intro X m
    rw [sub_zero]
    exact hiso ((shiftFunctorZero _ ℤ).app X) m
  | succ j ih =>
    intro X m
    refine (hiso ((shiftFunctorAdd' _ (j : ℤ) 1 _ rfl).app X) m).trans ((hone _ m).trans ?_)
    rw [show m - ((j : ℤ) + 1) = m - 1 - j by ring]
    exact ih X (m - 1)
  | pred j ih =>
    intro X m
    have h := (hiso ((shiftFunctorAdd' _ (-(j : ℤ) - 1) 1 (-(j : ℤ)) (by omega)).app X)
      (m + 1)).symm.trans (ih X (m + 1))
    have h' := (hone _ (m + 1)).symm.trans h
    rw [add_sub_cancel_right] at h'
    rw [show m - (-(j : ℤ) - 1) = m + 1 - -(j : ℤ) by ring]
    exact h'

/-- **Finitely generated homology from that of a shift in degree zero.** -/
theorem hasFiniteHomology_valueTuple_of_finite_shift
    (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (q : ℤ)
    (hfin : Module.Finite R.1.zeroHomology
      ((valueHomology hR).obj
        ((shiftFunctor (hoFunctor.obj (QCoh Y : SSet.{u + 1})) q).obj (hoObj F)))) :
    ∀ a, ((valueTuple Y F y).obj a).toDGModule.HasFiniteHomology (-q) := by
  rw [valueTuple_eq_pointValue hR F]
  intro a
  let X := (shiftFunctor (hoFunctor.obj (QCoh Y : SSet.{u + 1})) q).obj (hoObj F)
  have h₀ : (moduleOf R ((pointValue hR).app _ X.as.as)).toDGModule.HasFiniteHomology 0 :=
    (DGModule.hasFiniteHomology_iff_finite 0).2
      (@Module.Finite.equiv _ _ _ _ _ _ _ _ hfin (valueHomologyObjIso hR X.as.as).toLinearEquiv)
  have h := (hasFiniteHomology_pointValue_shift_iff φ hR q (hoObj F) 0).1 h₀
  rwa [zero_sub] at h

end Prestack

end DerivedGeometry

end
