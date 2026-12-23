import Canon.DerivedGeometry.NegatedSheaves
import Canon.Lemmas.DerivedGeometry.DGModule.NegationEdge
import Canon.Lemmas.DerivedGeometry.StructureSheaf
import Canon.Lemmas.DerivedGeometry.ZeroValues

/-!
# Sheaves on which the identity is minus itself

Over a field of characteristic zero a module is zero if its identity is homotopic to negation, as
twice the identity is invertible.  So is a quasi-coherent sheaf whose values are of this kind.

## Main results

* `DerivedGeometry.isZeroVertex_of_isNegationEdge`: modules;
* `DerivedGeometry.Prestack.isZeroVertex_of_isNegationEdge`: sheaves.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory CartesianMonoidalCategory
open Opposite SSet InfinityCat DerivedGeometry.DGModule

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- A module whose identity is homotopic to negation is zero. -/
theorem isZeroVertex_of_isNegationEdge {v : (DGAlgebra k) _⦋0⦌}
    (x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌)
    (h : Prestack.IsNegationEdge v x.1.1 ((moduleFamily k).σ 0 x.1.1)) :
    IsZeroVertex (underlying (modProj v) : SSet.{u + 1}) x := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  obtain ⟨P, rfl⟩ := exists_eq_moduleObject (R := R) x
  have := quasicategory_moduleCategory R
  let c := homCycleOfHom (𝟙 P.toDGModule)
  have hc : (chainMapEdge (R := R) c).edge.1.1 = (moduleFamily k).σ 0 (moduleObject R P).1.1 :=
    congrArg (fun z => z.1.1) (chainMapEdge_id R P)
  have h₁ : homClass c = -homClass c :=
    homMk_chainMapEdge_eq_iff.1 ((isNegationEdge_iff_homMk (chainMapEdge (R := R) c)).1 (hc ▸ h))
  have h₂ : IsUnit (2 : CommDGAlgCat.zeroHomology R.1) := by
    simpa only [map_ofNat] using (IsUnit.mk0 (2 : k) two_ne_zero).map (algebraMap k _)
  have h₃ : homClass c = 0 :=
    h₂.smul_eq_zero.1 ((two_smul _ (homClass c)).trans (eq_neg_iff_add_eq_zero.1 h₁))
  have : IsEmpty (zeroSemifree R).basis := inferInstanceAs (IsEmpty PEmpty.{u + 1})
  have hZ := isZeroVertex_moduleObject_of_isEmpty (R := R) (zeroSemifree R)
  obtain ⟨a, b, hab⟩ := (exists_factor_zeroVertex_iff _ hZ c).2 h₃
  exact isZeroVertex_of_iso ⟨b, a, (isZero_hoObj hZ).eq_of_src _ _,
    hab.symm.trans homMk_chainMapEdge_id⟩ hZ

/-- **A sheaf on which the identity is minus itself is zero.** -/
theorem Prestack.isZeroVertex_of_isNegationEdge {Y : Prestack k}
    {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ y, IsNegationEdge ((dgPoints.algebra Y).app _ y) ((sectionMap Y F).app (op ⦋0⦌) y)
      ((moduleFamily k).σ 0 ((sectionMap Y F).app _ y))) :
    IsZeroVertex (QCoh Y : SSet.{u + 1}) F := by
  refine (isZeroVertex_qcoh_iff Y F).2 fun y => DerivedGeometry.isZeroVertex_of_isNegationEdge _ ?_
  rw [show ((underlyingEvaluation Y y).app _ F).1.1 = (sectionMap Y F).app _ y from
    evaluation_eq_section Y y F.1]
  exact h y

end DerivedGeometry
