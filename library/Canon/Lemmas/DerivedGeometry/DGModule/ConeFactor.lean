import Canon.Lemmas.DerivedGeometry.DGModule.Cone
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObstruction
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy

/-!
# Maps out of a cone up to homotopy

A map out of the target of `f` whose composite with `f` is null homotopic extends to the cone of
`f`: the values of a null homotopy at the generators give the extension.

## Main results

* `DerivedGeometry.SemifreeModule.exists_coneIncl_comp_eq`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

open DGModule (homClass homCycleOfHom)

variable {k : Type u} [CommRing k] {A : DGAlgCat.{u} k} {M N : SemifreeModule A}

/-- A map with null homotopic composite with `f` extends to the cone of `f`. -/
theorem exists_coneIncl_comp_eq {P : DGModule A} (f : M.toDGModule ⟶ N.toDGModule)
    (u : N.toDGModule ⟶ P) (h : homClass (homCycleOfHom (f ≫ u)) = 0) :
    ∃ G : (cone f).toDGModule ⟶ P, coneIncl f ≫ G = u := by
  obtain ⟨H, hH, hd⟩ := (DGModule.homClass_eq_zero_iff _).1 h
  let v : M.basis → P.carrier := fun i => H (M.gen i).val
  have hext : ∀ x : M.basis →₀ A.carrier, H x =
      Finsupp.linearCombination A.carrier v (x.mapRange (Twist.twist A) (map_zero _)) := fun x => by
    refine (apply_eq_sum hH x).trans ?_
    rw [Finsupp.linearCombination_apply]
    refine Eq.trans ?_ (Finsupp.sum_mapRange_index (h := fun i a => a • v i) fun i =>
      zero_smul A.carrier (v i)).symm
    exact Finset.sum_congr rfl fun i _ => by
      rw [zero_add]; exact congrArg (· • v i) (Twist.twist_eq_twistPow (x i)).symm
  refine ⟨coneLift f u v ⟨fun i => hH.1 (M.gen_mem i), fun i => ?_⟩,
    coneIncl_coneLift f u v _⟩
  have e : DGModule.homD M.toDGModule P (0 + 1) H (M.gen i).val =
      u.toLinearMap (f.toLinearMap (M.gen i).val) := DFunLike.congr_fun hd _
  rw [DGModule.homD_apply, M.d_gen, zero_add, Int.negOnePow_one, Units.val_neg, Units.val_one,
    neg_smul, one_smul, sub_neg_eq_add, hext (M.differential i)] at e
  exact e

end DerivedGeometry.SemifreeModule
