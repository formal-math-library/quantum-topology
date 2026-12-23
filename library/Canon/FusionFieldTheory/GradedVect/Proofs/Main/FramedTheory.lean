import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.TensorCat.TC.Presentation

/-!
# Framed theories of fully dualizable objects

Over the cobordism hypothesis for framed manifolds, a fully dualizable object is, up to
equivalence, the value at the point of a framed field theory, unique up to a path, and
conversely such a value is fully dualizable.

## Main results

* `FusionFieldTheory.exists_framedTheory_of_isFullyDualizable`
* `FusionFieldTheory.π₀_mk_framedTheory_eq_of_isEquivalentObj`
* `FusionFieldTheory.isFullyDualizable_of_isEquivalentObj_evalPoint`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

namespace FusionFieldTheory

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- In positive dimension a fully dualizable object is, up to equivalence, the value at the
point of a framed field theory. -/
theorem exists_framedTheory_of_isFullyDualizable (hn : 1 ≤ n)
    (hA : IsSymmetricMonoidalComplete A) {x : (A.obj (1 : ℕ)).Obj}
    (hx : IsFullyDualizable A x) :
    ∃ Z : (symmMonoidalFun (PBordFrGamma n n) A).Obj,
      IsEquivalentObj (A.obj (1 : ℕ)) ((PBordFrGamma.evalPoint n A).app (op ⦋0⦌) Z) x := by
  obtain ⟨f, hf, hw⟩ := ((cobordism_hypothesis_framed_proved n A hA).1 hn).2
  let y : (fullyDualizableCore A hA : SSet.{0}) _⦋0⦌ :=
    ⟨x, fun v => by
      obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
      exact (congrArg (IsFullyDualizable A)
        ((A.obj (1 : ℕ)).core.map_id_apply (op ⦋0⦌) x)).mpr hx⟩
  obtain ⟨z, hz⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk y)
  obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective z
  refine ⟨Z, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).2 ?_⟩
  have e := congrArg (SSet.mapπ₀ (fullyDualizableCore A hA).ι) hz
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  exact (congrArg SSet.π₀.mk (congrArg (fun g => g.app (op ⦋0⦌) Z) hf)).symm.trans e

/-- In positive dimension two framed field theories with equivalent values at the point lie in
one path component. -/
theorem π₀_mk_framedTheory_eq_of_isEquivalentObj (hn : 1 ≤ n)
    (hA : IsSymmetricMonoidalComplete A) (Z Z' : (symmMonoidalFun (PBordFrGamma n n) A).Obj)
    (h : IsEquivalentObj (A.obj (1 : ℕ)) ((PBordFrGamma.evalPoint n A).app (op ⦋0⦌) Z)
      ((PBordFrGamma.evalPoint n A).app (op ⦋0⦌) Z')) :
    SSet.π₀.mk (X := (symmMonoidalFun (PBordFrGamma n n) A).core) Z = SSet.π₀.mk Z' := by
  obtain ⟨f, hf, hw⟩ := ((cobordism_hypothesis_framed_proved n A hA).1 hn).2
  have := (hA.2 (1 : ℕ)).2.1 (zeroIndex n)
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).1 h)
  refine hw.bijective_mapπ₀.1 ((SSet.mapπ₀_mk f _).trans (Eq.trans ?_ (SSet.mapπ₀_mk f _).symm))
  have hv : ∀ W, ((f.app (op ⦋0⦌) W).1 : (A.obj (1 : ℕ)).core _⦋0⦌) =
      (PBordFrGamma.evalPoint n A).app (op ⦋0⦌) W := fun W =>
    congrArg (fun g => g.app (op ⦋0⦌) W) hf
  refine SSet.π₀.sound (SSet.Edge.mk
    (⟨e.edge, fun v => ?_⟩ : (fullyDualizableCore A hA : SSet.{0}) _⦋1⦌)
    (Subtype.ext (e.src_eq.trans (hv Z).symm)) (Subtype.ext (e.tgt_eq.trans (hv Z').symm)))
  obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.δ i := by
    obtain ⟨i, hi⟩ : ∃ i, v.toOrderHom 0 = (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom 0 := by
      generalize v.toOrderHom 0 = a
      fin_cases a
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    refine ⟨i, ?_⟩
    ext j
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    exact congrArg Fin.val hi
  fin_cases i
  · have := (f.app (op ⦋0⦌) Z').2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at this
    exact Eq.mpr (congrArg (IsFullyDualizable A) (e.tgt_eq.trans (hv Z').symm)) this
  · have := (f.app (op ⦋0⦌) Z).2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at this
    exact Eq.mpr (congrArg (IsFullyDualizable A) (e.src_eq.trans (hv Z).symm)) this

/-- An object equivalent to the value at the point of some framed field theory is fully
dualizable, in positive dimension. -/
theorem isFullyDualizable_of_isEquivalentObj_evalPoint (hn : 1 ≤ n)
    (hA : IsSymmetricMonoidalComplete A) (Z : (symmMonoidalFun (PBordFrGamma n n) A).Obj)
    {x : (A.obj (1 : ℕ)).Obj}
    (hx : IsEquivalentObj (A.obj (1 : ℕ))
      ((PBordFrGamma.evalPoint n A).app (op ⦋0⦌) Z) x) :
    IsFullyDualizable A x := by
  obtain ⟨f, hf, -⟩ := ((cobordism_hypothesis_framed_proved n A hA).1 hn).2
  have hmem := (f.app (op ⦋0⦌) Z).2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at hmem
  obtain ⟨D, F, d, hD, hd, he⟩ := hmem
  have hv : ((f.app (op ⦋0⦌) Z).1 : (A.obj (1 : ℕ)).Obj) =
      (PBordFrGamma.evalPoint n A).app (op ⦋0⦌) Z :=
    congrArg (fun g => g.app (op ⦋0⦌) Z) hf
  exact ⟨D, F, d, hD, hd, isEquivalentObj_trans_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) (hv ▸ he) hx⟩

end FusionFieldTheory
