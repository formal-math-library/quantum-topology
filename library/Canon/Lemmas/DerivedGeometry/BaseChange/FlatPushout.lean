import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.FlatDescent.CellHomology
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveModel
import Canon.Lemmas.InfinityCat.CoherentSlicePushout

/-!
# Pushouts of cell extensions of semifree algebras

Let `E` and `F` be cell extensions of a semifree algebra `R`.  In the infinity-category of dg
algebras the fibre product of the slices under them over the slice under `R` is the slice under
the cobase change of `F` along `R ⟶ E`.  If `E` is flat over `R` and `F` has no homology outside
degree zero, neither has the cobase change, whose `H₀` is the pushout of theirs.

## Main results

* `DerivedGeometry.CellExtension.leftFibrations_restrictSlice_incl`: restriction to a slice.
* `DerivedGeometry.CellExtension.exists_isStronglyInitial_pullback_restrictSlice`: the pushout.
* `DerivedGeometry.CellExtension.subsingleton_homologyModule_push`: discreteness of the pushout.
-/

universe u

open CategoryTheory SSet Simplicial SimplicialCategory Opposite Limits CoherentNerve InfinityCat
  HomotopicalAlgebra SSet.modelCategoryQuillen CommDGAlgCat

noncomputable section

namespace DerivedGeometry.CellExtension

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : (semifreeAlgebras k).Obj}

/-- Restriction of slices along a cell extension is a left fibration. -/
theorem leftFibrations_restrictSlice_incl (E : CellExtension R.1) :
    SSet.leftFibrations (restrictSlice (homOfMap (X := R) (Y := semifreeTotal E) E.incl)) := by
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  have : ∀ Z : (semifreeAlgebras k).Obj,
      Fibration (sPrecomp (homOfMap (X := R) (Y := semifreeTotal E) E.incl) Z) := fun Z => by
    rw [sPrecomp_homOfMap]
    exact E.fibration_mapsPrecomp_incl (eq_zero_of_isSemifree_of_neg R.2) Z.1
  exact leftFibrations_restrictSlice _

/-- The cobase change of `F` along the inclusion of `E`, as a semifree algebra. -/
abbrev semifreePushout (E F : CellExtension R.1) : (semifreeAlgebras k).Obj :=
  semifreeTotal (B := semifreeTotal E) (F.push E.incl)

/-- The simplices of maps out of the cobase change are compatible pairs. -/
theorem existsUnique_sHom_semifreePushout (E F : CellExtension R.1) (Z : (semifreeAlgebras k).Obj)
    (d : SimplexCategoryᵒᵖ) (wa : (sHom (semifreeTotal E) Z).obj d)
    (wb : (sHom (semifreeTotal F) Z).obj d)
    (h : sComp (constSimplex (homOfMap (X := R) (Y := semifreeTotal E) E.incl) d) wa =
      sComp (constSimplex (homOfMap (X := R) (Y := semifreeTotal F) F.incl) d) wb) :
    ∃! x : (sHom (semifreePushout E F) Z).obj d,
      sComp (constSimplex (homOfMap (X := semifreeTotal E) (Y := semifreePushout E F)
        (F.push E.incl).incl) d) x = wa ∧
      sComp (constSimplex (homOfMap (X := semifreeTotal F) (Y := semifreePushout E F)
        (F.pushHom E.incl)) d) x = wb := by
  have sq := isPullback_mapsPrecomp_of_isPushout (F.isPushout_pushHom E.incl) Z.1
  have e : ∀ {X Y : (semifreeAlgebras k).Obj} (f : X.1 ⟶ Y.1) (y : (sHom Y Z).obj d),
      sComp (constSimplex (homOfMap f) d) y = (mapsPrecomp Z.1 f).app d y := fun f y => by
    rw [← sPrecomp_homOfMap f Z]
    rfl
  have h' := ((e (X := R) (Y := semifreeTotal E) E.incl wa).symm.trans h).trans
    (e (X := R) (Y := semifreeTotal F) F.incl wb)
  have sqd := sq.map ((CategoryTheory.evaluation _ _).obj d)
  obtain ⟨x, hxb, hxa⟩ := (Types.isPullback_iff _ _ _ _).1 sqd |>.2.2 wb wa h'.symm
  refine ⟨x, ⟨(e (X := semifreeTotal E) (Y := semifreePushout E F) _ x).trans hxa,
    (e (X := semifreeTotal F) (Y := semifreePushout E F) _ x).trans hxb⟩, fun x' hx' => ?_⟩
  refine ((Types.isPullback_iff _ _ _ _).1 sqd).2.1 x' x ⟨?_, ?_⟩
  · exact ((e (X := semifreeTotal F) (Y := semifreePushout E F) _ x').symm.trans hx'.2).trans
      hxb.symm
  · exact ((e (X := semifreeTotal E) (Y := semifreePushout E F) _ x').symm.trans hx'.1).trans
      hxa.symm

/-- **The pushout of cell extensions in dg algebras.** -/
theorem exists_isStronglyInitial_pullback_restrictSlice (E F : CellExtension R.1) :
    ∃ w : (pullback (restrictSlice (homOfMap (X := R) (Y := semifreeTotal E) E.incl))
        (restrictSlice (homOfMap (X := R) (Y := semifreeTotal F) F.incl))) _⦋0⦌,
      IsStronglyInitial w ∧
        (pullback.fst (restrictSlice _) (restrictSlice _)).app _ w =
          altSlice.edgeVertex (vertexOf (semifreeTotal E)) (morphismEdge
            (homOfMap (X := semifreeTotal E) (Y := semifreePushout E F) (F.push E.incl).incl)) ∧
        (pullback.snd (restrictSlice _) (restrictSlice _)).app _ w =
          altSlice.edgeVertex (vertexOf (semifreeTotal F)) (morphismEdge
            (homOfMap (X := semifreeTotal F) (Y := semifreePushout E F) (F.pushHom E.incl))) := by
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  refine CoherentNerve.exists_isStronglyInitial_pullback_restrictSlice
    (homOfMap (X := semifreeTotal E) (Y := semifreePushout E F) (F.push E.incl).incl)
    (homOfMap (X := semifreeTotal F) (Y := semifreePushout E F) (F.pushHom E.incl)) ?_
    (existsUnique_sHom_semifreePushout E F)
  exact (homOfMap_comp _ _).symm.trans
    ((congrArg homOfMap (F.incl_pushHom E.incl).symm).trans (homOfMap_comp _ _))

/-- **A flat base change of an algebra without higher homology has none.** -/
theorem subsingleton_homologyModule_push (E F : CellExtension R.1) (hE : IsFlatMap E.incl)
    (n : ℤ) (hF : Subsingleton (F.total.homologyModule n)) :
    Subsingleton ((F.push E.incl).total.homologyModule n) := by
  have h := ((F.isFlatMap_pushHom (eq_zero_of_isSemifree_of_neg R.2) hE).2 n)
  rw [LinearMap.isSemilinearBaseChange_iff] at h
  refine @Function.Surjective.subsingleton _ _ _ ⟨fun a b => ?_⟩ h.2
  refine Eq.trans (b := 0) ?_ (Eq.symm ?_)
  · induction a using TensorProduct.induction_on with
    | zero => rfl
    | tmul s m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  · induction b using TensorProduct.induction_on with
    | zero => rfl
    | tmul s m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]

end DerivedGeometry.CellExtension
