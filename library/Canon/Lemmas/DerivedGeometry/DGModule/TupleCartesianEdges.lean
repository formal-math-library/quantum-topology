import Canon.Lemmas.DerivedGeometry.DGModule.AcyclicSurjectionLift
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.RestrictionCartesian
import Canon.Lemmas.DerivedGeometry.DG.TupleEdges
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.PrRLimits.IsofibrationOp
import Mathlib.Algebra.CharP.Algebra

/-!
# Cartesian edges of tuples of semilinear maps

A map of semifree tuples that keeps the positions and is at each a quasi-isomorphism to the
restriction of scalars gives an edge that is Cartesian over semifree algebras and pointed finite
sets: it factors through a semifree model of the restrictions by a quasi-isomorphism over one
algebra.

## Main results

* `DerivedGeometry.SemifreeTuples.isCoCartesianEdge_op_edge`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry.SemifreeTuples

variable {k : Type u} [Field k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {φ : R.1 ⟶ S.1} {n : ℕ} {M : Fin n → SemifreeModule R.1.obj}
  {N : Fin n → SemifreeModule S.1.obj}

/-- The map of semifree tuples given at each position by a map to a restriction of scalars has
the edge of that data. -/
theorem edge_unaryHom (q : ∀ j, (M j).toDGModule ⟶ (N j).toDGModule.restrictScalars φ.hom) :
    edge (InducedCategory.homMk (ModuleTuple.unaryHom φ (𝟙 _) id
      (fun j => ModuleTuple.fibre_id j) q) :
        @Quiver.Hom (SemifreeTuples k) _ ⟨R, FinPtd.of n, M⟩ ⟨S, FinPtd.of n, N⟩) =
      restrictionEdge (Y := ⟨S, FinPtd.of n, N⟩) φ M q := by
  refine congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Subtype.ext (NatTrans.ext (funext fun d => ?_))
  show tupleExtension (X := ⟨R, FinPtd.of n, M⟩) (Y := ⟨S, FinPtd.of n, N⟩) _ d =
    restrictionLevelHom (Y := ⟨S, FinPtd.of n, N⟩) φ M q d
  refine SemifreeTuple.hom_ext_constants (tupleExtension_algHom _ d)
    (tupleExtension_indexHom _ d) ?_
  refine (constants_tupleExtension _ d).trans (ModuleTuple.Hom.ext
    (constIncl_formsMap φ d).symm rfl fun a x => ?_)
  refine Eq.trans ?_ (SemifreeTuple.constants_comp_maps
    (restrictionLevelHom (Y := ⟨S, FinPtd.of n, N⟩) φ M q d) a x).symm
  refine Eq.trans ?_ (extend_restrictionValue (Y := ⟨S, FinPtd.of n, N⟩) φ M q d a
    (x a).val).symm
  refine Eq.trans (congrArg₂ (fun (m : ℤ) w => (m.negOnePow : ℤ) • w)
    (Koszul.crossing_id_eq_zero _ _) rfl) ((one_smul ℤ _).trans ?_)
  rfl

variable [Algebra ℚ k]

/-- **Cartesian edges.**  A map that keeps the positions, with quasi-isomorphisms to the
restrictions of scalars, gives a Cartesian edge. -/
theorem isCoCartesianEdge_op_edge
    {f : @Quiver.Hom (SemifreeTuples k) _ ⟨R, FinPtd.of n, M⟩ ⟨S, FinPtd.of n, N⟩}
    (hφ : f.hom.algHom = φ) (hindex : f.hom.indexHom = 𝟙 _)
    (Φ : ∀ j, (M j).toDGModule ⟶ (N j).toDGModule.restrictScalars φ.hom)
    (hf : ∀ j x, (f.hom.maps j).toFun x = (Φ j).toLinearMap (x j).val)
    (hΦ : ∀ j, DGModule.quasiIsomorphisms R.1.obj (Φ j)) :
    IsCoCartesianEdge (opFunctor.map (moduleFamilyProj k)) (opObjEquiv.symm (edge f)) := by
  choose P q hq using fun j => DGModule.exists_semifree_resolution
    ((N j).toDGModule.restrictScalars φ.hom)
  choose g hg using fun j => (hq j).exists_lift (Φ j)
  let Q : (⟨FinPtd.of n, M⟩ : SemifreeOperators R.1) ⟶ ⟨FinPtd.of n, P⟩ :=
    ⟨ModuleTuple.unaryHom (X := ⟨R.1, FinPtd.of n, fun j => (M j).toDGModule⟩)
      (Y := ⟨R.1, FinPtd.of n, fun j => (P j).toDGModule⟩) (𝟙 R.1) (𝟙 _) id
      (fun j => ModuleTuple.fibre_id j) (fun j => ModuleTuple.toRestrictId (g j)), rfl⟩
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ k).injective
  let Q' : @Quiver.Hom (SemifreeTuples k) _ ⟨R, FinPtd.of n, M⟩ ⟨R, FinPtd.of n, P⟩ :=
    InducedCategory.homMk Q.1
  let r : @Quiver.Hom (SemifreeTuples k) _ ⟨R, FinPtd.of n, P⟩ ⟨S, FinPtd.of n, N⟩ :=
    InducedCategory.homMk (ModuleTuple.unaryHom φ (𝟙 _) id (fun j => ModuleTuple.fibre_id j) q)
  have hQr : Q' ≫ r = f := by
    refine InducedCategory.hom_ext (ModuleTuple.Hom.ext ((Category.id_comp _).trans hφ.symm)
      ((Category.comp_id _).trans hindex.symm) fun j x => ?_)
    refine (ModuleTuple.comp_unaryHom_maps
      (X := ⟨R.1, FinPtd.of n, fun j => (P j).toDGModule⟩)
      (Y := ⟨S.1, FinPtd.of n, fun j => (N j).toDGModule⟩) φ (𝟙 _) id
      (fun i => ModuleTuple.fibre_id i) q Q'.hom j x).trans (Eq.trans ?_ (hf j x).symm)
    exact congrArg (fun e => e.toLinearMap (x j).val) (hg j)
  let t : (moduleFamily k) _⦋2⦌ :=
    (toFamily k).app (op ⦋2⦌) (ComposableArrows.mk₂ Q' r)
  have hface : ∀ j : Fin 3, (moduleFamily k).δ j t = (toFamily k).app (op ⦋1⦌)
      ((nerve (SemifreeTuples k)).δ j (ComposableArrows.mk₂ Q' r)) :=
    fun j => (SSet.δ_naturality_apply (toFamily k) j _).symm
  have h₁ : (moduleFamily k).δ 1 t = edge f := by
    rw [hface]
    exact congrArg ((toFamily k).app (op ⦋1⦌))
      ((nerve.δ₁_mk₂_eq _ r).trans (congrArg ComposableArrows.mk₁ hQr))
  have h₂ : (moduleFamily k).δ 2 t = edge Q' := by
    rw [hface]
    exact congrArg ((toFamily k).app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq _ r)
  have h₀ : (moduleFamily k).δ 0 t = edge r := by
    rw [hface]
    exact congrArg ((toFamily k).app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq _ r)
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensorObj _ _
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}).op :=
    SSet.JoyalHorn.quasicategory_op
  have hp := innerFibration_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hp
  have hQ : (moduleFamily k).IsInvertibleEdge (edge Q') :=
    isInvertibleEdge_edge Q (isQuasiIso_unaryHom_id g fun j =>
      (DGModule.quasiIsomorphisms R.1.obj).of_postcomp (g j) (q j) (hq j).quasiIsomorphisms
        ((hg j).symm ▸ hΦ j))
  rw [← h₁]
  have hlong := IsCoCartesianEdge.long_of_triangle
    (p := opFunctor.map (moduleFamilyProj k)) SSet.JoyalHorn.innerFibration_op
    (opObjEquiv.symm t) ?_ ?_
  · simpa using hlong
  · have h : IsCoCartesianEdge (opFunctor.map (moduleFamilyProj k))
        (opObjEquiv.symm (edge r)) :=
      (edge_unaryHom q).symm ▸ (isCartesianEdge_iff_isCoCartesianEdge_op _).1
        (isCartesianEdge_restrictionEdge (Y := ⟨S, FinPtd.of n, N⟩) φ P q hq)
    simpa [h₀] using h
  · have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
    have : Quasicategory (moduleFamily k).op := SSet.JoyalHorn.quasicategory_op
    obtain ⟨I⟩ := hQ
    obtain ⟨J⟩ := (isInvertibleEdge_of_invStruct (e := SSet.Edge.mk' (edge Q'))
      (I.ofEq rfl)).opEdge.nonempty_invStruct
    have := isCoCartesianEdge_of_isInvertibleEdge (p := opFunctor.map (moduleFamilyProj k))
      SSet.JoyalHorn.innerFibration_op
      (InfinityCat.opEdge (SSet.Edge.mk' (edge Q'))) ⟨J.ofEq rfl⟩
    simpa [h₂, InfinityCat.opEdge] using this

end DerivedGeometry.SemifreeTuples
