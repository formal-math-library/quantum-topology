import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.Components
import Canon.Lemmas.DerivedGeometry.DGModule.TupleCartesianEdges

/-!
# Cartesian edges between replaced tuples of modules

A map of tuples of modules that keeps the positions and is at each a quasi-isomorphism to the
restriction of scalars is replaced by a map of semifree tuples with the same properties, so gives
a Cartesian edge of the family of modules.

## Main results

* `DerivedGeometry.ModuleTuple.isCoCartesianEdge_op_toSemifreeTuples`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry.ModuleTuple

variable {k : Type u} [Field k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k} {n : ℕ}
  {M : Fin n → DGModule A.obj} {N : Fin n → DGModule B.obj}

/-- **Cartesian edges of replaced tuples.** -/
theorem isCoCartesianEdge_op_toSemifreeTuples {φ : A ⟶ B}
    (m : (⟨A, FinPtd.of n, M⟩ : ModuleTuple.{u} k) ⟶ ⟨B, FinPtd.of n, N⟩)
    (hφ : m.algHom = φ) (hm : m.indexHom = 𝟙 _)
    (T : ∀ j, M j ⟶ (N j).restrictScalars φ.hom)
    (hT : ∀ j x, (m.maps j).toFun x = (T j).toLinearMap (x j).val)
    (hqis : ∀ j, DGModule.quasiIsomorphisms A.obj (T j)) :
    IsCoCartesianEdge (opFunctor.map (moduleFamilyProj k))
      (SSet.opObjEquiv.symm (SemifreeTuples.edge ((toSemifreeTuples k).map m))) := by
  subst hφ
  let X : ModuleTuple.{u} k := ⟨A, FinPtd.of n, M⟩
  let Y : ModuleTuple.{u} k := ⟨B, FinPtd.of n, N⟩
  let f := (toSemifreeTuples k).map m
  have hfib : ∀ j, fibre f.hom.indexHom j = {j} := fun j =>
    show fibre m.indexHom j = {j} from hm ▸ ModuleTuple.fibre_id.{u} j
  choose Φ hΦ using fun j : Fin n => MultilinearMap.exists_semilinear
    (((replacementAlong (resolutionProjNat k)).map m).maps j) (hfib j)
  refine SemifreeTuples.isCoCartesianEdge_op_edge (n := n)
    (R := ⟨semifreeResolution A, isSemifree_semifreeResolution A⟩)
    (S := ⟨semifreeResolution B, isSemifree_semifreeResolution B⟩)
    (M := replacementModule (restrictObj (resolutionProjNat k) X))
    (N := replacementModule (restrictObj (resolutionProjNat k) Y)) (f := f)
    (φ := f.hom.algHom) rfl hm Φ hΦ fun j => ?_
  classical
  let p := replacementComponent (resolutionProjNat k) X j
  let q := replacementComponent (resolutionProjNat k) Y j
  have hp := quasiIsomorphisms_replacementComponent (resolutionProjNat k) X j
  have hcomp : DGModule.quasiIsomorphisms _
      (p ≫ DGModule.restrictHom ((resolutionProjNat k).app A).hom (T j)) :=
    (DGModule.quasiIsomorphisms _).comp_mem _ _ hp
      (DGModule.quasiIsomorphisms_restrictHom _ (hqis j))
  refine (DGModule.quasiIsomorphisms _).of_postcomp (Φ j) (DGModule.restrictHom _ q)
    (DGModule.quasiIsomorphisms_restrictHom _
      (quasiIsomorphisms_replacementComponent (resolutionProjNat k) Y j)) fun d => ?_
  have e : ∀ x, x ∈ (replacementModule (restrictObj (resolutionProjNat k) X) j).toDGModule.deg d →
      q.toLinearMap ((Φ j).toLinearMap x) = (T j).toLinearMap (p.toLinearMap x) := fun x hx => by
    let Q := fun l => replacementModule (restrictObj (resolutionProjNat k) X) l
    let z : ∀ l, (Q l).toDGModule.Homog :=
      Function.update (fun l => (Q l).toDGModule.zeroHomog) j ⟨d, x, hx⟩
    have hz : z j = ⟨d, x, hx⟩ := Function.update_self _ _ _
    refine (congrArg (fun w => q.toLinearMap ((Φ j).toLinearMap (DGModule.Homog.val w))) hz).symm
      |>.trans ((congrArg q.toLinearMap (hΦ j z)).symm.trans
        ((replacementComponent_map (resolutionProjNat k) m j z).trans ((hT j _).trans ?_)))
    exact congrArg (fun w => (T j).toLinearMap (p.toLinearMap (DGModule.Homog.val w))) hz
  refine ⟨fun y hy => ?_, fun x hx hb => ?_⟩
  · obtain ⟨x, hx, h⟩ := (hcomp d).1 y hy
    refine ⟨x, hx, ?_⟩
    let y₀ : (N j).carrier := y
    let u₀ : (N j).carrier := q.toLinearMap ((Φ j).toLinearMap x)
    have h' : u₀ - y₀ ∈ (N j).boundaries d :=
      (congrArg (fun z : (N j).carrier => z - y₀ ∈ (N j).boundaries d) (e x hx.1)).mpr h
    exact h' 
  · refine (hcomp d).2 x hx ?_
    show (T j).toLinearMap (p.toLinearMap x) ∈ _
    rw [← e x hx.1]
    exact hb

end DerivedGeometry.ModuleTuple
