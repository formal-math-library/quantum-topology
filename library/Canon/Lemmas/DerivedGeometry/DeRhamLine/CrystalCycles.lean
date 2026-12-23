import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.LiftCycles
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConnectionModel

/-!
# Cycles in the crystal of a connection

The crystal of one module with connection is a functor of the points to semifree tuples with one
position.  The sections of cycles of the base changes at the points are carried into each other
strictly: the transition map sends the section of a cycle to the section of its transport.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.crystalFunctor W`: the crystal of one module with connection;
* `DerivedGeometry.DeRhamLine.crystalSec W z`: the sections in its values;
* `DerivedGeometry.DeRhamLine.crystalFunctor_map_sec`: the transitions on sections of cycles;
* `DerivedGeometry.DeRhamLine.exists_boundary_crystal`: cycles with one image are homologous.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry.Koszul

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k] [CharZero k] (W : ConnectionModule (lineDerivation k))

/-- The crystal of one module with connection. -/
def crystalFunctor : LinePoint k ⥤ SemifreeTuples k :=
  CategoryTheory.Prod.sectL (LinePoint k) ((ConnectionModule.single _).obj W) ⋙ connectionModel k

/-- The contracted resolution that gives the value of the crystal at a point. -/
abbrev crystalResolution (z : LinePoint k) (a : Fin 1) :
    ContractedResolution (A := (semifreeResolution (CommDGAlgCat.ofAlgebra k z.alg)).obj)
      ((fibreAt W z.pt).toDGModule.restrictScalars
        (resolutionProj (CommDGAlgCat.ofAlgebra k z.alg)).hom) :=
  ModuleTuple.memberResolution (ModuleTuple.restrictObj (resolutionProjNat k)
    (crystalObj ((ConnectionModule.single _).obj W) z)) a

/-- The value of the crystal at a point, as a semifree module over the resolved algebra. -/
abbrev crystalModule (z : LinePoint k) (a : Fin 1) :
    SemifreeModule (semifreeResolution (CommDGAlgCat.ofAlgebra k z.alg)).obj :=
  (crystalResolution W z a).Q

/-- The section of an element of the base change at a point. -/
abbrev crystalSec (z : LinePoint k) (a : Fin 1) :
    (W.toSemifree.basis →₀ z.alg) →+ (crystalModule W z a).toDGModule.carrier :=
  (crystalResolution W z a).sec

/-- The section of a cycle is a cycle. -/
theorem d_crystalSec {z : LinePoint k} {a : Fin 1} {v : W.toSemifree.basis →₀ z.alg}
    (hd : (fibreAt W z.pt).toDGModule.d v = 0) :
    (crystalModule W z a).toDGModule.d (crystalSec W z a v) = 0 :=
  ((crystalResolution W z a).d_sec v).trans
    ((congrArg (crystalResolution W z a).sec hd).trans (map_zero _))

variable {W} {z w : LinePoint k}

/-- The transition along a map of points is the replacement of the transport. -/
theorem crystalFunctor_map_hom (f : z ⟶ w) :
    ((crystalFunctor W).map f).hom = (ModuleTuple.replacementAlong (resolutionProjNat k)).map
      (transportTuple ((ConnectionModule.single _).obj W) f) :=
  congrArg (ModuleTuple.replacementAlong (resolutionProjNat k)).map
    ((congrArg (· ≫ _) (pushTuple_id z)).trans (Category.id_comp _))

/-- **The transitions send sections of cycles to sections of their transports.** -/
theorem crystalFunctor_map_sec (f : z ⟶ w) (a : Fin 1)
    (x : ∀ _ : Fin 1, (fibreAt W z.pt).toDGModule.Homog)
    (hx : (fibreAt W z.pt).toDGModule.d (x a).val = 0) :
    (((crystalFunctor W).map f).hom.maps a).toFun
        (fun b => ⟨(x b).degree, crystalSec W z b (x b).val,
          (crystalResolution W z b).sec_mem (x b).mem⟩) =
      crystalSec W w a (pushLin W f.toAlgHom w.pt (displacement f) (x a).val) := by
  let X := (ConnectionModule.single _).obj W
  rw [crystalFunctor_map_hom]
  let y : ∀ b : Fin 1, ((ModuleTuple.restrictObj (resolutionProjNat k)
      (crystalObj X z)).obj b).Homog := fun b => ⟨(x b).degree, (x b).val, (x b).mem⟩
  refine ((ModuleTuple.isLift_replacementHom (ModuleTuple.restrictHom (resolutionProjNat k)
    (transportTuple X f)) a).apply_sec y fun b _ => ?_).trans ?_
  · rw [show b = a from Subsingleton.elim (α := Fin 1) _ _]
    exact hx
  · rfl

/-- Cycles of the crystal with one image differ by a boundary. -/
theorem exists_boundary_crystal {a : Fin 1} {n : ℤ}
    {x y : (crystalModule W z a).toDGModule.carrier}
    (hx : x ∈ (crystalModule W z a).toDGModule.deg n)
    (hy : y ∈ (crystalModule W z a).toDGModule.deg n)
    (hdx : (crystalModule W z a).toDGModule.d x = 0)
    (hdy : (crystalModule W z a).toDGModule.d y = 0)
    (h : (crystalResolution W z a).map.toLinearMap x =
      (crystalResolution W z a).map.toLinearMap y) :
    ∃ c ∈ (crystalModule W z a).toDGModule.deg (n + 1),
      (crystalModule W z a).toDGModule.d c = x - y :=
  (crystalResolution W z a).exists_primitive (sub_mem hx hy)
    ((map_sub _ x y).trans (by rw [hdx, hdy, sub_self])) (zero_mem _)
    ((map_zero _).trans ((sub_eq_zero.2 h).symm.trans
      (map_sub (crystalResolution W z a).map.toLinearMap x y).symm))

end DerivedGeometry.DeRhamLine
