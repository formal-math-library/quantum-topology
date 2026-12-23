import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Coalgebra
import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLaneModule.SelfModule

/-!
# Flat coalgebras over ordinary rings

A flat cocommutative coalgebra over a commutative ring `k` is a flat coalgebra over the discrete
ring space `k`: its underlying module is the Eilenberg–MacLane module.

## Main definitions

* `ComplementaryLemmas.EilenbergMacLane.pi0Ring`: the ring of path components of a discrete ring.
* `ComplementaryLemmas.EilenbergMacLane.flatCoalgebra`: the flat coalgebra over the discrete ring space.
-/

universe u

open Set TensorProduct EInfinityRingSpace
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

variable (P : Operad.EInfinityPair.{u}) (k M : Type u) [CommRing k] [AddCommGroup M] [Module k M]

instance : DiscreteTopology (ofCommRing P k).carrier := ⟨rfl⟩

/-- The path components of a discrete ring are its elements. -/
def componentsEquiv : k ≃ ZerothHomotopy (ofCommRing P k).carrier where
  toFun x := ZerothHomotopy.mk (show (ofCommRing P k).carrier from x)
  invFun := ZerothHomotopy.lift (fun x => (show k from x)) fun x y γ => by
    have h := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
    rwa [γ.source, γ.target] at h
  left_inv _ := rfl
  right_inv x := by
    induction x
    rfl

/-- The ring of path components of a discrete ring. -/
def pi0Ring : (ofCommRing P k).Pi0Ring where
  ring := CommRingCat.of k
  equiv := componentsEquiv P k
  map_add x y := congrArg (ZerothHomotopy.mk (X := (ofCommRing P k).carrier))
    (Fin.sum_univ_two (M := k) ![x, y]).symm
  map_mul x y := congrArg (ZerothHomotopy.mk (X := (ofCommRing P k).carrier))
    (Fin.prod_univ_two (M := k) ![x, y]).symm

instance (n : ℕ) : Subsingleton (π_ (n + 1) (ofCommRing P k).carrier (ofCommRing P k).zero) :=
  subsingleton_homotopyGroup_discrete n _

/-- The trivial higher homotopy of a discrete ring. -/
def higherHomotopy (n : ℕ) : (ofCommRing P k).HomotopyModule (pi0Ring P k) n where
  mod := ModuleCat.of k PUnit
  equiv := equivOfSubsingletonOfSubsingleton (fun _ => 1) fun _ => PUnit.unit
  map_add _ _ := Subsingleton.elim _ _
  map_smul _ _ _ _ _ := Subsingleton.elim _ _

variable {k} in
/-- **A flat coalgebra over a commutative ring is one over the discrete ring space.** -/
def flatCoalgebra (C : FlatCocommCoalgCat.{u, u} k) : (ofCommRing P k).FlatCoalgebra where
  pi0Ring := pi0Ring P k
  toModule := eilenbergMacLane P k C.obj
  coalg := C
  pi0Equiv := pi2Equiv k C.obj
  pi0Equiv_add := pi2Equiv_add (k := k) (M := C.obj)
  pi0Equiv_smul a γ γ' h := pi2Equiv_smul (M := C.obj) (show DiscreteNorm k from a) γ γ' h
  higher := higherHomotopy P k
  homotopyModule _ := ModuleCat.of k PUnit
  homotopyEquiv n :=
    haveI := subsingleton_eilenbergMacLane (P := P) (k := k) (M := C.obj) (m := n + 3) (i := 2)
      (by omega)
    equivOfSubsingletonOfSubsingleton (fun _ => 1) fun _ => PUnit.unit
  homotopyEquiv_add _ _ _ := (subsingleton_eilenbergMacLane (by omega)).elim _ _
  homotopyEquiv_smul _ _ _ _ _ := (subsingleton_eilenbergMacLane (by omega)).elim _ _
  tensorEquiv _ := LinearEquiv.ofSubsingleton (PUnit.{u + 1} ⊗[k] C.obj) PUnit
  tensorEquiv_tmul _ _ _ _ _ := (subsingleton_eilenbergMacLane (by omega)).elim _ _
  connective _ := isDiscrete_eilenbergMacLane _ (by omega)

end ComplementaryLemmas.EilenbergMacLane
