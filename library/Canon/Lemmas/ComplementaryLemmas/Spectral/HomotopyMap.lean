import Canon.Lemmas.ComplementaryLemmas.Spectral.HomotopyModule
import Canon.Lemmas.HomotopyGroup.SphereSelfMap

/-!
# The maps of homotopy groups induced by a map of ring spaces

A map `f : A ⟶ B` of `E∞` ring spaces induces a homomorphism of the rings `π₀` and homomorphisms of
the homotopy groups at zero that are linear over it. In particular the ring `π₀` and the homotopy
groups as modules are unique up to isomorphism.

## Main definitions and results

* `ComplementaryLemmas.Spectral.pi0Hom f R S`: the homomorphism of the rings `π₀`.
* `ComplementaryLemmas.Spectral.piMap_piSMul`: the maps of homotopy groups are linear.
* `ComplementaryLemmas.Spectral.pi0RingEquiv`, `ComplementaryLemmas.Spectral.homotopyModuleEquiv`: the uniqueness
  of the ring `π₀` and of the homotopy groups as modules.
-/

universe u

open DeltaGeneratedQuillen GenLoop
open scoped Topology Topology.Homotopy

namespace ComplementaryLemmas.Spectral

variable {P : Operad.EInfinityPair.{u}} {A B : EInfinityRingSpace P}
  (f : EInfinityRingSpace.Hom A B)

/-- A map of ring spaces sends zero to zero. -/
theorem hom_zero : f.toContinuousMap A.zero = B.zero :=
  (f.isHom_add default Fin.elim0).trans (congrArg _ (Subsingleton.elim _ _))

/-- A map of ring spaces sends one to one. -/
theorem hom_one : f.toContinuousMap A.one = B.one :=
  (f.isHom_mul default Fin.elim0).trans (congrArg _ (Subsingleton.elim _ _))

/-- A map of ring spaces commutes with sums of two elements. -/
theorem hom_add (c : P.add.ops 2) (a b : A.carrier) : f.toContinuousMap (A.addAct.act c ![a, b]) =
    B.addAct.act c ![f.toContinuousMap a, f.toContinuousMap b] :=
  (f.isHom_add c _).trans (congrArg (B.addAct.act c) (funext fun i => by fin_cases i <;> rfl))

/-- A map of ring spaces commutes with products of two elements. -/
theorem hom_mul (c : P.mul.ops 2) (a b : A.carrier) : f.toContinuousMap (A.mulAct.act c ![a, b]) =
    B.mulAct.act c ![f.toContinuousMap a, f.toContinuousMap b] :=
  (f.isHom_mul c _).trans (congrArg (B.mulAct.act c) (funext fun i => by fin_cases i <;> rfl))

/-- The map of `π₀` induced by a map of ring spaces is additive. -/
theorem pi0Map_pi0Add (x y : ZerothHomotopy A.carrier) : pi0Map f.toContinuousMap (A.pi0Add x y) =
    B.pi0Add (pi0Map f.toContinuousMap x) (pi0Map f.toContinuousMap y) := by
  induction x with | mk a => ?_
  induction y with | mk b => ?_
  exact congrArg ZerothHomotopy.mk (hom_add f _ a b)

/-- The map of `π₀` induced by a map of ring spaces is multiplicative. -/
theorem pi0Map_pi0Mul (x y : ZerothHomotopy A.carrier) : pi0Map f.toContinuousMap (A.pi0Mul x y) =
    B.pi0Mul (pi0Map f.toContinuousMap x) (pi0Map f.toContinuousMap y) := by
  induction x with | mk a => ?_
  induction y with | mk b => ?_
  exact congrArg ZerothHomotopy.mk (hom_mul f _ a b)

/-- The map of homotopy groups induced by a map of ring spaces is linear over the map of `π₀`. -/
theorem piMap_piSMul {n : ℕ} (x : ZerothHomotopy A.carrier) (y : π_ n A.carrier A.zero) :
    piMap f.toContinuousMap (hom_zero f) n (piSMul A x y) =
      piSMul B (pi0Map f.toContinuousMap x) (piMap f.toContinuousMap (hom_zero f) n y) := by
  induction x with | mk a => ?_
  induction y using Quotient.inductionOn with | h p => ?_
  obtain ⟨c⟩ : Nonempty (P.mul.ops 2) := (P.isEInfinity_mul.2 2).elim fun g _ => ⟨g PUnit.unit⟩
  exact (congrArg (piMap f.toContinuousMap (hom_zero f) n) (piSMul_mk A c a p)).trans
    ((congrArg homotopyClass (GenLoop.ext _ _ fun t => hom_mul f c a (p t))).trans
      (piSMul_mk B c (f.toContinuousMap a) (loopMap f.toContinuousMap (hom_zero f) n p)).symm)

/-- The zero of the ring `π₀` is the class of zero. -/
theorem pi0Ring_equiv_zero (R : A.Pi0Ring) : R.equiv 0 = .mk A.zero := by
  have key (x : ZerothHomotopy A.carrier) : A.pi0Add x (.mk A.zero) = x := by
    induction x with | mk a => ?_
    obtain ⟨d, hd⟩ := exists_act_base_right A.addAct
      (Classical.choice ((P.isEInfinity_add.2 2).elim fun g _ => ⟨g PUnit.unit⟩))
    obtain ⟨γ⟩ := joined_ops P.isEInfinity_add d P.add.one
    have h := γ.map (f := fun c => A.addAct.act c fun _ => a)
      ((A.addAct.continuous_act 1).comp (continuous_id.prodMk continuous_const))
    rw [← hd, A.addAct.act_one, ← A.addAct.act_zero] at h
    exact ZerothHomotopy.sound h
  obtain ⟨e, he⟩ := R.equiv.surjective (.mk A.zero)
  have h := key (R.equiv 0)
  rw [← he, ← R.map_add, zero_add] at h
  rw [← he, h]

/-- The homomorphism of the rings `π₀` induced by a map of ring spaces. -/
def pi0Hom (R : A.Pi0Ring) (S : B.Pi0Ring) : R.ring →+* S.ring where
  toFun x := S.equiv.symm (pi0Map f.toContinuousMap (R.equiv x))
  map_one' := by
    rw [Equiv.symm_apply_eq, pi0Ring_equiv_one, pi0Ring_equiv_one]
    exact congrArg ZerothHomotopy.mk (hom_one f)
  map_mul' x y := by
    rw [Equiv.symm_apply_eq, R.map_mul, S.map_mul, pi0Map_pi0Mul, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  map_zero' := by
    rw [Equiv.symm_apply_eq, pi0Ring_equiv_zero, pi0Ring_equiv_zero]
    exact congrArg ZerothHomotopy.mk (hom_zero f)
  map_add' x y := by
    rw [Equiv.symm_apply_eq, R.map_add, S.map_add, pi0Map_pi0Add, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]

/-- The homomorphism of the rings `π₀` is the map of path components. -/
theorem equiv_pi0Hom (R : A.Pi0Ring) (S : B.Pi0Ring) (x : R.ring) :
    S.equiv (pi0Hom f R S x) = pi0Map f.toContinuousMap (R.equiv x) :=
  S.equiv.apply_symm_apply _

/-! ### Uniqueness -/

/-- Any two choices of the ring `π₀` are isomorphic. -/
def pi0RingEquiv (R R' : A.Pi0Ring) : R.ring ≃+* R'.ring :=
  { R.equiv.trans R'.equiv.symm with
    map_mul' := fun x y => by
      change R'.equiv.symm (R.equiv (x * y)) = R'.equiv.symm (R.equiv x) * R'.equiv.symm (R.equiv y)
      rw [Equiv.symm_apply_eq, R'.map_mul, R.map_mul, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    map_add' := fun x y => by
      change R'.equiv.symm (R.equiv (x + y)) = R'.equiv.symm (R.equiv x) + R'.equiv.symm (R.equiv y)
      rw [Equiv.symm_apply_eq, R'.map_add, R.map_add, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply] }

instance (R R' : A.Pi0Ring) : RingHomInvPair (pi0RingEquiv R R' : R.ring →+* R'.ring)
    (pi0RingEquiv R' R : R'.ring →+* R.ring) :=
  .of_ringEquiv (pi0RingEquiv R R')

/-- The multiplication of a module of homotopy groups is the action of `π₀`. -/
theorem equiv_smul {R : A.Pi0Ring} {n : ℕ} (M : A.HomotopyModule R n) (r : R.ring) (m : M.mod) :
    M.equiv (r • m) = piSMul A (R.equiv r) (M.equiv m) := by
  obtain ⟨x, rfl⟩ := R.equiv.symm.surjective r
  obtain ⟨y, rfl⟩ := M.equiv.symm.surjective m
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  induction x with | mk a => ?_
  induction y using Quotient.inductionOn with | h p => ?_
  obtain ⟨c⟩ : Nonempty (P.mul.ops 2) := (P.isEInfinity_mul.2 2).elim fun g _ => ⟨g PUnit.unit⟩
  exact (M.map_smul a c p (scaleLoop A c a p) fun _ => rfl).trans (piSMul_mk A c a p).symm

/-- Any two choices of a homotopy group as a module are isomorphic. -/
def homotopyModuleEquiv {R R' : A.Pi0Ring} {n : ℕ} (M : A.HomotopyModule R n)
    (M' : A.HomotopyModule R' n) :
    M.mod ≃ₛₗ[(pi0RingEquiv R R' : R.ring →+* R'.ring)] M'.mod :=
  { M.equiv.trans M'.equiv.symm with
    map_add' := fun x y => by
      change M'.equiv.symm (M.equiv (x + y)) = M'.equiv.symm (M.equiv x) + M'.equiv.symm (M.equiv y)
      rw [Equiv.symm_apply_eq, M'.map_add, M.map_add, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    map_smul' := fun r x => by
      change M'.equiv.symm (M.equiv (r • x)) =
        R'.equiv.symm (R.equiv r) • M'.equiv.symm (M.equiv x)
      rw [Equiv.symm_apply_eq, equiv_smul, equiv_smul, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply] }

end ComplementaryLemmas.Spectral
