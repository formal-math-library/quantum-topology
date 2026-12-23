import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLaneModule.HomotopyGroups
import Canon.Lemmas.ComplementaryLemmas.Spectral.CircleRing

/-!
# A ring space with a given second homotopy group

Let `M` be a module over a commutative ring `k`. The pairs of an element of `k` and a point of the
Eilenberg–MacLane space `K(M, 2)` are a topological commutative ring, in which the points of
`K(M, 2)` have products zero. As an `E∞` ring space it has `π₀ = k` and `π₂ = M`, and its other
homotopy groups are trivial.

## Main definitions

* `ComplementaryLemmas.EilenbergMacLane.SquareZero`: the topological ring.
* `ComplementaryLemmas.EilenbergMacLane.SquareZero.pi0Ring`: its path components are the elements of `k`.
* `ComplementaryLemmas.EilenbergMacLane.SquareZero.homotopyModule`: its higher homotopy groups.
-/

universe u

open Set EInfinityRingSpace
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

variable (P : Operad.EInfinityPair.{u}) (k M : Type u) [CommRing k] [AddCommGroup M] [Module k M]

/-- The pairs of an element of `k` and a point of the Eilenberg–MacLane space `K(M, 2)`. -/
def SquareZero : Type u := TrivSqZeroExt (DiscreteNorm k) ((tower k M).Space (2 : ℕ))

namespace SquareZero

instance : CommRing (SquareZero k M) :=
  letI : Module (DiscreteNorm k)ᵐᵒᵖ ((tower k M).Space (2 : ℕ)) :=
    Module.compHom _ ((RingHom.id (DiscreteNorm k)).fromOpposite mul_comm)
  haveI : IsCentralScalar (DiscreteNorm k) ((tower k M).Space (2 : ℕ)) := ⟨fun _ _ => rfl⟩
  inferInstanceAs (CommRing (TrivSqZeroExt (DiscreteNorm k) ((tower k M).Space (2 : ℕ))))

instance : TopologicalSpace (SquareZero k M) :=
  inferInstanceAs (TopologicalSpace (TrivSqZeroExt (DiscreteNorm k) ((tower k M).Space (2 : ℕ))))

instance : IsTopologicalRing (SquareZero k M) :=
  letI : Module (DiscreteNorm k)ᵐᵒᵖ ((tower k M).Space (2 : ℕ)) :=
    Module.compHom _ ((RingHom.id (DiscreteNorm k)).fromOpposite mul_comm)
  haveI : IsCentralScalar (DiscreteNorm k) ((tower k M).Space (2 : ℕ)) := ⟨fun _ _ => rfl⟩
  haveI : ContinuousSMul (DiscreteNorm k) ((tower k M).Space (2 : ℕ)) :=
    ⟨continuous_prod_of_discrete_left.2 continuous_const_smul⟩
  haveI : ContinuousSMul (DiscreteNorm k)ᵐᵒᵖ ((tower k M).Space (2 : ℕ)) :=
    ⟨(continuous_smul (M := DiscreteNorm k) (X := (tower k M).Space (2 : ℕ))).comp
      ((MulOpposite.continuous_unop.comp continuous_fst).prodMk continuous_snd)⟩
  inferInstanceAs (IsTopologicalRing (TrivSqZeroExt (DiscreteNorm k) ((tower k M).Space (2 : ℕ))))

variable {k M}

/-- The element of `k` of a pair. -/
def toRing : SquareZero k M →+* DiscreteNorm k where
  toFun a := a.fst
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The point of `K(M, 2)` of a pair. -/
def toSpace : C(SquareZero k M, (tower k M).Space (2 : ℕ)) :=
  ⟨fun a => a.snd, TrivSqZeroExt.continuous_snd⟩

/-- The pair of an element of `k` and a point of `K(M, 2)`. -/
def mk (a : DiscreteNorm k) : C((tower k M).Space (2 : ℕ), SquareZero k M) :=
  ⟨fun x => (a, x), continuous_const.prodMk continuous_id⟩

theorem toRing_eq_of_path {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    (f : C(Z, SquareZero k M)) (s t : Z) : toRing (f s) = toRing (f t) :=
  PreconnectedSpace.constant inferInstance
    (TrivSqZeroExt.continuous_fst.comp f.continuous)

/-- The path components are the elements of `k`. -/
theorem toRing_eq_iff (a b : SquareZero k M) : toRing a = toRing b ↔ Joined a b := by
  obtain ⟨m, x⟩ := a
  obtain ⟨n, y⟩ := b
  refine ⟨fun h => ?_, fun ⟨p⟩ => ?_⟩
  · obtain rfl : m = n := h
    have h₂ : ((2 : ℕ) : ℤ) ≠ 0 := by decide
    exact ((joined_zero h₂ x).symm.trans (joined_zero h₂ y)).map (mk m).continuous
  · exact (congrArg toRing p.source).symm.trans
      ((toRing_eq_of_path p.toContinuousMap 0 1).trans (congrArg toRing p.target))

variable (k M) in
/-- The path components are the elements of `k`. -/
def pi0Ring : (ofTopologicalRing P (SquareZero k M)).Pi0Ring :=
  Spectral.pi0RingOfTopologicalRing P toRing (fun m => ⟨mk m 0, rfl⟩) toRing_eq_iff

variable {n : ℕ}

/-- A cube in `K(M, 2)` as a cube in the ring. -/
def ofCube (γ : Ω^ (Fin n) ((tower k M).Space (2 : ℕ)) 0) : Ω^ (Fin n) (SquareZero k M) 0 :=
  ⟨(mk 0).comp γ.1, fun t ht => congrArg (mk 0) (γ.2 t ht)⟩

/-- A cube in the ring gives one in `K(M, 2)`. -/
def toCube (γ : Ω^ (Fin n) (SquareZero k M) 0) : Ω^ (Fin n) ((tower k M).Space (2 : ℕ)) 0 :=
  ⟨toSpace.comp γ.1, fun t ht => congrArg toSpace (γ.2 t ht)⟩

theorem ofCube_toCube (γ : Ω^ (Fin (n + 1)) (SquareZero k M) 0) : ofCube (toCube γ) = γ :=
  GenLoop.ext _ _ fun t => Prod.ext
    ((congrArg toRing (γ.2 0 ⟨0, Or.inl rfl⟩)).symm.trans (toRing_eq_of_path γ.1 0 t)) rfl

variable (k M) in
/-- The higher homotopy groups of the ring are those of `K(M, 2)`. -/
def homotopyEquiv (n : ℕ) :
    π_ (n + 1) ((tower k M).Space (2 : ℕ)) 0 ≃ π_ (n + 1) (SquareZero k M) 0 where
  toFun := Quotient.map ofCube fun _ _ h => h.comp_continuousMap (mk 0)
  invFun := Quotient.map toCube fun _ _ h => h.comp_continuousMap toSpace
  left_inv := by
    rintro ⟨γ⟩
    rfl
  right_inv := by
    rintro ⟨γ⟩
    exact congrArg (Quotient.mk _) (ofCube_toCube γ)

theorem homotopyEquiv_mul (x y : π_ (n + 1) ((tower k M).Space (2 : ℕ)) 0) :
    homotopyEquiv k M n (x * y) = homotopyEquiv k M n x * homotopyEquiv k M n y := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  obtain ⟨q, rfl⟩ := Quotient.exists_rep y
  let r : Ω^ (Fin (n + 1)) ((tower k M).Space (2 : ℕ)) 0 := ⟨q.1 + p.1, fun t ht =>
    (congrArg₂ (· + ·) (q.2 t ht) (p.2 t ht)).trans (add_zero 0)⟩
  refine (congrArg (homotopyEquiv k M n) (homotopyClass_eq_of_forall_eq_add (r := r) (p := q)
    (q := p) fun _ => rfl).symm).trans ?_
  exact homotopyClass_eq_of_forall_eq_add (r := ofCube r) (p := ofCube q) (q := ofCube p)
    fun t => Prod.ext (add_zero (0 : DiscreteNorm k)).symm rfl

/-- The multiplication with an element of the ring on the second homotopy group. -/
theorem homotopyEquiv_smul (a : SquareZero k M) (γ γ' : Ω^ (Fin 2) (SquareZero k M) 0)
    (h : ∀ t, γ' t = a * γ t) :
    homotopyEquiv k M 1 (pi2Equiv k M (toRing a •
      (pi2Equiv k M).symm ((homotopyEquiv k M 1).symm ⟦γ⟧))) = ⟦γ'⟧ := by
  have h₀ (t) : toRing (γ t) = 0 :=
    (toRing_eq_of_path γ.1 t 0).trans (congrArg toRing (γ.2 0 ⟨0, Or.inl rfl⟩))
  have h₁ (t) : toCube γ' t = toRing a • toCube γ t :=
    (congrArg toSpace (h t)).trans ((congrArg (fun r => toRing a • toSpace (γ t) + r • toSpace a)
      (h₀ t)).trans (by rw [zero_smul, add_zero]; rfl))
  exact (congrArg (homotopyEquiv k M 1) (pi2Equiv_smul _ _ _ h₁)).trans
    (congrArg (Quotient.mk _) (ofCube_toCube γ'))

variable (k M)

/-- The second homotopy group of the ring is `M`. -/
def secondHomotopy : (ofTopologicalRing P (SquareZero k M)).HomotopyModule (pi0Ring P k M) 1 where
  mod := ModuleCat.of (DiscreteNorm k) (DiscreteNorm M)
  equiv := (pi2Equiv k M).trans (homotopyEquiv k M 1)
  map_add x y := (congrArg (homotopyEquiv k M 1) (pi2Equiv_add (k := k) (M := M) x y)).trans
    (homotopyEquiv_mul _ _)
  map_smul a _ γ γ' h := homotopyEquiv_smul a γ γ' fun t =>
    (h t).trans (Fin.prod_univ_two (M := SquareZero k M) ![a, γ t])

/-- The other homotopy groups of the ring are trivial. -/
def otherHomotopy (n : ℕ) (hn : n ≠ 1) :
    (ofTopologicalRing P (SquareZero k M)).HomotopyModule (pi0Ring P k M) n :=
  haveI : Subsingleton (π_ (n + 1) (ofTopologicalRing P (SquareZero k M)).carrier
      (ofTopologicalRing P (SquareZero k M)).zero) :=
    haveI := subsingleton_homotopyGroup (k := k) (M := M) (m := n + 1) (n := (2 : ℕ)) (by omega)
    (homotopyEquiv k M n).symm.subsingleton
  { mod := ModuleCat.of (DiscreteNorm k) PUnit
    equiv := equivOfSubsingletonOfSubsingleton (fun _ => 1) fun _ => PUnit.unit
    map_add := fun _ _ => Subsingleton.elim _ _
    map_smul := fun _ _ _ _ _ => Subsingleton.elim _ _ }

/-- The higher homotopy groups of the ring. -/
def homotopyModule : ∀ n,
    (ofTopologicalRing P (SquareZero k M)).HomotopyModule (pi0Ring P k M) n
  | 0 => otherHomotopy P k M 0 zero_ne_one
  | 1 => secondHomotopy P k M
  | n + 2 => otherHomotopy P k M (n + 2) (by omega)

end SquareZero

end ComplementaryLemmas.EilenbergMacLane
