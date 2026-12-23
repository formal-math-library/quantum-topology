/-
The Heisenberg algebra and the group of translations, acting on polynomials.
-/
import Canon.Lemmas.ComplementaryLemmas.HarishChandra.AbelianPair
import Canon.Lemmas.ComplementaryLemmas.HarishChandra.ConnectedGroup
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Connected
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Exponential

/-!
# The Heisenberg algebra and the group of translations

The Heisenberg algebra has the basis `p, q, 𝟏` with `[p, q] = 𝟏` and `𝟏` central.  The additive
group acts on it by `exp(t ad p)`, `q ↦ q + t 𝟏`, and this is a Harish-Chandra pair.  Its modules
are the modules of the Heisenberg algebra on which `p` is locally nilpotent, such as the polynomials
in `X`, on which `p` is `d/dX`, `q` is the multiplication by `X` and `𝟏` is the identity.

## Main definitions

* `ComplementaryLemmas.HeisenbergAlgebra`: the Heisenberg algebra.
* `ComplementaryLemmas.HeisenbergAlgebra.pair`: the pair of this algebra and the additive group.
* `ComplementaryLemmas.HeisenbergAlgebra.gkModule`: the modules over the pair.
-/

noncomputable section

open HopfAlgebra LieAlgebra Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas

/-- The Heisenberg algebra: the vectors `a p + b q + c 𝟏`, with `[p, q] = 𝟏`. -/
def HeisenbergAlgebra (k : Type*) : Type _ := k × k × k

namespace HeisenbergAlgebra

open RegularFunctions

variable {k : Type*} [Field k]

/-- The vector `a p + b q + c 𝟏`. -/
def mk (a b c : k) : HeisenbergAlgebra k := (a, b, c)

instance : AddCommGroup (HeisenbergAlgebra k) := inferInstanceAs (AddCommGroup (k × k × k))
instance : Module k (HeisenbergAlgebra k) := inferInstanceAs (Module k (k × k × k))
instance : FiniteDimensional k (HeisenbergAlgebra k) :=
  inferInstanceAs (FiniteDimensional k (k × k × k))

instance : LieRing (HeisenbergAlgebra k) where
  bracket x y := mk 0 0 (x.1 * y.2.1 - x.2.1 * y.1)
  add_lie x y z := Prod.ext (add_zero _).symm <| Prod.ext (add_zero _).symm <| by
    change (x.1 + y.1) * z.2.1 - (x.2.1 + y.2.1) * z.1 =
      x.1 * z.2.1 - x.2.1 * z.1 + (y.1 * z.2.1 - y.2.1 * z.1)
    ring
  lie_add x y z := Prod.ext (add_zero _).symm <| Prod.ext (add_zero _).symm <| by
    change x.1 * (y.2.1 + z.2.1) - x.2.1 * (y.1 + z.1) =
      x.1 * y.2.1 - x.2.1 * y.1 + (x.1 * z.2.1 - x.2.1 * z.1)
    ring
  lie_self x := Prod.ext rfl <| Prod.ext rfl <| sub_eq_zero.2 (mul_comm _ _)
  leibniz_lie x y z := Prod.ext (add_zero _).symm <| Prod.ext (add_zero _).symm <| by
    change x.1 * 0 - x.2.1 * 0 = 0 * z.2.1 - 0 * z.1 + (y.1 * 0 - y.2.1 * 0)
    ring

instance : LieAlgebra k (HeisenbergAlgebra k) where
  lie_smul c x y := Prod.ext (mul_zero _).symm <| Prod.ext (mul_zero _).symm <| by
    change x.1 * (c * y.2.1) - x.2.1 * (c * y.1) = c * (x.1 * y.2.1 - x.2.1 * y.1)
    ring

variable (k) in
/-- The central element `𝟏`. -/
def one : LieAlgebra.center k (HeisenbergAlgebra k) :=
  ⟨mk 0 0 1, (LieModule.mem_maxTrivSubmodule _ _ _ _).2 fun x ↦ Prod.ext rfl <| Prod.ext rfl <| by
    change x.1 * 0 - x.2.1 * 0 = 0
    ring⟩

variable (k) in
/-- The line of `p`, the Lie algebra of the group of translations. -/
def translations : LieSubalgebra k (HeisenbergAlgebra k) where
  carrier := {x | x.2 = 0}
  add_mem' {x y} hx hy := by
    change x.2 + y.2 = 0
    rw [hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' c x hx := by
    change c • x.2 = 0
    rw [hx, smul_zero]
  lie_mem' {x y} hx hy := by
    refine Prod.ext rfl ?_
    change x.1 * y.2.1 - x.2.1 * y.1 = 0
    rw [hx, hy]
    exact (congrArg₂ (· - ·) (mul_zero _) (zero_mul _)).trans (sub_zero 0)

/-- The translation by `t` of the Heisenberg algebra: `q ↦ q + t 𝟏`. -/
def translate : Representation k (Multiplicative k) (HeisenbergAlgebra k) where
  toFun t :=
    { toFun x := mk x.1 x.2.1 (x.2.2 + t.toAdd * x.2.1)
      map_add' x y := Prod.ext rfl <| Prod.ext rfl <| by
        change x.2.2 + y.2.2 + t.toAdd * (x.2.1 + y.2.1) =
          x.2.2 + t.toAdd * x.2.1 + (y.2.2 + t.toAdd * y.2.1)
        ring
      map_smul' c x := Prod.ext rfl <| Prod.ext rfl <| by
        change c * x.2.2 + t.toAdd * (c * x.2.1) = c * (x.2.2 + t.toAdd * x.2.1)
        ring }
  map_one' := LinearMap.ext fun x ↦ Prod.ext rfl <| Prod.ext rfl <| by
    change x.2.2 + 0 * x.2.1 = x.2.2
    ring
  map_mul' s t := LinearMap.ext fun x ↦ Prod.ext rfl <| Prod.ext rfl <| by
    change x.2.2 + (s.toAdd + t.toAdd) * x.2.1 = x.2.2 + t.toAdd * x.2.1 + s.toAdd * x.2.1
    ring

variable (k) in
/-- The pair of the Heisenberg algebra and the additive group, which acts by `exp(t ad p)`. -/
def pair [Infinite k] : HarishChandraPair k (HeisenbergAlgebra k) (Multiplicative k) where
  regular := additive k
  Ad := translate.toHomUnits
  map_lie t x y := Prod.ext rfl <| Prod.ext rfl <| by
    change x.1 * y.2.1 - x.2.1 * y.1 + t.toAdd * 0 = x.1 * y.2.1 - x.2.1 * y.1
    ring
  lieAlgebra := translations k
  lieEquiv := (additiveLieEquiv k).trans
    { toFun c := ⟨mk c 0 0, rfl⟩
      map_add' c d := Subtype.ext <| Prod.ext rfl (add_zero _).symm
      map_smul' c d := Subtype.ext <| Prod.ext rfl (smul_zero _).symm
      map_lie' {c d} := Subtype.ext <| Prod.ext (sub_eq_zero.2 (mul_comm c d)) <| Prod.ext rfl <| by
        change 0 = c * 0 - 0 * d
        ring
      invFun x := x.1.1
      left_inv := fun _ ↦ rfl
      right_inv x := Subtype.ext <| Prod.ext rfl x.2.symm }
  lieEquiv_adjoint t ξ := by
    rw [(additive k).adjoint_eq_self]
    refine Prod.ext rfl <| Prod.ext rfl ?_
    change 0 = 0 + t.toAdd * 0
    ring
  exists_hasDerivative x hx := by
    obtain ⟨l, hl⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k x).1 hx)
    refine ⟨l, hl, fun y ↦ ⟨algebraMap k _ (l y) + (y.2.1 * l (mk 0 0 1)) • additiveCoordinate k,
      fun t ↦ ?_, fun ξ ↦ ?_⟩⟩
    · have h : translate t y = y + (t.toAdd * y.2.1) • mk 0 0 1 :=
        Prod.ext (by change y.1 = y.1 + _ * 0; ring) <| Prod.ext
          (by change y.2.1 = y.2.1 + _ * 0; ring)
          (by change _ = y.2.2 + t.toAdd * y.2.1 * 1; rw [mul_one]; rfl)
      rw [map_add, AlgHom.commutes, map_smul, smul_eq_mul]
      refine Eq.trans ?_ (congrArg l h).symm
      rw [map_add, map_smul, smul_eq_mul, mul_right_comm, mul_comm _ y.2.1]
      rfl
    · have h : ⁅mk (additiveLieEquiv k ξ) 0 0, y⁆ = (additiveLieEquiv k ξ * y.2.1) • mk 0 0 1 :=
        Prod.ext (mul_zero _).symm <| Prod.ext (mul_zero _).symm <| by
          change additiveLieEquiv k ξ * y.2.1 - 0 * y.1 = additiveLieEquiv k ξ * y.2.1 * 1
          ring
      rw [map_add, toForm_algebraMap, zero_add, map_smul, smul_eq_mul]
      refine Eq.trans ?_ (congrArg l h).symm
      rw [map_smul, smul_eq_mul, mul_right_comm, mul_comm _ y.2.1]
      rfl

/-- The polynomials as a module over the Heisenberg algebra: `p` is `d/dX`, `q` is the
multiplication by `X`, and `𝟏` is the identity. -/
instance : LieRingModule (HeisenbergAlgebra k) k[X] where
  bracket x f := x.1 • derivative f + x.2.1 • (X * f) + x.2.2 • f
  add_lie x y f := by
    change (x.1 + y.1) • derivative f + (x.2.1 + y.2.1) • (X * f) + (x.2.2 + y.2.2) • f = _
    module
  lie_add x f f' := by
    change x.1 • derivative (f + f') + x.2.1 • (X * (f + f')) + x.2.2 • (f + f') = _
    rw [derivative_add, mul_add]
    module
  leibniz_lie x y f := by
    change x.1 • derivative (y.1 • derivative f + y.2.1 • (X * f) + y.2.2 • f) +
      x.2.1 • (X * (y.1 • derivative f + y.2.1 • (X * f) + y.2.2 • f)) +
      x.2.2 • (y.1 • derivative f + y.2.1 • (X * f) + y.2.2 • f) =
      ((0 : k) • derivative f + (0 : k) • (X * f) + (x.1 * y.2.1 - x.2.1 * y.1) • f) +
      (y.1 • derivative (x.1 • derivative f + x.2.1 • (X * f) + x.2.2 • f) +
        y.2.1 • (X * (x.1 • derivative f + x.2.1 • (X * f) + x.2.2 • f)) +
        y.2.2 • (x.1 • derivative f + x.2.1 • (X * f) + x.2.2 • f))
    simp only [derivative_add, derivative_smul, derivative_mul, derivative_X]
    simp only [smul_eq_C_mul, map_sub, map_mul, map_zero]
    ring

instance : LieModule k (HeisenbergAlgebra k) k[X] where
  smul_lie c x f := by
    change (c * x.1) • derivative f + (c * x.2.1) • (X * f) + (c * x.2.2) • f =
      c • (x.1 • derivative f + x.2.1 • (X * f) + x.2.2 • f)
    module
  lie_smul c x f := by
    change x.1 • derivative (c • f) + x.2.1 • (X * c • f) + x.2.2 • c • f =
      c • (x.1 • derivative f + x.2.1 • (X * f) + x.2.2 • f)
    rw [derivative_smul, mul_smul_comm]
    module

theorem lie_polynomial (a b c : k) (f : k[X]) :
    ⁅mk a b c, f⁆ = a • derivative f + b • (X * f) + c • f :=
  rfl

variable [CharZero k]

section Nilpotent

variable {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule (HeisenbergAlgebra k) V]
  [LieModule k (HeisenbergAlgebra k) V]

/-- A module on which `p` is locally nilpotent, as a module over the pair: the additive group acts
by `exp(tp)`. -/
def gkModule (h : ∀ v : V, ∃ m, (LieModule.toEnd k _ V (mk (1 : k) 0 0) ^ m) v = 0) :
    (pair k).GKModule V :=
  haveI : IsDomain (pair k).regular.Ring := isDomain_additive
  haveI : Algebra.FiniteType k (pair k).regular.Ring := finiteType_additive
  gkModuleOfIsAlgebraic (ρ := expRepresentation _ h) <| by
    refine (congrArg ((additive k).IsAlgebraic _) (funext fun ξ ↦ ?_)).mp
      (isAlgebraic_expRepresentation h)
    rw [← map_smul]
    exact congrArg _ (Prod.ext (mul_one _) (smul_zero _))

/-- On a module over the pair the vector `p` is locally nilpotent. -/
theorem exists_pow_eq_zero (M : (pair k).GKModule V) (v : V) :
    ∃ m, (LieModule.toEnd k _ V (mk (1 : k) 0 0) ^ m) v = 0 := by
  have h : ((pair k).lieEquiv ((additiveLieEquiv k).symm 1) : HeisenbergAlgebra k) = mk 1 0 0 :=
    congrArg (mk · 0 0) ((additiveLieEquiv k).apply_symm_apply 1)
  obtain ⟨m, hm, -⟩ := IsAlgebraic.exists_apply_eq_sum_additive (k := k) M.isAlgebraic v
  exact ⟨m, h ▸ hm⟩

end Nilpotent

variable (k) in
/-- The polynomials as a module over the pair: the additive group acts by `exp(t d/dX)`. -/
def polynomials : (pair k).GKModule k[X] :=
  gkModule fun f ↦ ⟨f.natDegree + 1, by
    have h : LieModule.toEnd k _ k[X] (mk (1 : k) 0 0) = derivative := LinearMap.ext fun f ↦ by
      rw [LieModule.toEnd_apply_apply, lie_polynomial, one_smul, zero_smul, zero_smul, add_zero,
        add_zero]
    rw [h, Module.End.pow_apply]
    exact iterate_derivative_eq_zero f.natDegree.lt_succ_self⟩

end HeisenbergAlgebra

end ComplementaryLemmas
