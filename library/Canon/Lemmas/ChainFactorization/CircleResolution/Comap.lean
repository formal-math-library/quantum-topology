/-
The cyclic bar datum on a part kept by all operations.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.Normalisation

/-!
# Cyclic bar data on a part

Operations that an injective linear map carries to those of a cyclic bar datum form such a datum,
and so do units.

* `ChainFactorization.CyclicBar.comap`, `ChainFactorization.CyclicBar.Units.comap`.
-/

universe w v v'

namespace ChainFactorization.CyclicBar

variable {K : Type w} [CommRing K] {M : Type v} [AddCommGroup M] [Module K M]
  {S : Type v'} [AddCommGroup S] [Module K S]

/-- The cyclic bar datum on a part. -/
def comap (B : CyclicBar K M) (i : S →ₗ[K] M) (hi : Function.Injective i)
    (hV : DirectSum.IsInternal fun n => (B.V n).comap i) {d rot : Module.End K S}
    {op : ℕ → ℕ → Module.End K S} (hd : ∀ x, i (d x) = B.d (i x))
    (hrot : ∀ x, i (rot x) = B.rot (i x)) (hop : ∀ a s x, i (op a s x) = B.op a s (i x)) :
    CyclicBar K S :=
  have hpow : ∀ (j : ℕ) x, i ((rot ^ j) x) = (B.rot ^ j) (i x) := fun j x => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hrot, ih]
  { V := fun n => (B.V n).comap i
    isInternal := hV
    d := d
    rot := rot
    op := op
    d_mem := fun {n x} h => by
      rw [Submodule.mem_comap, hd]
      exact B.d_mem h
    rot_mem := fun {n x} h => by
      rw [Submodule.mem_comap, hrot]
      exact B.rot_mem h
    op_mem := fun {a s n x} hs ha h => by
      rw [Submodule.mem_comap, hop]
      exact B.op_mem hs ha h
    d_d := fun x => hi (by rw [hd, hd, B.d_d, map_zero])
    d_rot := fun x => hi (by rw [hd, hrot, hrot, hd, B.d_rot])
    rot_period := fun {n x} h => hi (by rw [hpow, B.rot_period h])
    rot_op := fun {a s n x} hs ha h => hi (by rw [hrot, hop, hop, hrot, B.rot_op hs ha h])
    rot_op_last := fun {a s n x} hs ha h => hi (by
      rw [hrot, hop, hop, hpow, B.rot_op_last hs ha h])
    op_op := fun {a s b t n x} hs ht hab hb h => hi (by
      rw [map_add, hop, hop, hop, hop, B.op_op hs ht hab hb h, map_zero])
    d_op := fun {a T n x} hT ha h => hi (by
      simp only [map_add, map_sum, hd, hop, map_zero]
      exact B.d_op hT ha h) }

/-- A linear map that commutes with the operations commutes with the cyclic bar differentials. -/
theorem map_boundary {B : CyclicBar K M} {C : CyclicBar K S} {i : S →ₗ[K] M}
    (hV : ∀ {n x}, x ∈ C.V n → i x ∈ B.V n) (hd : ∀ x, i (C.d x) = B.d (i x))
    (hrot : ∀ x, i (C.rot x) = B.rot (i x)) (hop : ∀ a s x, i (C.op a s x) = B.op a s (i x))
    (x : S) : i (C.boundary x) = B.boundary (i x) := by
  have hpow : ∀ (j : ℕ) x, i ((C.rot ^ j) x) = (B.rot ^ j) (i x) := fun j x => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hrot, ih]
  refine Submodule.iSup_induction C.V (motive := fun x => i (C.boundary x) = B.boundary (i x))
    (C.isInternal.submodule_iSup_eq_top.ge Submodule.mem_top) (fun n x hx => ?_) (by simp)
    fun x y hx hy => by simp only [map_add, hx, hy]
  rw [C.boundary_apply hx, B.boundary_apply (hV hx)]
  simp only [boundaryTerm, LinearMap.add_apply, LinearMap.sum_apply, slotSum_apply, map_add,
    map_sum, hd, hop, hpow]

/-- The units on a part. -/
def Units.comap {B : CyclicBar K M} (U : B.Units) {i : S →ₗ[K] M} {hi : Function.Injective i}
    {hV : DirectSum.IsInternal fun n => (B.V n).comap i} {d rot : Module.End K S}
    {op : ℕ → ℕ → Module.End K S} {hd : ∀ x, i (d x) = B.d (i x)}
    {hrot : ∀ x, i (rot x) = B.rot (i x)} {hop : ∀ a s x, i (op a s x) = B.op a s (i x)}
    {unit : ℕ → Module.End K S} (hunit : ∀ p x, i (unit p x) = U.unit p (i x)) :
    (B.comap i hi hV hd hrot hop).Units where
  unit := unit
  unit_mem {p n x} hp h := by
    change unit p x ∈ (B.V (n + 1)).comap i
    rw [Submodule.mem_comap, hunit]
    exact U.unit_mem hp h
  d_unit {p n x} hp h := hi (by
    change i (d _) = i (-unit _ (d _))
    rw [hd, hunit, map_neg, hunit, hd, U.d_unit hp h])
  rot_unit {p n x} hp h := hi (by
    change i (rot _) = i (unit _ (rot _))
    rw [hrot, hunit, hunit, hrot, U.rot_unit hp h])
  rot_unit_last {n x} h := hi (by
    change i (rot _) = _
    rw [hrot, hunit, hunit, U.rot_unit_last h])
  unit_unit {a b n x} hab hb h := hi (by
    rw [map_add, hunit, hunit, hunit, hunit, U.unit_unit hab hb h, map_zero])
  op_unit_after {a s p n x} hs ha hp h := hi (by
    change i (op _ _ _) = i (-unit _ (op _ _ _))
    rw [hop, hunit, map_neg, hunit, hop, U.op_unit_after hs ha hp h])
  op_unit_before {a s p n x} hs ha hp h := hi (by
    change i (op _ _ _) = i (-unit _ (op _ _ _))
    rw [hop, hunit, map_neg, hunit, hop, U.op_unit_before hs ha hp h])
  op_unit_higher {a s p n x} hs ha hp hn h := hi (by
    change i (op _ _ _) = _
    rw [hop, hunit, map_zero, U.op_unit_higher hs ha hp hn h])
  op_unit_right {a n x} ha h := hi (by
    change i (op _ _ _) = _
    rw [hop, hunit, U.op_unit_right ha h])
  op_unit_left {a n x} ha h := hi (by
    change i (op _ _ _) = _
    rw [hop, hunit, map_neg, U.op_unit_left ha h])

end ChainFactorization.CyclicBar
