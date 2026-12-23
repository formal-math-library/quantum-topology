/-
The coil braid `σ_0 σ_1 ⋯ σ_{m-1}`.
-/
import Canon.Lemmas.Braid.BlockCrossing

/-!
# The coil braid

The coil `σ_0 σ_1 ⋯ σ_{m-1}` is the braid on `m + 1` strands whose closure is an unknot of
writhe `m`. It is the ascending product of the Artin generators, so that its power `m + 1` is
the full twist of the `m + 1` strands (`Garside.ArtinFamily.ascProd_pow_succ_eq`).

## Main definitions

* `StrandChord.BraidRep.coil m`: the braid `σ_0 σ_1 ⋯ σ_{m-1}` on `m + 1` strands, defined by
  adding one strand and one crossing at a time.

## Main results

* `StrandChord.BraidRep.coil_eq_ascProd`: the coil is the ascending product of the Artin
  generators.
-/

namespace StrandChord

namespace BraidRep

open Braid BraidGroup

/-- The braid `σ_0 σ_1 ⋯ σ_{m-1}` on `m + 1` strands; its closure is an unknot of writhe `m`. -/
def coil : (m : ℕ) → BraidGroup (m + 1)
  | 0 => 1
  | m + 1 => inclSucc (m + 1) (coil m) * σ (n := m + 2) (Fin.last m)

/-- The coil on one strand is trivial. -/
theorem coil_zero : coil 0 = 1 :=
  rfl

/-- The coil on `m + 2` strands is the coil on `m + 1` strands followed by the last crossing. -/
theorem coil_succ (m : ℕ) :
    coil (m + 1) = inclSucc (m + 1) (coil m) * σ (n := m + 2) (Fin.last m) :=
  rfl

/-- The inclusion `B_{m+1} → B_{m+2}` on the ascending products of the first generators. -/
theorem inclSucc_ascProd (m : ℕ) {k : ℕ} (hk : k ≤ m) :
    inclSucc (m + 1) (Garside.ascProd (σNat (m + 1)) k) = Garside.ascProd (σNat (m + 2)) k := by
  induction k with
  | zero => simp [Garside.ascProd_zero]
  | succ k ih =>
    rw [Garside.ascProd_succ, map_mul, ih (by omega), inclSucc_σNat (by omega),
      Garside.ascProd_succ]

/-- The last generator of `B_{m+2}` in the family indexed by natural numbers. -/
theorem σNat_last (m : ℕ) : σNat (m + 2) m = σ (n := m + 2) (Fin.last m) :=
  σNat_of_lt (by omega)

/-- The coil is the ascending product `σ_0 σ_1 ⋯ σ_{m-1}` of the Artin generators. -/
theorem coil_eq_ascProd (m : ℕ) : coil m = Garside.ascProd (σNat (m + 1)) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [coil_succ, ih, inclSucc_ascProd m le_rfl, Garside.ascProd_succ, σNat_last]

end BraidRep

end StrandChord
