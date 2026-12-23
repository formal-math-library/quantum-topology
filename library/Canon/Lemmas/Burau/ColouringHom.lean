/-
Homomorphisms from the colouring group of a braid to `ℤ/q`.
-/
import Canon.Lemmas.Burau.Alexander
import Canon.Lemmas.Burau.ColouringGroup
import Canon.Lemmas.Burau.NumFixed
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.StdBasis

/-!
# Homomorphisms from the colouring group of a braid to `ℤ/q`

Let `β` be a braid on `n + 1` strands and `B` its Burau matrix at `t = -1`.  A homomorphism
from the colouring group `ℤ ^ (n + 1) / Burau.colouringRelations β` to `ℤ/q` is a vector `c`
over `ℤ/q` with `B c = c` and `c 0 = 0`.  As `B` fixes the vector with all entries `1`, every
vector that `B` fixes is such a `c` plus a constant vector, in one way.  Hence the number of
homomorphisms, times `q`, is the number `Burau.numFixed q β` of vectors that `B` fixes.

## Main statements

* `AddMonoidHom.pi_int_apply`: a homomorphism from `ℤ ^ m` in terms of its values on the basis
  vectors.
* `Burau.colouringRelations_le_ker_iff`: the homomorphisms from `ℤ ^ (n + 1)` to `ℤ/q` that
  kill the relations of the colouring group.
* `Burau.colouringHomEquiv`: the homomorphisms from the colouring group to `ℤ/q` are the
  vectors fixed by the Burau matrix whose first entry is zero.
* `Burau.card_addMonoidHom_colouringRelations`: the count.
-/

/-- A homomorphism from `ℤ ^ m` to an abelian group is determined by its values on the basis
vectors: it sends `v` to the sum of the multiples `v j • f (e j)`. -/
theorem AddMonoidHom.pi_int_apply {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A]
    (f : (ι → ℤ) →+ A) (v : ι → ℤ) : f v = ∑ j, v j • f (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_zsmul, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- The linear map from `R ^ m` to a module with prescribed values on the basis vectors takes
these values. -/
theorem Pi.constr_basisFun_single {ι R M : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    [AddCommMonoid M] [Module R M] (S : Type*) [Semiring S] [Module S M] [SMulCommClass R S M]
    (c : ι → M) (j : ι) : (Pi.basisFun R ι).constr S c (Pi.single j 1) = c j := by
  rw [← Pi.basisFun_apply R, Module.Basis.constr_basis]

namespace Burau

open Matrix

variable {n : ℕ}

/-- The Burau matrix at `t = -1` over `ℤ/q` is the reduction of the integer one. -/
theorem rep_neg_one_zmod (q : ℕ) (β : Braid.BraidGroup n) :
    (rep (-1 : (ZMod q)ˣ) 1 n β : Matrix (Fin n) (Fin n) (ZMod q)) =
      (rep (-1 : ℤˣ) 1 n β : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom (ZMod q)) := by
  rw [← rep_map]
  congr 3
  · ext
    simp
  · simp

/-- The Burau matrix at `t = -1` fixes the vector with all entries `1`. -/
theorem rep_neg_one_mulVec_one {R : Type*} [CommRing R] (β : Braid.BraidGroup n) :
    (rep (-1 : Rˣ) 1 n β : Matrix (Fin n) (Fin n) R) *ᵥ 1 = 1 := by
  have h := rep_mulVec_fixedVec (-1 : Rˣ) 1 β
  have h1 : fixedVec ((1 : Rˣ) : R) n = 1 := by
    funext k
    simp [fixedVec]
  rwa [h1] at h

/-- A homomorphism from `ℤ ^ (n + 1)` to `ℤ/q` kills the relations of the colouring group of a
braid if and only if its values on the basis vectors form a vector that the Burau matrix at
`t = -1` fixes, with first entry zero. -/
theorem colouringRelations_le_ker_iff (q : ℕ) (β : Braid.BraidGroup (n + 1))
    (f : (Fin (n + 1) → ℤ) →+ ZMod q) :
    colouringRelations β ≤ f.ker ↔
      (rep (-1 : (ZMod q)ˣ) 1 (n + 1) β).val *ᵥ (fun j => f (Pi.single j 1)) =
          (fun j => f (Pi.single j 1)) ∧ f (Pi.single 0 1) = 0 := by
  have hrow : ∀ i : Fin (n + 1),
      f ((1 - (rep (-1 : ℤˣ) 1 (n + 1) β : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)) i) =
        f (Pi.single i 1) -
          ((rep (-1 : (ZMod q)ˣ) 1 (n + 1) β).val *ᵥ (fun j => f (Pi.single j 1))) i := by
    intro i
    rw [AddMonoidHom.pi_int_apply f, rep_neg_one_zmod, mulVec, dotProduct]
    simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Matrix.map_apply,
      Int.coe_castRingHom, zsmul_eq_mul]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Matrix.one_apply_ne hj.symm]
    · simp
  rw [colouringRelations, AddSubgroup.closure_le, Set.union_subset_iff, Set.range_subset_iff,
    Set.singleton_subset_iff]
  simp only [SetLike.mem_coe, AddMonoidHom.mem_ker]
  refine and_congr ⟨fun h => ?_, fun h i => ?_⟩ Iff.rfl
  · funext i
    have := h i
    rw [hrow i, sub_eq_zero] at this
    exact this.symm
  · rw [hrow i, h, sub_self]

/-- The homomorphisms from the colouring group of a braid to `ℤ/q` are the vectors over `ℤ/q`
that the Burau matrix at `t = -1` fixes and whose first entry is zero: a homomorphism goes to
its values on the classes of the basis vectors. -/
noncomputable def colouringHomEquiv (q : ℕ) (β : Braid.BraidGroup (n + 1)) :
    (((Fin (n + 1) → ℤ) ⧸ colouringRelations β) →+ ZMod q) ≃
      {c : Fin (n + 1) → ZMod q //
        (rep (-1 : (ZMod q)ˣ) 1 (n + 1) β).val *ᵥ c = c ∧ c 0 = 0} where
  toFun g :=
    ⟨fun j => g.comp (QuotientAddGroup.mk' (colouringRelations β)) (Pi.single j 1),
      (colouringRelations_le_ker_iff q β (g.comp (QuotientAddGroup.mk' _))).1 fun v hv => by
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
          (QuotientAddGroup.eq_zero_iff v).2 hv, map_zero]⟩
  invFun c :=
    QuotientAddGroup.lift (colouringRelations β)
      ((Pi.basisFun ℤ (Fin (n + 1))).constr ℤ c.1).toAddMonoidHom
      ((colouringRelations_le_ker_iff q β _).2 (by
        simp only [LinearMap.toAddMonoidHom_coe, Pi.constr_basisFun_single]
        exact c.2))
  left_inv g := by
    refine QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun v => ?_)
    rw [AddMonoidHom.pi_int_apply _ v, AddMonoidHom.pi_int_apply (g.comp _) v]
    simp only [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk,
      LinearMap.toAddMonoidHom_coe, Pi.constr_basisFun_single]
  right_inv c := by
    ext j
    simp only [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk,
      LinearMap.toAddMonoidHom_coe, Pi.constr_basisFun_single]

/-- **Homomorphisms from the colouring group to `ℤ/q`.**  Their number, times `q`, is the
number of vectors over `ℤ/q` fixed by the Burau matrix of the braid at `t = -1`. -/
theorem card_addMonoidHom_colouringRelations (β : Braid.BraidGroup (n + 1)) (q : ℕ) :
    Nat.card (((Fin (n + 1) → ℤ) ⧸ colouringRelations β) →+ ZMod q) * q = numFixed q β := by
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod q) :=
    (rep (-1 : (ZMod q)ˣ) 1 (n + 1) β).val with hB
  have hone : B *ᵥ 1 = 1 := rep_neg_one_mulVec_one β
  let e : {v : Fin (n + 1) → ZMod q // B *ᵥ v = v} ≃
      {c : Fin (n + 1) → ZMod q // B *ᵥ c = c ∧ c 0 = 0} × ZMod q :=
    { toFun := fun v => (⟨v.1 - v.1 0 • 1, by
        rw [mulVec_sub, mulVec_smul, hone, v.2]
        simp⟩, v.1 0)
      invFun := fun c => ⟨c.1.1 + c.2 • 1, by
        rw [mulVec_add, mulVec_smul, hone, c.1.2.1]⟩
      left_inv := fun v => by
        apply Subtype.ext
        simp
      right_inv := fun c => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · simp [c.1.2.2]
        · simp [c.1.2.2] }
  rw [numFixed, Nat.card_congr e, Nat.card_prod, Nat.card_zmod,
    Nat.card_congr (colouringHomEquiv q β)]

end Burau
