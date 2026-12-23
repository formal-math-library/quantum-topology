import Canon.Lemmas.Braid.ClosedBraid.SameCycle
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.Coil
import Canon.Lemmas.Braid.GammaGroup.Shift
import Canon.Lemmas.Braid.Pure
import Canon.Lemmas.Braid.Torus
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Cycle braids and the normal form of a braid that closes to a knot

The cycle braid `c_N = σ 0 * σ 1 * ⋯ * σ (N - 2)` on `N` strands passes the first strand across
all the others: it is the torus braid with one twist. Its permutation is the rotation of the `N`
points and its closure is the unknot. A braid whose closure is a knot has a permutation with one
cycle, so it is conjugate to a braid with the permutation of `c_N`: every knot is the closure of
a braid `q * c_N` with `q` pure.

## Main definitions

* `Braid.cycleBraid N`: the braid `σ 0 * σ 1 * ⋯ * σ (N - 2)`.
* `Braid.doubleCycle N`: the braid `(c_N ⊗ c_N) * σ (N - 1)` on `N + N` strands, two cycle
  braids side by side joined by one crossing.

## Main results

* `Braid.cycleBraid_eq_torusBraid`, `Braid.toPerm_cycleBraid`: the cycle braid is the torus
  braid with one twist, and its permutation is the rotation.
* `Braid.isClosure_cycleBraid_unknot`: the closure of the cycle braid is the unknot.
* `Braid.exists_conj_eq_pure_mul`: the normal form `a * b * a⁻¹ = q * c` with `q` pure.
* `Braid.shiftHom_cycleBraid_mul_shiftHom_cycleBraid_mul_σNat`, `Braid.doubleCycle_eq_conj`:
  `(c_k ⊗ c_l) * σ (k - 1) = B * c_{k+l} * B⁻¹`, where `B` is the cycle braid on the last `l`
  strands.
-/

open scoped Manifold

namespace Braid

/-- The cycle braid `σ 0 * σ 1 * ⋯ * σ (N - 2)` on `N` strands. -/
def cycleBraid (N : ℕ) : BraidGroup N :=
  ((List.range (N - 1)).map (BraidGroup.σNat N)).prod

/-- The cycle braid is the ascending product of the Artin generators. -/
theorem cycleBraid_eq_ascProd (N : ℕ) :
    cycleBraid N = Garside.ascProd (BraidGroup.σNat N) (N - 1) :=
  (ascProd_eq_prod_map_range _ _).symm

/-- The cycle braid on `m + 1` strands is the coil with `m` crossings. -/
theorem cycleBraid_succ_eq_coil (m : ℕ) : cycleBraid (m + 1) = StrandChord.BraidRep.coil m := by
  rw [cycleBraid_eq_ascProd, StrandChord.BraidRep.coil_eq_ascProd]
  rfl

/-- The cycle braid on `m + 2` strands is the cycle braid on `m + 1` strands, read on one more
strand, followed by the last generator. -/
theorem cycleBraid_add_two (m : ℕ) :
    cycleBraid (m + 2) = BraidGroup.inclSucc (m + 1) (cycleBraid (m + 1)) *
      BraidGroup.σ (n := m + 2) (Fin.last m) := by
  rw [cycleBraid_succ_eq_coil, cycleBraid_succ_eq_coil, StrandChord.BraidRep.coil_succ]

/-! ### The permutation of the cycle braid -/

/-- The cycle braid is the torus braid with one twist. -/
theorem cycleBraid_eq_torusBraid (N : ℕ) : cycleBraid N = torusBraid N 1 := by
  rw [torusBraid_one_right, map_σ_finRange]
  rfl

/-- The permutation of the cycle braid is the rotation of the points: every point moves one
place up, and the last point to the first place. -/
theorem toPerm_cycleBraid (N : ℕ) : BraidGroup.toPerm N (cycleBraid N) = finRotate N := by
  rw [cycleBraid_eq_torusBraid, toPerm_torusBraid_one]

/-- The permutation of the cycle braid is one cycle. -/
theorem sameCycle_toPerm_cycleBraid (N : ℕ) (i j : Fin N) :
    (BraidGroup.toPerm N (cycleBraid N)).SameCycle i j := by
  rw [cycleBraid_eq_torusBraid, sameCycle_toPerm_torusBraid_iff, Int.gcd_one]
  exact Nat.modEq_one

/-! ### The closure of the cycle braid -/

/-- **The closure of the cycle braid is the unknot**: each of its crossings is a stabilisation
of the trivial braid on one strand. -/
theorem isClosure_cycleBraid_unknot (N : ℕ) (hN : 1 ≤ N) :
    IsClosure (cycleBraid N)
      (Knot.unknot : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  clear hN
  induction m with
  | zero => exact ClosedBraid.isClosure_one_unknot
  | succ m ih =>
    rw [cycleBraid_add_two]
    exact ih.stabilise (n := m + 1) (Fin.last m) rfl true

/-! ### The normal form -/

/-- Two permutations of a finite type that are each one cycle through all the points are
conjugate. -/
theorem _root_.Equiv.Perm.isConj_of_forall_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {f g : Equiv.Perm α} (hf : ∀ x y, f.SameCycle x y) (hg : ∀ x y, g.SameCycle x y) :
    IsConj f g := by
  rcases subsingleton_or_nontrivial α with hα | hα
  · rw [Subsingleton.elim f g]
  · have key : ∀ h : Equiv.Perm α, (∀ x y, h.SameCycle x y) →
        h.IsCycle ∧ h.support = Finset.univ := by
      intro h hh
      have hne : ∀ x, h x ≠ x := by
        intro x hx
        obtain ⟨y, hy⟩ := exists_ne x
        exact hy ((hh x y).eq_of_left hx).symm
      obtain ⟨x⟩ : Nonempty α := inferInstance
      exact ⟨⟨x, hne x, fun y _ => hh x y⟩,
        Finset.eq_univ_of_forall fun y => Equiv.Perm.mem_support.2 (hne y)⟩
    obtain ⟨hf1, hf2⟩ := key f hf
    obtain ⟨hg1, hg2⟩ := key g hg
    exact hf1.isConj hg1 (by rw [hf2, hg2])

/-- **Normal form.** A braid whose closure is a knot is conjugate to `q * c` with `q` pure, for
any braid `c` whose permutation is one cycle. -/
theorem exists_conj_eq_pure_mul {N : ℕ} {b c : BraidGroup N}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hb : IsClosure b K) (hc : ∀ i j : Fin N, (BraidGroup.toPerm N c).SameCycle i j) :
    ∃ a q : BraidGroup N, q ∈ PureBraidGroup N ∧ a * b * a⁻¹ = q * c := by
  obtain ⟨π, hπ⟩ := isConj_iff.1
    (Equiv.Perm.isConj_of_forall_sameCycle hb.sameCycle_toPerm hc)
  obtain ⟨a, rfl⟩ := BraidGroup.toPerm_surjective N π
  refine ⟨a, a * b * a⁻¹ * c⁻¹, ?_, by group⟩
  rw [PureBraidGroup.mem_iff, map_mul, map_mul, map_mul, map_inv, map_inv, hπ, mul_inv_cancel]

/-! ### Cycle braids on blocks of strands -/

/-- A block takes the `i`-th member of the family of generators indexed by natural numbers to
the member `s + i`. -/
theorem BraidGroup.shiftHom_σNat (s : ℕ) {n N : ℕ} (h : s + n ≤ N) {i : ℕ} (hi : i < n - 1) :
    BraidGroup.shiftHom s h (BraidGroup.σNat n i) = BraidGroup.σNat N (s + i) := by
  rw [BraidGroup.σNat_of_lt hi, BraidGroup.σNat_of_lt (show s + i < N - 1 by omega),
    BraidGroup.shiftHom_σ]

/-- A block of a cycle braid is the product `σ s * σ (s + 1) * ⋯ * σ (s + n - 2)` of consecutive
generators. -/
theorem shiftHom_cycleBraid (s : ℕ) {n N : ℕ} (h : s + n ≤ N) :
    BraidGroup.shiftHom s h (cycleBraid n) =
      ((List.range (n - 1)).map fun i => BraidGroup.σNat N (s + i)).prod := by
  rw [cycleBraid, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun i hi => BraidGroup.shiftHom_σNat s h (List.mem_range.1 hi)

/-- The cycle braid on `k + l` strands is the cycle braid on the first `k` strands, the crossing
of the strands `k - 1` and `k`, and the cycle braid on the last `l` strands. -/
theorem cycleBraid_add {k l : ℕ} (hk : 1 ≤ k) :
    cycleBraid (k + l) = BraidGroup.shiftHom 0 (by omega : 0 + k ≤ k + l) (cycleBraid k) *
      BraidGroup.σNat (k + l) (k - 1) * BraidGroup.shiftHom k le_rfl (cycleBraid l) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [shiftHom_cycleBraid, shiftHom_cycleBraid]
  rcases l with _ | l
  · simp [cycleBraid, BraidGroup.σNat_of_le]
  · have e : k + 1 + (l + 1) - 1 = k + 1 + l := by omega
    rw [cycleBraid, e, List.range_add, List.range_succ]
    simp [List.map_append, List.prod_append, Function.comp_def, mul_assoc]

/-- **Two cycle braids side by side, joined by one crossing, are conjugate to the cycle braid on
all the strands**: `(c_k ⊗ c_l) * σ (k - 1) = B * c_{k+l} * B⁻¹`, where `B` is the cycle braid
on the last `l` strands. -/
theorem shiftHom_cycleBraid_mul_shiftHom_cycleBraid_mul_σNat {k l : ℕ} (hk : 1 ≤ k) :
    BraidGroup.shiftHom 0 (by omega : 0 + k ≤ k + l) (cycleBraid k) *
        BraidGroup.shiftHom k le_rfl (cycleBraid l) * BraidGroup.σNat (k + l) (k - 1) =
      BraidGroup.shiftHom k le_rfl (cycleBraid l) * cycleBraid (k + l) *
        (BraidGroup.shiftHom k le_rfl (cycleBraid l))⁻¹ := by
  rw [cycleBraid_add hk, (commute_shiftHom (by omega : 0 + k ≤ k + l) le_rfl (by omega)
    (cycleBraid k) (cycleBraid l)).eq]
  group

/-- The braid `(c_N ⊗ c_N) * σ (N - 1)` on `N + N` strands: the cycle braids on the first `N`
and on the last `N` strands, followed by the crossing of the strands `N - 1` and `N`. -/
def doubleCycle (N : ℕ) : BraidGroup (N + N) :=
  BraidGroup.shiftHom 0 (n := N) (by omega) (cycleBraid N) *
    BraidGroup.shiftHom N (n := N) (by omega) (cycleBraid N) * BraidGroup.σNat (N + N) (N - 1)

/-- The braid `(c_N ⊗ c_N) * σ (N - 1)` is conjugate to the cycle braid on `N + N` strands, by
the cycle braid on the last `N` strands. -/
theorem doubleCycle_eq_conj (N : ℕ) (hN : 1 ≤ N) :
    doubleCycle N = BraidGroup.shiftHom N (n := N) (by omega) (cycleBraid N) *
      cycleBraid (N + N) * (BraidGroup.shiftHom N (n := N) (by omega) (cycleBraid N))⁻¹ :=
  shiftHom_cycleBraid_mul_shiftHom_cycleBraid_mul_σNat hN

end Braid
