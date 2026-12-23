/-
Rows of tangles, one on each petal.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LegForks
import Canon.Bridge.Proofs.GilmerMasbaum.PetalSums

/-!
# Rows of tangles, one on each petal

Stable tangles side by side form a row; rows are stacked block by block.  The band of a row of
petals is such a row, with one block on the two bundles of each petal.

## Main definitions

* `Canon.StrandShift.blockRow`: the row;
* `Canon.TL.petalBlock`: the block of the band at one petal.

## Main results

* `Canon.StrandShift.blockRow_single`: a row with one block;
* `Canon.TL.blockRow_mul`: a row stacked on a row;
* `Canon.TL.stableOf_petalBand`: the band as a row.
-/

noncomputable section

open CategoryTheory Finset
open Canon.PlanarMatching (petalSize petalMatching rightBend leftBend)

namespace Canon

namespace StrandShift

variable {K : Type*} [CommRing K] {δ : K} {R : Type*} [Ring R] [Algebra K R] (S : StrandShift δ R)

/-- The elements `L` side by side, the `t`-th with `w t` points above. -/
def blockRow (w : ℕ → ℕ) (L : ℕ → R) : ℕ → R
  | 0 => 1
  | t + 1 => S.sh (∑ i ∈ range t, w i) (L t) * blockRow w L t

/-- A row only sees its blocks. -/
theorem blockRow_congr {w w' : ℕ → ℕ} {L L' : ℕ → R} : ∀ {N : ℕ}, (∀ t < N, w t = w' t) →
    (∀ t < N, L t = L' t) → S.blockRow w L N = S.blockRow w' L' N
  | 0, _, _ => rfl
  | N + 1, hw, hL => by
    rw [blockRow, blockRow, blockRow_congr (N := N) (fun t ht => hw t (by omega))
      fun t ht => hL t (by omega), hL N (by omega),
      sum_congr rfl fun t ht => hw t (by have := mem_range.1 ht; omega)]

/-- A row with a block zero is zero. -/
theorem blockRow_eq_zero {w : ℕ → ℕ} {L : ℕ → R} : ∀ {N t : ℕ}, t < N → L t = 0 →
    S.blockRow w L N = 0
  | N + 1, t, ht, h => by
    rw [blockRow]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
    · rw [blockRow_eq_zero ht h, mul_zero]
    · rw [h, map_zero, zero_mul]

/-- Multiples of the blocks give a multiple of the row. -/
theorem blockRow_smul {w : ℕ → ℕ} {L : ℕ → R} (c : ℕ → K) : ∀ {N : ℕ},
    S.blockRow w (fun t => c t • L t) N = (∏ t ∈ range N, c t) • S.blockRow w L N
  | 0 => by simp [blockRow]
  | N + 1 => by
    rw [blockRow, blockRow, blockRow_smul c, map_smul, smul_mul_smul_comm, prod_range_succ,
      mul_comm (c N)]

/-- A row with one block. -/
theorem blockRow_single {w : ℕ → ℕ} {L : ℕ → R} {j : ℕ} : ∀ {N : ℕ},
    (∀ t < N, t ≠ j → L t = 1) →
    S.blockRow w L N = if j < N then S.sh (∑ t ∈ range j, w t) (L j) else 1
  | 0, _ => by simp [blockRow]
  | N + 1, h => by
    rw [blockRow, blockRow_single (N := N) fun t ht => h t (by omega)]
    rcases eq_or_ne j N with rfl | hj
    · rw [if_neg (by omega), if_pos (by omega), mul_one]
    · rw [h N (by omega) hj.symm, map_one, one_mul]
      exact if_congr (by omega) rfl rfl

end StrandShift

namespace TL

variable {K : Type*} [Field K] {δ : K}

/-- A row of blocks is a morphism between the sums of their points. -/
theorem blockRow_mem_stableHoms {v w : ℕ → ℕ} {L : ℕ → StableTangle δ} : ∀ {N : ℕ},
    (∀ t < N, L t ∈ stableHoms δ (v t) (w t)) →
    (stableStrands δ).blockRow w L N ∈ stableHoms δ (∑ t ∈ range N, v t) (∑ t ∈ range N, w t)
  | 0, _ => ⟨𝟙 _, stableOf_id _⟩
  | N + 1, h => by
    rw [StrandShift.blockRow]
    exact mul_mem_stableHoms
      (pad_mem_stableHoms (k := 0) (add_zero _) (by rw [sum_range_succ]; rfl)
        (sh_mem_stableHoms _ (h N (by omega))))
      (pad_mem_stableHoms (k := v N) (sum_range_succ v N).symm rfl
        (blockRow_mem_stableHoms fun t ht => h t (by omega)))

/-- A row stacked on a row is the row of the products. -/
theorem blockRow_mul {v u w : ℕ → ℕ} {L L' : ℕ → StableTangle δ} : ∀ {N : ℕ},
    (∀ t < N, L t ∈ stableHoms δ (u t) (w t)) → (∀ t < N, L' t ∈ stableHoms δ (v t) (u t)) →
    (stableStrands δ).blockRow w L N * (stableStrands δ).blockRow u L' N =
      (stableStrands δ).blockRow w (fun t => L t * L' t) N
  | 0, _, _ => one_mul _
  | N + 1, hL, hL' => by
    obtain ⟨f, hf⟩ := hL' N (by omega)
    simp only [StrandShift.blockRow]
    rw [← blockRow_mul (N := N) (fun t ht => hL t (by omega)) fun t ht => hL' t (by omega),
      map_mul, mul_assoc, ← mul_assoc ((stableStrands δ).blockRow w L N), ← hf,
      ← sh_mul_of_mem_stableHoms (blockRow_mem_stableHoms fun t ht => hL t (by omega))]
    simp only [mul_assoc]

/-! ### The band as a row -/

variable (δ) in
/-- The block of the band at a petal with `n` strands below and `m` above. -/
def petalBlock (n m : ℕ) : StableTangle δ :=
  ∑ P : PlanarMatching n m × PlanarMatching n m,
    (gramMatrix δ (n + m))⁻¹ (rightBend P.2) (leftBend P.1) •
      stableOf (diagram δ (P.1.tensor P.2))

theorem petalBlock_mem_stableHoms (n m : ℕ) : petalBlock δ n m ∈ stableHoms δ (n + n) (m + m) :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (stableOf_mem _)

/-- The band is the row of its blocks. -/
theorem stableOf_petalBand : ∀ {g : ℕ} (a b : Fin g → ℕ) {a' b' : ℕ → ℕ},
    (∀ j : Fin g, a' j = a j) → (∀ j : Fin g, b' j = b j) →
    stableOf (petalBand δ a b) = (stableStrands δ).blockRow (fun t => b' t + b' t)
      (fun t => petalBlock δ (a' t) (b' t)) g
  | 0, a, b, a', b', _, _ => by
    rw [petalBand, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    exact (congrArg stableOf (diagram_id δ 0)).trans (stableOf_id 0)
  | g + 1, a, b, a', b', ha, hb => by
    have ih := stableOf_petalBand (fun j => a j.castSucc) (fun j => b j.castSucc) (a' := a')
      (b' := b') (fun j => ha j.castSucc) fun j => hb j.castSucc
    have hsum : ∑ t ∈ range g, (b' t + b' t) = petalSize fun j => b j.castSucc :=
      sum_range_add_self_eq_petalSize _ fun j => hb j.castSucc
    have hla : a' g = a (Fin.last g) := ha (Fin.last g)
    have hlb : b' g = b (Fin.last g) := hb (Fin.last g)
    rw [StrandShift.blockRow, ← ih, hsum, hla, hlb]
    simp only [petalBlock, petalBand, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm]
    rw [← (Fin.snocEquiv fun j : Fin (g + 1) =>
      PlanarMatching (a j) (b j) × PlanarMatching (a j) (b j)).sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last]
    refine congrArg _ ?_
    show stableOf (diagram δ (((petalMatching fun j => Fin.snoc
      (α := fun j => PlanarMatching (a j) (b j) × PlanarMatching (a j) (b j)) P Y j.castSucc).tensor
        (Fin.snoc (α := fun j => PlanarMatching (a j) (b j) × PlanarMatching (a j) (b j))
          P Y (Fin.last g)).1).tensor (Fin.snoc
        (α := fun j => PlanarMatching (a j) (b j) × PlanarMatching (a j) (b j))
          P Y (Fin.last g)).2)) = _
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [← tensorHom_diagram, ← tensorHom_diagram, ← tensorHom_diagram, stableOf_tensorHom,
      stableOf_tensorHom, stableOf_tensorHom, map_mul, ← mul_assoc, (stableStrands δ).sh_sh rfl]

end TL

end Canon

end
