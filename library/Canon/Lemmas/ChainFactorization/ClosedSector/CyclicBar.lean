/-
The cyclic bar differential of operations on blocks of cyclic words.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.Filtration
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat

/-!
# The cyclic bar differential

A datum of cyclic words over a module `M` consists of the part `V n` of words of length `n`, a
square-zero endomorphism `d`, the rotation `ρ` that moves the last letter to the front, and odd
operations `op i s` on the block of `s ≥ 2` letters that begins at position `i`.  Operations on
disjoint blocks anticommute and those on nested blocks cancel against `d`.  All signs are part of
the operations.  The cyclic bar differential sums `op i s` over all blocks of cyclically
consecutive letters, a block at the front being fed by the rotations.

The tensor words of an A∞ category are such a datum, and so are the values at cyclic words of a
module over discs, where no tensor products of single intervals are available.

* `ChainFactorization.CyclicBar.boundary`: the cyclic bar differential.
* `ChainFactorization.CyclicBar.boundary_boundary`: it squares to zero.
-/

universe w v

namespace ChainFactorization

/-- Operations on blocks of cyclic words, with all signs built in. -/
structure CyclicBar (K : Type w) [CommRing K] (M : Type v) [AddCommGroup M] [Module K M] where
  /-- The words of a given length. -/
  V : ℕ → Submodule K M
  isInternal : DirectSum.IsInternal V
  /-- The internal differential. -/
  d : Module.End K M
  /-- Moving the last letter to the front. -/
  rot : Module.End K M
  /-- The operation on the block of `s` letters from position `i`. -/
  op : ℕ → ℕ → Module.End K M
  d_mem : ∀ {n x}, x ∈ V n → d x ∈ V n
  rot_mem : ∀ {n x}, x ∈ V n → rot x ∈ V n
  op_mem : ∀ {i s n x}, 2 ≤ s → i + s ≤ n → x ∈ V n → op i s x ∈ V (n + 1 - s)
  d_d : ∀ x, d (d x) = 0
  d_rot : ∀ x, d (rot x) = rot (d x)
  rot_period : ∀ {n x}, x ∈ V n → (rot ^ n) x = x
  rot_op : ∀ {i s n x}, 2 ≤ s → i + s < n → x ∈ V n →
    rot (op i s x) = op (i + 1) s (rot x)
  rot_op_last : ∀ {i s n x}, 2 ≤ s → i + s = n → x ∈ V n →
    rot (op i s x) = op 0 s ((rot ^ s) x)
  op_op : ∀ {i s j t n x}, 2 ≤ s → 2 ≤ t → i + s ≤ j → j + t ≤ n → x ∈ V n →
    op i s (op j t x) + op (j + 1 - s) t (op i s x) = 0
  d_op : ∀ {i T n x}, 2 ≤ T → i + T ≤ n → x ∈ V n →
    d (op i T x) + op i T (d x) +
      ∑ p ∈ (Finset.range (T + 1) ×ˢ Finset.range T).filter
          (fun p => 2 ≤ p.2 ∧ p.1 + p.2 ≤ T),
        op i (T + 1 - p.2) (op (i + p.1) p.2 x) = 0

namespace CyclicBar

variable {K : Type w} [CommRing K] {M : Type v} [AddCommGroup M] [Module K M]

/-- The position of the letter `j` after the block of `s` letters from `i` has become one. -/
def collapse (i s j : ℕ) : ℕ := if j < i then j else if j < i + s then i else j + 1 - s

variable (B : CyclicBar K M)

/-- The sum over the blocks of `s` letters of a word of length `n`, all rotations being allowed,
for which the letter that was first lands in position `j'`. -/
def slotSum (n s j' : ℕ) : Module.End K M :=
  ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range n).filter
      (fun p => p.1 + s ≤ n ∧ collapse p.1 s p.2 = j'),
    B.op p.1 s * B.rot ^ p.2

/-- The cyclic bar differential on words of length `n`. -/
def boundaryTerm (n : ℕ) : Module.End K M :=
  B.d + ∑ s ∈ Finset.Icc 2 n, B.slotSum n s 0

/-- The cyclic bar differential. -/
noncomputable def boundary : Module.End K M :=
  DirectSum.toModule K ℕ M (fun n => (B.boundaryTerm n).comp (B.V n).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap B.V) B.isInternal).symm.toLinearMap

theorem boundary_apply {n : ℕ} {x : M} (hx : x ∈ B.V n) : B.boundary x = B.boundaryTerm n x := by
  classical
  have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap B.V) B.isInternal).symm x =
      DirectSum.lof K ℕ (fun n => B.V n) n ⟨x, hx⟩ := by
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    erw [LinearEquiv.ofBijective_apply, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  rw [boundary, LinearMap.comp_apply, LinearEquiv.coe_coe, h, DirectSum.toModule_lof]
  rfl

theorem rot_pow_mem {n : ℕ} {x : M} (hx : x ∈ B.V n) : ∀ j : ℕ, (B.rot ^ j) x ∈ B.V n
  | 0 => hx
  | j + 1 => by
    rw [pow_succ', Module.End.mul_apply]
    exact B.rot_mem (rot_pow_mem hx j)

theorem d_rot_pow (x : M) : ∀ j : ℕ, B.d ((B.rot ^ j) x) = (B.rot ^ j) (B.d x)
  | 0 => rfl
  | j + 1 => by
    simp only [pow_succ', Module.End.mul_apply, B.d_rot, d_rot_pow x j]

theorem slotSum_apply (n s j' : ℕ) (x : M) :
    B.slotSum n s j' x = ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range n).filter
      (fun p => p.1 + s ≤ n ∧ collapse p.1 s p.2 = j'), B.op p.1 s ((B.rot ^ p.2) x) := by
  simp only [slotSum, LinearMap.sum_apply, Module.End.mul_apply]

theorem slotSum_mem {n s j' : ℕ} {x : M} (hs : 2 ≤ s) (hx : x ∈ B.V n) :
    B.slotSum n s j' x ∈ B.V (n + 1 - s) := by
  rw [slotSum_apply]
  exact sum_mem fun p hp => B.op_mem hs (Finset.mem_filter.1 hp).2.1 (B.rot_pow_mem hx _)

/-- Rotating moves the first letter one place on. -/
theorem rot_slotSum {n s j' : ℕ} {x : M} (hs : 2 ≤ s) (hj : j' + 1 + s ≤ n) (hx : x ∈ B.V n) :
    B.rot (B.slotSum n s j' x) = B.slotSum n s (j' + 1) x := by
  simp only [slotSum_apply, map_sum]
  refine Finset.sum_nbij' (fun p => if p.1 + s < n then (p.1 + 1, p.2 + 1) else (0, p.2 + s))
    (fun q => if q.1 = 0 then (n - s, q.2 - s) else (q.1 - 1, q.2 - 1)) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    simp only [collapse] at hp ⊢
    obtain ⟨hb, hi, hc⟩ := hp
  iterate 4 (split_ifs at hc ⊢ <;>
    first | contradiction | omega | (simp only [Prod.mk.injEq] at *; omega))
  split_ifs with h
  · rw [B.rot_op hs h (B.rot_pow_mem hx j), pow_succ', Module.End.mul_apply]
  · rw [B.rot_op_last hs (by omega) (B.rot_pow_mem hx j)]
    show _ = B.op 0 s ((B.rot ^ (j + s)) x)
    rw [Nat.add_comm j s, pow_add, Module.End.mul_apply]

theorem rot_pow_slotSum {n s : ℕ} {x : M} (hs : 2 ≤ s) (hx : x ∈ B.V n) :
    ∀ {j' : ℕ}, j' + s ≤ n → (B.rot ^ j') (B.slotSum n s 0 x) = B.slotSum n s j' x
  | 0, _ => rfl
  | j' + 1, h => by
    rw [pow_succ', Module.End.mul_apply, rot_pow_slotSum hs hx (j' := j') (by omega),
      B.rot_slotSum hs h hx]

/-- Two blocks, the second taken in the word that is left by the first. -/
def blockPairs (n : ℕ) : Finset ((ℕ × ℕ) × ℕ × ℕ) :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1))).filter
    fun p => 2 ≤ p.1.2 ∧ p.1.1 + p.1.2 ≤ n ∧ 2 ≤ p.2.2 ∧ p.2.1 + p.2.2 + p.1.2 ≤ n + 1

/-- The composite of the operations on two blocks. -/
def pairTerm (p : (ℕ × ℕ) × ℕ × ℕ) (x : M) : M := B.op p.2.1 p.2.2 (B.op p.1.1 p.1.2 x)

/-- The letter `j` lands first. -/
def PairFirst (j : ℕ) (p : (ℕ × ℕ) × ℕ × ℕ) : Prop :=
  collapse p.2.1 p.2.2 (collapse p.1.1 p.1.2 j) = 0

instance (j : ℕ) : DecidablePred (PairFirst j) := fun _ => inferInstanceAs (Decidable (_ = 0))

/-- The operations on disjoint blocks cancel. -/
theorem disjoint_sum {n j : ℕ} {x : M} (hx : x ∈ B.V n) :
    ((∑ p ∈ (blockPairs n).filter (fun p => PairFirst j p ∧ p.2.1 + p.2.2 ≤ p.1.1),
        B.pairTerm p x) +
      ∑ p ∈ (blockPairs n).filter (fun p => PairFirst j p ∧ p.1.1 < p.2.1), B.pairTerm p x) =
      0 := by
  rw [← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' (fun p => (p.2, (p.1.1 + 1 - p.2.2, p.1.2)))
    (fun q => ((q.2.1 + q.1.2 - 1, q.2.2), q.1)) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨⟨i, s⟩, a, S⟩ hp
    simp only [blockPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    simp only [PairFirst] at hp ⊢
    obtain ⟨⟨hb, h₁, h₂, h₃, h₄⟩, hc, h₅⟩ := hp
  iterate 2
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      first | omega | (simp only [collapse] at hc ⊢; split_ifs at hc ⊢ <;> omega)
  iterate 2 (simp only [Prod.mk.injEq, and_true, true_and]; omega)
  exact eq_neg_of_add_eq_zero_left (B.op_op h₃ h₁ h₅ h₂ hx)

/-- The operations on nested blocks cancel against the internal differential. -/
theorem nested_sum {n j : ℕ} {x : M} (hx : x ∈ B.V n) :
    ((∑ b ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        (fun b => 2 ≤ b.2 ∧ b.1 + b.2 ≤ n ∧ collapse b.1 b.2 j = 0),
        (B.d (B.op b.1 b.2 x) + B.op b.1 b.2 (B.d x))) +
      ∑ p ∈ (blockPairs n).filter
        (fun p => PairFirst j p ∧ p.2.1 ≤ p.1.1 ∧ p.1.1 < p.2.1 + p.2.2), B.pairTerm p x) = 0 := by
  have key : (∑ p ∈ (blockPairs n).filter
      (fun p => PairFirst j p ∧ p.2.1 ≤ p.1.1 ∧ p.1.1 < p.2.1 + p.2.2), B.pairTerm p x) =
      ∑ c ∈ ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun b => 2 ≤ b.2 ∧ b.1 + b.2 ≤ n ∧ collapse b.1 b.2 j = 0)).sigma
          (fun b => (Finset.range (b.2 + 1) ×ˢ Finset.range b.2).filter
            (fun p => 2 ≤ p.2 ∧ p.1 + p.2 ≤ b.2)),
        B.op c.1.1 (c.1.2 + 1 - c.2.2) (B.op (c.1.1 + c.2.1) c.2.2 x) := by
    refine Finset.sum_nbij'
      (fun p => ⟨(p.2.1, p.2.2 + p.1.2 - 1), (p.1.1 - p.2.1, p.1.2)⟩)
      (fun c => ((c.1.1 + c.2.1, c.2.2), (c.1.1, c.1.2 + 1 - c.2.2))) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨i, s⟩, a, S⟩ hp
      simp only [blockPairs, Finset.mem_filter, Finset.mem_sigma, Finset.mem_product,
        Finset.mem_range] at hp ⊢
      simp only [PairFirst] at hp ⊢
      obtain ⟨⟨hb, h₁, h₂, h₃, h₄⟩, hc, h₅, h₆⟩ := hp
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
        first | omega | (simp only [collapse] at hc ⊢; split_ifs at hc ⊢ <;> omega)
    · rintro ⟨⟨a, T⟩, r, t⟩ hp
      simp only [blockPairs, Finset.mem_filter, Finset.mem_sigma, Finset.mem_product,
        Finset.mem_range] at hp ⊢
      simp only [PairFirst] at hp ⊢
      obtain ⟨⟨hb, h₁, h₂, hc⟩, hb', h₃, h₄⟩ := hp
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
        first | omega | (simp only [collapse] at hc ⊢; split_ifs at hc ⊢ <;> omega)
    · rintro ⟨⟨i, s⟩, a, S⟩ hp
      simp only [blockPairs, Finset.mem_filter] at hp
      dsimp only
      simp only [Prod.mk.injEq, and_true, true_and]
      omega
    · rintro ⟨⟨a, T⟩, r, t⟩ hp
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hp
      have h₁ : a + r - a = r := by omega
      have h₂ : T + 1 - t + t - 1 = T := by omega
      simp only [h₁, h₂]
    · rintro ⟨⟨i, s⟩, a, S⟩ hp
      simp only [blockPairs, Finset.mem_filter] at hp
      show B.op a S (B.op i s x) = _
      rw [show S + s - 1 + 1 - s = S by omega, show a + (i - a) = i by omega]
  rw [key, Finset.sum_sigma, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b hb => ?_
  obtain ⟨-, h₁, h₂, -⟩ := Finset.mem_filter.1 hb
  exact B.d_op h₁ h₂ hx

/-- Every pair of blocks is disjoint or nested. -/
theorem pairSum_split {n j : ℕ} (x : M) :
    (∑ p ∈ (blockPairs n).filter (PairFirst j), B.pairTerm p x) =
      ((∑ p ∈ (blockPairs n).filter (fun p => PairFirst j p ∧ p.2.1 + p.2.2 ≤ p.1.1),
          B.pairTerm p x) +
        ∑ p ∈ (blockPairs n).filter (fun p => PairFirst j p ∧ p.1.1 < p.2.1), B.pairTerm p x) +
      ∑ p ∈ (blockPairs n).filter
        (fun p => PairFirst j p ∧ p.2.1 ≤ p.1.1 ∧ p.1.1 < p.2.1 + p.2.2), B.pairTerm p x := by
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [blockPairs, Finset.mem_filter] at hp
  by_cases hc : PairFirst j p
  · by_cases h₁ : p.2.1 + p.2.2 ≤ p.1.1
    · rw [if_pos hc, if_pos ⟨hc, h₁⟩, if_neg (by omega), if_neg (by omega), add_zero, add_zero]
    · by_cases h₂ : p.1.1 < p.2.1
      · rw [if_pos hc, if_neg (by omega), if_pos ⟨hc, h₂⟩, if_neg (by omega), zero_add, add_zero]
      · rw [if_pos hc, if_neg (by omega), if_neg (by omega),
          if_pos ⟨hc, by omega, by omega⟩, zero_add, zero_add]
  · simp only [hc, false_and, if_false, add_zero]

/-- The second differential, on one of the terms of the first. -/
theorem boundary_slotSum {n s : ℕ} {x : M} (hs : 2 ≤ s) (hx : x ∈ B.V n) :
    B.boundary (B.slotSum n s 0 x) = B.d (B.slotSum n s 0 x) +
      ∑ S ∈ Finset.Icc 2 (n + 1 - s),
        ∑ q ∈ (Finset.range (n + 1 - s + 1) ×ˢ Finset.range (n + 1 - s)).filter
          (fun q => q.1 + S ≤ n + 1 - s ∧ collapse q.1 S q.2 = 0),
          B.op q.1 S (B.slotSum n s q.2 x) := by
  rw [B.boundary_apply (B.slotSum_mem hs hx), boundaryTerm, LinearMap.add_apply,
    LinearMap.sum_apply]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun S _ => ?_)
  rw [slotSum_apply (B := B) (n := n + 1 - s)]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
  rw [B.rot_pow_slotSum hs hx (by omega)]

/-- **The cyclic bar differential squares to zero.** -/
theorem boundary_boundary_apply {n : ℕ} {x : M} (hx : x ∈ B.V n) :
    B.boundary (B.boundary x) = 0 := by
  have hd : B.boundary (B.d x) = ∑ s ∈ Finset.Icc 2 n, B.slotSum n s 0 (B.d x) := by
    rw [B.boundary_apply (B.d_mem hx), boundaryTerm, LinearMap.add_apply, LinearMap.sum_apply,
      B.d_d, zero_add]
  have hone : (∑ s ∈ Finset.Icc 2 n, B.slotSum n s 0 (B.d x)) +
      (∑ s ∈ Finset.Icc 2 n, B.d (B.slotSum n s 0 x)) =
      ∑ j ∈ Finset.range n, ∑ b ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        (fun b => 2 ≤ b.2 ∧ b.1 + b.2 ≤ n ∧ collapse b.1 b.2 j = 0),
        (B.d (B.op b.1 b.2 ((B.rot ^ j) x)) + B.op b.1 b.2 (B.d ((B.rot ^ j) x))) := by
    simp only [slotSum_apply, map_sum, B.d_rot_pow, ← Finset.sum_add_distrib]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun c => ⟨c.2.2, (c.2.1, c.1)⟩) (fun c => ⟨c.2.2, (c.2.1, c.1)⟩)
      ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => add_comm _ _)
    all_goals
      rintro ⟨a, b, c⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product,
        Finset.mem_range, and_assoc] at hp ⊢
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hp
      exact ⟨by omega, by omega, by omega, by omega, by omega, h₆⟩
  have htwo : (∑ s ∈ Finset.Icc 2 n, ∑ S ∈ Finset.Icc 2 (n + 1 - s),
      ∑ q ∈ (Finset.range (n + 1 - s + 1) ×ˢ Finset.range (n + 1 - s)).filter
          (fun q => q.1 + S ≤ n + 1 - s ∧ collapse q.1 S q.2 = 0),
        B.op q.1 S (B.slotSum n s q.2 x)) =
      ∑ j ∈ Finset.range n, ∑ p ∈ (blockPairs n).filter (PairFirst j),
        B.pairTerm p ((B.rot ^ j) x) := by
    simp only [slotSum_apply, map_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun c => ⟨c.2.2, ((c.2.1, c.1.1.1), (c.1.2.1, c.1.1.2))⟩)
      (fun c => ⟨⟨⟨c.2.1.2, c.2.2.2⟩, (c.2.2.1, collapse c.2.1.1 c.2.1.2 c.1)⟩, (c.2.1.1, c.1)⟩)
      ?_ ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · rintro ⟨⟨⟨s, S⟩, a, j'⟩, i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product,
        Finset.mem_range, blockPairs] at hp ⊢
      simp only [PairFirst] at hp ⊢
      obtain ⟨⟨⟨h₁, h₂⟩, -, h₃, h₄⟩, ⟨-, h₅⟩, h₆, h₇⟩ := hp
      rw [h₇]
      exact ⟨h₅, ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, h₆, by omega, by omega⟩,
        h₄⟩
    · rintro ⟨j, ⟨i, s⟩, a, S⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product,
        Finset.mem_range, blockPairs] at hp ⊢
      simp only [PairFirst] at hp ⊢
      obtain ⟨hj, ⟨hb, h₁, h₂, h₃, h₄⟩, hc⟩ := hp
      have hlt : collapse i s j < n + 1 - s := by
        simp only [collapse]; split_ifs <;> omega
      exact ⟨⟨⟨⟨h₁, by omega⟩, h₃, by omega⟩, ⟨by omega, hlt⟩, by omega, hc⟩, ⟨by omega, hj⟩,
        h₂, trivial⟩
    · rintro ⟨⟨⟨s, S⟩, a, j'⟩, i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter] at hp
      simp only [hp.2.2.2]
  have hsplit : B.boundary (B.boundary x) = B.boundary (B.d x) +
      ∑ s ∈ Finset.Icc 2 n, B.boundary (B.slotSum n s 0 x) := by
    rw [B.boundary_apply hx, boundaryTerm, LinearMap.add_apply, LinearMap.sum_apply, map_add,
      map_sum]
  rw [hsplit, hd, Finset.sum_congr rfl fun s hs => B.boundary_slotSum (Finset.mem_Icc.1 hs).1 hx,
    Finset.sum_add_distrib, ← add_assoc, hone, htwo, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [pairSum_split, B.disjoint_sum (B.rot_pow_mem hx j), zero_add]
  exact B.nested_sum (B.rot_pow_mem hx j)

theorem boundary_boundary : B.boundary ∘ₗ B.boundary = 0 := by
  refine LinearMap.ext fun x => ?_
  have h : x ∈ ⨆ n, B.V n := B.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
  refine Submodule.iSup_induction B.V (motive := fun y => (B.boundary ∘ₗ B.boundary) y = 0) h
    (fun n y hy => B.boundary_boundary_apply hy) (map_zero _) fun y z hy hz => ?_
  simp only [map_add, hy, hz, add_zero]

end CyclicBar

end ChainFactorization
