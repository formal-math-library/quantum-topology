/-
The squares along a boundary line as one strip.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Band.Square
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.LocallyFinite

/-!
# The strip along a boundary line

The squares over the edges of one boundary line follow each other along common sides, so read
along the line they are one map of the strip.  It is continuous, and two of its values are equal
only for points that differ by a period of the line.

## Main definitions and results

* `FinePattern.Collar.strip`: the strip from a position.
* `FinePattern.Collar.strip_shift`: the strip from a later position.
* `FinePattern.Collar.strip_of_mem`: over one step it is the square.
* `FinePattern.Collar.continuousOn_strip`, `FinePattern.Collar.strip_eq_iff`.
* `FinePattern.Collar.injOn_strip`: it is one to one on what is shorter than every period.
-/

universe u w

noncomputable section

open Set

namespace FinePattern.Collar

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {X : Type w} {b : X → V}
  {σ : Equiv.Perm X} (B : Collar G b σ) (x : X)

/-- The squares along the line of a position, as a map of the strip. -/
def strip (z : ℝ × ℝ) : V → ℝ := B.square ((σ ^ ⌊z.1⌋) x) (Int.fract z.1, z.2)

/-- The strip from a later position is the same strip moved. -/
theorem strip_shift (n : ℤ) (r s : ℝ) :
    B.strip ((σ ^ n) x) (r, s) = B.strip x (r + n, s) := by
  simp only [strip, Int.floor_add_intCast, Int.fract_add_intCast, zpow_add, Equiv.Perm.mul_apply]

/-- Over one step it is the square of that step. -/
theorem strip_of_mem {n : ℤ} {z : ℝ × ℝ} (h : z.1 ∈ Icc (n : ℝ) (n + 1))
    (hs : z.2 ∈ Icc (0 : ℝ) 1) : B.strip x z = B.square ((σ ^ n) x) (z.1 - n, z.2) := by
  rcases h.2.eq_or_lt with e | e
  · have e' : z.1 - n = 1 := by linarith
    have hf : ⌊z.1⌋ = n + 1 := by rw [e]; simp
    rw [strip, hf, Int.fract, hf, show z.1 - ((n + 1 : ℤ) : ℝ) = 0 by push_cast; linarith,
      e', B.square_right _ hs, ← Equiv.Perm.mul_apply, ← mul_self_zpow]
  · have hf : ⌊z.1⌋ = n := Int.floor_eq_iff.2 ⟨h.1, e⟩
    rw [strip, hf, Int.fract, hf]

/-- A square is a step of the strip of its position. -/
theorem square_eq_strip {z : ℝ × ℝ} (hz : z ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1) :
    B.square x z = B.strip x z := by
  rw [B.strip_of_mem x (n := 0) (by simpa using hz.1) hz.2]
  simp

/-- **The strip is continuous.** -/
theorem continuousOn_strip : ContinuousOn (B.strip x) (univ ×ˢ Icc (0 : ℝ) 1) := by
  have hfin : LocallyFinite fun n : ℤ => Icc (n : ℝ) (n + 1) ×ˢ Icc (0 : ℝ) 1 := fun z => by
    refine ⟨Ioo (z.1 - 1) (z.1 + 1) ×ˢ univ,
      prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) Filter.univ_mem,
      (finite_Icc (⌊z.1⌋ - 2) (⌊z.1⌋ + 2)).subset ?_⟩
    rintro n ⟨⟨r, s⟩, ⟨⟨h₁, h₂⟩, -⟩, ⟨h₃, h₄⟩, -⟩
    have h₅ := Int.floor_le z.1
    have h₆ := Int.lt_floor_add_one z.1
    constructor
    · have : ((⌊z.1⌋ - 2 : ℤ) : ℝ) < n := by push_cast; linarith
      exact (Int.cast_lt.1 this).le
    · have : ((n : ℤ) : ℝ) < ((⌊z.1⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
      exact (Int.cast_lt.1 this).le
  refine (hfin.continuousOn_iUnion (fun n => isClosed_Icc.prod isClosed_Icc) fun n => ?_).mono
    fun z hz => mem_iUnion.2 ⟨⌊z.1⌋, ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩, hz.2⟩
  refine ((B.continuousOn_square ((σ ^ n) x)).comp
    (Continuous.continuousOn (f := fun z : ℝ × ℝ => (z.1 - n, z.2)) (by fun_prop)) ?_).congr
      fun z hz => B.strip_of_mem x hz.1 hz.2
  exact fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩

/-- **Two values are equal only at corresponding points.** -/
theorem strip_eq_iff {x' : X} {z z' : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1)
    (hz' : z'.2 ∈ Icc (0 : ℝ) 1) : B.strip x z = B.strip x' z' ↔
      (σ ^ ⌊z.1⌋) x = (σ ^ ⌊z'.1⌋) x' ∧ Int.fract z.1 = Int.fract z'.1 ∧ z.2 = z'.2 := by
  have hf : ∀ r : ℝ, Int.fract r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩
  rw [strip, strip, B.square_eq_iff _ (z := (Int.fract z.1, z.2)) (z' := (Int.fract z'.1, z'.2))
    ⟨hf _, hz⟩ ⟨hf _, hz'⟩]
  refine ⟨?_, fun h => .inl ⟨h.1, Prod.ext h.2.1 h.2.2⟩⟩
  rintro (⟨h, e⟩ | ⟨-, h, -⟩ | ⟨-, -, h, -⟩)
  · exact ⟨h, Prod.mk.inj e⟩
  · exact absurd h (Int.fract_lt_one _).ne
  · exact absurd h (Int.fract_lt_one _).ne

/-- **On a set shorter than every period the strip is one to one.** -/
theorem injOn_strip {S : Set (ℝ × ℝ)} (hS : S ⊆ univ ×ˢ Icc (0 : ℝ) 1)
    (hper : ∀ z ∈ S, ∀ z' ∈ S, ∀ n : ℤ, (σ ^ n) x = x → z.1 = z'.1 + n → n = 0) :
    InjOn (B.strip x) S := by
  intro z hz z' hz' h
  obtain ⟨h₁, h₂, h₃⟩ := (B.strip_eq_iff x (hS hz).2 (hS hz').2).1 h
  refine Prod.ext ?_ h₃
  have hn : (σ ^ (⌊z.1⌋ - ⌊z'.1⌋)) x = x := by
    rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, h₁, ← Equiv.Perm.mul_apply, ← zpow_add,
      neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  have e : z.1 = z'.1 + (⌊z.1⌋ - ⌊z'.1⌋ : ℤ) := by
    push_cast
    linarith [Int.floor_add_fract z.1, Int.floor_add_fract z'.1]
  rw [e, hper z hz z' hz' _ hn e, Int.cast_zero, add_zero]

end FinePattern.Collar

end
