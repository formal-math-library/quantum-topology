import Canon.Cluster.Feed
import Canon.Cluster.RationalFeed
import Canon.Cluster.Seed
import Canon.Skein.Cluster.Ensemble.Duality
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for feeds with rational multipliers and the Langlands dual

The feed of type `B₂`, with exchange matrix `(0 2; -1 0)` and multipliers `(1, 2)`, and its
Langlands dual, of type `C₂`, with exchange matrix `(0 1; -2 0)` and multipliers `(1, 1/2)`;
matrices that are the exchange matrix of no feed; first properties of feeds; the duality is an
involution, fixes the feeds with all multipliers `1`, and multiplies the skew-symmetric matrix
`ε i j / d j` by `d i * d j`; feeds are the seeds of `Cluster.Seed` without the subset `J`; the
feeds of Fock and Goncharov, `Cluster.Feed`, are the feeds with integer multipliers, and the
dual of the feed of type `B₂` is none of them; the feeds of `ClusterAlgebra.Feed`, with integer
multipliers, are feeds, and their dual there is the Langlands dual here with the multipliers
multiplied by the least common multiple of the `d i`.
-/

namespace Cluster.RationalFeed

variable {I : Type*} [Finite I]

/-! ### Examples and non-examples of feeds -/

/-- Example: the feed of type `B₂`, with exchange matrix `(0 2; -1 0)` and multipliers
`(1, 2)`. -/
theorem exists_b2 : ∃ f : RationalFeed (Fin 2), f.ε = !![0, 2; -1, 0] ∧ f.d = ![1, 2] :=
  ⟨⟨!![0, 2; -1, 0], ![1, 2], fun i => by fin_cases i <;> norm_num,
    fun i j => by fin_cases i <;> fin_cases j <;> norm_num⟩, rfl, rfl⟩

/-- Example: every skew-symmetric integer matrix is the exchange matrix of a feed with all
multipliers `1`. -/
theorem exists_of_skew (ε : Matrix I I ℤ) (h : ∀ i j, ε i j = -ε j i) :
    ∃ f : RationalFeed I, f.ε = ε ∧ ∀ i, f.d i = 1 :=
  ⟨⟨ε, fun _ => 1, fun _ => one_pos, fun i j => by rw [h i j]; push_cast; ring⟩, rfl,
    fun _ => rfl⟩

/-- Property: the exchange matrix of a feed vanishes on the diagonal. -/
theorem ε_self (f : RationalFeed I) (i : I) : f.ε i i = 0 := by
  have h := f.skew i i
  have hd := (f.d_pos i).ne'
  have h2 : (f.ε i i : ℚ) / f.d i = 0 := by linarith
  exact_mod_cast (div_eq_zero_iff.1 h2).resolve_right hd

/-- Property: with the denominators cleared, `d i * ε i j = -(d j * ε j i)`. -/
theorem d_mul_ε (f : RationalFeed I) (i j : I) :
    f.d i * (f.ε i j : ℚ) = -(f.d j * (f.ε j i : ℚ)) := by
  have hi := (f.d_pos i).ne'
  have hj := (f.d_pos j).ne'
  have h := f.skew i j
  field_simp at h
  linear_combination h

/-- Property: the exchange matrix is sign-skew-symmetric, `ε i j > 0` exactly when
`ε j i < 0`. -/
theorem ε_pos_iff (f : RationalFeed I) (i j : I) : 0 < f.ε i j ↔ f.ε j i < 0 := by
  have h := f.d_mul_ε i j
  have hi := f.d_pos i
  have hj := f.d_pos j
  constructor
  · intro hp
    have hp' : (0 : ℚ) < f.ε i j := by exact_mod_cast hp
    have : (f.ε j i : ℚ) < 0 := by nlinarith
    exact_mod_cast this
  · intro hn
    have hn' : (f.ε j i : ℚ) < 0 := by exact_mod_cast hn
    have : (0 : ℚ) < f.ε i j := by nlinarith
    exact_mod_cast this

/-- Non-example: the symmetric matrix `(0 1; 1 0)` is the exchange matrix of no feed. -/
theorem not_exists_symmetric : ¬ ∃ f : RationalFeed (Fin 2), f.ε = !![0, 1; 1, 0] := by
  rintro ⟨f, hf⟩
  have h := (f.ε_pos_iff 0 1).1 (by rw [hf]; decide)
  rw [hf] at h
  exact absurd h (by decide)

/-- Non-example: the `1 × 1` matrix `(1)` is the exchange matrix of no feed. -/
theorem not_exists_one : ¬ ∃ f : RationalFeed (Fin 1), f.ε = !![1] := by
  rintro ⟨f, hf⟩
  have h := f.ε_self 0
  rw [hf] at h
  exact absurd h (by decide)

/-- Non-example: the exchange matrix `(0 2; -1 0)` of type `B₂` does not admit the multipliers
`(2, 1)`, those of type `C₂`. -/
theorem not_exists_b2_swapped :
    ¬ ∃ f : RationalFeed (Fin 2), f.ε = !![0, 2; -1, 0] ∧ f.d = ![2, 1] := by
  rintro ⟨f, hε, hd⟩
  have h := f.skew 0 1
  rw [hε, hd] at h
  norm_num at h

/-- Property: a feed with equal multipliers has a skew-symmetric exchange matrix. -/
theorem ε_skew_of_d_eq (f : RationalFeed I) (h : ∀ i j, f.d i = f.d j) (i j : I) :
    f.ε i j = -f.ε j i := by
  have h1 := f.d_mul_ε i j
  rw [h i j, ← mul_neg] at h1
  exact_mod_cast mul_left_cancel₀ (f.d_pos j).ne' h1

/-- Property: the multipliers of a feed may be rescaled by any positive rational number. -/
theorem exists_smul_d (f : RationalFeed I) {c : ℚ} (hc : 0 < c) :
    ∃ g : RationalFeed I, g.ε = f.ε ∧ ∀ i, g.d i = c * f.d i :=
  ⟨⟨f.ε, fun i => c * f.d i, fun i => mul_pos hc (f.d_pos i), fun i j => by
    have hi := (f.d_pos i).ne'
    have hj := (f.d_pos j).ne'
    have h := f.d_mul_ε i j
    field_simp
    linear_combination h⟩, rfl, fun _ => rfl⟩

/-! ### The Langlands dual -/

/-- Value: the entries of the exchange matrix of the dual feed are `-ε j i`. -/
theorem langlandsDual_ε_apply (f : RationalFeed I) (i j : I) :
    f.langlandsDual.ε i j = -f.ε j i :=
  rfl

/-- Value: the multipliers of the dual feed are the reciprocals `1 / d i`. -/
theorem langlandsDual_d_apply (f : RationalFeed I) (i : I) : f.langlandsDual.d i = 1 / f.d i :=
  (one_div _).symm

/-- Value: the Langlands dual of the feed of type `B₂`, with exchange matrix `(0 2; -1 0)` and
multipliers `(1, 2)`, is the feed of type `C₂`, with exchange matrix `(0 1; -2 0)` and
multipliers `(1, 1/2)`. -/
theorem langlandsDual_b2 (f : RationalFeed (Fin 2)) (hε : f.ε = !![0, 2; -1, 0])
    (hd : f.d = ![1, 2]) :
    f.langlandsDual.ε = !![0, 1; -2, 0] ∧ f.langlandsDual.d = ![1, 1 / 2] := by
  constructor
  · ext i j
    rw [langlandsDual_ε_apply, hε]
    fin_cases i <;> fin_cases j <;> rfl
  · funext i
    rw [langlandsDual_d_apply, hd]
    fin_cases i <;> norm_num

/-- Property: the product of a multiplier and the dual multiplier is `1`. -/
theorem d_mul_langlandsDual_d (f : RationalFeed I) (i : I) : f.d i * f.langlandsDual.d i = 1 :=
  mul_inv_cancel₀ (f.d_pos i).ne'

/-- Property: Langlands duality is an involution. -/
theorem langlandsDual_langlandsDual (f : RationalFeed I) : f.langlandsDual.langlandsDual = f := by
  ext i j
  · simp [langlandsDual]
  · simp [langlandsDual]

/-- Property: a feed with all multipliers `1` is its own Langlands dual. -/
theorem langlandsDual_of_d_eq_one (f : RationalFeed I) (h : ∀ i, f.d i = 1) :
    f.langlandsDual = f := by
  ext i j
  · rw [langlandsDual_ε_apply]
    exact (f.ε_skew_of_d_eq (fun i j => by rw [h i, h j]) i j).symm
  · rw [langlandsDual_d_apply, h, div_one]

/-- Non-example: the feeds of type `B₂` are not their own Langlands duals. -/
theorem langlandsDual_b2_ne (f : RationalFeed (Fin 2)) (hε : f.ε = !![0, 2; -1, 0]) :
    f.langlandsDual ≠ f := by
  intro h
  have h1 : f.langlandsDual.ε 0 1 = f.ε 0 1 := by rw [h]
  rw [langlandsDual_ε_apply, hε] at h1
  exact absurd h1 (by decide)

/-- Value: there is a feed of type `B₂`, with exchange matrix `(0 2; -1 0)` and multipliers
`(1, 2)`; its Langlands dual is the feed of type `C₂`, with exchange matrix `(0 1; -2 0)` and
multipliers `(1, 1/2)`, and it is not the feed itself. -/
theorem exists_b2_langlandsDual :
    ∃ f : RationalFeed (Fin 2), f.ε = !![0, 2; -1, 0] ∧ f.d = ![1, 2] ∧
      f.langlandsDual.ε = !![0, 1; -2, 0] ∧ f.langlandsDual.d = ![1, 1 / 2] ∧
      f.langlandsDual ≠ f := by
  obtain ⟨f, hε, hd⟩ := exists_b2
  exact ⟨f, hε, hd, (langlandsDual_b2 f hε hd).1, (langlandsDual_b2 f hε hd).2,
    langlandsDual_b2_ne f hε⟩

/-- Value: there is a feed of type `G₂`, with exchange matrix `(0 3; -1 0)` and multipliers
`(1, 3)`; its Langlands dual has the exchange matrix `(0 1; -3 0)` and the multipliers
`(1, 1/3)`. -/
theorem exists_g2_langlandsDual :
    ∃ f : RationalFeed (Fin 2), f.ε = !![0, 3; -1, 0] ∧ f.d = ![1, 3] ∧
      f.langlandsDual.ε = !![0, 1; -3, 0] ∧ f.langlandsDual.d = ![1, 1 / 3] := by
  refine ⟨⟨!![0, 3; -1, 0], ![1, 3], fun i => by fin_cases i <;> norm_num,
    fun i j => by fin_cases i <;> fin_cases j <;> norm_num⟩, rfl, rfl, ?_, ?_⟩
  · ext i j
    rw [langlandsDual_ε_apply]
    fin_cases i <;> fin_cases j <;> rfl
  · funext i
    rw [langlandsDual_d_apply]
    fin_cases i <;> norm_num

/-- Property: the skew-symmetric matrix of the dual feed has the entries
`d i * d j * (ε i j / d j)`. -/
theorem langlandsDual_skewMatrix (f : RationalFeed I) (i j : I) :
    (f.langlandsDual.ε i j : ℚ) / f.langlandsDual.d j =
      f.d i * f.d j * ((f.ε i j : ℚ) / f.d j) := by
  have hj := (f.d_pos j).ne'
  have h := f.d_mul_ε i j
  rw [langlandsDual_ε_apply, langlandsDual_d_apply]
  field_simp
  push_cast
  linear_combination -h

/-- Property: the exchange matrix of the dual feed has the same signs as that of the feed. -/
theorem langlandsDual_ε_pos_iff (f : RationalFeed I) (i j : I) :
    0 < f.langlandsDual.ε i j ↔ 0 < f.ε i j := by
  rw [langlandsDual_ε_apply, neg_pos, ε_pos_iff]

/-! ### Feeds and seeds -/

/-- Link: a feed is a seed of `Cluster.Seed` without its subset `J`: every feed and every subset
`J` give a seed with the same exchange matrix and multipliers. -/
theorem exists_seed (f : RationalFeed I) (J : Set I) :
    ∃ s : Seed I, s.J = J ∧ s.ε = f.ε ∧ s.d = f.d :=
  ⟨⟨J, f.ε, f.d, f.d_pos, f.d_mul_ε⟩, rfl, rfl, rfl⟩

/-- Link: every seed of `Cluster.Seed` gives a feed with the same exchange matrix and
multipliers. -/
theorem exists_of_seed (s : Seed I) : ∃ f : RationalFeed I, f.ε = s.ε ∧ f.d = s.d :=
  ⟨⟨s.ε, s.d, s.d_pos, fun i j => by
    have hi := (s.d_pos i).ne'
    have hj := (s.d_pos j).ne'
    have h := s.skew i j
    field_simp
    linear_combination h⟩, rfl, rfl⟩

/-! ### Feeds with integer multipliers -/

/-- Link: the feeds of Fock and Goncharov, `Cluster.Feed`, whose multipliers are positive
integers, are the feeds here with integer multipliers: an integer matrix and a family of natural
numbers are the matrix and the multipliers of a `Cluster.Feed` exactly when they are those of a
feed here. -/
theorem exists_feed_iff (ε : Matrix I I ℤ) (d : I → ℕ) :
    (∃ g : Feed I, g.ε = ε ∧ g.d = d) ↔ ∃ f : RationalFeed I, f.ε = ε ∧ ∀ i, f.d i = d i := by
  constructor
  · rintro ⟨g, rfl, rfl⟩
    exact ⟨⟨g.ε, fun i => g.d i, fun i => by exact_mod_cast g.d_pos i, g.skew⟩, rfl,
      fun _ => rfl⟩
  · rintro ⟨f, rfl, hd⟩
    refine ⟨⟨f.ε, d, fun i => ?_, fun i j => ?_⟩, rfl, rfl⟩
    · have h := f.d_pos i
      rw [hd i] at h
      exact_mod_cast h
    · rw [← hd i, ← hd j]
      exact f.skew i j


/-- Non-example: the Langlands dual of the feed of type `B₂`, with the multipliers `(1, 1/2)`,
is a feed here that is no feed of Fock and Goncharov: no `Cluster.Feed` has its exchange matrix
and its multipliers. -/
theorem exists_b2_langlandsDual_not_feed :
    ∃ f : RationalFeed (Fin 2), f.ε = !![0, 2; -1, 0] ∧ f.d = ![1, 2] ∧
      ¬ ∃ g : Feed (Fin 2), g.ε = f.langlandsDual.ε ∧ ∀ i, (g.d i : ℚ) = f.langlandsDual.d i := by
  obtain ⟨f, hε, hd⟩ := exists_b2
  refine ⟨f, hε, hd, ?_⟩
  rintro ⟨g, -, h⟩
  have h1 := h 1
  rw [langlandsDual_d_apply, hd] at h1
  have h2 : ((2 * g.d 1 : ℕ) : ℚ) = (1 : ℕ) := by
    push_cast
    rw [h1]
    norm_num
  have h3 : 2 * g.d 1 = 1 := by exact_mod_cast h2
  omega

/-- Link: every feed of `ClusterAlgebra.Feed`, whose multipliers are positive integers, is a
feed here, with the same exchange matrix and multipliers. -/
theorem exists_of_integerFeed (i : ClusterAlgebra.Feed I) :
    ∃ f : RationalFeed I, f.ε = i.ε ∧ ∀ a, f.d a = i.d a :=
  ⟨⟨i.ε, fun a => i.d a, fun a => by exact_mod_cast i.d_pos a, fun a b => by
    have ha : (i.d a : ℚ) ≠ 0 := by exact_mod_cast (i.d_pos a).ne'
    have hb : (i.d b : ℚ) ≠ 0 := by exact_mod_cast (i.d_pos b).ne'
    have h : (i.ε a b : ℚ) * i.d a = -(i.ε b a * i.d b) := by exact_mod_cast i.skew a b
    field_simp
    linear_combination h⟩, rfl, fun _ => rfl⟩

/-- Link: the dual `ClusterAlgebra.Feed.integralLanglandsDual` of a feed with integer multipliers has
the exchange matrix of the Langlands dual here, and its multipliers are those of the Langlands
dual here multiplied by the least common multiple of the multipliers `d a`. -/
theorem langlandsDual_integerFeed {I : Type*} [Fintype I] [DecidableEq I]
    (i : ClusterAlgebra.Feed I) (f : RationalFeed I) (hε : f.ε = i.ε)
    (hd : ∀ a, f.d a = i.d a) :
    f.langlandsDual.ε = i.integralLanglandsDual.ε ∧
      ∀ a, (i.integralLanglandsDual.d a : ℚ) = (Finset.univ.lcm i.d : ℤ) * f.langlandsDual.d a := by
  refine ⟨?_, fun a => ?_⟩
  · change -f.ε.transpose = -i.ε.transpose
    rw [hε]
  · have ha : (i.d a : ℚ) ≠ 0 := by exact_mod_cast (i.d_pos a).ne'
    rw [langlandsDual_d_apply, hd a]
    change ((Finset.univ.lcm i.d / i.d a : ℤ) : ℚ) = _
    rw [Int.cast_div (Finset.dvd_lcm (Finset.mem_univ a)) ha]
    ring

end Cluster.RationalFeed
