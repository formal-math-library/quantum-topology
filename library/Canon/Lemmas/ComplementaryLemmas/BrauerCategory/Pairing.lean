import Canon.Lemmas.ComplementaryLemmas.BrauerCategory.Matching
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Algebraic.Basic

/-!
# The pairing of perfect matchings

Two perfect matchings of `n` points form loops, and they form the most loops when they are equal.
So the matrix of the powers `δ ^ loops` has a non-zero determinant when `δ` is transcendental.
-/

namespace ComplementaryLemmas

open CategoryTheory Polynomial

/-- A matrix of powers of a transcendental element is invertible if in each column the largest
exponent is the one on the diagonal, and no other. -/
theorem det_pow_transcendental_ne_zero {ι k : Type*} [Fintype ι] [DecidableEq ι] [CommRing k]
    (L : ι → ι → ℕ) (hL : ∀ i j, j ≠ i → L j i < L i i) {δ : k} (hδ : Transcendental ℤ δ) :
    (Matrix.of fun i j => δ ^ L i j).det ≠ 0 := by
  let M : Matrix ι ι ℤ[X] := Matrix.of fun i j => X ^ L i j
  have h : (Matrix.of fun i j => δ ^ L i j).det = aeval δ M.det := by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp [M]
  rw [h]
  refine fun h0 => hδ ⟨M.det, fun hM => ?_, h0⟩
  have hc : M.det.coeff (∑ i, L i i) = 1 := by
    rw [Matrix.det_apply, finsetSum_coeff, Finset.sum_eq_single 1]
    · simp [M, Finset.prod_pow_eq_pow_sum]
    · intro σ _ hσ
      have hlt : ∑ i, L (σ i) i < ∑ i, L i i := by
        obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
          by_contra! h
          exact hσ (Equiv.ext h)
        refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, hL i _ hi⟩
        by_cases hj : σ j = j
        · rw [hj]
        · exact (hL j _ hj).le
      simp [M, Finset.prod_pow_eq_pow_sum, coeff_X_pow, hlt.ne']
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [hM, coeff_zero] at hc
  exact zero_ne_one hc

/-- The mirror image of a diagram. -/
@[instance_reducible]
def mirrorDiagram {n m : ℕ} (p : PartitionDiagram n m) : PartitionDiagram m n := p.comap Sum.swap

/-- The mirror image of a perfect matching is a perfect matching. -/
theorem IsMatching.mirrorDiagram {n m : ℕ} {p : PartitionDiagram n m} (hp : IsMatching p) :
    IsMatching (mirrorDiagram p) := hp.comap_equiv (Equiv.sumComm _ _)

/-- A colouring of the mirror image. -/
theorem colours_mirrorDiagram {n m : ℕ} {X : Type*} (p : PartitionDiagram n m) (x : Fin m → X)
    (y : Fin n → X) : (mirrorDiagram p).Colours x y ↔ p.Colours y x := by
  constructor
  · intro h a b hab
    have := h a.swap b.swap (show p a.swap.swap b.swap.swap by rwa [Sum.swap_swap, Sum.swap_swap])
    rcases a with a | a <;> rcases b with b | b <;> exact this
  · intro h a b hab
    have := h a.swap b.swap hab
    rcases a with a | a <;> rcases b with b | b <;> exact this

/-- A perfect matching is determined by the arcs that it contains. -/
theorem IsMatching.eq_of_le {X : Type*} {p q : Setoid X} (hp : IsMatching p) (hq : IsMatching q)
    (h : p ≤ q) : p = q := by
  refine le_antisymm h fun x y hxy => ?_
  obtain ⟨z, hz, hxz, -⟩ := hp x
  obtain ⟨z', hz', -, hall⟩ := hq x
  have hzz : z = z' := (hall z (h hxz)).resolve_left hz
  rcases hall y hxy with rfl | rfl
  · exact Setoid.refl' p y
  · exact hzz ▸ hxz

/-- Two perfect matchings form fewer loops than a perfect matching with itself. -/
theorem loops_mirrorDiagram_lt {n : ℕ} {p q : PartitionDiagram n 0} (hp : IsMatching p)
    (hq : IsMatching q) (h : p ≠ q) : (mirrorDiagram p).loops q < (mirrorDiagram q).loops q := by
  refine (Nat.pow_lt_pow_iff_right (le_refl 2)).1 ?_
  rw [PartitionDiagram.two_pow_loops, PartitionDiagram.two_pow_loops]
  obtain ⟨x, y, hq, hp⟩ : ∃ (x : Fin n → Bool) (y : Fin 0 → Bool),
      q.Colours x y ∧ ¬p.Colours x y := by
    by_contra! h'
    exact h (hp.eq_of_le hq (PartitionDiagram.le_of_colours h'))
  obtain rfl : y = fun _ => true := Subsingleton.elim _ _
  refine Set.ncard_lt_ncard (s := {y | (mirrorDiagram p).Colours (fun _ => true) y ∧
    q.Colours y fun _ => true}) (t := {y | (mirrorDiagram q).Colours (fun _ => true) y ∧
      q.Colours y fun _ => true}) ⟨fun y hy => ⟨(colours_mirrorDiagram _ _ _).2 hy.2, hy.2⟩,
        fun h => ?_⟩
  exact hp ((colours_mirrorDiagram _ _ _).1 (h ⟨(colours_mirrorDiagram _ _ _).2 hq, hq⟩).1)

end ComplementaryLemmas
