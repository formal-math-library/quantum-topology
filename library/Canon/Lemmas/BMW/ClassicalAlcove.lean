/-
The diagrams of the alcove of a classical group and the Weyl alcove of its Lie algebra.
-/
import Canon.BMW.RootOfUnity
import Canon.Lemmas.Tilting.Vector.Alcove

/-!
# The alcoves of the orthogonal and the symplectic groups

The diagrams `IsAlcoveDiagram t ℓ` are those of the irreducible representations of the group `t`
whose highest weights lie in the Weyl alcove `CartanDatum.alcove` of its Lie algebra.

* `BWMAlgebra.isAlcoveDiagram_iff_typeB`: for `O(2 n + 1)`.
* `BWMAlgebra.isAlcoveDiagram_iff_typeC`: for `Sp(2 n)`.
* `BWMAlgebra.isAlcoveDiagram_iff_typeD`: for `O(2 n)`.
-/

namespace BWMAlgebra

open QuantumGroup CartanDatum StandardCoordinates
open ClassicalSeries (B D)

/-- The rows of the restriction to `SO(m)` decrease. -/
theorem restrictedRow_antitone (m : ℕ) (lam : YoungDiagram) : Antitone (restrictedRow m lam) := by
  intro i j hij
  have := lam.rowLen_anti i j hij
  unfold restrictedRow
  split_ifs <;> omega

/-- In standard coordinates decreasing numbers that are not negative are a dominant weight. -/
theorem simpleRoot_dotProduct_nonneg {S : ClassicalSeries} {n : ℕ} (hS : S ≠ .A)
    (hn : S.minParam ≤ n) {f : ℕ → ℕ} (hf : Antitone f) (i : Fin (S.rank n)) :
    0 ≤ S.simpleRoot n i ⬝ᵥ fun j : Fin n => (f j : ℤ) := by
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt (ClassicalSeries.lt_of_rankIndex hS i)) with hi | hi
  · rw [ClassicalSeries.simpleRoot_dotProduct_of_lt hi]
    exact sub_nonneg.2 (Int.ofNat_le.2 (hf (Nat.le_succ i)))
  · rcases ClassicalSeries.eq_B_or_C_or_D hS with rfl | rfl | rfl
    · rw [ClassicalSeries.simpleRoot_dotProduct_last (Or.inl rfl) hi]
      simp
    · rw [ClassicalSeries.simpleRoot_dotProduct_last (Or.inr rfl) hi]
      simp
    · rw [ClassicalSeries.simpleRoot_dotProduct_fork rfl hi hn]
      positivity

variable {n ℓ : ℕ} {lam : YoungDiagram}

/-- **The alcove of `O(2 n + 1)`.**  The highest weight of the restriction to `SO(2 n + 1)` lies in
the Weyl alcove of type `B_n` at `2 ℓ`: the parameter of the quantum group is a square root of that
of the algebras. -/
theorem isAlcoveDiagram_iff_typeB (hn : 1 < n) {C : CartanDatum (Fin (B.rank n))}
    (hC : C.cartan = B.cartanMatrix n) (hs : C.IsSimple) :
    IsAlcoveDiagram (.orthogonal (2 * n + 1)) ℓ lam ↔ lam.colLen 0 + lam.colLen 1 ≤ 2 * n + 1 ∧
      (ofSeries (by decide) hn.le hC).weight
        (fun i => restrictedRow (2 * n + 1) lam i) ∈ C.alcove (2 * ℓ) := by
  refine and_congr_right fun _ => ?_
  rw [weight_mem_alcove_iff_typeB hn hC hs, if_pos (Dvd.intro _ rfl), and_iff_right fun i =>
    simpleRoot_dotProduct_nonneg (by decide) hn.le (restrictedRow_antitone _ lam) i]
  simp only
  omega

/-- **The alcove of `O(2 n)`.**  The highest weight of the restriction to `SO(2 n)` lies in the Weyl
alcove of type `D_n` at `ℓ`. -/
theorem isAlcoveDiagram_iff_typeD (hn : 2 < n) {C : CartanDatum (Fin (D.rank n))}
    (hC : C.cartan = D.cartanMatrix n) (hs : C.IsSimple) :
    IsAlcoveDiagram (.orthogonal (2 * n)) ℓ lam ↔ lam.colLen 0 + lam.colLen 1 ≤ 2 * n ∧
      (ofSeries (by decide) hn.le hC).weight
        (fun i => restrictedRow (2 * n) lam i) ∈ C.alcove ℓ := by
  refine and_congr_right fun _ => ?_
  rw [weight_mem_alcove_iff_typeD hn hC hs, and_iff_right fun i =>
    simpleRoot_dotProduct_nonneg (by decide) hn.le (restrictedRow_antitone _ lam) i]
  simp only
  omega

/-- **The alcove of `Sp(2 n)`.**  The highest weight, whose coordinates are the rows of the diagram,
lies in the Weyl alcove of type `C_n` at `ℓ`. -/
theorem isAlcoveDiagram_iff_typeC (hn : 1 < n) {C : CartanDatum (Fin (ClassicalSeries.C.rank n))}
    (hC : C.cartan = ClassicalSeries.C.cartanMatrix n) (hs : C.IsSimple) :
    IsAlcoveDiagram (.symplectic (2 * n)) ℓ lam ↔ lam.colLen 0 ≤ n ∧
      (ofSeries (by decide) hn.le hC).weight (fun i => lam.rowLen i) ∈ C.alcove ℓ := by
  refine and_congr (by simp) ?_
  rw [weight_mem_alcove_iff_typeC hn hC hs, and_iff_right fun i =>
    simpleRoot_dotProduct_nonneg (by decide) hn.le (fun i j h => lam.rowLen_anti i j h) i]
  simp only [even_iff_two_dvd]
  split_ifs <;> omega

end BWMAlgebra
