/-
Tests for the grid τ-invariant.
-/
import Canon.Grid.HatTau
import Canon.Grid.Moves
import Canon.Grid.Tau
import Canon.Lemmas.Grid.NonTorsion
import Canon.Lemmas.Grid.NonTorsionExists
import Canon.Lemmas.Grid.TauAgreement
import Canon.Lemmas.Grid.TrefoilFiveMirror
import Canon.Lemmas.Grid.VariableHomotopy

/-!
# Tests for the grid τ-invariant

* `τ = 0` for the grid diagram of the unknot of grid number two;
* `τ = -1` for the grid diagram of grid number five of the left-handed trefoil, so `τ` is not
  constant and its sign is seen;
* `τ = 1` for the mirror image of that diagram, a grid diagram of the right-handed trefoil: the
  sign of `τ` changes under mirror image, and here the greatest Alexander grading `-1` of a class
  killed by no power of a variable is smaller than the greatest Alexander grading `1` of a
  non-zero class, which is killed by every variable;
* `τ = 0` again for a grid diagram of grid number three that arises from the diagram of the
  unknot of grid number two by a stabilization: the value does not change under this grid move;
* every bihomogeneous class that is killed by no power of a variable has Alexander grading at
  most `-τ`, and `τ = -a` as soon as such a class has Alexander grading `a` and none has a larger
  one;
* for a diagram of a knot all the variables act alike on the homology, so any one of them can
  play the role of `U`;
* for every grid diagram of a knot the greatest Alexander grading of such a class exists, so
  `-τ` is this maximum and the default value is never used;
* for every grid diagram of a knot `τ` is the value read from the filtered complex `Ĉ(G)`: the
  least level with a non-zero class.
-/

namespace Grid

namespace Diagram

namespace TauSanity

/-- The Alexander grading of a bihomogeneous class of the minus grid homology over the field with
two elements that is killed by no power of a variable is at most `-τ`. -/
theorem le_neg_tau {n : ℕ} (G : Diagram n) (i₀ : Fin n) (d a : ℤ)
    (ξ : G.minusHomology (ZMod 2) fun _ => 1)
    (hξ : ξ ∈ G.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ))
    (hnt : ∀ (i : Fin n) (m : ℕ),
      (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ ≠ 0) :
    a ≤ -G.tau := by
  unfold tau
  rw [neg_neg]
  exact le_csSup (G.bddAbove_nonTorsion i₀) ⟨d, ξ, hξ, hnt⟩

/-- If some bihomogeneous class that is killed by no power of a variable has Alexander grading
`a`, and no such class has a larger Alexander grading, then `τ = -a`. -/
theorem tau_eq_neg_of_forall_le {n : ℕ} (G : Diagram n) (d a : ℤ)
    (ξ : G.minusHomology (ZMod 2) fun _ => 1)
    (hξ : ξ ∈ G.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ))
    (hnt : ∀ (i : Fin n) (m : ℕ),
      (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ ≠ 0)
    (hmax : ∀ (d' a' : ℤ) (ξ' : G.minusHomology (ZMod 2) fun _ => 1),
      ξ' ∈ G.minusHomologyPiece (ZMod 2) (fun _ => 1) d' (fun _ => (a' : ℚ)) →
      (∀ (i : Fin n) (m : ℕ),
        (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ' ≠ 0) → a' ≤ a) :
    G.tau = -a := by
  have h : IsGreatest {a : ℤ | ∃ d : ℤ,
      ∃ ξ ∈ G.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ),
        ∀ (i : Fin n) (m : ℕ),
          (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ ≠ 0} a :=
    ⟨⟨d, ξ, hξ, hnt⟩, fun a' h' => by
      obtain ⟨d', ξ', h1, h2⟩ := h'
      exact hmax d' a' ξ' h1 h2⟩
  unfold tau
  rw [h.csSup_eq]

/-- For a grid diagram of a knot it does not matter which variable plays the role of `U`: all
the variables act alike on the minus grid homology, so `τ` is minus the greatest Alexander
grading of a bihomogeneous class that is killed by no power of the variable of one fixed column
`i₀`. -/
theorem tau_eq_of_forall_comp_eq {n : ℕ} (G : Diagram n) (hG : ∀ i j, G.comp i = G.comp j)
    (i₀ : Fin n) :
    G.tau = -sSup {a : ℤ | ∃ d : ℤ,
      ∃ ξ ∈ G.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ),
        ∀ m : ℕ, (MvPolynomial.X i₀ : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ ≠ 0} := by
  have hset : {a : ℤ | ∃ d : ℤ,
      ∃ ξ ∈ G.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ),
        ∀ (i : Fin n) (m : ℕ),
          (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ ≠ 0} =
      {a : ℤ | ∃ d : ℤ,
        ∃ ξ ∈ G.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ),
          ∀ m : ℕ, (MvPolynomial.X i₀ : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ ≠ 0} := by
    ext a
    constructor
    · rintro ⟨d, ξ, hξ, h⟩
      exact ⟨d, ξ, hξ, fun m => h i₀ m⟩
    · rintro ⟨d, ξ, hξ, h⟩
      refine ⟨d, ξ, hξ, fun i m => ?_⟩
      rw [G.X_pow_smul_eq_X_pow_smul_of_comp_eq (ZMod 2) _ (hG i i₀)]
      exact h m
  unfold tau
  rw [hset]

/-- The maximum exists for every grid diagram of a knot, whatever its grid number: some
bihomogeneous class of the minus grid homology over the field with two elements is killed by no
power of a variable, and among the Alexander gradings of such classes there is a greatest one,
which is `-τ`.  So the default value of `τ` is never used for a diagram of a knot. -/
theorem isGreatest_neg_tau {n : ℕ} (G : Diagram n) (hG : ∀ i j, G.comp i = G.comp j)
    (i₀ : Fin n) :
    IsGreatest {a : ℤ | ∃ d : ℤ,
      ∃ ξ ∈ G.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ),
        ∀ (i : Fin n) (m : ℕ),
          (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ ≠ 0} (-G.tau) := by
  unfold tau
  rw [neg_neg]
  exact G.isGreatest_sSup_nonTorsion hG i₀

/-- The unknot: for the grid diagram of grid number two with its `O`s on the diagonal and its
`X`s on the antidiagonal, `τ = 0`. -/
theorem tau_unknotTwo : (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).tau = 0 := by
  have h : unknotTwo.tau = 0 := by
    unfold tau
    rw [IsGreatest.csSup_eq unknotTwo_isGreatest_nonTorsion, neg_zero]
  exact h

/-- The left-handed trefoil: for the grid diagram of grid number five with the `O` of column `i`
in row `i` and its `X` in row `i + 2` modulo `5`, `τ = -1`.  (With vertical segments crossing
over horizontal ones, oriented from `X` to `O`, its three crossings are negative.) -/
theorem tau_trefoilFive :
    (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
      Diagram 5).tau = -1 := by
  have h : trefoilFive.tau = -1 := by
    unfold tau
    rw [IsGreatest.csSup_eq trefoilFive_isGreatest_nonTorsion]
  exact h

/-- The right-handed trefoil: for the reflection of the previous diagram in a horizontal line,
the grid diagram of grid number five with the `O` of column `i` in row `4 - i` and its `X` in
row `4 - (i + 2)` (the sum modulo `5`), `τ = 1`.  The sign of `τ` changes under mirror image;
here the greatest Alexander grading `-1` of a class killed by no power of a variable lies two
below the greatest Alexander grading `1` of a non-zero class, so the clause on the powers of the
variables is seen. -/
theorem tau_trefoilFiveMirror :
    (⟨⟨![4, 3, 2, 1, 0], ![4, 3, 2, 1, 0], by decide, by decide⟩,
      ⟨![2, 1, 0, 4, 3], ![2, 1, 0, 4, 3], by decide, by decide⟩, by decide⟩ : Diagram 5).tau =
        1 := by
  have h : trefoilFiveMirror.tau = 1 := by
    unfold tau
    rw [IsGreatest.csSup_eq trefoilFiveMirror_isGreatest_nonTorsion, neg_neg]
  exact h

/-- A grid move: the grid diagram of grid number three with the `O` of column `i` in row `i` and
its `X` in row `i + 2` modulo `3` arises from the grid diagram of the unknot of grid number two
by a stabilization, and its `τ` is `0` as well. -/
theorem tau_unknotThree :
    (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).IsStabilization
        (⟨1, ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, by decide⟩ : Diagram 3) ∧
      (⟨1, ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, by decide⟩ : Diagram 3).tau = 0 := by
  refine ⟨by decide +kernel, ?_⟩
  have h : unknotThree.tau = 0 := by
    unfold tau
    rw [IsGreatest.csSup_eq unknotThree_isGreatest_nonTorsion, neg_zero]
  exact h

open scoped Manifold in
/-- **The value through the complex `Ĉ(G)`.**  For a grid diagram of a knot, `τ` is the least level
`m` such that the inclusion of the level `m` of the Alexander filtration of
`Ĉ(G) = C⁻(G) / U C⁻(G)` is non-zero on homology. -/
theorem isHatTau_iff {n : ℕ} {G : Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hG : G.Presents K)
    (m : ℤ) : G.IsHatTau m ↔ m = G.tau :=
  isHatTau_iff_eq_tau hG m

end TauSanity

end Diagram

end Grid
