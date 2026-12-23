import Canon.Cluster.BipartiteMatrix
import Canon.Cluster.CartanCounterpart
import Canon.Cluster.FieldSeedMutationAt
import Canon.Lemmas.Cluster.ExchangeType
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Tactic

/-!
# Tests of the bipartite exchange matrices

In type `A₃` with `I₀ = {1, 3}`, numbered `0`, `2` here; and in every bipartite diagram the
second matrix is skew-symmetric on the vertices and is reached from the bipartite quiver by
mutating, in any order, at all the vertices of one part.
-/

namespace Cluster.BipartiteMatrixTest

/-- The exchangeable label of a vertex. -/
def label {n : ℕ} (i : Fin n) : mutableLabels n :=
  ⟨Fin.castAdd n i, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2⟩⟩

/-- The exchangeable labels are the first `n`, and each names its vertex. -/
theorem mem_mutableLabels {n : ℕ} (u : Fin (n + n)) :
    (u ∈ mutableLabels n ↔ (u : ℕ) < n) ∧ ∀ i : Fin n, mutableVertex (label i) = i :=
  ⟨by simp [mutableLabels], fun _ => Fin.ext rfl⟩

/-- There are `n` exchangeable labels: for `n = 3` the labels `0`, `1`, `2` of six. -/
theorem mutableLabels_three : mutableLabels 3 = {0, 1, 2} ∧ (mutableLabels 4).card = 4 := by
  decide

/-- The printed matrix of type `A₃` with `I₀ = {1, 3}`. -/
theorem hernandezLeclercMatrix_A_three (u : Fin (3 + 3)) (j : Fin 3) :
    hernandezLeclercMatrix (CartanMatrix.A 3) {0, 2} u (label j) =
      ![![0, -1, 0], ![1, 0, 1], ![0, -1, 0], ![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]] u j := by
  revert u j
  decide

/-- The principal part is skew-symmetric, with the Cartan matrix as counterpart. -/
theorem principal_A_three (i j : Fin 3) :
    hernandezLeclercMatrix (CartanMatrix.A 3) {0, 2} (Fin.castAdd 3 i) (label j) =
        -hernandezLeclercMatrix (CartanMatrix.A 3) {0, 2} (Fin.castAdd 3 j) (label i) ∧
      (Matrix.of fun a b : Fin 3 =>
        hernandezLeclercMatrix (CartanMatrix.A 3) {0, 2} (Fin.castAdd 3 a)
          (label b)).cartanCounterpart = CartanMatrix.A 3 := by
  revert i j
  decide

/-- The second matrix in type `A₃`: arrows `1 → 2 ← 3`, `i' → i`, `2 → 1'`, `2 → 3'`. -/
theorem sourceMutatedMatrix_A_three (u : Fin (3 + 3)) (j : Fin 3) :
    sourceMutatedMatrix (CartanMatrix.A 3) {0, 2} u (label j) =
      ![![0, -1, 0], ![1, 0, 1], ![0, -1, 0], ![-1, 1, 0], ![0, -1, 0], ![0, 1, -1]] u j := by
  revert u j
  decide

/-- The second matrix is the negative of the first mutated at the vertices of `I₀`. -/
theorem sourceMutatedMatrix_eq_mutation :
    sourceMutatedMatrix (CartanMatrix.A 3) {0, 2} =
      -matrixMutation (fun k : mutableLabels 3 => (k : Fin (3 + 3)))
        (matrixMutation (fun k : mutableLabels 3 => (k : Fin (3 + 3)))
          (hernandezLeclercMatrix (CartanMatrix.A 3) {0, 2}) (label 0)) (label 2) := by
  have h : ∀ (u : Fin (3 + 3)) (j : Fin 3),
      sourceMutatedMatrix (CartanMatrix.A 3) {0, 2} u (label j) =
        -matrixMutation (fun k : mutableLabels 3 => (k : Fin (3 + 3)))
          (matrixMutation (fun k : mutableLabels 3 => (k : Fin (3 + 3)))
            (hernandezLeclercMatrix (CartanMatrix.A 3) {0, 2}) (label 0)) (label 2) u (label j) := by
    decide
  ext u k
  rw [show k = label (mutableVertex k) from Subtype.ext (Fin.ext rfl)]
  simpa using h u (mutableVertex k)

/-- Nakajima's quiver of the variables `z` for `I₀ = {1, 3}`, which is mutated at `I₁ = {2}`:
arrows `2 → 1`, `2 → 3`, `i' → i`, `1 → 2'`, `3 → 2'`. -/
theorem sourceMutatedMatrix_z_quiver (u : Fin (3 + 3)) (j : Fin 3) :
    sourceMutatedMatrix (CartanMatrix.A 3) {1} u (label j) =
      ![![0, 1, 0], ![-1, 0, -1], ![0, 1, 0], ![-1, 0, 0], ![1, -1, 1], ![0, 0, -1]] u j := by
  revert u j
  decide

/-- The quiver with sources `I₀ = {1, 3}`, mutated at `I₁ = {2}`, is the matrix at `I₁`: its
principal part is reversed. -/
theorem sourceMutatedMatrix_z_eq_mutation :
    sourceMutatedMatrix (CartanMatrix.A 3) {1} =
        matrixMutation (fun k : mutableLabels 3 => (k : Fin (3 + 3)))
          (hernandezLeclercMatrix (CartanMatrix.A 3) {0, 2}) (label 1) ∧
      ∀ i j : Fin 3, sourceMutatedMatrix (CartanMatrix.A 3) {1} (Fin.castAdd 3 i) (label j) =
        -hernandezLeclercMatrix (CartanMatrix.A 3) {0, 2} (Fin.castAdd 3 i) (label j) := by
  refine ⟨?_, by decide⟩
  have h : ∀ (u : Fin (3 + 3)) (j : Fin 3),
      sourceMutatedMatrix (CartanMatrix.A 3) {1} u (label j) =
        matrixMutation (fun k : mutableLabels 3 => (k : Fin (3 + 3)))
          (hernandezLeclercMatrix (CartanMatrix.A 3) {0, 2}) (label 1) u (label j) := by
    decide
  ext u k
  rw [show k = label (mutableVertex k) from Subtype.ext (Fin.ext rfl)]
  exact h u (mutableVertex k)

/-- The printed entries of the seed `z`, in every bipartite diagram, edges of any multiplicity: at
`I₁` the matrix has `ε_j a_ij` between two vertices, with `ε = 1` on `I₀` and `-1` elsewhere, `-1`
between a copy and its vertex and `-a_kj` from the copy `k'` to `j ∈ I₀`. -/
theorem sourceMutatedMatrix_printed {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (I₀ : Finset (Fin n))
    (hA₀ : ∀ i j, i ≠ j → A i j ≤ 0)
    (hA : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (i j : Fin n) :
    (i ≠ j → sourceMutatedMatrix A I₀ᶜ (Fin.castAdd n i) (label j) =
        (if j ∈ I₀ then 1 else -1) * A i j) ∧
      sourceMutatedMatrix A I₀ᶜ (Fin.natAdd n i) (label j) =
        if i = j then -1 else if j ∈ I₀ then -A i j else 0 := by
  have h : mutableVertex (label j) = j := Fin.ext rfl
  simp only [sourceMutatedMatrix, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, h,
    Finset.mem_compl]
  constructor
  · intro hij
    by_cases ha : A i j < 0
    · have := hA i j ha
      by_cases hi : i ∈ I₀ <;> simp_all
    · rw [if_neg ha, show A i j = 0 by have := hA₀ i j hij; omega, mul_zero]
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [if_neg hij, if_neg hij]
      by_cases ha : A i j < 0
      · have := hA i j ha
        by_cases hj : j ∈ I₀ <;> simp_all
      · simp [show A i j = 0 by have := hA₀ i j hij; omega]

/-- In type `A₁` both are one arrow between the vertex and its copy, of opposite directions when
the vertex is outside `I₀`. -/
theorem type_A_one :
    hernandezLeclercMatrix (CartanMatrix.A 1) {0} 1 (label 0) = -1 ∧
      hernandezLeclercMatrix (CartanMatrix.A 1) ∅ 1 (label 0) = 1 ∧
      sourceMutatedMatrix (CartanMatrix.A 1) ∅ 1 (label 0) = -1 := by
  decide

/-- The exchanged variables at the initial seed of type `A₃`:
`(x₂ + f₁) / x₁` and `(x₁ x₃ + f₂) / x₂`. -/
theorem exchange_A_three (x : Fin (3 + 3) → ℚ) :
    (SkewSymmetrizableSeed.mutationAt (label 0) x
        (hernandezLeclercMatrix (CartanMatrix.A 3) {0, 2})).1 0 = (x 3 + x 1) / x 0 ∧
      (SkewSymmetrizableSeed.mutationAt (label 1) x
        (hernandezLeclercMatrix (CartanMatrix.A 3) {0, 2})).1 1 = (x 0 * x 2 + x 4) / x 1 := by
  have h := hernandezLeclercMatrix_A_three
  refine ⟨?_, ?_⟩
  · simp [SkewSymmetrizableSeed.mutationAt, Fin.prod_univ_succ, h]
    simp [label, add_comm]
  · simp [SkewSymmetrizableSeed.mutationAt, Fin.prod_univ_succ, h]
    simp [label, add_comm]

/-- The bipartite quiver with `-a_ij` arrows for an edge, sources `I₀`, after the mutations at a
set `s` of vertices outside `I₀`: the edges at `s` and the arrows between `s` and its copies are
reversed, and an edge from `i ∈ s` to `j` adds as many arrows from `j` to the copy of `i`. -/
def mutatedAt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (I₀ s : Finset (Fin n)) :
    Matrix (Fin (n + n)) (mutableLabels n) ℤ :=
  Matrix.of fun u k => Fin.addCases
    (fun i => if A i (mutableVertex k) < 0 then
      (if i ∈ I₀ then A i (mutableVertex k) else -A i (mutableVertex k)) *
        (if i ∈ s ∨ mutableVertex k ∈ s then -1 else 1) else 0)
    (fun i => if i = mutableVertex k then (if i ∈ s ∨ i ∈ I₀ then -1 else 1)
      else if i ∈ s ∧ A i (mutableVertex k) < 0 then -A i (mutableVertex k) else 0) u

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {I₀ : Finset (Fin n)}

/-- Without multiple edges the quiver before any mutation is that of Hernandez and Leclerc. -/
theorem mutatedAt_empty (hlaced : ∀ i j, A i j < 0 → A i j = -1) :
    mutatedAt A I₀ ∅ = hernandezLeclercMatrix A I₀ := by
  ext u k
  induction u using Fin.addCases with
  | left i =>
    by_cases h : A i (mutableVertex k) < 0
    · simp [mutatedAt, hernandezLeclercMatrix, hlaced _ _ h]
    · simp [-Fin.natAdd_eq_addNat, mutatedAt, hernandezLeclercMatrix, h]
  | right i => simp [-Fin.natAdd_eq_addNat, mutatedAt, hernandezLeclercMatrix]

/-- One further mutation at a vertex outside `I₀`. -/
theorem matrixMutation_mutatedAt (hA : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) {s : Finset (Fin n)}
    (hs : ∀ i ∈ s, i ∉ I₀) {c : Fin n} (hc : c ∉ I₀) (hcs : c ∉ s) :
    matrixMutation (fun k : mutableLabels n => (k : Fin (n + n))) (mutatedAt A I₀ s) (label c) =
      mutatedAt A I₀ (insert c s) := by
  have hL : ∀ i : Fin n, mutableVertex (label i) = i := fun _ => Fin.ext rfl
  ext u k
  obtain ⟨l, rfl⟩ : ∃ l, k = label l := ⟨mutableVertex k, Subtype.ext (Fin.ext rfl)⟩
  by_cases h : u = Fin.castAdd n c ∨ label l = label c
  · rw [matrixMutation_of_eq _ _ _ _ _ h]
    rcases h with rfl | h
    · by_cases hcl : A c l < 0
      · have hl : l ∈ I₀ := not_not.1 fun hl => hc ((hA c l hcl).2 hl)
        simp [mutatedAt, hL, hcl, hc, hcs, show l ∉ s from fun hls => hs l hls hl]
      · simp [-Fin.natAdd_eq_addNat, mutatedAt, hL, hcl]
    · obtain rfl : l = c := by simpa [hL] using congrArg mutableVertex h
      induction u using Fin.addCases with
      | left i =>
        by_cases hil : A i l < 0
        · have hi : i ∈ I₀ := (hA i l hil).2 hc
          simp [mutatedAt, hL, hil, hi, hcs, show i ∉ s from fun his => hs i his hi]
        · simp [-Fin.natAdd_eq_addNat, mutatedAt, hL, hil]
      | right i =>
        rcases eq_or_ne i l with rfl | hil
        · simp [-Fin.natAdd_eq_addNat, mutatedAt, hL, hc, hcs]
        · have hi : ¬ (i ∈ s ∧ A i l < 0) := fun h => hs i h.1 ((hA i l h.2).2 hc)
          simp only [mutatedAt, Matrix.of_apply, Fin.addCases_right, hL, if_neg hi, if_false,
            Finset.mem_insert, hil, false_or, neg_zero]
  · rw [not_or] at h
    have hlc : l ≠ c := fun e => h.2 (by rw [e])
    rw [matrixMutation_of_ne (fun k : mutableLabels n => (k : Fin (n + n))) _ (label c) u (label l)
      h.1 h.2]
    have hrow : mutatedAt A I₀ s (Fin.castAdd n c) (label l) =
        if A c l < 0 then -A c l else 0 := by
      by_cases hcl : A c l < 0
      · have hl : l ∈ I₀ := not_not.1 fun hl => hc ((hA c l hcl).2 hl)
        simp [mutatedAt, hL, hcl, hc, hcs, show l ∉ s from fun hls => hs l hls hl]
      · simp [-Fin.natAdd_eq_addNat, mutatedAt, hL, hcl]
    have hrow0 : max (-mutatedAt A I₀ s (Fin.castAdd n c) (label l)) 0 = 0 := by
      rw [hrow]
      split_ifs <;> omega
    rw [show ((label c : mutableLabels n) : Fin (n + n)) = Fin.castAdd n c from rfl, hrow0,
      mul_zero, add_zero]
    induction u using Fin.addCases with
    | left i =>
      have hic : i ≠ c := fun e => h.1 (by rw [e])
      have hcol : max (mutatedAt A I₀ s (Fin.castAdd n i) (label c)) 0 = 0 := by
        by_cases hi' : A i c < 0
        · have hi : i ∈ I₀ := (hA i c hi').2 hc
          simp [mutatedAt, hL, hi', hi, hcs, show i ∉ s from fun his => hs i his hi, hi'.le]
        · simp [-Fin.natAdd_eq_addNat, mutatedAt, hL, hi']
      rw [hcol, zero_mul, add_zero]
      simp [-Fin.natAdd_eq_addNat, mutatedAt, hL, hic, hlc]
    | right i =>
      rcases eq_or_ne i c with rfl | hic
      · rw [hrow]
        simp [-Fin.natAdd_eq_addNat, mutatedAt, hL, hc, hcs, hlc.symm]
      · have hi : ¬ (i ∈ s ∧ A i c < 0) := fun h => hs i h.1 ((hA i c h.2).2 hc)
        simp [-Fin.natAdd_eq_addNat, mutatedAt, hL, hic, hi]

/-- **The mutation identity.** In every bipartite diagram, edges of any multiplicity, mutating
the quiver with `-a_ij` arrows for an edge and sources `I₀` at all the other vertices, in any
order, gives the second matrix at `I₀ᶜ`. -/
theorem sourceMutatedMatrix_eq_foldl (hA : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    {l : List (Fin n)} (hl : l.Nodup) (hmem : ∀ i, i ∈ l ↔ i ∉ I₀) :
    l.foldl (fun B c => matrixMutation (fun k : mutableLabels n => (k : Fin (n + n))) B (label c))
      (mutatedAt A I₀ ∅) = sourceMutatedMatrix A I₀ᶜ := by
  have key : ∀ l : List (Fin n), l.Nodup → (∀ i ∈ l, i ∉ I₀) → ∀ s : Finset (Fin n),
      (∀ i ∈ s, i ∉ I₀) → (∀ i ∈ l, i ∉ s) →
      l.foldl (fun B c => matrixMutation (fun k : mutableLabels n => (k : Fin (n + n))) B (label c))
        (mutatedAt A I₀ s) = mutatedAt A I₀ (s ∪ l.toFinset) := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      intro hnd hlI s hs hls
      have hc := hlI c List.mem_cons_self
      rw [List.nodup_cons] at hnd
      rw [List.foldl_cons, matrixMutation_mutatedAt hA hs hc (hls c List.mem_cons_self),
        ih hnd.2 (fun i hi => hlI i (List.mem_cons_of_mem _ hi)) _
          (fun i hi => by
            rcases Finset.mem_insert.1 hi with rfl | hi
            · exact hc
            · exact hs i hi)
          (fun i hi => by
            rw [Finset.mem_insert, not_or]
            exact ⟨fun e => hnd.1 (e ▸ hi), hls i (List.mem_cons_of_mem _ hi)⟩)]
      congr 1
      ext i
      simp
  rw [key l hl (fun i hi => (hmem i).1 hi) ∅ (by simp) (by simp), show
    (∅ : Finset (Fin n)) ∪ l.toFinset = I₀ᶜ by ext i; simp [hmem]]
  ext u k
  induction u using Fin.addCases with
  | left i =>
    by_cases h : A i (mutableVertex k) < 0
    · have := hA _ _ h
      by_cases hi : i ∈ I₀ <;> simp_all [mutatedAt, sourceMutatedMatrix]
    · simp [-Fin.natAdd_eq_addNat, mutatedAt, sourceMutatedMatrix, h]
  | right i =>
    rcases eq_or_ne i (mutableVertex k) with rfl | hik
    · simp [-Fin.natAdd_eq_addNat, mutatedAt, sourceMutatedMatrix, em']
    · simp [-Fin.natAdd_eq_addNat, mutatedAt, sourceMutatedMatrix, hik]

/-- Without multiple edges the quiver so mutated is that of Hernandez and Leclerc. -/
theorem sourceMutatedMatrix_eq_foldl_hernandezLeclerc (hlaced : ∀ i j, A i j < 0 → A i j = -1)
    (hA : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    {l : List (Fin n)} (hl : l.Nodup) (hmem : ∀ i, i ∈ l ↔ i ∉ I₀) :
    l.foldl (fun B c => matrixMutation (fun k : mutableLabels n => (k : Fin (n + n))) B (label c))
      (hernandezLeclercMatrix A I₀) = sourceMutatedMatrix A I₀ᶜ := by
  rw [← mutatedAt_empty hlaced, sourceMutatedMatrix_eq_foldl hA hl hmem]

/-- With a double edge the mutated matrix of Hernandez and Leclerc, one arrow for each negative
entry, is another one. -/
theorem sourceMutatedMatrix_ne_of_double_edge :
    matrixMutation (fun k : mutableLabels 2 => (k : Fin (2 + 2)))
        (hernandezLeclercMatrix !![2, -2; -2, 2] {0}) (label 1) (Fin.castAdd 2 1) (label 0) = -1 ∧
      sourceMutatedMatrix !![2, -2; -2, 2] {1} (Fin.castAdd 2 1) (label 0) = -2 := by
  decide

/-- The principal part is skew-symmetric, for every symmetric matrix and every part `J` of a
bipartition of its edges. -/
theorem sourceMutatedMatrix_skew (hsym : ∀ i j, A i j = A j i) {J : Finset (Fin n)}
    (hJ : ∀ i j, A i j < 0 → (i ∈ J ↔ j ∉ J)) (i j : Fin n) :
    sourceMutatedMatrix A J (Fin.castAdd n i) (label j) =
      -sourceMutatedMatrix A J (Fin.castAdd n j) (label i) := by
  simp only [sourceMutatedMatrix, Matrix.of_apply, Fin.addCases_left,
    show ∀ i : Fin n, mutableVertex (label i) = i from fun _ => Fin.ext rfl]
  by_cases h : A i j < 0
  · have := hJ i j h
    by_cases hi : i ∈ J <;> simp_all [hsym j i]
  · rw [if_neg h, if_neg (hsym i j ▸ h), neg_zero]

end Cluster.BipartiteMatrixTest
