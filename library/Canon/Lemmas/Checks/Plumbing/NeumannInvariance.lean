/-
The quantum invariant of a plumbed manifold under the Neumann moves.
-/
import Canon.Lemmas.Checks.Plumbing.SurgeryMoves
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Plumbing.SurgerySumVertex

/-!
# The quantum invariant of a plumbed manifold under the Neumann moves

The Neumann moves are the moves between plumbing trees that present one 3-manifold, so an invariant
of the plumbed manifold takes one value on both ends of a move.  `Plumbing.Graph.wrtValue` does so:
a move changes the sum over the colourings by the sums of the one-vertex graphs of weight `1` and
`-1`, as often as it adds positive and negative eigenvalues to the linking matrix.

## Main definitions

* `NeumannMoves.inertia`: the pair `(b₊, b₋)` of the inertia indices of the linking matrix.

## Main results

* `NeumannMoves.inertia_addLeaf`, `inertia_subdivide`, `inertia_split`: the eigenvalues that a move
  adds.
* `NeumannMoves.wrtValue_eq`: a chain of moves through plumbing trees does not change the quantum
  invariant.
-/

open Finset Matrix Plumbing Plumbing.Graph

namespace Checks.NeumannMoves

variable {s t k : ℕ}

/-- The inertia of a symmetric matrix from a complementary pair of blocks: the lower one counts, and
the upper one counts once the lower one is split off. -/
theorem inertia_eq {n : ℕ} {M : Matrix (Fin (s + n)) (Fin (s + n)) ℝ} (hM : M.IsSymm)
    {L : Matrix (Fin s) (Fin s) ℝ} (hL : L.IsSymm) {D E : Matrix (Fin n) (Fin n) ℝ}
    (hD : ∀ a b, M (.natAdd s a) (.natAdd s b) = D a b) (hE : D * E = 1) {d : Fin s → ℝ}
    (hd : ∀ i, d i ≠ 0) (h : ∀ i j, M (.castAdd n i) (.castAdd n j) = d i * L i j * d j +
      ∑ a, ∑ b, M (.castAdd n i) (.natAdd s a) * E a b * M (.castAdd n j) (.natAdd s b)) :
    M.posInertia = L.posInertia + D.posInertia ∧ M.negInertia = L.negInertia + D.negInertia := by
  let B : Matrix (Fin s) (Fin n) ℝ := .of fun i a ↦ M (.castAdd n i) (.natAdd s a)
  have hDs : D.IsSymm := by
    ext a b
    rw [transpose_apply, ← hD, ← hD, hM.apply]
  have hE' : Eᵀ * D = 1 := by
    rw [← hDs.eq, ← transpose_mul, hE, transpose_one]
  let P : Matrix (Fin s ⊕ Fin n) (Fin s ⊕ Fin n) ℝ := fromBlocks (diagonal d) 0 (E * Bᵀ) 1
  have hP : IsUnit P.det := by
    rw [det_fromBlocks_zero₁₂, det_diagonal, det_one, mul_one]
    exact (prod_ne_zero_iff.2 fun i _ ↦ hd i).isUnit
  have h1 : M.submatrix finSumFinEquiv finSumFinEquiv = Pᵀ * fromBlocks L 0 0 D * P := by
    have h2 : Pᵀ * fromBlocks L 0 0 D * P =
        fromBlocks (diagonal d * L * diagonal d + B * E * Bᵀ) B Bᵀ D := by
      simp only [P, fromBlocks_transpose, fromBlocks_multiply, transpose_mul, transpose_transpose,
        transpose_zero, transpose_one, diagonal_transpose, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, Matrix.mul_assoc, hE']
      rw [← Matrix.mul_assoc D, hE, Matrix.one_mul]
    rw [h2]
    ext (i | a) (j | b)
    · rw [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_left, h,
        fromBlocks_apply₁₁, Matrix.add_apply, mul_diagonal, diagonal_mul]
      simp only [mul_apply, transpose_apply, sum_mul]
      rw [sum_comm]
      rfl
    · rfl
    · exact hM.apply _ _
    · simp [hD]
  have h2 : (fromBlocks L 0 0 D).IsHermitian :=
    isHermitian_fromBlocks_iff.2 ⟨hL, by simp, by simp, hDs⟩
  rw [← posInertia_submatrix_equiv finSumFinEquiv M, ← negInertia_submatrix_equiv finSumFinEquiv M,
    h1, h2.posInertia_congr P hP, h2.negInertia_congr P hP, posInertia_fromBlocks_zero,
    negInertia_fromBlocks_zero]
  exact ⟨rfl, rfl⟩

/-- On a forest the signs of some edges at one vertex can be changed by signs of the vertices. -/
theorem exists_sign {G : SimpleGraph (Fin s)} (hG : G.IsAcyclic) (w : Fin s) (B : Set (Fin s)) :
    ∃ d : Fin s → ℤ, (∀ i, d i * d i = 1) ∧ (∀ i j, G.Adj i j → s(i, j) ∉ (s(w, ·)) '' B →
      d i * d j = 1) ∧ ∀ b ∈ B, G.Adj w b → d w * d b = -1 := by
  classical
  let H := G.deleteEdges ((s(w, ·)) '' B)
  refine ⟨fun i ↦ if H.Reachable w i then 1 else -1, fun i ↦ by dsimp only; split_ifs <;> rfl,
    fun i j h hij ↦ ?_, fun b hb h ↦ ?_⟩
  · have h1 : H.Adj i j := SimpleGraph.deleteEdges_adj.2 ⟨h, hij⟩
    have h2 : H.Reachable w i ↔ H.Reachable w j :=
      ⟨fun h ↦ h.trans h1.reachable, fun h ↦ h.trans h1.symm.reachable⟩
    simp only [h2]
    split_ifs <;> rfl
  · have h0 : H ≤ G.deleteEdges {s(w, b)} := fun x y hxy ↦ by
      rw [SimpleGraph.deleteEdges_adj] at hxy ⊢
      exact ⟨hxy.1, fun h' ↦ hxy.2 ⟨b, hb, (Set.mem_singleton_iff.1 h').symm⟩⟩
    have h1 : ¬H.Reachable w b := fun h2 ↦
      SimpleGraph.isBridge_iff.1 (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hG h) (h2.mono h0)
    simp [h1]

/-- The inertia `(b₊, b₋)` of the linking matrix: its positive and its negative index. -/
noncomputable def inertia (Γ : Graph s) : ℕ × ℕ :=
  ((Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia,
    (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).negInertia)

/-- The inertia of a linking matrix from a complementary pair of blocks. -/
theorem inertia_graph {n : ℕ} {Γ : Graph s} {Γ' : Graph (s + n)} {D E : Matrix (Fin n) (Fin n) ℤ}
    (hD : ∀ a b, Γ'.linkingMatrix (.natAdd s a) (.natAdd s b) = D a b) (hE : D * E = 1)
    {d : Fin s → ℤ} (hd : ∀ i, d i * d i = 1)
    (h : ∀ i j, Γ'.linkingMatrix (.castAdd n i) (.castAdd n j) = d i * Γ.linkingMatrix i j * d j +
      ∑ a, ∑ b, Γ'.linkingMatrix (.castAdd n i) (.natAdd s a) * E a b *
        Γ'.linkingMatrix (.castAdd n j) (.natAdd s b)) :
    inertia Γ' = inertia Γ + ((D.map (Int.cast : ℤ → ℝ)).posInertia,
      (D.map (Int.cast : ℤ → ℝ)).negInertia) := by
  have h1 := inertia_eq (M := Γ'.linkingMatrix.map (Int.cast : ℤ → ℝ))
    (L := Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)) (D := D.map (Int.cast : ℤ → ℝ))
    (E := E.map (Int.cast : ℤ → ℝ)) (d := fun i ↦ (d i : ℝ)) (Γ'.linkingMatrix_isSymm.map _)
    (Γ.linkingMatrix_isSymm.map _) (fun a b ↦ by simp [hD]) ?_ (fun i h ↦ ?_)
    fun i j ↦ by simp [h]
  · exact Prod.ext h1.1 h1.2
  · have h1 := congrArg (Int.castRingHom ℝ).mapMatrix hE
    rwa [map_mul, map_one] at h1
  · have := hd i
    simp_all

variable {ε : ℤ}

/-- The linking matrix among the first vertices. -/
theorem linkingMatrix_castSucc (Γ : Graph (s + 1)) (i j : Fin s) :
    Γ.linkingMatrix i.castSucc j.castSucc =
      (⟨Γ.graph.comap Fin.castSucc, Fin.init Γ.weight⟩ : Graph s).linkingMatrix i j := by
  simp [linkingMatrix, Fin.init]
  rfl

/-- A last vertex of weight `ε = ±1` that can be split off adds one eigenvalue of the sign of
`ε`. -/
theorem inertia_last (hε : ε = 1 ∨ ε = -1) {Γ : Graph s} {Γ' : Graph (s + 1)}
    (h1 : Γ'.weight (Fin.last s) = ε) {d : Fin s → ℤ} (hd : ∀ i, d i * d i = 1)
    (h : ∀ i j, Γ'.linkingMatrix i.castSucc j.castSucc = d i * Γ.linkingMatrix i j * d j +
      ε * Γ'.linkingMatrix i.castSucc (Fin.last s) * Γ'.linkingMatrix j.castSucc (Fin.last s)) :
    inertia Γ' = inertia Γ + inertia (singleVertex ε) := by
  have h2 (a : Fin 1) : Fin.natAdd s a = Fin.last s := by ext; simp
  have h3 : (singleVertex ε).linkingMatrix = ε • 1 := by
    ext a b
    have hab : a = b := Subsingleton.elim a b
    subst hab
    simp [linkingMatrix, singleVertex]
  refine inertia_graph (fun a b ↦ ?_) (E := ε • 1) ?_ hd fun i j ↦ ?_
  · have hab : a = b := Subsingleton.elim a b
    subst hab
    simp [linkingMatrix, h2, h1, singleVertex]
  · obtain rfl | rfl := hε <;> simp [h3]
  · refine (h i j).trans ?_
    simp only [h2, univ_unique, sum_singleton, Matrix.smul_apply, one_apply_eq, smul_eq_mul]
    congr 1
    exact congrArg (· * _) ((mul_comm _ _).trans (by rw [mul_one]; rfl))

/-- A new leaf of weight `ε = ±1` adds one eigenvalue of the sign of `ε`. -/
theorem inertia_addLeaf (hε : ε = 1 ∨ ε = -1) (Γ : Graph s) (v : Fin s) :
    inertia (addLeaf Γ ε v) = inertia Γ + inertia (singleVertex ε) := by
  classical
  have h2 : Fin.init (addLeaf Γ ε v).weight = Function.update Γ.weight v (Γ.weight v + ε) :=
    Fin.init_snoc (α := fun _ ↦ ℤ) _ _
  have h3 (i : Fin s) : (addLeaf Γ ε v).linkingMatrix i.castSucc (Fin.last s) =
      if i = v then 1 else 0 := by
    simp [linkingMatrix, addLeaf_adj_last, Fin.castSucc_ne_last]
  refine inertia_last hε (Fin.snoc_last (α := fun _ ↦ ℤ) _ _) (d := 1) (fun i ↦ rfl) fun i j ↦ ?_
  rw [linkingMatrix_castSucc, comap_addLeaf, h2, h3, h3]
  rcases eq_or_ne i j with rfl | hij
  · rcases eq_or_ne i v with rfl | hv
    · simp [linkingMatrix]
    · simp [linkingMatrix, hv]
  · rcases eq_or_ne i v with rfl | hv
    · simp [linkingMatrix, hij, hij.symm]
    · simp [linkingMatrix, hij, hv]

/-- A new vertex of weight `ε = ±1` in the middle of an edge of a forest adds one eigenvalue of the
sign of `ε`. -/
theorem inertia_subdivide (hε : ε = 1 ∨ ε = -1) {Γ : Graph s} (hΓ : Γ.graph.IsAcyclic) {u v : Fin s}
    (huv : Γ.graph.Adj u v) :
    inertia (subdivide Γ ε u v) = inertia Γ + inertia (singleVertex ε) := by
  classical
  have h2 : Fin.init (subdivide Γ ε u v).weight =
      fun i ↦ if i = u ∨ i = v then Γ.weight i + ε else Γ.weight i := by
    simp only [subdivide, Fin.init_snoc]
  have h3 (i : Fin s) : (subdivide Γ ε u v).linkingMatrix i.castSucc (Fin.last s) =
      if i = u ∨ i = v then 1 else 0 := by
    simp [linkingMatrix, subdivide_adj_last, Fin.castSucc_ne_last]
  obtain ⟨d, hd, hd1, hd2⟩ : ∃ d : Fin s → ℤ, (∀ i, d i * d i = 1) ∧
      (∀ i j, Γ.graph.Adj i j → s(i, j) ≠ s(u, v) → d i * d j = 1) ∧ d u * d v = -ε := by
    obtain rfl | rfl := hε
    · obtain ⟨d, hd, hd1, hd2⟩ := exists_sign hΓ u {v}
      exact ⟨d, hd, fun i j h h' ↦ hd1 i j h (by rwa [Set.image_singleton]), hd2 v rfl huv⟩
    · exact ⟨1, fun _ ↦ rfl, fun _ _ _ _ ↦ rfl, rfl⟩
  refine inertia_last hε (by simp [subdivide]) hd fun i j ↦ ?_
  rw [linkingMatrix_castSucc, comap_subdivide, h2, h3, h3]
  rcases eq_or_ne i j with rfl | hij
  · simp only [linkingMatrix, of_apply, if_true]
    split_ifs <;> linear_combination -Γ.weight i * hd i
  simp only [linkingMatrix, of_apply, if_neg hij, SimpleGraph.deleteEdges_adj,
    Set.mem_singleton_iff]
  by_cases hs : s(i, j) = s(u, v)
  · rw [if_neg fun h ↦ h.2 hs]
    obtain ⟨h, h'⟩ | ⟨h, h'⟩ := Sym2.eq_iff.1 hs
    · simp [h, h', huv, hd2]
    · simp [h, h', huv.symm, mul_comm (d v), hd2]
  · have h4 : (if i = u ∨ i = v then 1 else 0) * (if j = u ∨ j = v then 1 else 0) = (0 : ℤ) := by
      rw [mul_eq_zero, ite_eq_right_iff, ite_eq_right_iff]
      by_contra! h
      obtain ⟨⟨rfl | rfl, -⟩, ⟨rfl | rfl, -⟩⟩ := h
      · exact hij rfl
      · exact hs rfl
      · exact hs Sym2.eq_swap
      · exact hij rfl
    rw [mul_assoc ε, h4]
    by_cases h : Γ.graph.Adj i j
    · simp [h, hs, hd1 i j h hs]
    · simp [h]

/-- A vertex of a forest pulled apart adds one positive and one negative eigenvalue. -/
theorem inertia_split {Γ : Graph s} (hΓ : Γ.graph.IsAcyclic) (w : Fin s) (B : Set (Fin s)) (m : ℤ) :
    inertia (split Γ w B m) = inertia Γ + (1, 1) := by
  classical
  have h2 : Fin.init (split Γ w B m).weight =
      Fin.snoc (α := fun _ ↦ ℤ) (Function.update Γ.weight w (Γ.weight w - m)) 0 :=
    Fin.init_snoc (α := fun _ ↦ ℤ) _ _
  have h3 (i j : Fin s) : (split Γ w B m).linkingMatrix i.castSucc.castSucc j.castSucc.castSucc =
      (⟨Γ.graph.deleteEdges ((s(w, ·)) '' B), Function.update Γ.weight w (Γ.weight w - m)⟩ :
        Graph s).linkingMatrix i j := by
    rw [linkingMatrix_castSucc, linkingMatrix_castSucc, comap_split, comap_addLeaf, h2]
    simp only [Fin.init_snoc]
  have h4 (i : Fin s) : (split Γ w B m).linkingMatrix i.castSucc.castSucc (Fin.last s).castSucc =
      if i = w then 1 else 0 := by
    rw [linkingMatrix_castSucc, comap_split]
    simp [linkingMatrix, addLeaf_adj_last, Fin.castSucc_ne_last]
  have h5 (i : Fin s) : (split Γ w B m).linkingMatrix i.castSucc.castSucc (Fin.last (s + 1)) =
      if i ∈ B ∧ Γ.graph.Adj w i then 1 else 0 := by
    simp [linkingMatrix, split, SimpleGraph.edge_adj, not_map_castSucc_adj_last,
      Fin.castSucc_ne_last]
  have h6 : (split Γ w B m).linkingMatrix (Fin.last s).castSucc (Fin.last s).castSucc = 0 := by
    rw [linkingMatrix_castSucc, h2, linkingMatrix, of_apply, if_pos rfl]
    exact Fin.snoc_last (α := fun _ ↦ ℤ) _ _
  have h7 : (split Γ w B m).linkingMatrix (Fin.last s).castSucc (Fin.last (s + 1)) = 1 := by
    simp [linkingMatrix, split, SimpleGraph.edge_adj, Fin.castSucc_ne_last]
  have h8 : (split Γ w B m).linkingMatrix (Fin.last (s + 1)) (Fin.last (s + 1)) = m := by
    rw [linkingMatrix, of_apply, if_pos rfl]
    exact Fin.snoc_last (α := fun _ ↦ ℤ) _ _
  have hy : Fin.natAdd s (0 : Fin 2) = (Fin.last s).castSucc := by ext; simp
  have hz : Fin.natAdd s (1 : Fin 2) = Fin.last (s + 1) := by ext; simp
  obtain ⟨d, hd, hd1, hd2⟩ := exists_sign hΓ w B
  have h := inertia_graph (Γ := Γ) (Γ' := split Γ w B m) (D := !![0, 1; 1, m])
    (E := !![-m, 1; 1, 0]) (d := d) ?_ ?_ hd fun i j ↦ ?_
  · have h9 := posInertia_negInertia_of_card_two_of_det_neg
      (B := (!![0, 1; 1, m] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ))
      (by ext a b; fin_cases a <;> fin_cases b <;> simp) (by simp) (by simp [det_fin_two])
    rw [h, h9.1, h9.2]
  · intro a b
    fin_cases a <;> fin_cases b
    · simpa [hy] using h6
    · simpa [hy, hz] using h7
    · simpa [hy, hz] using ((split Γ w B m).linkingMatrix_isSymm.apply _ _).trans h7
    · simpa [hz] using h8
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [mul_apply]
  · rw [show Fin.castAdd 2 i = i.castSucc.castSucc from rfl,
      show Fin.castAdd 2 j = j.castSucc.castSucc from rfl]
    simp only [Fin.sum_univ_two, hy, hz, h3, h4, h5]
    simp only [linkingMatrix, of_apply, cons_val_zero, cons_val_one, SimpleGraph.deleteEdges_adj,
      mul_zero, zero_mul, add_zero, mul_one]
    rcases eq_or_ne i j with rfl | hij
    · rcases eq_or_ne i w with rfl | hw
      · simp
        linear_combination -Γ.weight i * hd i
      · simp [hw]
        linear_combination -Γ.weight i * hd i
    rw [if_neg hij, if_neg hij]
    by_cases hs : s(i, j) ∈ (s(w, ·)) '' B
    · obtain ⟨b, hb, hbij⟩ := hs
      rw [if_neg fun h ↦ h.2 ⟨b, hb, hbij⟩]
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hbij
      · by_cases h : Γ.graph.Adj w b
        · simp [h, hij.symm, hb, hd2 b hb h]
        · simp [h, hij.symm]
      · by_cases h : Γ.graph.Adj w b
        · simp [h, h.symm, hij, hb, mul_comm (d b), hd2 b hb h]
        · simp [h, hij, Γ.graph.adj_comm b]
    · have hi : (if i = w then 1 else 0) * (if j ∈ B ∧ Γ.graph.Adj w j then 1 else 0) =
          (0 : ℤ) := by
        rw [mul_eq_zero, ite_eq_right_iff, ite_eq_right_iff]
        by_contra! h
        exact hs ⟨j, h.2.1.1, by rw [h.1.1]⟩
      have hj : (if i ∈ B ∧ Γ.graph.Adj w i then 1 else 0) * (if j = w then 1 else 0) =
          (0 : ℤ) := by
        rw [mul_eq_zero, ite_eq_right_iff, ite_eq_right_iff]
        by_contra! h
        exact hs ⟨i, h.1.1.1, by rw [h.2.1, Sym2.eq_swap]⟩
      have hw : (if i = w then 1 else 0) * -m * (if j = w then 1 else 0) = 0 := by
        rcases eq_or_ne i w with rfl | h
        · simp [hij.symm]
        · simp [h]
      rw [hi, hj, hw]
      by_cases h : Γ.graph.Adj i j
      · rw [if_pos ⟨h, hs⟩, if_pos h]
        linear_combination -hd1 i j h hs
      · simp [h]

/-- The eigenvalue of one vertex of weight `±1`. -/
theorem inertia_singleVertex :
    inertia (singleVertex 1) = (1, 0) ∧ inertia (singleVertex (-1)) = (0, 1) := by
  have h (w : ℤ) : (singleVertex w).linkingMatrix.map (Int.cast : ℤ → ℝ) =
      diagonal fun _ ↦ (w : ℝ) := by
    ext a b
    have hab : a = b := Subsingleton.elim a b
    subst hab
    simp [linkingMatrix, singleVertex]
  simp only [inertia, h, posInertia_diagonal, negInertia_diagonal]
  norm_num

/-- A Neumann move changes the surgery sum as it changes the normalisation. -/
theorem surgerySum_of_move (hk : 2 ≤ k) {Γ : Graph s} {Γ' : Graph t} (h : Move Γ Γ')
    (hΓ : Γ.graph.IsAcyclic) : ∃ p : ℕ × ℕ, inertia Γ' = inertia Γ + p ∧ Γ'.surgerySum k =
      (singleVertex 1).surgerySum k ^ p.1 * (singleVertex (-1)).surgerySum k ^ p.2 *
        Γ.surgerySum k := by
  obtain ⟨h1, h2⟩ := inertia_singleVertex
  have h3 {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : (singleVertex ε).surgerySum k =
      (singleVertex 1).surgerySum k ^ (inertia (singleVertex ε)).1 *
        (singleVertex (-1)).surgerySum k ^ (inertia (singleVertex ε)).2 := by
    obtain rfl | rfl := hε <;> simp [h1, h2]
  cases h with
  | renumber _ σ =>
    refine ⟨0, ?_, by rw [surgerySum_renumber]; simp⟩
    rw [inertia, linkingMatrix_relabel, ← submatrix_map, posInertia_submatrix_equiv,
      negInertia_submatrix_equiv, add_zero, inertia]
  | edge _ hε huv =>
    exact ⟨_, inertia_subdivide hε hΓ huv, by rw [surgerySum_subdivide hk hε Γ huv, ← h3 hε]⟩
  | leaf _ hε v => exact ⟨_, inertia_addLeaf hε Γ v, by rw [surgerySum_addLeaf hk hε, ← h3 hε]⟩
  | split _ w B m =>
    exact ⟨_, inertia_split hΓ w B m, by
      rw [surgerySum_split, surgerySum_zero hk, pow_one, pow_one]⟩

/-- A Neumann move between plumbing trees does not change the quantum invariant. -/
theorem wrtValue_eq_of_move (hk : 2 ≤ k) {Γ : Graph s} {Γ' : Graph t} (h : Move Γ Γ')
    (hΓ : Γ.graph.IsAcyclic) : Γ'.wrtValue k = Γ.wrtValue k := by
  obtain ⟨p, h1, h2⟩ := surgerySum_of_move hk h hΓ
  have h3 {s : ℕ} (Γ : Graph s) : Γ.wrtValue k = Γ.surgerySum k /
    ((singleVertex 1).surgerySum k ^ (inertia Γ).1 *
      (singleVertex (-1)).surgerySum k ^ (inertia Γ).2) := rfl
  have h4 := surgerySum_singleVertex_one_ne_zero hk
  have h5 := surgerySum_singleVertex_neg_one_ne_zero hk
  rw [h3, h3, h1, h2, Prod.fst_add, Prod.snd_add, pow_add, pow_add]
  field_simp

/-- **The quantum invariant** is the same for all plumbing trees that a chain of Neumann moves
joins. -/
theorem wrtValue_eq (hk : 2 ≤ k) {X Y : {X : Σ s, Graph s // X.2.graph.IsTree}}
    (h : Relation.EqvGen (fun X Y ↦ Move X.1.2 Y.1.2) X Y) :
    X.1.2.wrtValue k = Y.1.2.wrtValue k := by
  induction h with
  | rel X Y h => exact (wrtValue_eq_of_move hk h X.2.isAcyclic).symm
  | refl X => rfl
  | symm X Y _ ih => exact ih.symm
  | trans X Y Z _ _ ih ih' => exact ih.trans ih'

end Checks.NeumannMoves
