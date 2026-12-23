import Canon.CategoryTheory.Monoidal.Fusion.ModularData

noncomputable section

universe v u

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `dynkinEdgeMultiplicity A ≤ m` (for `1 ≤ m`) exactly when every product `A i j * A j i`
over `i ≠ j` is at most `m`.
Catalogue: qt-not-dynkin-diagram-edge-multiplicity-m. -/
theorem dynkinEdgeMultiplicity_le_iff (A : Matrix ι ι ℤ) {m : ℕ} (hm : 1 ≤ m) :
    A.dynkinEdgeMultiplicity ≤ m ↔ ∀ i j, i ≠ j → A i j * A j i ≤ m := by
  simp only [dynkinEdgeMultiplicity, max_le_iff, hm, true_and, Finset.sup_le_iff,
    Finset.mem_univ, true_implies, Prod.forall]
  refine forall₂_congr fun i j => ?_
  split_ifs with h <;> simp [h, Int.toNat_le]

/-- If every product `A i j * A j i` over `i ≠ j` is at most `m ≥ 1`, and one of them equals
`m`, then `dynkinEdgeMultiplicity A = m`.
Catalogue: qt-not-dynkin-diagram-edge-multiplicity-m. -/
theorem dynkinEdgeMultiplicity_eq_of (A : Matrix ι ι ℤ) {m : ℕ} (hm : 1 ≤ m)
    (hle : ∀ i j, i ≠ j → A i j * A j i ≤ m) (hex : ∃ i j, i ≠ j ∧ A i j * A j i = m) :
    A.dynkinEdgeMultiplicity = m := by
  refine le_antisymm ((A.dynkinEdgeMultiplicity_le_iff hm).2 hle) ?_
  obtain ⟨i, j, hij, h⟩ := hex
  refine le_max_of_le_right (Finset.le_sup_of_le (Finset.mem_univ (i, j)) ?_)
  simp [hij, h]

/-- A simply laced integer matrix (off-diagonal entries `0` or `-1`) has edge multiplicity `1`.
Catalogue: qt-not-dynkin-diagram-edge-multiplicity-m. -/
theorem dynkinEdgeMultiplicity_eq_one_of_isSimplyLaced {A : Matrix ι ι ℤ} (h : A.IsSimplyLaced) :
    A.dynkinEdgeMultiplicity = 1 := by
  refine le_antisymm ((A.dynkinEdgeMultiplicity_le_iff le_rfl).2 fun i j hij => ?_)
    (le_max_left _ _)
  rcases h hij with h1 | h1 <;> rcases h hij.symm with h2 | h2 <;> simp [h1, h2]

/-- For an integer matrix with non-positive off-diagonal entries whose zero pattern is symmetric
(as for a generalised Cartan matrix), the edge multiplicity is `1` exactly when the matrix is
simply laced.
Catalogue: qt-not-dynkin-diagram-edge-multiplicity-m. -/
theorem dynkinEdgeMultiplicity_eq_one_iff_isSimplyLaced {A : Matrix ι ι ℤ}
    (hneg : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 → A j i = 0) :
    A.dynkinEdgeMultiplicity = 1 ↔ A.IsSimplyLaced := by
  refine ⟨fun h i j hij => ?_, dynkinEdgeMultiplicity_eq_one_of_isSimplyLaced⟩
  have hle := (A.dynkinEdgeMultiplicity_le_iff le_rfl).1 h.le i j hij
  rcases eq_or_ne (A i j) 0 with h0 | h0
  · exact Or.inl h0
  · have h1 : A j i ≠ 0 := fun h' => h0 (hzero j i h')
    have a := hneg i j hij
    have b := hneg j i hij.symm
    right
    have a' : A i j ≤ -1 := by omega
    have b' : A j i ≤ -1 := by omega
    push_cast at hle
    nlinarith

/-- If the off-diagonal entries of `A` are non-positive and `dynkinEdgeMultiplicity A ≤ 3`, every
product `A i j * A j i` with `i ≠ j` lies in `{0, 1, 2, 3}`.
Catalogue: qt-not-dynkin-diagram-edge-multiplicity-m. -/
theorem mul_mem_of_dynkinEdgeMultiplicity_le_three {A : Matrix ι ι ℤ}
    (hneg : ∀ i j, i ≠ j → A i j ≤ 0) (h3 : A.dynkinEdgeMultiplicity ≤ 3) {i j : ι}
    (hij : i ≠ j) : A i j * A j i ∈ ({0, 1, 2, 3} : Finset ℤ) := by
  have hle := (A.dynkinEdgeMultiplicity_le_iff (by norm_num)).1 h3 i j hij
  have a := hneg i j hij
  have b := hneg j i hij.symm
  have h0 : 0 ≤ A i j * A j i := mul_nonneg_of_nonpos_of_nonpos a b
  push_cast at hle
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The Cartan matrix `A n` (type `A_{n-1}`) has edge multiplicity `1`.
Catalogue: qt-not-dynkin-diagram-edge-multiplicity-m. -/
theorem dynkinEdgeMultiplicity_cartanA (n : ℕ) : (CartanMatrix.A n).dynkinEdgeMultiplicity = 1 :=
  dynkinEdgeMultiplicity_eq_one_of_isSimplyLaced (CartanMatrix.isSimplyLaced_A n)

/-- The Cartan matrix `D n` has edge multiplicity `1`.
Catalogue: qt-not-dynkin-diagram-edge-multiplicity-m. -/
theorem dynkinEdgeMultiplicity_cartanD (n : ℕ) : (CartanMatrix.D n).dynkinEdgeMultiplicity = 1 :=
  dynkinEdgeMultiplicity_eq_one_of_isSimplyLaced (CartanMatrix.isSimplyLaced_D n)

/-- The Cartan matrix `E₆` has edge multiplicity `1`.
Catalogue: qt-not-dynkin-diagram-edge-multiplicity-m. -/
theorem dynkinEdgeMultiplicity_cartanE₆ : CartanMatrix.E₆.dynkinEdgeMultiplicity = 1 :=
  dynkinEdgeMultiplicity_eq_one_of_isSimplyLaced CartanMatrix.isSimplyLaced_E₆

/-- The Cartan matrix `E₇` has edge multiplicity `1`.
Catalogue: qt-not-dynkin-diagram-edge-multiplicity-m. -/
theorem dynkinEdgeMultiplicity_cartanE₇ : CartanMatrix.E₇.dynkinEdgeMultiplicity = 1 :=
  dynkinEdgeMultiplicity_eq_one_of_isSimplyLaced CartanMatrix.isSimplyLaced_E₇

/-- The Cartan matrix `E₈` has edge multiplicity `1`.
Catalogue: qt-not-dynkin-diagram-edge-multiplicity-m. -/
theorem dynkinEdgeMultiplicity_cartanE₈ : CartanMatrix.E₈.dynkinEdgeMultiplicity = 1 :=
  dynkinEdgeMultiplicity_eq_one_of_isSimplyLaced CartanMatrix.isSimplyLaced_E₈

/-- The Cartan matrix `B n` (type `B_n`) has edge multiplicity `2` for `n ≥ 2`.
Catalogue: qt-not-dynkin-diagram-edge-multiplicity-m. -/
theorem dynkinEdgeMultiplicity_cartanB {n : ℕ} (hn : 2 ≤ n) :
    (CartanMatrix.B n).dynkinEdgeMultiplicity = 2 := by
  refine dynkinEdgeMultiplicity_eq_of _ (by norm_num) (fun i j hij => ?_) ?_
  · have hij' : i.val ≠ j.val := Fin.val_ne_of_ne hij
    simp only [CartanMatrix.B, Matrix.of_apply]
    split_ifs <;> omega
  · refine ⟨⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩, fun h => by simp at h; omega, ?_⟩
    simp only [CartanMatrix.B, Matrix.of_apply, Fin.mk.injEq]
    split_ifs <;> omega

/-- The Cartan matrix `C n` (type `C_n`) has edge multiplicity `2` for `n ≥ 2`.
Catalogue: qt-not-dynkin-diagram-edge-multiplicity-m. -/
theorem dynkinEdgeMultiplicity_cartanC {n : ℕ} (hn : 2 ≤ n) :
    (CartanMatrix.C n).dynkinEdgeMultiplicity = 2 := by
  refine dynkinEdgeMultiplicity_eq_of _ (by norm_num) (fun i j hij => ?_) ?_
  · have hij' : i.val ≠ j.val := Fin.val_ne_of_ne hij
    simp only [CartanMatrix.C, Matrix.of_apply]
    split_ifs <;> omega
  · refine ⟨⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩, fun h => by simp at h; omega, ?_⟩
    simp only [CartanMatrix.C, Matrix.of_apply, Fin.mk.injEq]
    split_ifs <;> omega

/-- For every Cartan matrix of Mathlib (`A n`, `B n`, `C n`, `D n`, `E₆`, `E₇`, `E₈`, `F₄`, `G₂`),
each product `A i j * A j i` with `i ≠ j` lies in `{0, 1, 2, 3}`: here the cases `B n`, `C n`.
Catalogue: qt-not-dynkin-diagram-edge-multiplicity-m. -/
theorem cartanB_mul_mem (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    CartanMatrix.B n i j * CartanMatrix.B n j i ∈ ({0, 1, 2, 3} : Finset ℤ) := by
  have hij' : i.val ≠ j.val := Fin.val_ne_of_ne hij
  simp only [CartanMatrix.B, Matrix.of_apply, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> omega

/-- For the Cartan matrix `C n`, each product `A i j * A j i` with `i ≠ j` lies in
`{0, 1, 2, 3}`.
Catalogue: qt-not-dynkin-diagram-edge-multiplicity-m. -/
theorem cartanC_mul_mem (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    CartanMatrix.C n i j * CartanMatrix.C n j i ∈ ({0, 1, 2, 3} : Finset ℤ) := by
  have hij' : i.val ≠ j.val := Fin.val_ne_of_ne hij
  simp only [CartanMatrix.C, Matrix.of_apply, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> omega

omit [Fintype ι] [DecidableEq ι] in
/-- For a simply laced matrix (the Cartan matrices `A n`, `D n`, `E₆`, `E₇`, `E₈`), each product
`A i j * A j i` with `i ≠ j` lies in `{0, 1}`, hence in `{0, 1, 2, 3}`.
Catalogue: qt-not-dynkin-diagram-edge-multiplicity-m. -/
theorem mul_mem_of_isSimplyLaced {A : Matrix ι ι ℤ} (h : A.IsSimplyLaced) {i j : ι}
    (hij : i ≠ j) : A i j * A j i ∈ ({0, 1} : Finset ℤ) := by
  rcases h hij with h1 | h1 <;> rcases h hij.symm with h2 | h2 <;> simp [h1, h2]

/-- For the Cartan matrix `F₄`, each product `A i j * A j i` with `i ≠ j` lies in
`{0, 1, 2, 3}`.
Catalogue: qt-not-dynkin-diagram-edge-multiplicity-m. -/
theorem cartanF₄_mul_mem {i j : Fin 4} (hij : i ≠ j) :
    CartanMatrix.F₄ i j * CartanMatrix.F₄ j i ∈ ({0, 1, 2, 3} : Finset ℤ) :=
  mul_mem_of_dynkinEdgeMultiplicity_le_three CartanMatrix.F₄_off_diag_nonpos (by decide) hij

/-- For the Cartan matrix `G₂`, each product `A i j * A j i` with `i ≠ j` lies in
`{0, 1, 2, 3}`.
Catalogue: qt-not-dynkin-diagram-edge-multiplicity-m. -/
theorem cartanG₂_mul_mem {i j : Fin 2} (hij : i ≠ j) :
    CartanMatrix.G₂ i j * CartanMatrix.G₂ j i ∈ ({0, 1, 2, 3} : Finset ℤ) :=
  mul_mem_of_dynkinEdgeMultiplicity_le_three CartanMatrix.G₂_off_diag_nonpos (by decide) hij

end Matrix
