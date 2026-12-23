/-
Tests for the elements of Aiston and Morton.
-/
import Canon.Homfly.AistonMorton
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Hecke.SkeinSymmetrizer
import Canon.Lemmas.Homfly.AistonMorton
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Tests for the elements of Aiston and Morton

* a row of cells gives the symmetriser `∑ (x⁻¹ s) ^ ℓ(π) ω_π` and a column the antisymmetriser
  `∑ (-(x s)⁻¹) ^ ℓ(π) ω_π`; each is central, every crossing being `x s`, resp. `-x s⁻¹`, on it,
  and a row squares to `s ^ (n choose 2) [n]!` times itself;
* the element absorbs the crossings within rows on one side and those within columns, moved to
  the strands of their cells, on the other;
* in the skein algebra, for transcendental `s`, the element squares to a non-zero multiple of
  itself, elements of different diagrams multiply to zero, and `e H e` lies in the line of `e`;
* the hook `(2, 1)` has the scalar `s ^ 2 + 1 + s⁻²`, the product over its hooks;
* at `x = s = 1` the elements of a row and of `(3, 1)` are classical symmetrisers;
* the braid of a permutation is the product along any of its shortest words, so no choice enters.
-/

namespace Homfly.AistonMortonSanity

open YoungDiagram Equiv Finset

variable {R : Type*} [CommRing R]

/-- The reading along rows is the increasing enumeration of the cells. -/
theorem readingEquiv_eq {μ : YoungDiagram} {n : ℕ} (h : μ.cells.card = n) (f : Fin n → ℕ × ℕ)
    (hf : ∀ a, f a ∈ μ) (hmono : StrictMono fun a => toLex (f a)) (a : Fin n) :
    ofLex (μ.readingEquiv h a : ℕ ×ₗ ℕ) = f a := by
  have key := Finset.orderEmbOfFin_unique ((Finset.card_map _).trans h)
    (s := μ.cells.map toLex.toEmbedding) (f := fun a => toLex (f a))
    (fun a => by simpa using hf a) hmono
  rw [readingEquiv, Finset.coe_orderIsoOfFin_apply, ← key]
  rfl

/-- When the reading along columns lists the cells in the same order as that along rows, the
transposing permutation is the identity. -/
theorem transposeReading_eq_one {μ : YoungDiagram} {n : ℕ} (h : μ.cells.card = n)
    (hmono : StrictMono fun a => toLex (ofLex (μ.readingEquiv h a : ℕ ×ₗ ℕ)).swap) :
    μ.transposeReading h = 1 := by
  have key := readingEquiv_eq ((card_cells_transpose μ).trans h)
    (fun a => (ofLex (μ.readingEquiv h a : ℕ ×ₗ ℕ)).swap) (fun a => by
      have := (μ.readingEquiv h a).2
      simp only [Finset.mem_map_equiv] at this
      simpa [mem_transpose] using this) hmono
  ext a
  have := readingCell_transposeReading μ h a
  simp only [readingCell] at this
  rw [← key] at this
  have h2 := (μ.transpose.readingEquiv ((card_cells_transpose μ).trans h)).injective
    (Subtype.ext (ofLex.injective this))
  rw [h2, Equiv.Perm.one_apply]

/-- The braid of the identity is trivial. -/
theorem positivePermBraid_one {n : ℕ} :
    Hecke.positivePermBraid (1 : Perm (Fin n)) = 1 := by
  cases n with
  | zero => rfl
  | succ m => exact Garside.Perm.permBraid_one (Braid.braidRel_σ m)

/-- The braid of a permutation is the product of the generators along every word of least length
that writes it, whichever word is chosen. -/
theorem positivePermBraid_eq_prod {m : ℕ} (π : Perm (Fin (m + 1))) (w : List (Fin m))
    (hw : (w.map fun i => Equiv.swap i.castSucc i.succ).prod = π)
    (hl : w.length = Garside.Perm.invCount π) :
    Hecke.positivePermBraid π = (w.map fun i : Fin m => Braid.BraidGroup.σ (n := m + 1) i).prod := by
  subst hw
  exact Garside.Perm.permBraid_wordPerm (Braid.braidRel_σ m) hl.symm

open scoped Classical in
/-- Whatever words of least length are picked for the permutations, the element is the same
product of their braids: the choice of a word inside the definition does not enter. -/
theorem aistonMortonElement_eq_of_words (x s : Rˣ) (μ : YoungDiagram)
    (W : Perm (Fin μ.cells.card) → Braid.BraidGroup μ.cells.card)
    (hW : ∀ π, ∃ w : List (Fin (μ.cells.card - 1)),
      (w.map fun (i : Fin (μ.cells.card - 1)) => Equiv.swap (⟨i, by omega⟩ : Fin μ.cells.card)
        ⟨i + 1, by omega⟩).prod = π ∧
        w.length = Garside.Perm.invCount π ∧
          W π = (w.map fun i => Braid.BraidGroup.σ (n := μ.cells.card) i).prod) :
    let o : Braid.BraidGroup μ.cells.card →* SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) _ :=
      SkeinAlgebra.ofBraid _ _
    let β := W (μ.transposeReading rfl)
    aistonMortonElement x s μ = o β⁻¹ *
      (∑ π ∈ Finset.univ.filter (fun π => π ∈ μ.transpose.rowStabilizer
        (card_cells_transpose μ)), (-(↑(x * s)⁻¹ : R)) ^ Garside.Perm.invCount π • o (W π)) *
      o β * ∑ π ∈ Finset.univ.filter (fun π => π ∈ μ.rowStabilizer rfl),
        (↑(x⁻¹ * s) : R) ^ Garside.Perm.invCount π • o (W π) := by
  intro o β
  have key : ∀ (n : ℕ) (π : Perm (Fin n)) (w : List (Fin (n - 1))),
      (w.map fun (i : Fin (n - 1)) => Equiv.swap (⟨i, by omega⟩ : Fin n)
        ⟨i + 1, by omega⟩).prod = π →
      w.length = Garside.Perm.invCount π →
      Hecke.positivePermBraid π = (w.map fun i => Braid.BraidGroup.σ (n := n) i).prod := by
    rintro (_ | m) π w hw hl
    · cases w with
      | nil => rfl
      | cons a _ => exact a.elim0
    · exact positivePermBraid_eq_prod π w hw hl
  have hW' : W = fun π => Hecke.positivePermBraid π := funext fun π => by
    obtain ⟨w, hw, hl, e⟩ := hW π
    rw [e, key _ π w hw hl]
  have hs : ∀ (b : Braid.BraidGroup μ.cells.card) (c : R),
      RingQuot.mkAlgHom R (skeinRel R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) μ.cells.card)
        (MonoidAlgebra.single b c) = c • o b := fun b c => by
    rw [show MonoidAlgebra.single b c = c • MonoidAlgebra.of R _ b by simp, map_smul]
    rfl
  rw [aistonMortonElement, aistonMortonSum]
  simp only [β, hW', rowSum, map_mul, map_sum, hs, one_smul]
  congr!

/-- A diagram with a single row gives the symmetriser of Lukac on all strands. -/
theorem aistonMortonSum_row (x s : Rˣ) (μ : YoungDiagram) (hμ : μ.rowLen 1 = 0) :
    aistonMortonSum x s μ = ∑ π : Perm (Fin μ.cells.card),
      MonoidAlgebra.single (Hecke.positivePermBraid π)
        ((↑(x⁻¹ * s) : R) ^ Garside.Perm.invCount π) := by
  classical
  have h0 : ∀ c : ℕ × ℕ, c ∈ μ → c.1 = 0 := fun c hc => by
    by_contra hne
    have h1 : (1, 0) ∈ μ := μ.up_left_mem (Nat.pos_of_ne_zero hne) (Nat.zero_le _) hc
    have := mem_iff_lt_rowLen.1 h1
    omega
  have h1 : ∀ a, (ofLex (μ.readingEquiv rfl a : ℕ ×ₗ ℕ)).1 = 0 := fun a => h0 _ (by
    simpa using (μ.readingEquiv (rfl : μ.cells.card = μ.cells.card) a).2)
  have hβ : μ.transposeReading rfl = 1 := transposeReading_eq_one rfl fun a b hab => by
    rcases Prod.Lex.toLex_lt_toLex.1 ((μ.readingEquiv rfl).strictMono hab) with h | ⟨-, h⟩
    · exact absurd ((h1 _).trans (h1 _).symm) h.ne
    · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
  have hA : rowSum ((↑(x⁻¹ * s) : R)) μ (rfl : μ.cells.card = μ.cells.card) =
      ∑ π : Perm (Fin μ.cells.card), MonoidAlgebra.single (Hecke.positivePermBraid π)
        ((↑(x⁻¹ * s) : R) ^ Garside.Perm.invCount π) := by
    rw [rowSum, Finset.filter_true_of_mem fun π _ a => (h1 _).trans (h1 _).symm]
  have hB : rowSum (-(↑(x * s)⁻¹ : R)) μ.transpose (card_cells_transpose μ) = 1 := by
    have e : Finset.univ.filter (fun π => π ∈ μ.transpose.rowStabilizer
        (card_cells_transpose μ)) = {1} := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hπ => Equiv.ext fun a => ?_, fun hπ => hπ ▸ one_mem _⟩
      refine (μ.transpose.readingEquiv (card_cells_transpose μ)).injective
        (Subtype.ext (ofLex.injective (Prod.ext (hπ a) ?_)))
      have hc : ∀ b, (ofLex (μ.transpose.readingEquiv (card_cells_transpose μ) b : ℕ ×ₗ ℕ)).2
          = 0 := fun b => h0 (ofLex _ : ℕ × ℕ).swap (by
        simpa [mem_transpose] using (μ.transpose.readingEquiv (card_cells_transpose μ) b).2)
      exact (hc _).trans (hc _).symm
    rw [rowSum, e, Finset.sum_singleton, positivePermBraid_one, Garside.Perm.invCount_one,
      pow_zero]
    rfl
  rw [aistonMortonSum, hβ, hA, hB, positivePermBraid_one, inv_one]
  simp [← MonoidAlgebra.one_def]

/-- A diagram with a single column gives the antisymmetriser on all strands. -/
theorem aistonMortonSum_column (x s : Rˣ) (μ : YoungDiagram) (hμ : μ.colLen 1 = 0) :
    aistonMortonSum x s μ = ∑ π : Perm (Fin μ.cells.card),
      MonoidAlgebra.single (Hecke.positivePermBraid π)
        ((-(↑(x * s)⁻¹ : R)) ^ Garside.Perm.invCount π) := by
  classical
  have h0 : ∀ c : ℕ × ℕ, c ∈ μ → c.2 = 0 := fun c hc => by
    by_contra hne
    have h1 : (0, 1) ∈ μ := μ.up_left_mem (Nat.zero_le _) (Nat.pos_of_ne_zero hne) hc
    have := mem_iff_lt_colLen.1 h1
    omega
  have h1 : ∀ a, (ofLex (μ.readingEquiv rfl a : ℕ ×ₗ ℕ)).2 = 0 := fun a => h0 _ (by
    simpa using (μ.readingEquiv (rfl : μ.cells.card = μ.cells.card) a).2)
  have hβ : μ.transposeReading rfl = 1 := transposeReading_eq_one rfl fun a b hab => by
    rcases Prod.Lex.toLex_lt_toLex.1 ((μ.readingEquiv rfl).strictMono hab) with h | ⟨-, h⟩
    · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨(h1 _).trans (h1 _).symm, h⟩)
    · exact absurd ((h1 _).trans (h1 _).symm) h.ne
  have hA : rowSum ((↑(x⁻¹ * s) : R)) μ (rfl : μ.cells.card = μ.cells.card) = 1 := by
    have e : Finset.univ.filter (fun π => π ∈ μ.rowStabilizer
        (rfl : μ.cells.card = μ.cells.card)) = {1} := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hπ => Equiv.ext fun a => ?_, fun hπ => hπ ▸ one_mem _⟩
      exact (μ.readingEquiv rfl).injective
        (Subtype.ext (ofLex.injective (Prod.ext (hπ a) ((h1 _).trans (h1 _).symm))))
    rw [rowSum, e, Finset.sum_singleton, positivePermBraid_one, Garside.Perm.invCount_one,
      pow_zero]
    rfl
  have hB : rowSum (-(↑(x * s)⁻¹ : R)) μ.transpose (card_cells_transpose μ) =
      ∑ π : Perm (Fin μ.cells.card), MonoidAlgebra.single (Hecke.positivePermBraid π)
        ((-(↑(x * s)⁻¹ : R)) ^ Garside.Perm.invCount π) := by
    have hc : ∀ b, (ofLex (μ.transpose.readingEquiv (card_cells_transpose μ) b : ℕ ×ₗ ℕ)).1
        = 0 := fun b => h0 (ofLex _ : ℕ × ℕ).swap (by
      simpa [mem_transpose] using (μ.transpose.readingEquiv (card_cells_transpose μ) b).2)
    rw [rowSum, Finset.filter_true_of_mem fun π _ a => (hc _).trans (hc _).symm]
  rw [aistonMortonSum, hβ, hA, hB, positivePermBraid_one, inv_one]
  simp [← MonoidAlgebra.one_def]

/-- The hook `(2, 1)`: the reading along rows is `(0,0), (0,1), (1,0)` and that along columns
`(0,0), (1,0), (0,1)`, so `β = σ₂` and the element is `σ₂⁻¹ (1 + d σ₁) σ₂ (1 + c σ₁)`. -/
theorem aistonMortonSum_hook (x s : Rˣ) :
    (aistonMortonSum x s (ofRowLens [2, 1] (by decide)) :
        MonoidAlgebra R (Braid.BraidGroup 3)) =
      MonoidAlgebra.single (Braid.BraidGroup.σ (n := 3) 1)⁻¹ 1 *
        (1 + MonoidAlgebra.single (Braid.BraidGroup.σ (n := 3) 0) (-(↑(x * s)⁻¹ : R))) *
        MonoidAlgebra.single (Braid.BraidGroup.σ (n := 3) 1) 1 *
        (1 + MonoidAlgebra.single (Braid.BraidGroup.σ (n := 3) 0) (↑(x⁻¹ * s) : R)) := by
  classical
  set μ := ofRowLens [2, 1] (by decide) with hμ
  have h3 : μ.cells.card = 3 := rfl
  have h3' : μ.transpose.cells.card = 3 := (card_cells_transpose μ).trans h3
  have hr : ∀ a : Fin 3, ofLex (μ.readingEquiv h3 a : ℕ ×ₗ ℕ) =
      ![(0, 0), (0, 1), (1, 0)] a := fun a => by
    refine readingEquiv_eq _ _ (fun a => by fin_cases a <;> simp [hμ, mem_ofRowLens]) ?_ a
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [Prod.Lex.toLex_lt_toLex]
  have hc : ∀ a : Fin 3, ofLex (μ.transpose.readingEquiv h3' a : ℕ ×ₗ ℕ) =
      ![(0, 0), (0, 1), (1, 0)] a := fun a => by
    refine readingEquiv_eq _ _
      (fun a => by fin_cases a <;> simp [hμ, mem_ofRowLens, mem_transpose]) ?_ a
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [Prod.Lex.toLex_lt_toLex]
  have hβ : μ.transposeReading h3 = Equiv.swap 1 2 := by
    ext a
    have h := readingCell_transposeReading μ h3 a
    simp only [readingCell] at h
    rw [hr, hc] at h
    generalize μ.transposeReading h3 a = b at h
    fin_cases a <;> fin_cases b <;> simp_all <;> decide
  have e : ∀ π : Perm (Fin 3), (∀ a, (![(0, 0), (0, 1), (1, 0)] (π a) : ℕ × ℕ).1 =
      (![(0, 0), (0, 1), (1, 0)] a : ℕ × ℕ).1) ↔ π = 1 ∨ π = Equiv.swap 0 1 := by decide
  have hA : ∀ (c : R), rowSum c μ h3 =
      1 + MonoidAlgebra.single (Braid.BraidGroup.σ (n := 3) 0) c := fun c => by
    have f : Finset.univ.filter (fun π : Perm (Fin 3) => π ∈ μ.rowStabilizer h3) =
        {1, Equiv.swap 0 1} := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact Iff.trans (forall_congr' fun a => by rw [hr, hr]) (e π)
    simp only [rowSum]
    rw [f, Finset.sum_pair (by decide), positivePermBraid_one, Garside.Perm.invCount_one,
      pow_zero, show Hecke.positivePermBraid (Equiv.swap (0 : Fin 3) 1) =
        Braid.BraidGroup.σ (n := 3) 0 from Garside.Perm.permBraid_adjSwap (Braid.braidRel_σ 2) 0,
      show Garside.Perm.invCount (Equiv.swap (0 : Fin 3) 1) = 1 by decide, pow_one]
    rfl
  have hB : ∀ (c : R), rowSum c μ.transpose h3' =
      1 + MonoidAlgebra.single (Braid.BraidGroup.σ (n := 3) 0) c := fun c => by
    have f : Finset.univ.filter (fun π : Perm (Fin 3) =>
        π ∈ μ.transpose.rowStabilizer h3') = {1, Equiv.swap 0 1} := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact Iff.trans (forall_congr' fun a => by rw [hc, hc]) (e π)
    simp only [rowSum]
    rw [f, Finset.sum_pair (by decide), positivePermBraid_one, Garside.Perm.invCount_one,
      pow_zero, show Hecke.positivePermBraid (Equiv.swap (0 : Fin 3) 1) =
        Braid.BraidGroup.σ (n := 3) 0 from Garside.Perm.permBraid_adjSwap (Braid.braidRel_σ 2) 0,
      show Garside.Perm.invCount (Equiv.swap (0 : Fin 3) 1) = 1 by decide, pow_one]
    rfl
  have gen : ∀ (n : ℕ) (h : μ.cells.card = n), HEq (aistonMortonSum x s μ)
      (MonoidAlgebra.single (Hecke.positivePermBraid (μ.transposeReading h))⁻¹ (1 : R) *
        rowSum (-(↑(x * s)⁻¹ : R)) μ.transpose ((card_cells_transpose μ).trans h) *
        MonoidAlgebra.single (Hecke.positivePermBraid (μ.transposeReading h)) (1 : R) *
        rowSum ((↑(x⁻¹ * s) : R)) μ h) := by
    rintro n rfl
    exact HEq.rfl
  have key := gen 3 h3
  rw [hβ, hA, hB, show Hecke.positivePermBraid (Equiv.swap (1 : Fin 3) 2) =
    Braid.BraidGroup.σ (n := 3) 1 from Garside.Perm.permBraid_adjSwap (Braid.braidRel_σ 2) 1] at key
  exact eq_of_heq key

/-- For `(3, 1)` the braid `β` is `σ₂ σ₃`, not its reverse: it carries the numbers along the
columns to those along the rows by a three cycle, which is no involution. -/
theorem aistonMortonSum_threeOne (x s : Rˣ) :
    let μ : YoungDiagram := ofRowLens [3, 1] (by decide)
    (aistonMortonSum x s μ : MonoidAlgebra R (Braid.BraidGroup 4)) =
      MonoidAlgebra.single (Braid.BraidGroup.σ (n := 4) 1 * Braid.BraidGroup.σ (n := 4) 2)⁻¹ 1 *
        rowSum (-(↑(x * s)⁻¹ : R)) μ.transpose (n := 4) (by decide) *
        MonoidAlgebra.single (Braid.BraidGroup.σ (n := 4) 1 * Braid.BraidGroup.σ (n := 4) 2) 1 *
        rowSum ((↑(x⁻¹ * s) : R)) μ (n := 4) rfl := by
  intro μ
  have h4 : μ.cells.card = 4 := rfl
  have h4' : μ.transpose.cells.card = 4 := (card_cells_transpose μ).trans h4
  have hr : ∀ a : Fin 4, ofLex (μ.readingEquiv h4 a : ℕ ×ₗ ℕ) =
      ![(0, 0), (0, 1), (0, 2), (1, 0)] a := fun a => by
    refine readingEquiv_eq _ _ (fun a => by fin_cases a <;> simp [μ, mem_ofRowLens]) ?_ a
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [Prod.Lex.toLex_lt_toLex]
  have hc : ∀ a : Fin 4, ofLex (μ.transpose.readingEquiv h4' a : ℕ ×ₗ ℕ) =
      ![(0, 0), (0, 1), (1, 0), (2, 0)] a := fun a => by
    refine readingEquiv_eq _ _
      (fun a => by fin_cases a <;> simp [μ, mem_ofRowLens, mem_transpose]) ?_ a
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [Prod.Lex.toLex_lt_toLex]
  have hβ : Hecke.positivePermBraid (μ.transposeReading h4) =
      Braid.BraidGroup.σ (n := 4) 1 * Braid.BraidGroup.σ (n := 4) 2 := by
    have hπ : ([(1 : Fin 3), 2].map fun i => Equiv.swap i.castSucc i.succ).prod =
        μ.transposeReading h4 := by
      ext a
      have h := readingCell_transposeReading μ h4 a
      simp only [readingCell] at h
      rw [hr, hc] at h
      generalize μ.transposeReading h4 a = b at h ⊢
      fin_cases a <;> fin_cases b <;> simp_all <;> decide
    rw [positivePermBraid_eq_prod _ [(1 : Fin 3), 2] hπ (by rw [← hπ]; decide)]
    simp
  have gen : ∀ (n : ℕ) (h : μ.cells.card = n), HEq (aistonMortonSum x s μ)
      (MonoidAlgebra.single (Hecke.positivePermBraid (μ.transposeReading h))⁻¹ (1 : R) *
        rowSum (-(↑(x * s)⁻¹ : R)) μ.transpose ((card_cells_transpose μ).trans h) *
        MonoidAlgebra.single (Hecke.positivePermBraid (μ.transposeReading h)) (1 : R) *
        rowSum ((↑(x⁻¹ * s) : R)) μ h) := by
    rintro n rfl
    exact HEq.rfl
  have key := gen 4 h4
  rw [hβ] at key
  exact eq_of_heq key

/-- The map to the skein algebra is the linear extension of the classes of the braids. -/
theorem braidSkeinClass_eq_mkAlgHom {K : Type*} [CommRing K] (t z : K) (n : ℕ) :
    braidSkeinClass t z n = RingQuot.mkAlgHom K (skeinRel K t z n) :=
  (MonoidAlgebra.lift K (SkeinAlgebra K t z n) _).apply_symm_apply (RingQuot.mkAlgHom K _)

/-- In the skein algebra, the diagram of a single row gives `∑ (x⁻¹ s) ^ ℓ(π) ω_π`. -/
theorem aistonMortonElement_row (x s : Rˣ) (μ : YoungDiagram) (hμ : μ.rowLen 1 = 0) :
    aistonMortonElement x s μ = ∑ π : Perm (Fin μ.cells.card),
      ((↑(x⁻¹ * s) : R) ^ Garside.Perm.invCount π) •
        SkeinAlgebra.ofBraid (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) (Hecke.positivePermBraid π) := by
  rw [aistonMortonElement, aistonMortonSum_row x s μ hμ]
  refine (map_sum (RingQuot.mkAlgHom R _) _ _).trans (Finset.sum_congr rfl fun π _ => ?_)
  rw [show MonoidAlgebra.single (Hecke.positivePermBraid π)
      ((↑(x⁻¹ * s) : R) ^ Garside.Perm.invCount π) = ((↑(x⁻¹ * s) : R) ^ Garside.Perm.invCount π) •
      MonoidAlgebra.of R _ (Hecke.positivePermBraid π) by simp, map_smul]
  rfl

/-- In the skein algebra the hook `(2, 1)` gives `σ₂⁻¹ (1 - (x s)⁻¹ σ₁) σ₂ (1 + x⁻¹ s σ₁)`. -/
theorem aistonMortonElement_hook (x s : Rˣ) :
    let b := SkeinAlgebra.ofBraid (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) (k := 3)
    (aistonMortonElement x s (ofRowLens [2, 1] (by decide)) :
        SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) 3) =
      b (Braid.BraidGroup.σ (n := 3) 1)⁻¹ *
        (1 + (-(↑(x * s)⁻¹ : R)) • b (Braid.BraidGroup.σ (n := 3) 0)) *
        b (Braid.BraidGroup.σ (n := 3) 1) *
        (1 + (↑(x⁻¹ * s) : R) • b (Braid.BraidGroup.σ (n := 3) 0)) := by
  intro b
  let m : MonoidAlgebra R (Braid.BraidGroup 3) →ₐ[R]
      SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) 3 :=
    RingQuot.mkAlgHom R (skeinRel R (↑x⁻¹ : R) ((s : R) - (↑s⁻¹ : R)) 3)
  have key : ∀ (g : Braid.BraidGroup 3) (c : R), m (MonoidAlgebra.single g c) = c • b g :=
    fun g c => by
      rw [show MonoidAlgebra.single g c = c • MonoidAlgebra.of R _ g by simp, map_smul]
      rfl
  have expand : ∀ (g h k : Braid.BraidGroup 3) (c d : R),
      m (MonoidAlgebra.single g 1 * (1 + MonoidAlgebra.single h c) * MonoidAlgebra.single k 1 *
          (1 + MonoidAlgebra.single h d)) = b g * (1 + c • b h) * b k * (1 + d • b h) :=
    fun g h k c d => by simp only [map_mul, map_add, map_one, key, one_smul]
  exact (congrArg m (aistonMortonSum_hook x s)).trans (expand _ _ _ _ _)

/-- In the skein algebra a diagram of a single column gives `∑ (-(x s)⁻¹) ^ ℓ(π) ω_π`. -/
theorem aistonMortonElement_column (x s : Rˣ) (μ : YoungDiagram) (hμ : μ.colLen 1 = 0) :
    aistonMortonElement x s μ = ∑ π : Perm (Fin μ.cells.card),
      ((-(↑(x * s)⁻¹ : R)) ^ Garside.Perm.invCount π) •
        SkeinAlgebra.ofBraid (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) (Hecke.positivePermBraid π) := by
  rw [aistonMortonElement, aistonMortonSum_column x s μ hμ]
  refine (map_sum (RingQuot.mkAlgHom R _) _ _).trans (Finset.sum_congr rfl fun π _ => ?_)
  rw [show MonoidAlgebra.single (Hecke.positivePermBraid π)
      ((-(↑(x * s)⁻¹ : R)) ^ Garside.Perm.invCount π) =
      ((-(↑(x * s)⁻¹ : R)) ^ Garside.Perm.invCount π) •
      MonoidAlgebra.of R _ (Hecke.positivePermBraid π) by simp, map_smul]
  rfl

/-- In the skein algebra the element squares to a non-zero multiple of itself. -/
theorem aistonMortonElement_mul_self {K : Type*} [Field K] [CharZero K] (x s : Kˣ)
    (hs : Transcendental ℤ (s : K)) (μ : YoungDiagram) :
    aistonMortonElement x s μ ≠ 0 ∧ ∃ α : K, α ≠ 0 ∧
      aistonMortonElement x s μ * aistonMortonElement x s μ = α • aistonMortonElement x s μ := by
  have h := exists_smul_mul_self x s (rfl : (s : K) - ((s⁻¹ : Kˣ) : K) = _) hs μ
  rw [braidSkeinClass_eq_mkAlgHom] at h
  exact h

/-- In the skein algebra `x⁻¹σ` acts as `s` on the symmetriser of two strands:
`σ a₂ = x s a₂`. -/
theorem σ_mul_aistonMortonElement_two (x s : Rˣ) :
    let μ := ofRowLens [2] (by decide)
    let e : SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) 2 := aistonMortonElement x s μ
    SkeinAlgebra.ofBraid (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) (Braid.BraidGroup.σ (n := 2) 0) * e =
      (↑(x * s) : R) • e := by
  classical
  intro μ e
  have he : e = 1 + (↑(x⁻¹ * s) : R) •
      SkeinAlgebra.ofBraid (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) (Braid.BraidGroup.σ (n := 2) 0) := by
    have hl : μ.rowLen 1 = 0 := by
      by_contra hne
      have := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne)
      simp [μ, mem_ofRowLens] at this
    have key : ∀ c : R, (∑ π : Perm (Fin 2), (c ^ Garside.Perm.invCount π) •
        SkeinAlgebra.ofBraid (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) (Hecke.positivePermBraid π)) =
          1 + c • SkeinAlgebra.ofBraid (↑x⁻¹ : R) ((s : R) - ↑s⁻¹)
            (Braid.BraidGroup.σ (n := 2) 0) := fun c => by
      rw [show (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
        Finset.sum_pair (by decide), positivePermBraid_one, Garside.Perm.invCount_one, pow_zero,
        one_smul, map_one, show Hecke.positivePermBraid (Equiv.swap (0 : Fin 2) 1) =
          Braid.BraidGroup.σ (n := 2) 0 from Garside.Perm.permBraid_adjSwap (Braid.braidRel_σ 1) 0,
        show Garside.Perm.invCount (Equiv.swap (0 : Fin 2) 1) = 1 by decide, pow_one]
    exact (aistonMortonElement_row x s μ hl).trans (key _)
  rw [he, mul_add, mul_one, mul_smul_comm, SkeinAlgebra.σ_mul_self, smul_add, smul_smul,
    Algebra.algebraMap_eq_smul_one, smul_smul, smul_add, smul_smul]
  have h1 : ((x⁻¹ : Rˣ) : R) * (x : R) = 1 := Units.inv_mul x
  have h2 : (s : R) * ((s⁻¹ : Rˣ) : R) = 1 := Units.mul_inv s
  simp only [Units.val_mul]
  match_scalars
  · linear_combination ((s : R) * s - (s : R) * ((s⁻¹ : Rˣ) : R) - (s : R) * s) * h1 - h2
  · linear_combination ((s : R) * x) * h1

/-- In the skein algebra `x⁻¹σ` acts as `-s⁻¹` on the antisymmetriser of two strands:
`σ b₂ = -x s⁻¹ b₂`. -/
theorem σ_mul_aistonMortonElement_one_one (x s : Rˣ) :
    let μ := ofRowLens [1, 1] (by decide)
    let e : SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) 2 := aistonMortonElement x s μ
    SkeinAlgebra.ofBraid (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) (Braid.BraidGroup.σ (n := 2) 0) * e =
      (-↑(x * s⁻¹) : R) • e := by
  classical
  intro μ e
  have he : e = 1 + (-↑(x * s)⁻¹ : R) •
      SkeinAlgebra.ofBraid (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) (Braid.BraidGroup.σ (n := 2) 0) := by
    have hl : μ.colLen 1 = 0 := by
      by_contra hne
      have := mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne)
      simp [μ, mem_ofRowLens] at this
    have key : ∀ c : R, (∑ π : Perm (Fin 2), MonoidAlgebra.single (Hecke.positivePermBraid π)
        (c ^ Garside.Perm.invCount π)) =
          1 + c • MonoidAlgebra.of R _ (Braid.BraidGroup.σ (n := 2) 0) := fun c => by
      rw [show (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
        Finset.sum_pair (by decide), positivePermBraid_one, Garside.Perm.invCount_one, pow_zero,
        show Hecke.positivePermBraid (Equiv.swap (0 : Fin 2) 1) =
          Braid.BraidGroup.σ (n := 2) 0 from Garside.Perm.permBraid_adjSwap (Braid.braidRel_σ 1) 0,
        show Garside.Perm.invCount (Equiv.swap (0 : Fin 2) 1) = 1 by decide, pow_one]
      simp [MonoidAlgebra.one_def]
    refine (congrArg (RingQuot.mkAlgHom R _)
      ((aistonMortonSum_column x s μ hl).trans (key _))).trans ?_
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_one _) (map_smul _ _ _))
  rw [he, mul_add, mul_one, mul_smul_comm, SkeinAlgebra.σ_mul_self, smul_add, smul_smul,
    Algebra.algebraMap_eq_smul_one, smul_smul, smul_add, smul_smul]
  have h1 : ((x⁻¹ : Rˣ) : R) * (x : R) = 1 := Units.inv_mul x
  have h2 : (s : R) * ((s⁻¹ : Rˣ) : R) = 1 := Units.mul_inv s
  simp only [mul_inv_rev, Units.val_mul]
  match_scalars
  · linear_combination (((s⁻¹ : Rˣ) : R) * ((s⁻¹ : Rˣ) : R) - ((s⁻¹ : Rˣ) : R) * (s : R) - ((s⁻¹ : Rˣ) : R) * ((s⁻¹ : Rˣ) : R)) * h1 - h2
  · linear_combination (-(((s⁻¹ : Rˣ) : R) * x)) * h1

/-- The element for a diagram with a given number of cells, in the skein algebra. -/
noncomputable abbrev elementAt (x s : Rˣ) (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) :
    SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) n :=
  braidSkeinClass _ _ n (aistonMortonAt x s μ h)

/-- It is the element of the diagram. -/
theorem elementAt_self (x s : Rˣ) (μ : YoungDiagram) :
    elementAt x s μ (rfl : μ.cells.card = μ.cells.card) = aistonMortonElement x s μ := by
  rw [elementAt, aistonMortonAt_self, braidSkeinClass_eq_mkAlgHom]
  rfl

open HeckeAlgebraB HeckeAlgebraB.ContentRep in
/-- Two cells next to each other in a row absorb the crossing of their strands. -/
theorem rowSum_absorbs (x s : Rˣ) (ν : YoungDiagram) {m : ℕ} (h : ν.cells.card = m + 1)
    (i : Fin m) (hi : (readingCell ν h i.castSucc).1 = (readingCell ν h i.succ).1) :
    let z : R := (s : R) - ↑s⁻¹
    let σ := SkeinAlgebra.ofBraid (↑x⁻¹ : R) z (Braid.BraidGroup.σ (n := m + 1) i)
    let A := braidSkeinClass (↑x⁻¹ : R) z (m + 1) (rowSum (↑(x⁻¹ * s) : R) ν h)
    let B := braidSkeinClass (↑x⁻¹ : R) z (m + 1) (rowSum (-(↑(x * s)⁻¹ : R)) ν h)
    A * σ = (↑(x * s) : R) • A ∧ σ * A = (↑(x * s) : R) • A ∧
      B * σ = (-↑(x * s⁻¹) : R) • B ∧ σ * B = (-↑(x * s⁻¹) : R) • B := by
  intro z σ A B
  set φ := heckeToSkeinHom x s (rfl : z = z) (m + 1)
  let f : Fin (m + 1) → ℕ := fun a => (readingCell ν h a).1
  have hA : A = φ (Garside.Perm.stabSum (genT (s * s)) (1 : R) f) := by
    have e := braidSkeinClass_rowSum x s (rfl : z = z) 1 ν h
    rwa [one_mul] at e
  have hd : (-(↑(x * s)⁻¹ : R)) = -(↑(s * s)⁻¹ : R) * (↑(x⁻¹ * s) : R) := by
    rw [neg_mul, ← Units.val_mul, show (s * s)⁻¹ * (x⁻¹ * s) = (x * s)⁻¹ by
      rw [mul_inv, mul_inv, mul_comm x⁻¹ s, mul_assoc, inv_mul_cancel_left, mul_comm]]
  have hB : B = φ (Garside.Perm.stabSum (genT (s * s)) (-(↑(s * s)⁻¹ : R)) f) := by
    show braidSkeinClass _ z (m + 1) (rowSum (-(↑(x * s)⁻¹ : R)) ν h) = _
    rw [hd]
    exact braidSkeinClass_rowSum x s (rfl : z = z) _ ν h
  have hT : σ = (↑(x * s⁻¹) : R) • φ (genT (s * s) i) := by
    rw [genT, heckeToSkeinHom_T x s (rfl : z = z) (n := m + 1) i, smul_smul, ← Units.val_mul,
      show x * s⁻¹ * (x⁻¹ * s) = 1 by rw [mul_mul_mul_comm, mul_inv_cancel, inv_mul_cancel, one_mul],
      Units.val_one, one_smul]
  have hc1 : (1 : R) * 1 * ((s * s : Rˣ) : R) = 1 + 1 * (((s * s : Rˣ) : R) - 1) := by ring
  have hc2 : (-(↑(s * s)⁻¹ : R)) * -(↑(s * s)⁻¹ : R) * ((s * s : Rˣ) : R) =
      1 + -(↑(s * s)⁻¹ : R) * (((s * s : Rˣ) : R) - 1) := by
    linear_combination ((↑(s * s)⁻¹ : R) + 1) * Units.inv_mul (s * s)
  have e1 : (↑(x * s⁻¹) : R) * ((1 : R) * ((s * s : Rˣ) : R)) = ↑(x * s) := by
    rw [one_mul, ← Units.val_mul, mul_assoc x, inv_mul_cancel_left]
  have e2 : (↑(x * s⁻¹) : R) * (-(↑(s * s)⁻¹ : R) * ((s * s : Rˣ) : R)) = -↑(x * s⁻¹) := by
    rw [neg_mul, Units.inv_mul, mul_neg, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hA, hT, mul_smul_comm, ← map_mul, Garside.Perm.stabSum_mul_gen (braidRel_genT _)
      (genT_mul_self _) hc1 (i := i) hi, map_smul, smul_smul, e1]
  · rw [hA, hT, smul_mul_assoc, ← map_mul, Garside.Perm.gen_mul_stabSum (braidRel_genT _)
      (genT_mul_self _) hc1 (i := i) hi, map_smul, smul_smul, e1]
  · rw [hB, hT, mul_smul_comm, ← map_mul, Garside.Perm.stabSum_mul_gen (braidRel_genT _)
      (genT_mul_self _) hc2 (i := i) hi, map_smul, smul_smul, e2]
  · rw [hB, hT, smul_mul_assoc, ← map_mul, Garside.Perm.gen_mul_stabSum (braidRel_genT _)
      (genT_mul_self _) hc2 (i := i) hi, map_smul, smul_smul, e2]

/-- Swallowing: on the side of the symmetrisers the crossing of two neighbours in a row is `x s`,
and on the other side a crossing of two neighbours in a column, moved by `β`, is `-x s⁻¹`. -/
theorem elementAt_absorbs (x s : Rˣ) (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n)
    (i : Fin (n - 1)) :
    let o : Braid.BraidGroup n →* SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) n :=
      SkeinAlgebra.ofBraid _ _
    let β := Hecke.positivePermBraid (μ.transposeReading h)
    ((readingCell μ h ⟨i, by omega⟩).1 = (readingCell μ h ⟨i + 1, by omega⟩).1 →
        elementAt x s μ h * o (Braid.BraidGroup.σ i) = (↑(x * s) : R) • elementAt x s μ h) ∧
      ((readingCell μ.transpose ((card_cells_transpose μ).trans h) ⟨i, by omega⟩).1 =
          (readingCell μ.transpose ((card_cells_transpose μ).trans h) ⟨i + 1, by omega⟩).1 →
        o (β⁻¹ * Braid.BraidGroup.σ i * β) * elementAt x s μ h =
          (-↑(x * s⁻¹) : R) • elementAt x s μ h) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    intro o β
    have e : elementAt x s μ h = o β⁻¹ *
        braidSkeinClass _ _ (m + 1)
          (rowSum (-(↑(x * s)⁻¹ : R)) μ.transpose ((card_cells_transpose μ).trans h)) *
        o β * braidSkeinClass _ _ (m + 1) (rowSum (↑(x⁻¹ * s) : R) μ h) := by
      simp only [elementAt, aistonMortonAt, map_mul, braidSkeinClass_single, one_smul]
      rfl
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · rw [e, mul_assoc, (rowSum_absorbs x s μ h i hi).1, mul_smul_comm]
    · have h1 : o (β⁻¹ * Braid.BraidGroup.σ i * β) * o β⁻¹ =
          o β⁻¹ * o (Braid.BraidGroup.σ i) := by
        rw [← map_mul, mul_inv_cancel_right, map_mul]
      have h2 : o (Braid.BraidGroup.σ i) * braidSkeinClass _ _ (m + 1)
          (rowSum (-(↑(x * s)⁻¹ : R)) μ.transpose ((card_cells_transpose μ).trans h)) = _ :=
        (rowSum_absorbs x s μ.transpose _ i hi).2.2.2
      rw [e, ← mul_assoc, ← mul_assoc, ← mul_assoc, h1, mul_assoc (o β⁻¹), h2, mul_smul_comm,
        smul_mul_assoc, smul_mul_assoc]
      rfl

/-- The same for the element itself. -/
theorem swallows_row (x s : Rˣ) (μ : YoungDiagram) (i : Fin (μ.cells.card - 1))
    (hi : (readingCell μ rfl ⟨i, by omega⟩).1 = (readingCell μ rfl ⟨i + 1, by omega⟩).1) :
    aistonMortonElement x s μ *
        SkeinAlgebra.ofBraid (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) (Braid.BraidGroup.σ i) =
      (↑(x * s) : R) • aistonMortonElement x s μ := by
  rw [← elementAt_self]
  exact (elementAt_absorbs x s μ rfl i).1 hi

/-- A braid acting by scalars on generators acts by `c ^ ℓ` throughout: an element on which every
`σ i` is `c` spans a two-sided ideal of rank at most one. -/
theorem mul_eq_character_smul (x s : Rˣ) {n : ℕ} (c : Rˣ)
    (hc : (↑x⁻¹ : R) * c - (x : R) * ↑c⁻¹ = (s : R) - ↑s⁻¹)
    (e : SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) n)
    (hl : ∀ i, SkeinAlgebra.ofBraid (↑x⁻¹ : R) _ (Braid.BraidGroup.σ i) * e = (c : R) • e)
    (hr : ∀ i, e * SkeinAlgebra.ofBraid (↑x⁻¹ : R) _ (Braid.BraidGroup.σ i) = (c : R) • e) :
    ∃ φ : SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) n →ₐ[R] R,
      (∀ i, φ (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ i)) = c) ∧
        ∀ h, e * h = φ h • e ∧ h * e = φ h • e := by
  let f : Braid.BraidGroup n →* R := (Units.coeHom R).comp
    (Braid.BraidGroup.lift (fun _ => c) (fun _ _ _ => rfl) fun _ _ _ => rfl)
  have hf : ∀ i, f (Braid.BraidGroup.σ i) = c := fun i => by simp [f]
  let φ : SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) n →ₐ[R] R :=
    RingQuot.liftAlgHom R ⟨MonoidAlgebra.lift R R _ f, by
      rintro _ _ ⟨i, rfl, rfl⟩
      have e1 : f (Braid.BraidGroup.σ i)⁻¹ = ↑c⁻¹ := by simp [f]
      simp only [map_sub, map_smul, MonoidAlgebra.lift_of, Ring.inverse_unit, inv_inv, map_one,
        hf, e1, smul_eq_mul, mul_one]
      exact hc⟩
  have hφ : ∀ g, φ (SkeinAlgebra.ofBraid _ _ g) = f g := fun g =>
    (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (MonoidAlgebra.lift_of _ _)
  refine ⟨φ, fun i => (hφ _).trans (hf i), fun h => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, braidSkeinClass (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) n a = h := by
    rw [braidSkeinClass_eq_mkAlgHom]
    exact RingQuot.mkAlgHom_surjective R _ h
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, mul_add, add_mul, add_smul, ha.1, ha.2, hb.1, hb.2, and_self]
  | single g r =>
    rw [braidSkeinClass_single, map_smul, mul_smul_comm, smul_mul_assoc, smul_assoc]
    suffices e * SkeinAlgebra.ofBraid (↑x⁻¹ : R) _ g = f g • e ∧
        SkeinAlgebra.ofBraid (↑x⁻¹ : R) _ g * e = f g • e by
      rw [← hφ] at this
      exact ⟨congrArg (r • ·) this.1, congrArg (r • ·) this.2⟩
    have hg : g ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ (n := n))) := by
      rw [Braid.BraidGroup.closure_range_σ]; trivial
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      rw [hf]
      exact ⟨hr i, hl i⟩
    | one => simp
    | mul a b _ _ ha hb =>
      constructor
      · rw [map_mul, ← mul_assoc, ha.1, smul_mul_assoc, hb.1, smul_smul, map_mul]
      · rw [map_mul, mul_assoc, hb.2, mul_smul_comm, ha.2, smul_smul, map_mul, mul_comm]
    | inv a _ ha =>
      have hu : f a⁻¹ * f a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      have key : ∀ y : SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) n, f a • y = e →
          y = f a⁻¹ • e := fun y hy => by rw [← hy, smul_smul, hu, one_smul]
      constructor <;> refine key _ ?_
      · rw [← smul_mul_assoc, ← ha.1, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
      · rw [← mul_smul_comm, ← ha.2, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- Lemma 4.3 and `α_n`: the element of a row is central, every crossing is `x s` on it, and
its square is `s ^ (n choose 2) [n]!` times it. -/
theorem row_swallows (x s : Rˣ) (μ : YoungDiagram) (hμ : μ.rowLen 1 = 0) :
    (∃ φ : SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) μ.cells.card →ₐ[R] R,
      (∀ i, φ (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ i)) = ↑(x * s)) ∧
        ∀ h, aistonMortonElement x s μ * h = φ h • aistonMortonElement x s μ ∧
          h * aistonMortonElement x s μ = φ h • aistonMortonElement x s μ) ∧
      aistonMortonElement x s μ * aistonMortonElement x s μ =
        ((s : R) ^ μ.cells.card.choose 2 * QuantumGroup.qFactorial s μ.cells.card) •
          aistonMortonElement x s μ := by
  have h0 : ∀ a, (readingCell μ rfl a).1 = 0 := fun a => by
    by_contra hne
    have hm : readingCell μ rfl a ∈ μ := by
      simpa using (μ.readingEquiv (rfl : μ.cells.card = μ.cells.card) a).2
    have := mem_iff_lt_rowLen.1
      (μ.up_left_mem (Nat.pos_of_ne_zero hne) (Nat.zero_le _) hm : (1, 0) ∈ μ)
    omega
  have hc : (↑x⁻¹ : R) * ↑(x * s) - (x : R) * ↑(x * s)⁻¹ = (s : R) - ↑s⁻¹ := by
    simp only [Units.val_mul, mul_inv, Units.inv_mul_cancel_left, Units.mul_inv_cancel_left]
  have hr : ∀ i, aistonMortonElement x s μ *
      SkeinAlgebra.ofBraid (↑x⁻¹ : R) _ (Braid.BraidGroup.σ i) =
        (↑(x * s) : R) • aistonMortonElement x s μ := fun i =>
    swallows_row x s μ i ((h0 _).trans (h0 _).symm)
  have hsum := aistonMortonElement_row x s μ hμ
  have hl : ∀ i, SkeinAlgebra.ofBraid (↑x⁻¹ : R) _ (Braid.BraidGroup.σ i) *
      aistonMortonElement x s μ = (↑(x * s) : R) • aistonMortonElement x s μ := by
    have key : ∀ (n : ℕ) (h : μ.cells.card = n) (i : Fin (n - 1)),
        (∀ a, (readingCell μ h a).1 = 0) →
        SkeinAlgebra.ofBraid (↑x⁻¹ : R) _ (Braid.BraidGroup.σ i) *
            (∑ π : Perm (Fin n), ((↑(x⁻¹ * s) : R) ^ Garside.Perm.invCount π) •
              SkeinAlgebra.ofBraid (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) (Hecke.positivePermBraid π)) =
          (↑(x * s) : R) • ∑ π : Perm (Fin n), ((↑(x⁻¹ * s) : R) ^ Garside.Perm.invCount π) •
              SkeinAlgebra.ofBraid (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) (Hecke.positivePermBraid π) := by
      rintro (_ | m) h i h0
      · exact i.elim0
      · classical
        have e := (rowSum_absorbs x s μ h i ((h0 _).trans (h0 _).symm)).2.1
        rw [rowSum, Finset.filter_true_of_mem fun π _ a => (h0 _).trans (h0 _).symm] at e
        simpa only [map_sum, braidSkeinClass_single] using e
    intro i
    rw [hsum]
    exact key _ rfl i h0
  obtain ⟨φ, hφ, hh⟩ := mul_eq_character_smul x s (x * s) hc (aistonMortonElement x s μ) hl hr
  refine ⟨⟨φ, hφ, hh⟩, ?_⟩
  rw [(hh _).1]
  congr 1
  have hb : ∀ π, φ (SkeinAlgebra.ofBraid _ _ (Hecke.positivePermBraid π)) =
      (↑(x * s) : R) ^ Garside.Perm.invCount π := by
    have key : ∀ (n : ℕ) (ψ : SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) n →ₐ[R] R),
        (∀ i, ψ (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ i)) = ↑(x * s)) →
        ∀ π : Perm (Fin n), ψ (SkeinAlgebra.ofBraid _ _ (Hecke.positivePermBraid π)) =
          (↑(x * s) : R) ^ Garside.Perm.invCount π := by
      rintro (_ | m) ψ hψ π
      · simp [Hecke.positivePermBraid, Subsingleton.elim π 1, Garside.Perm.invCount_one]
      · obtain ⟨w, rfl, hw⟩ := Garside.Perm.exists_isReduced π
        rw [show Hecke.positivePermBraid (Garside.Perm.wordPerm w) = _ from
            positivePermBraid_eq_prod _ w rfl hw.symm,
          show Garside.Perm.invCount (Garside.Perm.wordPerm w) = w.length from hw, map_list_prod,
          map_list_prod,
          List.map_map, List.map_map]
        exact (congrArg List.prod (List.map_congr_left fun i _ => hψ i)).trans
          (by rw [List.map_const', List.prod_replicate])
    exact key _ φ hφ
  rw [hsum, map_sum, ← QuantumGroup.prod_sum_sq_pow, ← Garside.Perm.sum_pow_invCount]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [map_smul, hb, smul_eq_mul, ← mul_pow, ← Units.val_mul, mul_mul_mul_comm, inv_mul_cancel,
    one_mul, Units.val_mul, sq]

/-- Lemma 4.3 for a column: the element is central and every crossing is `-x s⁻¹` on it. -/
theorem column_swallows (x s : Rˣ) (μ : YoungDiagram) (hμ : μ.colLen 1 = 0) :
    ∃ φ : SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) μ.cells.card →ₐ[R] R,
      (∀ i, φ (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ i)) = -↑(x * s⁻¹)) ∧
        ∀ h, aistonMortonElement x s μ * h = φ h • aistonMortonElement x s μ ∧
          h * aistonMortonElement x s μ = φ h • aistonMortonElement x s μ := by
  have h0 : ∀ a, (readingCell μ.transpose (card_cells_transpose μ) a).1 = 0 := fun a => by
    by_contra hne
    have hm : readingCell μ.transpose (card_cells_transpose μ) a ∈ μ.transpose := by
      simpa using (μ.transpose.readingEquiv (card_cells_transpose μ) a).2
    have := mem_iff_lt_rowLen.1
      (μ.transpose.up_left_mem (Nat.pos_of_ne_zero hne) (Nat.zero_le _) hm : (1, 0) ∈ μ.transpose)
    rw [rowLen_transpose] at this
    omega
  have key : ∀ (n : ℕ) (h : μ.transpose.cells.card = n) (i : Fin (n - 1)),
      (∀ a, (readingCell μ.transpose h a).1 = 0) →
      let S := ∑ π : Perm (Fin n), ((-(↑(x * s)⁻¹ : R)) ^ Garside.Perm.invCount π) •
        SkeinAlgebra.ofBraid (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) (Hecke.positivePermBraid π)
      SkeinAlgebra.ofBraid (↑x⁻¹ : R) _ (Braid.BraidGroup.σ i) * S = (-↑(x * s⁻¹) : R) • S ∧
        S * SkeinAlgebra.ofBraid (↑x⁻¹ : R) _ (Braid.BraidGroup.σ i) =
          (-↑(x * s⁻¹) : R) • S := by
    rintro (_ | m) h i h0
    · exact i.elim0
    · classical
      have e := (rowSum_absorbs x s μ.transpose h i ((h0 _).trans (h0 _).symm)).2.2
      rw [rowSum, Finset.filter_true_of_mem fun π _ a => (h0 _).trans (h0 _).symm] at e
      simp only [map_sum, braidSkeinClass_single] at e
      exact ⟨e.2, e.1⟩
  have hsum := aistonMortonElement_column x s μ hμ
  have hu : ((-(x * s⁻¹) : Rˣ) : R) = -↑(x * s⁻¹) := Units.val_neg _
  obtain ⟨φ, hφ, hh⟩ := mul_eq_character_smul x s (-(x * s⁻¹)) (by
      rw [hu, inv_neg, Units.val_neg, mul_inv, inv_inv]
      simp only [Units.val_mul, mul_neg, Units.inv_mul_cancel_left, Units.mul_inv_cancel_left]
      ring)
    (aistonMortonElement x s μ)
    (fun i => by rw [hu, hsum]; exact (key _ (card_cells_transpose μ) i h0).1)
    (fun i => by rw [hu, hsum]; exact (key _ (card_cells_transpose μ) i h0).2)
  exact ⟨φ, fun i => (hφ i).trans hu, hh⟩

/-- Swallowing for the hook `(2, 1)`: its first row absorbs `σ₁` from one side and its first
column, moved to the strands of its cells, absorbs `σ₂⁻¹ σ₁ σ₂` from the other. -/
theorem aistonMortonElement_hook_swallows (x s : Rˣ) :
    let o := SkeinAlgebra.ofBraid (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) (k := 3)
    let e : SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) 3 :=
      aistonMortonElement x s (ofRowLens [2, 1] (by decide))
    e * o (Braid.BraidGroup.σ (n := 3) 0) = (↑(x * s) : R) • e ∧
      o ((Braid.BraidGroup.σ (n := 3) 1)⁻¹ * Braid.BraidGroup.σ (n := 3) 0 *
        Braid.BraidGroup.σ (n := 3) 1) * e = (-↑(x * s⁻¹) : R) • e := by
  intro o e
  set a := o (Braid.BraidGroup.σ (n := 3) 0) with ha
  have he : e = o (Braid.BraidGroup.σ (n := 3) 1)⁻¹ * (1 + (-(↑(x * s)⁻¹ : R)) • a) *
      o (Braid.BraidGroup.σ (n := 3) 1) * (1 + (↑(x⁻¹ * s) : R) • a) :=
    aistonMortonElement_hook x s
  have h1 : ((x⁻¹ : Rˣ) : R) * (x : R) = 1 := Units.inv_mul x
  have h2 : (s : R) * ((s⁻¹ : Rˣ) : R) = 1 := Units.mul_inv s
  have eA : (1 + (↑(x⁻¹ * s) : R) • a) * a = (↑(x * s) : R) • (1 + (↑(x⁻¹ * s) : R) • a) := by
    rw [ha, add_mul, one_mul, smul_mul_assoc, SkeinAlgebra.σ_mul_self, smul_add, smul_add,
      smul_smul, smul_smul, Algebra.algebraMap_eq_smul_one, smul_smul]
    simp only [Units.val_mul]
    match_scalars
    · linear_combination ((s : R) * s - (s : R) * ((s⁻¹ : Rˣ) : R) - (s : R) * s) * h1 - h2
    · linear_combination ((s : R) * x) * h1
  have eB : a * (1 + (-(↑(x * s)⁻¹ : R)) • a) =
      (-↑(x * s⁻¹) : R) • (1 + (-(↑(x * s)⁻¹ : R)) • a) := by
    rw [ha, mul_add, mul_one, mul_smul_comm, SkeinAlgebra.σ_mul_self, smul_add, smul_add,
      smul_smul, smul_smul, Algebra.algebraMap_eq_smul_one, smul_smul]
    simp only [mul_inv_rev, Units.val_mul]
    match_scalars
    · linear_combination (((s⁻¹ : Rˣ) : R) * ((s⁻¹ : Rˣ) : R) - ((s⁻¹ : Rˣ) : R) * (s : R) -
        ((s⁻¹ : Rˣ) : R) * ((s⁻¹ : Rˣ) : R)) * h1 - h2
    · linear_combination (-(((s⁻¹ : Rˣ) : R) * x)) * h1
  refine ⟨?_, ?_⟩
  · rw [he, mul_assoc, eA, mul_smul_comm]
  · have hc : o ((Braid.BraidGroup.σ (n := 3) 1)⁻¹ * Braid.BraidGroup.σ (n := 3) 0 *
        Braid.BraidGroup.σ (n := 3) 1) * o (Braid.BraidGroup.σ (n := 3) 1)⁻¹ =
        o (Braid.BraidGroup.σ (n := 3) 1)⁻¹ * a := by
      rw [ha, ← map_mul, mul_inv_cancel_right, map_mul]
    rw [he, ← mul_assoc, ← mul_assoc, ← mul_assoc, hc, mul_assoc _ a, eB, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc]

/-- At `x = s = 1` the element of a row is the sum of all permutations, so its coefficients add
up to `n!`. -/
theorem aistonMortonSum_row_classical (μ : YoungDiagram) (hμ : μ.rowLen 1 = 0) :
    MonoidAlgebra.lift ℤ ℤ (Braid.BraidGroup μ.cells.card) 1 (aistonMortonSum (1 : ℤˣ) 1 μ) =
      μ.cells.card.factorial := by
  classical
  rw [aistonMortonSum_row 1 1 μ hμ, map_sum]
  simp [MonoidAlgebra.lift_single, Fintype.card_perm]

/-- The permutation of a positive permutation braid is that permutation. -/
theorem toPerm_positivePermBraid {m : ℕ} (π : Perm (Fin (m + 1))) :
    Braid.BraidGroup.toPerm (m + 1) (Hecke.positivePermBraid π) = π := by
  obtain ⟨w, rfl, hw⟩ := Garside.Perm.exists_isReduced π
  show Braid.BraidGroup.toPerm (m + 1) (Garside.Perm.permBraid _ _) = _
  rw [Garside.Perm.permBraid_wordPerm (Braid.braidRel_σ m) hw, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  exact Braid.BraidGroup.toPerm_σ (n := m + 1) i

/-- At `x = s = 1` the element of `(3, 1)` acts on four points as a Young symmetriser of its cells
`0 1 2 / 3`: it is fixed by exchanges in the row, changes sign under that of the column and is not
zero. -/
theorem aistonMortonSum_threeOne_classical :
    let F := MonoidAlgebra.lift ℤ (Matrix (Fin 4) (Fin 4) ℤ) (Braid.BraidGroup 4)
      (Matrix.permMatrixHom.comp (Braid.BraidGroup.toPerm 4))
    let e : MonoidAlgebra ℤ (Braid.BraidGroup 4) :=
      aistonMortonSum (1 : ℤˣ) 1 (ofRowLens [3, 1] (by decide))
    F e * (Equiv.swap (0 : Fin 4) 1).permMatrix ℤ = F e ∧
      (Equiv.swap (0 : Fin 4) 3).permMatrix ℤ * F e = -F e ∧ F e ≠ 0 := by
  classical
  intro F e
  set μ : YoungDiagram := ofRowLens [3, 1] (by decide) with hμ
  have h4 : μ.cells.card = 4 := rfl
  have h4' : μ.transpose.cells.card = 4 := (card_cells_transpose μ).trans h4
  have hr : ∀ a : Fin 4, ofLex (μ.readingEquiv h4 a : ℕ ×ₗ ℕ) =
      ![(0, 0), (0, 1), (0, 2), (1, 0)] a := fun a => by
    refine readingEquiv_eq _ _ (fun a => by fin_cases a <;> simp [hμ, mem_ofRowLens]) ?_ a
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [Prod.Lex.toLex_lt_toLex]
  have hc : ∀ a : Fin 4, ofLex (μ.transpose.readingEquiv h4' a : ℕ ×ₗ ℕ) =
      ![(0, 0), (0, 1), (1, 0), (2, 0)] a := fun a => by
    refine readingEquiv_eq _ _
      (fun a => by fin_cases a <;> simp [hμ, mem_ofRowLens, mem_transpose]) ?_ a
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [Prod.Lex.toLex_lt_toLex]
  have fA : Finset.univ.filter (fun π : Perm (Fin 4) => π ∈ μ.rowStabilizer h4) =
      Finset.univ.filter (fun π : Perm (Fin 4) => π 3 = 3) := by
    refine Finset.filter_congr fun π _ => ?_
    refine Iff.trans (forall_congr' fun a => by rw [hr, hr]) ?_
    revert π
    decide
  have fB : Finset.univ.filter (fun π : Perm (Fin 4) => π ∈ μ.transpose.rowStabilizer h4') =
      Finset.univ.filter (fun π : Perm (Fin 4) => π 2 = 2 ∧ π 3 = 3) := by
    refine Finset.filter_congr fun π _ => ?_
    refine Iff.trans (forall_congr' fun a => by rw [hc, hc]) ?_
    revert π
    decide
  have hF : ∀ (g : Braid.BraidGroup 4) (c : ℤ),
      F (MonoidAlgebra.single g c) = c • (Braid.BraidGroup.toPerm 4 g)⁻¹.permMatrix ℤ := fun g c => by
    rw [MonoidAlgebra.lift_single]
    rfl
  have he : e = (MonoidAlgebra.single
        (Braid.BraidGroup.σ (n := 4) 1 * Braid.BraidGroup.σ (n := 4) 2)⁻¹ (1 : ℤ) *
      rowSum (-(↑((1 : ℤˣ) * 1)⁻¹ : ℤ)) μ.transpose h4' *
      MonoidAlgebra.single (Braid.BraidGroup.σ (n := 4) 1 * Braid.BraidGroup.σ (n := 4) 2) 1 *
      rowSum ((↑((1 : ℤˣ)⁻¹ * 1) : ℤ)) μ h4 : MonoidAlgebra ℤ (Braid.BraidGroup 4)) :=
    aistonMortonSum_threeOne 1 1
  rw [he]
  simp only [rowSum, fA, fB, map_mul, map_sum, hF, toPerm_positivePermBraid, map_inv, one_smul]
  rw [show Braid.BraidGroup.toPerm 4 (Braid.BraidGroup.σ (n := 4) 1) = Equiv.swap (1 : Fin 4) 2
      from Braid.BraidGroup.toPerm_σ_eq_swap _,
    show Braid.BraidGroup.toPerm 4 (Braid.BraidGroup.σ (n := 4) 2) = Equiv.swap (2 : Fin 4) 3
      from Braid.BraidGroup.toPerm_σ_eq_swap _]
  simp only [inv_one, mul_one, Units.val_one, Int.reduceNeg]
  decide +kernel

section Orthogonality

open HeckeAlgebraB HeckeAlgebraB.ContentRep

variable {K : Type*} [Field K] [CharZero K] (x s : Kˣ) (hs : Transcendental ℤ (s : K))

omit [CharZero K] in
/-- In the seminormal representation the element is supported on one line of a single shape. -/
theorem exists_support (ht : Admissible (s * s)) (μ : YoungDiagram) {n : ℕ}
    (h : μ.cells.card = n) :
    ∃ (P : Std n) (E : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) n),
      P.shape = μ ∧
      heckeToSkein x s (rfl : (s : K) - ↑s⁻¹ = _) n (rev _ _ E) = elementAt x s μ h ∧
      ∀ U V, U ≠ P → seminormalRep ht n E U V = 0 := by
  cases n with
  | zero =>
    obtain ⟨P, hP, -⟩ := exists_std_readingCell μ h
    refine ⟨P, 1, hP, ?_, fun U V hU => absurd (Std.ext fun j => j.elim0) hU⟩
    rw [rev_one, map_one, elementAt, aistonMortonAt, braidSkeinClass_aistonMortonAt_zero x s μ h]
  | succ m =>
    obtain ⟨P, Q, β, Y, hP, hPQ, hPr, hQr, -, -, he⟩ :=
      exists_youngElt x s (rfl : (s : K) - ↑s⁻¹ = _) μ h
    exact ⟨P, youngElt (s * s) P Q β Y, hP, (heckeToSkein_apply x s rfl _).trans he,
      fun U V hU => seminormalRep_youngElt_of_ne ht hPr hQr hPQ β Y hU V⟩

omit [CharZero K] in
include hs in
/-- Theorem 4.7: elements of different diagrams with as many cells multiply to zero. -/
theorem elementAt_mul_eq_zero {μ ν : YoungDiagram} (hne : μ ≠ ν)
    (h : ν.cells.card = μ.cells.card) :
    aistonMortonElement x s μ * elementAt x s ν h = 0 ∧
      elementAt x s ν h * aistonMortonElement x s μ = 0 := by
  obtain ⟨ht, -⟩ := admissible_and_injective_eval₂ hs
  obtain ⟨P, E, hP, hE, sE⟩ := exists_support x s ht μ (rfl : μ.cells.card = μ.cells.card)
  obtain ⟨Q, F, hQ, hF, sF⟩ := exists_support x s ht ν h
  rw [elementAt_self] at hE
  have key : ∀ {P Q : Std μ.cells.card} {E F}, P.shape ≠ Q.shape →
      (∀ U V, U ≠ P → seminormalRep ht _ E U V = 0) →
      (∀ U V, U ≠ Q → seminormalRep ht _ F U V = 0) → E * F = 0 := by
    intro P Q E F hPQ sE sF
    refine seminormalRep_injective ht _ ?_
    rw [map_mul, map_zero]
    ext U V
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun W _ => ?_
    by_cases hU : U = P
    · by_cases hW : W = Q
      · rw [hU, hW, seminormalRep_apply_of_shape_ne ht E P Q hPQ, zero_mul]
      · rw [sF W V hW, mul_zero]
    · rw [sE U W hU, zero_mul]
  rw [← hE, ← hF, ← map_mul, ← rev_mul, ← map_mul, ← rev_mul,
    key (hQ.symm ▸ hP.symm ▸ hne.symm) sF sE, key (hQ.symm ▸ hP.symm ▸ hne) sE sF, map_zero,
    map_zero]
  exact ⟨rfl, rfl⟩

omit [CharZero K] in
include hs in
/-- Lemma 4.6 and its use in Theorem 4.7: `e H e` lies in the line of `e`. -/
theorem exists_smul_mul_mul (μ : YoungDiagram)
    (a : SkeinAlgebra K (↑x⁻¹ : K) ((s : K) - ↑s⁻¹) μ.cells.card) :
    ∃ c : K, aistonMortonElement x s μ * a * aistonMortonElement x s μ =
      c • aistonMortonElement x s μ := by
  obtain ⟨ht, -⟩ := admissible_and_injective_eval₂ hs
  obtain ⟨P, E, -, hE, sE⟩ := exists_support x s ht μ (rfl : μ.cells.card = μ.cells.card)
  rw [elementAt_self] at hE
  obtain ⟨b, rfl⟩ := (heckeToSkein x s (rfl : (s : K) - ↑s⁻¹ = _) _).surjective a
  rw [← rev_rev _ _ b]
  generalize rev _ _ b = H
  refine ⟨seminormalRep ht _ (E * H) P P, ?_⟩
  rw [← hE, ← map_mul, ← rev_mul, ← map_mul, ← rev_mul, ← map_smul, ← map_smul]
  congr 2
  refine seminormalRep_injective ht _ ?_
  rw [← mul_assoc, map_mul, map_smul]
  ext U V
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hU : U = P
  · rw [hU, Finset.sum_eq_single P (fun W _ hW => by rw [sE W V hW, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
  · rw [sE U V hU, mul_zero]
    refine Finset.sum_eq_zero fun W _ => ?_
    rw [map_mul, Matrix.mul_apply, Finset.sum_eq_zero fun W' _ => by rw [sE U W' hU, zero_mul],
      zero_mul]

end Orthogonality

/-- Two matrices satisfying the braid and skein relations on three strands, and the image of the
hook `(2, 1)` under them. -/
theorem exists_hook_rep {K : Type*} [Field K] (x s : Kˣ) :
    ∃ Φ : SkeinAlgebra K (↑x⁻¹ : K) ((s : K) - ↑s⁻¹) 3 →ₐ[K] Matrix (Fin 2) (Fin 2) K,
      Φ (aistonMortonElement x s (ofRowLens [2, 1] (by decide))) =
        !![0, (s : K) + ↑s⁻¹ + ↑s⁻¹ ^ 3; 0, (s : K) ^ 2 + 1 + ↑s⁻¹ ^ 2] := by
  have h1 : (x : K) ≠ 0 := x.ne_zero
  have h2 : (s : K) ≠ 0 := s.ne_zero
  let M : (Matrix (Fin 2) (Fin 2) K)ˣ :=
    ⟨(x : K) • !![-(s : K)⁻¹, 1; 0, (s : K)], (x : K)⁻¹ • !![-(s : K), 1; 0, (s : K)⁻¹],
      by rw [smul_mul_smul_comm, mul_inv_cancel₀ h1, one_smul, Matrix.one_fin_two]; simp [h2],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ h1, one_smul, Matrix.one_fin_two]; simp [h2]⟩
  let N : (Matrix (Fin 2) (Fin 2) K)ˣ :=
    ⟨(x : K) • !![(s : K), 0; 1, -(s : K)⁻¹], (x : K)⁻¹ • !![(s : K)⁻¹, 0; 1, -(s : K)],
      by rw [smul_mul_smul_comm, mul_inv_cancel₀ h1, one_smul, Matrix.one_fin_two]; simp [h2],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ h1, one_smul, Matrix.one_fin_two]; simp [h2]⟩
  have hMN : M * N * M = N * M * N := by
    apply Units.ext
    simp only [Units.val_mul, M, N, smul_mul_smul_comm]
    congr 1
    simp
  let g : Braid.BraidGroup 3 →* Matrix (Fin 2) (Fin 2) K :=
    (Units.coeHom _).comp (Braid.BraidGroup.lift (n := 3) ![M, N]
      (fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢)
      (fun i j h => by
        fin_cases i <;> fin_cases j <;> first | exact hMN | exact hMN.symm | simp at h))
  have hg0 : g (Braid.BraidGroup.σ (n := 3) 0) = (M : Matrix (Fin 2) (Fin 2) K) := by simp [g]
  have hg1 : g (Braid.BraidGroup.σ (n := 3) 1) = (N : Matrix (Fin 2) (Fin 2) K) := by simp [g]
  have hg1' : g (Braid.BraidGroup.σ (n := 3) 1)⁻¹ = ↑N⁻¹ := by simp [g]
  let Φ : SkeinAlgebra K (↑x⁻¹ : K) ((s : K) - ↑s⁻¹) 3 →ₐ[K] Matrix (Fin 2) (Fin 2) K :=
    RingQuot.liftAlgHom K ⟨MonoidAlgebra.lift K _ _ g, by
      rintro _ _ ⟨i, rfl, rfl⟩
      simp only [map_sub, map_smul, MonoidAlgebra.lift_of, Ring.inverse_unit, inv_inv, map_one]
      ext a b
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [g, M, N] <;> field_simp <;>
        ring⟩
  have hΦ : ∀ b, Φ (SkeinAlgebra.ofBraid _ _ b) = g b := fun b =>
    (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (MonoidAlgebra.lift_of _ _)
  refine ⟨Φ, ?_⟩
  have key : Φ (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ (n := 3) 1)⁻¹ *
      (1 + (-(↑(x * s)⁻¹ : K)) • SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ (n := 3) 0)) *
      SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ (n := 3) 1) *
      (1 + (↑(x⁻¹ * s) : K) • SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ (n := 3) 0))) =
      !![0, (s : K) + ↑s⁻¹ + ↑s⁻¹ ^ 3; 0, (s : K) ^ 2 + 1 + ↑s⁻¹ ^ 2] := ?_
  · exact (congrArg Φ (aistonMortonElement_hook x s)).trans key
  rw [map_mul, map_mul, map_mul, map_add, map_add, map_smul, map_smul, map_one, hΦ, hΦ, hΦ, hg0,
    hg1, hg1']
  simp [M, N, Matrix.one_fin_two]
  field_simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring_nf <;> simp

/-- The scalar of the hook `(2, 1)` is the product `s ^ 2 + 1 + s⁻²` over its hooks. -/
theorem hook_mul_self {K : Type*} [Field K] [CharZero K] (x s : Kˣ)
    (hs : Transcendental ℤ (s : K)) :
    let e : SkeinAlgebra K (↑x⁻¹ : K) ((s : K) - ↑s⁻¹) 3 :=
      aistonMortonElement x s (ofRowLens [2, 1] (by decide))
    e * e = ((s : K) ^ 2 + 1 + ↑s⁻¹ ^ 2) • e := by
  intro e
  obtain ⟨-, α, -, hα⟩ := aistonMortonElement_mul_self x s hs (ofRowLens [2, 1] (by decide))
  obtain ⟨Φ, hΦ⟩ := exists_hook_rep x s
  have hd : (s : K) ^ 2 + 1 + ↑s⁻¹ ^ 2 ≠ 0 := by
    intro h
    refine hs ⟨Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1, fun h' => ?_, ?_⟩
    · simpa using congrArg (Polynomial.eval 0) h'
    · have := s.ne_zero
      simp only [Units.val_inv_eq_inv_val] at h
      field_simp at h
      simp
      linear_combination h
  have key := congrArg Φ (show e * e = α • e from hα)
  rw [map_mul, map_smul, hΦ] at key
  have key' := congrFun (congrFun key 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at key'
  rw [show e * e = α • e from hα]
  congr 1
  simp only [Units.val_inv_eq_inv_val, inv_pow] at hd ⊢
  rcases key' with h | h
  · exact h.symm
  · exact absurd h (by simpa using hd)

end Homfly.AistonMortonSanity
