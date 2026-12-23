import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Combinatorics.Young.SemistandardTableau
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.PiLex

/-- A standard Young tableau of shape `μ`: a semistandard tableau (Mathlib's `entry`, `0` off
`μ`) whose entries on `μ` are a bijection onto `{1, …, |μ|}`; rows then increase strictly too.

See more: Aiston–Morton, Idempotents of Hecke algebras of type A, §3, prose (p. 6).
Catalogue: qt-def-standard-young-tableau. -/
structure StandardYoungTableau (μ : YoungDiagram) extends SemistandardYoungTableau μ where
  /-- The entries on `μ` are exactly the numbers `1, …, |μ|`, each used once. -/
  bijOn' : Set.BijOn (fun c : ℕ × ℕ => entry c.1 c.2) (μ : Set (ℕ × ℕ)) (Set.Icc 1 μ.cells.card)

namespace YoungDiagram

/-- `|λ∨| = |λ|`: transposition is a bijection of cells (`Finset.card_map`). -/
@[simp] theorem card_cells_transpose (μ : YoungDiagram) : μ.transpose.cells.card = μ.cells.card :=
  Finset.card_map _

/-- A cell `c` of `μ` is a corner (an extreme cell) when removing it leaves a Young diagram,
i.e. `μ \ {c}` is still a lower set of `ℕ × ℕ`.

See more: Aiston–Morton, Idempotents of Hecke algebras of type A, §3, prose (p. 6).
Catalogue: qt-def-corner-cell-of-a-young-diagram. -/
def IsCorner (μ : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  c ∈ μ ∧ IsLowerSet ((μ.cells.erase c : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))

/-- The extreme rectangle of a cell `c` of `μ`: the cells of `μ` weakly above and weakly to the
left of `c`.

See more: Aiston–Morton, Idempotents of Hecke algebras of type A, §3, prose (p. 6).
Catalogue: qt-def-corner-cell-of-a-young-diagram. -/
def extremeRectangle (μ : YoungDiagram) (c : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  μ.cells.filter fun d => d.1 ≤ c.1 ∧ d.2 ≤ c.2

/-- The hook length of the cell `c = (i, j)` of `μ`: `λ_i + λ∨_j − i − j + 1` in the source's
`1`-indexed coordinates, i.e. `rowLen i + colLen j − i − j − 1` in Mathlib's `0`-indexed ones.
A non-cell has hook length `0` (the truncated subtraction vanishes exactly off `μ`).

See more: Aiston–Morton, Idempotents of Hecke algebras of type A, p. 14, prose.
Catalogue: qt-def-hook-length. -/
def hookLength (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  μ.rowLen c.1 + μ.colLen c.2 - c.1 - c.2 - 1

/-- The cells of `μ` enumerated in row-reading order (left to right, top row first): the
order isomorphism `Fin n ≃o μ` for the lexicographic order, `n = |μ|`. Its `a`-th cell carries
the number `a + 1` in the row-reading tableau `T(λ)`.

See more: Aiston–Morton, Idempotents of Hecke algebras of type A, §3, prose (p. 6).
Catalogue: qt-def-standard-young-tableau. -/
def readingEquiv (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) :
    Fin n ≃o {x // x ∈ μ.cells.map toLex.toEmbedding} :=
  (μ.cells.map toLex.toEmbedding).orderIsoOfFin ((Finset.card_map _).trans h)

/-- The row-reading tableau `T(λ)`: the cells of `μ` numbered `1, …, |μ|` in reading order, left
to right along each row, top row first (the `a`-th cell of `readingEquiv` gets `a + 1`); `0` off
`μ`.

See more: Aiston–Morton, Idempotents of Hecke algebras of type A, §3, prose (p. 6).
Catalogue: qt-def-standard-young-tableau. -/
def rowReadingTableau (μ : YoungDiagram) : StandardYoungTableau μ where
  entry i j := if h : (i, j) ∈ μ then
    ((μ.readingEquiv rfl).symm ⟨toLex (i, j), by simpa using h⟩ : ℕ) + 1 else 0
  row_weak' {i j1 j2} hj h2 := by
    have h1 : (i, j1) ∈ μ := μ.up_left_mem le_rfl hj.le h2
    simp [h1, h2, Prod.Lex.toLex_le_toLex, hj.le]
  col_strict' {i1 i2 j} hi h2 := by
    have h1 : (i1, j) ∈ μ := μ.up_left_mem hi.le le_rfl h2
    simp [h1, h2, Prod.Lex.toLex_lt_toLex, hi]
  zeros' h := dif_neg h
  bijOn' := by
    refine ⟨fun c hc => ?_, fun c hc d hd hcd => ?_, fun m hm => ?_⟩
    · have hc' : (c.1, c.2) ∈ μ := hc
      simp only [Set.mem_Icc, dif_pos hc']
      exact ⟨Nat.le_add_left _ _, Fin.isLt _⟩
    · have hc' : (c.1, c.2) ∈ μ := hc
      have hd' : (d.1, d.2) ∈ μ := hd
      simp only [dif_pos hc', dif_pos hd', add_left_inj, Fin.val_inj,
        EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] at hcd
      exact hcd
    · obtain ⟨hm1, hm2⟩ := hm
      have hx := (μ.readingEquiv rfl ⟨m - 1, by omega⟩).2
      have hc : ofLex (μ.readingEquiv rfl ⟨m - 1, by omega⟩ : ℕ ×ₗ ℕ) ∈ μ := by simpa using hx
      refine ⟨_, hc, ?_⟩
      simp only [dif_pos hc, Prod.mk.eta, toLex_ofLex, Subtype.coe_eta, OrderIso.symm_apply_apply]
      omega

/-- The row stabiliser (Young subgroup) `R(λ) ⊆ S_n`, `n = |λ|`: the permutations that keep
each number in its own row of `T(λ)`.

See more: Aiston–Morton, Idempotents of Hecke algebras of type A, §3, prose (p. 7).
Catalogue: qt-def-young-subgroup-row-stabiliser. -/
def rowStabilizer (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ a, (ofLex (μ.readingEquiv h (σ a) : ℕ ×ₗ ℕ)).1 =
    (ofLex (μ.readingEquiv h a : ℕ ×ₗ ℕ)).1}
  one_mem' _ := rfl
  mul_mem' hσ hτ a := (hσ _).trans (hτ a)
  inv_mem' {σ} hσ a := by simpa using (hσ (σ⁻¹ a)).symm

/-- The permutation `π_λ ∈ S_n`, `n = |λ|`: `π_λ(a) = b` when transposing `λ` to `λ∨` carries
the cell numbered `a` in `T(λ)` to the cell numbered `b` in `T(λ∨)`.

See more: Aiston–Morton, Idempotents of Hecke algebras of type A, §3, prose (p. 7).
Catalogue: qt-def-the-permutation-transporting-t-to-t. -/
def transposeReading (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) : Equiv.Perm (Fin n) :=
  (μ.readingEquiv h).toEquiv.trans <|
    (Equiv.subtypeEquiv (ofLex.trans ((Equiv.prodComm ℕ ℕ).trans toLex))
      (fun x => by simp)).trans
    (μ.transpose.readingEquiv ((card_cells_transpose μ).trans h)).symm.toEquiv

/-- `π ∈ S_n` separates `μ` from `ν` (`|μ| = |ν| = n`): no two distinct numbers in the same row
of `T(μ)` are sent by `π` to the same row of `T(ν)`.

See more: Aiston–Morton, Idempotents of Hecke algebras of type A, §3, prose (p. 7).
Catalogue: qt-def-separation-of-young-diagrams-by-a-permutation. -/
def Separates (μ ν : YoungDiagram) {n : ℕ} (hμ : μ.cells.card = n) (hν : ν.cells.card = n)
    (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b, a ≠ b →
    (ofLex (μ.readingEquiv hμ a : ℕ ×ₗ ℕ)).1 = (ofLex (μ.readingEquiv hμ b : ℕ ×ₗ ℕ)).1 →
    (ofLex (ν.readingEquiv hν (π a) : ℕ ×ₗ ℕ)).1 ≠ (ofLex (ν.readingEquiv hν (π b) : ℕ ×ₗ ℕ)).1

/-- `μ` and `ν` are inseparable: they have the same size and no permutation separates `μ`
from `ν`. Diagrams of different sizes are not inseparable (the source compares only `|μ| = |ν|`).

See more: Aiston–Morton, Idempotents of Hecke algebras of type A, §3, prose (p. 7).
Catalogue: qt-def-inseparable-young-diagrams. -/
def Inseparable (μ ν : YoungDiagram) : Prop :=
  μ.cells.card = ν.cells.card ∧
    ∀ {n : ℕ} (hμ : μ.cells.card = n) (hν : ν.cells.card = n) (π : Equiv.Perm (Fin n)),
      ¬ μ.Separates ν hμ hν π

/-- `μ` is just separable from `ν` by `π₀`: the permutations separating `μ` from `ν` are
exactly the double coset `R(μ) π₀ R(ν)`, no more and no less.

The source composes permutations left to right (`ρ π₀ σ` applies `ρ ∈ R(μ)` first, to the
numbers of `T(μ)`, and `σ ∈ R(ν)` last, to the numbers of `T(ν)`), while Mathlib's
`Equiv.Perm` product composes right to left (`(σ * π₀ * ρ) a = σ (π₀ (ρ a))`). The source's
`R(μ) π₀ R(ν)` is therefore `{σ * π₀ * ρ | σ ∈ R(ν), ρ ∈ R(μ)}` here.

Two points of interpretation. (1) The source does not state an order of composition. Left to
right is inferred as the order under which the source's statement holds (`ρ` preserves the
rows of `T(λ)`, so it must act before `π`; `σ` preserves the rows of `T(μ)`, so it must act
after). This is a convention of this library. (2) The source uses the phrase "just separable"
only for the pair `λ`, `λ∨` with the permutation `π_λ`; the predicate here, for any `μ`, `ν`
of the same size and a named `π₀`, is this library's extension of the phrase, and the source's
case is `μ.JustSeparates μ.transpose … (μ.transposeReading …)`.

See more: Aiston–Morton, Idempotents of Hecke algebras of type A, §3, prose (p. 7).
Catalogue: qt-def-is-just-separable-from. -/
def JustSeparates (μ ν : YoungDiagram) {n : ℕ} (hμ : μ.cells.card = n) (hν : ν.cells.card = n)
    (π₀ : Equiv.Perm (Fin n)) : Prop :=
  {π | μ.Separates ν hμ hν π} =
    {π | ∃ σ ∈ ν.rowStabilizer hν, ∃ ρ ∈ μ.rowStabilizer hμ, π = σ * π₀ * ρ}

/-- `λ` is just separable from `λ∨`: the permutations separating `λ` from `λ∨` are exactly
the source's `R(λ) π_λ R(λ∨)` (left-to-right composition), which in Mathlib's right-to-left
`Equiv.Perm` product is `{σ * π_λ * ρ | σ ∈ R(λ∨), ρ ∈ R(λ)}`.

See more: Aiston–Morton, Idempotents of Hecke algebras of type A, §3, prose (p. 7).
Catalogue: qt-def-is-just-separable-from. -/
def IsJustSeparable (μ : YoungDiagram) : Prop :=
  μ.JustSeparates μ.transpose rfl (card_cells_transpose μ) (μ.transposeReading rfl)

/-- The lexicographic order on Young diagrams of any sizes, row by row: `μ <lex ν` when, at the
first row `t` where they differ, `μ_t < ν_t` (rows past the last are empty). The source's
`λ > µ` is `µ.LexLT λ`. This is not the dominance order.

See more: Aiston–Morton, Idempotents of Hecke algebras of type A, §3, prose (p. 7).
Catalogue: qt-def-dominance-free-lexicographic-order-on-partitions. -/
def LexLT (μ ν : YoungDiagram) : Prop :=
  toLex μ.rowLen < toLex ν.rowLen

end YoungDiagram
