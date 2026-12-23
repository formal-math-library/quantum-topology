import Canon.AlgebraicGeometry.FlagVariety.Schubert
import Canon.RepresentationTheory.Categorification.QuantumSLn.FlagCohomology

open Module

universe u v

/-- A (complete) flag in a vector space `V` of dimension `m`: a filtration
`0 = V₀ ⊂ V₁ ⊂ ⋯ ⊂ V_m = V` by subspaces with `dim V_i = i`, recorded as the chain
`i ↦ V_i`, `i = 0, …, m`. The dimension is the rank, so there is no flag when `V` is
infinite-dimensional.
See more: Fock–Goncharov, *Moduli spaces of local systems and higher Teichmüller theory*, p. 36,
  Examples, item a), formula (2.1).
Catalogue: qt-def-complete-flag. -/
def CompleteFlag (K : Type u) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V] :
    Type v :=
  {L : Fin (finrank K V + 1) → Submodule K V //
    Monotone L ∧ (∀ i, Module.rank K (L i) = ((i : ℕ) : Cardinal)) ∧ L (Fin.last _) = ⊤}

namespace NStepFlag

variable {r : ℕ}

/-- The component `Fl(k)` of the `n`-step partial flag variety (`n = r + 1`) of `ℂ^N`: the flags
`0 = F₀ ⊆ F₁ ⊆ ⋯ ⊆ F_n = ℂ^N` with `dim F_j = k_j`, as a subspace of `∏_j Gr(k_j, ℂ^N)`. It is
empty unless `0 = k₀ ≤ k₁ ≤ ⋯ ≤ k_n = N`.
See more: Khovanov–Lauda III, §5.1, unnumbered (opening paragraphs), p. 58.
Catalogue: qt-con-partial-flag-variety. -/
abbrev Component (N : ℕ) (k : DimSeq r) : Type :=
  {F : (j : Fin (r + 2)) → Grassmannian ℂ (Fin N → ℂ) (k j) //
    (∀ j : Fin (r + 1), (F j.castSucc).1 ≤ (F j.succ).1) ∧ (F 0).1 = ⊥ ∧
      (F (Fin.last _)).1 = ⊤}

variable (r) in
/-- The `n`-step partial flag variety `Fl(n)` of `ℂ^N` (`n = r + 1`): the flags
`F = (0 = F₀ ⊆ F₁ ⊆ ⋯ ⊆ F_n = ℂ^N)`, each in the component `Fl(k)` of its dimension vector
`k = dim F`; the topology is that of the disjoint union of the `Fl(k)`.
See more: Khovanov–Lauda III, §5.1, unnumbered (opening paragraphs), p. 58.
Catalogue: qt-con-partial-flag-variety. -/
abbrev Variety (N : ℕ) : Type := Σ k : DimSeq r, Component N k

namespace Variety

variable {N : ℕ}

/-- The subspace `F_j ⊆ ℂ^N` (a `Submodule ℂ (Fin N → ℂ)`) of an `n`-step flag `F`,
`j = 0, …, n`.
See more: Khovanov–Lauda III, §5.1, unnumbered (opening paragraphs), p. 58.
Catalogue: qt-con-partial-flag-variety. -/
def subspace (F : Variety r N) (j : Fin (r + 2)) := (F.2.1 j).1

/-- The dimension vector `dim F = (dim F₀, dim F₁, …, dim F_n)` of an `n`-step flag `F`.
See more: Khovanov–Lauda III, §5.1, unnumbered (opening paragraphs), p. 58.
Catalogue: qt-con-partial-flag-variety. -/
def dimVector (F : Variety r N) : DimSeq r := F.1

end Variety

end NStepFlag

namespace Fin

/-- `s_i n`: the sequence `n = (n₁, …, n_{m+1})` with the entries at positions `i`, `i + 1`
(`0`-based) transposed, `s_i n = n ∘ s_i`, `s_i = Equiv.Perm.coxeterGen m i`.
See more: Khovanov, *A functor-valued invariant of tangles*, §6.5, unnumbered, p. 732.
Catalogue: qt-not-s-i-n-transposition-of-adjacent-entries-of-a-composition. -/
def swapAdjacent {α : Type*} {m : ℕ} (n : Fin (m + 1) → α) (i : Fin m) : Fin (m + 1) → α :=
  n ∘ Equiv.Perm.coxeterGen m i

end Fin
