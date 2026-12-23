/-
The complex of the markings which agree with a given one outside a piece.
-/
import Canon.Combinatorics.WalkHomotopy
import Canon.Lemmas.BordismPresentation.Markings.Splice
import Canon.Lemmas.BordismPresentation.Markings.Transport

/-!
# The literal complex of a piece

For a piece `U` of a marking `M₀` the vertices are the markings, not their classes, which agree
with `M₀` outside `U`.  A step changes a marking inside a place of moves contained in `U`, and a
cell is a square of steps with disjoint supports or a closed path of markings which pairwise
agree outside a place of relations contained in `U`.

## Main definitions

* `BordismPresentation.Markings.IsStepIn`, `BordismPresentation.Markings.relGraph`
* `BordismPresentation.Markings.IsLiteralCell`, `BordismPresentation.Markings.relCells`
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M M' M₀ : Marking X} {U V : Set S}

/-- Two markings differ by a step inside `U`: they agree outside a place of moves in `U`. -/
def IsStepIn (U : Set S) (M M' : Marking X) : Prop :=
  ∃ V ⊆ U, Marking.IsMovePiece V ∧ Marking.AgreeOutside V M M'

/-- The markings which agree with `M₀` outside `U`. -/
abbrev Rel (U : Set S) (M₀ : Marking X) : Type _ :=
  {N : Marking X // Marking.AgreeOutside U M₀ N}

/-- The steps inside `U` between different markings which agree with `M₀` outside `U`. -/
def relGraph (U : Set S) (M₀ : Marking X) : SimpleGraph (Rel U M₀) where
  Adj M M' := M ≠ M' ∧ IsStepIn U M.1 M'.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hV => ⟨hV.1, hV.2.1, agreeOutside_symm hV.2.2⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A list of markings runs round a literal cell inside `U`: a square of steps with disjoint
supports, or markings which pairwise agree outside a place of relations. -/
def IsLiteralCell (U : Set S) (l : List (Marking X)) : Prop :=
  (∃ (M M₁ M₁₂ M₂ : Marking X) (U₁ U₂ : Set S), U₁ ⊆ U ∧ U₂ ⊆ U ∧
      Marking.IsMovePiece U₁ ∧ Marking.IsMovePiece U₂ ∧ Disjoint U₁ U₂ ∧
      Marking.AgreeOutside U₁ M M₁ ∧ Marking.AgreeOutside U₁ M₂ M₁₂ ∧
      Marking.AgreeOutside U₂ M M₂ ∧ Marking.AgreeOutside U₂ M₁ M₁₂ ∧
      l = [M, M₁, M₁₂, M₂, M]) ∨
    ∃ V : Set S, V ⊆ U ∧ Marking.IsRelationPiece V ∧
      ∀ N ∈ l, ∀ N' ∈ l, Marking.AgreeOutside V N N'

/-- The cells of the literal complex of `U`. -/
def relCells (U : Set S) (M₀ : Marking X) (a : Rel U M₀) : Set ((relGraph U M₀).Walk a a) :=
  {p | IsLiteralCell U (p.support.map Subtype.val)}

/-- A smaller piece has fewer steps. -/
theorem IsStepIn.mono (hV : V ⊆ U) (h : IsStepIn V M M') : IsStepIn U M M' :=
  h.imp fun _ hW => ⟨hW.1.trans hV, hW.2⟩

/-- A smaller piece has fewer cells. -/
theorem IsLiteralCell.mono (hV : V ⊆ U) {l : List (Marking X)} (h : IsLiteralCell V l) :
    IsLiteralCell U l := by
  rcases h with ⟨M, M₁, M₁₂, M₂, U₁, U₂, h₁, h₂, h⟩ | ⟨W, hW, h⟩
  · exact .inl ⟨M, M₁, M₁₂, M₂, U₁, U₂, h₁.trans hV, h₂.trans hV, h⟩
  · exact .inr ⟨W, hW.trans hV, h⟩

omit [IsManifold I ∞ S] in
/-- A place of moves is a place of relations. -/
theorem isRelationPiece_of_isMovePiece (h : Marking.IsMovePiece U) :
    Marking.IsRelationPiece U := by
  rcases h with h | h | h
  exacts [.inl ⟨3, by norm_num, h⟩, .inl ⟨4, by norm_num, h⟩, .inr ⟨1, by norm_num, h⟩]

/-- A marking which agrees with `M` outside a part of an adapted set agrees with it outside the
set. -/
theorem agreeOutside_mono (hU : M.IsAdapted U) (hVU : V ⊆ U)
    (h : Marking.AgreeOutside V M M') : Marking.AgreeOutside U M M' := by
  obtain ⟨-, hV', hc, hp, hs⟩ := h
  have hc' : {c ∈ M.curves | ¬ c ⊆ U} = {c ∈ M'.curves | ¬ c ⊆ U} := by
    ext c
    constructor
    · exact fun hcM => ⟨((Set.ext_iff.1 hc c).1 ⟨hcM.1, fun h => hcM.2 (h.trans hVU)⟩).1, hcM.2⟩
    · exact fun hcM => ⟨((Set.ext_iff.1 hc c).2 ⟨hcM.1, fun h => hcM.2 (h.trans hVU)⟩).1, hcM.2⟩
  refine ⟨hU, ⟨outer M U, fun c hcM => (hc' ▸ hcM : c ∈ {c ∈ M'.curves | ¬ c ⊆ U}).1,
    isCutComponent_outer hU⟩, hc', ?_, ?_⟩
  · ext x
    constructor
    · exact fun hx => ⟨((Set.ext_iff.1 hp x).1 ⟨hx.1, fun h => hx.2 (hVU h)⟩).1, hx.2⟩
    · exact fun hx => ⟨((Set.ext_iff.1 hp x).2 ⟨hx.1, fun h => hx.2 (hVU h)⟩).1, hx.2⟩
  · ext A
    constructor
    · intro hA
      have hA' := (Set.ext_iff.1 hs A).1 ⟨hA.1, fun h => hA.2 ⟨h.1, h.2.mono
        (inter_subset_inter_right A hVU)⟩⟩
      exact ⟨hA'.1, fun h => hA.2 ⟨hA.1, h.2⟩⟩
    · intro hA
      have hA' := (Set.ext_iff.1 hs A).2 ⟨hA.1, fun h => hA.2 ⟨h.1, h.2.mono
        (inter_subset_inter_right A hVU)⟩⟩
      exact ⟨hA'.1, fun h => hA.2 ⟨hA.1, h.2⟩⟩

/-- A step inside `U` stays among the markings agreeing with `M₀` outside `U`. -/
theorem agreeOutside_of_isStepIn (hM : Marking.AgreeOutside U M₀ M) (h : IsStepIn U M M') :
    Marking.AgreeOutside U M₀ M' := by
  obtain ⟨V, hVU, -, hMM'⟩ := h
  exact agreeOutside_trans hM (agreeOutside_mono hM.2.1 hVU hMM')

end BordismPresentation.Markings
