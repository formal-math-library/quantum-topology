/-
The classes of three arcs twisted by a commutator.
-/
import Canon.Lemmas.FurtherTheory.RealisedLinking
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.BorromeanArcs
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.StandardRealised
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueClasses
import Canon.Lemmas.FiniteTypeFoundations.QTangle.BoundaryPairs

/-!
# The classes of the Borromean arcs

Three top arcs twisted by a commutator of clasps cross each other, with signs, zero times.  So
their diagram presents a Lagrangian class with linking matrix zero.

## Main results

* `FiniteTypeFoundations.exists_borromeanClass`.
-/

noncomputable section

namespace FiniteTypeFoundations

open BorromeanArcs in
/-- The components of the Borromean arcs cross, with signs, zero times. -/
theorem writhe_borromeanArcs (σ : Fin 4 → Bool) (x y : ArcIndex 3 0 ⊕ Fin 0) :
    (borromeanArcs σ).writhe x y = 0 := by
  let t (j i : ℕ) : Option (ArcIndex 3 0 ⊕ Fin 0) :=
    if i < (table.getD j []).length then some (piece (Relations.thread table (j, i))).1 else none
  have ht : ∀ j i x, (j, i) ∈ BorromeanArcs.walk x ↔ t j i = some x := fun j i x => by
    simp only [t, mem_walk, Option.ite_none_right_eq_some, Option.some.injEq]
  let g (l : List Kontsevich.Level) (x y : ArcIndex 3 0 ⊕ Fin 0) : Fin l.length → ℤ := fun j =>
    match l[j].shape with
    | .crossing pos _ i =>
      if (t j i = some x ∧ t j (i + 1) = some y) ∨ (t j i = some y ∧ t j (i + 1) = some x) then
        (if pos then 1 else -1) *
          (if QTangle.isUp (bulletWord tripleWord) l (j, i) =
            QTangle.isUp (bulletWord tripleWord) l (j, i + 1) then 1 else -1)
      else 0
    | _ => 0
  have e : ∀ σ x y, (borromeanArcs σ).writhe x y = ∑ j, g (BorromeanArcs.levels σ) x y j :=
    fun σ x y => Finset.sum_congr rfl fun j _ => by
      simp only [g, ← ht]
      cases h : (borromeanArcs σ).levels[j].shape <;>
        simp_all [QTangleDecomposition.crossingSign, borromeanArcs, QTangleDecomposition.isUp]
  have key : ∀ a b c d x y, ∑ j, g (BorromeanArcs.levels ![a, b, c, d]) x y j = 0 := by
    decide +kernel
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, σ = ![a, b, c, d] :=
    ⟨σ 0, σ 1, σ 2, σ 3, by ext i; fin_cases i <;> rfl⟩
  rw [e]
  exact key a b c d x y

/-- The Borromean arcs have the places of standard ends. -/
theorem places_borromeanArcs (σ : Fin 4 → Bool) (i : ArcIndex 3 0) :
    (borromeanArcs σ).entryPlace (.inl i) = endPlace i false ∧
      (borromeanArcs σ).exitPlace (.inl i) = endPlace i true := by
  have key : ∀ a b c d (j : Fin 3),
      (borromeanArcs ![a, b, c, d]).entryPlace (.inl (.inl j)) = (true, 2 * (j : ℕ)) ∧
        (borromeanArcs ![a, b, c, d]).exitPlace (.inl (.inl j)) = (true, 2 * (j : ℕ) + 1) := by
    decide +kernel
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, σ = ![a, b, c, d] :=
    ⟨σ 0, σ 1, σ 2, σ 3, by ext i; fin_cases i <;> rfl⟩
  rcases i with j | j
  · simpa [endPlace, pairRank_eq] using key a b c d j
  · exact j.elim0

/-- **The Borromean arcs present a class with linking matrix zero.** -/
theorem exists_borromeanClass (σ : Fin 4 → Bool) :
    ∃ (c : LagrangianClass 3 0) (S : FramedTangleB (3 + 0) 0),
      (borromeanArcs σ).Presents (presentationComponents 3 0 0) S ∧ IsPresentedClass S c.1 ∧
        c.HasLinking 0 := by
  obtain ⟨S, hS, hD⟩ := QTangleDecomposition.exists_presents_standard (D := borromeanArcs σ)
    (fun _ => rfl)
    (fun i => (places_borromeanArcs σ i).1) fun i => (places_borromeanArcs σ i).2
  obtain ⟨S', x, -, hD', hx, -⟩ := hS.exists_presents_isPresentedClass hD
  obtain ⟨M, rfl, hM⟩ := hx.exists_isLinkingMatrix (L := 0) hD'
    fun a b => by simpa using writhe_borromeanArcs σ (.inl a) (.inl b)
  exact ⟨⟨_, M, rfl, hM.isLagrangian fun _ _ => rfl⟩, S', hD', hx, M, rfl, hM⟩

end FiniteTypeFoundations

end
