/-
Tests for complexes of local changes.
-/
import Canon.FurtherTheory.LocalChange
import Canon.FurtherTheory.LocalChange.Witnesses.Functions
import Canon.Surface.MarkingComplex
import Mathlib.InformationTheory.Hamming

/-!
# Tests for complexes of local changes

* Functions of which one value changes at a time are joined when they differ at one place.  Their
  squares are changes at two places, and with the loops at one place they give a simply connected
  complex.  When several values may change at once, the Hamming distance decides, and no value
  changes in two successive steps of a square.
* Finite sets up to their size show how the members of the classes are to be chosen.
* Without larger regions one place has no cells, and three values make a loop which is not null.
* The complex of the markings of a surface, with its moves and cells, is an example.
-/

namespace FurtherTheory.LocalChangeSanity

open Set SimpleGraph

variable {ι β : Type*}

/-- Value. When functions may change at one place at a time, two of them are joined if they differ
at exactly one place. -/
theorem adj_iff {f g : ι → β} :
    (localChangeGraph ⊥ (fun U (f g : ι → β) => EqOn f g Uᶜ) (range singleton)).Adj ⟦f⟧ ⟦g⟧ ↔
      ∃! i, f i ≠ g i :=
  placeGraph_adj_iff

/-- Value. When up to `k` values may change at once, two functions are joined if their Hamming
distance is between `1` and `k`.  The regions are here finite sets of places. -/
theorem adj_iff_hammingDist [Fintype ι] [DecidableEq β] {k : ℕ} {f g : ι → β} :
    (localChangeGraph ⊥ (fun (U : Finset ι) (f g : ι → β) => ∀ i ∉ U, f i = g i)
      {U | U.card ≤ k}).Adj ⟦f⟧ ⟦g⟧ ↔ 0 < hammingDist f g ∧ hammingDist f g ≤ k := by
  have e : ∀ {x y : ι → β}, (⟦x⟧ : Quotient (⊥ : Setoid (ι → β))) = ⟦y⟧ ↔ x = y := Quotient.eq
  have key : ∀ {x y : ι → β} {U : Finset ι}, (∀ i ∉ U, x i = y i) →
      hammingDist x y ≤ U.card := fun h =>
    Finset.card_le_card fun i hi => by_contra fun hU => (Finset.mem_filter.1 hi).2 (h i hU)
  simp only [localChangeGraph, fromRel_adj, ne_eq, e, hammingDist_pos]
  refine and_congr_right fun _ => ⟨?_, fun h => .inl ⟨_, h, f, g, rfl, rfl, fun i hi => ?_⟩⟩
  · rintro (⟨U, hU, x, y, rfl, rfl, h⟩ | ⟨U, hU, x, y, rfl, rfl, h⟩)
    · exact (key h).trans hU
    · exact (hammingDist_comm _ _).trans_le ((key h).trans hU)
  · by_contra hne
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)

/-- Value. Finite sets to which one element may be added or from which one may be removed, taken up
to their number of elements: two classes are joined when these numbers differ by one. -/
theorem adj_card_iff {A B : Finset ι} : (localChangeGraph (Setoid.ker Finset.card)
    (fun U (A B : Finset ι) => (A : Set ι) \ U = (B : Set ι) \ U) (range singleton)).Adj
      ⟦A⟧ ⟦B⟧ ↔ A.card + 1 = B.card ∨ B.card + 1 = A.card := by
  classical
  have e : ∀ {A B : Finset ι}, (⟦A⟧ : Quotient (Setoid.ker (Finset.card (α := ι)))) = ⟦B⟧ ↔
      A.card = B.card := Quotient.eq
  simp only [localChangeGraph, fromRel_adj, ne_eq, exists_range_iff, e]
  have card : ∀ {x y : Finset ι} {i : ι}, (x : Set ι) \ {i} = (y : Set ι) \ {i} →
      x.card ≤ y.card + 1 := fun {x y i} h => by
    have h : x.erase i = y.erase i := by exact_mod_cast h
    have h1 := Finset.pred_card_le_card_erase (s := x) (a := i)
    have h2 := Finset.card_erase_le (s := y) (a := i)
    rw [h] at h1
    omega
  have step : ∀ {A B : Finset ι}, A.card + 1 = B.card → ∃ (i : ι) (x y : Finset ι),
      x.card = A.card ∧ y.card = B.card ∧ (x : Set ι) \ {i} = (y : Set ι) \ {i} := fun {A B} h => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := A) (t := B) (by omega)
    exact ⟨i, A, insert i A, rfl, (Finset.card_insert_of_notMem hi).trans h, by simp [hi]⟩
  constructor
  · rintro ⟨hne, ⟨i, x, y, hx, hy, h⟩ | ⟨i, x, y, hx, hy, h⟩⟩ <;>
    · have h1 := card h
      have h2 := card h.symm
      omega
  · rintro (h | h)
    exacts [⟨by omega, .inl (step h)⟩, ⟨by omega, .inr (step h)⟩]

/-- Property. Changes at different places commute, so when loops at one place are null, the complex
of the functions on a finite set is simply connected. -/
theorem isSimplyConnectedWith_functions [Finite ι] [Nonempty β] :
    IsSimplyConnectedWith (localChangeCells (⊥ : Setoid (ι → β)) (fun U f g => EqOn f g Uᶜ)
      (range singleton) (range singleton)) :=
  isSimplyConnectedWith_placeCells

/-- Value. Without larger regions the cells are the squares of changes at two different places. -/
theorem mem_cells_iff [DecidableEq ι] {f : ι → β}
    {p : (localChangeGraph ⊥ (fun U (f g : ι → β) => EqOn f g Uᶜ) (range singleton)).Walk
      ⟦f⟧ ⟦f⟧} :
    p ∈ localChangeCells ⊥ (fun U (f g : ι → β) => EqOn f g Uᶜ) (range singleton) ∅ ⟦f⟧ ↔
      ∃ (i j : ι) (b c : β), i ≠ j ∧ p.support = [⟦f⟧, ⟦Function.update f i b⟧,
        ⟦Function.update (Function.update f i b) j c⟧, ⟦Function.update f j c⟧, ⟦f⟧] := by
  have e : ∀ {x y : ι → β}, (⟦x⟧ : Quotient (⊥ : Setoid (ι → β))) = ⟦y⟧ ↔ x = y := Quotient.eq
  have upd : ∀ {x y : ι → β} {i : ι}, EqOn x y {i}ᶜ → y = Function.update x i (y i) :=
    fun {x y i} h => funext fun k => by
      by_cases hk : k = i
      · rw [hk, Function.update_self]
      · rw [Function.update_of_ne hk, h hk]
  constructor
  · rintro (⟨x, x₁, x₁₂, x₂, _, _, ⟨i, rfl⟩, ⟨j, rfl⟩, hd, h₁, h₁', h₂, h₂', hp⟩ | ⟨_, h, -⟩)
    · obtain rfl : f = x := e.1 (List.cons.inj (p.cons_tail_support.trans hp)).1
      have hij : j ≠ i := (disjoint_singleton.1 hd).symm
      refine ⟨i, j, x₁ i, x₁₂ j, hij.symm, ?_⟩
      rw [hp, ← upd h₁, ← upd h₂', ← h₁' hij, ← upd h₂]
    · exact h.elim
  · rintro ⟨i, j, b, c, hij, hp⟩
    refine .inl ⟨f, _, _, _, {i}, {j}, ⟨i, rfl⟩, ⟨j, rfl⟩, disjoint_singleton.2 hij, ?_, ?_, ?_, ?_,
      hp⟩
    · exact fun k hk => (Function.update_of_ne hk _ _).symm
    · intro k hk
      by_cases h : k = j
      · simp [h]
      · rw [Function.update_of_ne h, Function.update_of_ne h, Function.update_of_ne hk]
    · exact fun k hk => (Function.update_of_ne hk _ _).symm
    · exact fun k hk => (Function.update_of_ne hk _ _).symm

/-- Value. When any number of values may change at once, the cells of length four are the closed
walks on which no value changes in two successive steps. -/
theorem mem_cells_univ_iff {f f₁ f₁₂ f₂ : ι → β}
    {p : (localChangeGraph ⊥ (fun U (f g : ι → β) => EqOn f g Uᶜ) univ).Walk ⟦f⟧ ⟦f⟧}
    (hp : p.support = [⟦f⟧, ⟦f₁⟧, ⟦f₁₂⟧, ⟦f₂⟧, ⟦f⟧]) :
    p ∈ localChangeCells ⊥ (fun U (f g : ι → β) => EqOn f g Uᶜ) univ ∅ ⟦f⟧ ↔
      ∀ i, (f i = f₁ i ∨ f₁ i = f₁₂ i) ∧ (f₁ i = f₁₂ i ∨ f₁₂ i = f₂ i) ∧
        (f₁₂ i = f₂ i ∨ f₂ i = f i) ∧ (f₂ i = f i ∨ f i = f₁ i) := by
  have e : ∀ {x y : ι → β}, (⟦x⟧ : Quotient (⊥ : Setoid (ι → β))) = ⟦y⟧ ↔ x = y := Quotient.eq
  constructor
  · rintro (⟨x, x₁, x₁₂, x₂, U, V, -, -, hd, h₁, h₁', h₂, h₂', hs⟩ | ⟨_, h, -⟩) i
    · simp only [hp, List.cons.injEq, e, and_true] at hs
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hs
      by_cases hi : i ∈ U
      · have hV : i ∉ V := disjoint_left.1 hd hi
        simp [h₂ hV, h₂' hV]
      · simp [h₁ hi, h₁' hi]
    · exact h.elim
  · intro h
    refine .inl ⟨f, f₁, f₁₂, f₂, {i | f i ≠ f₁ i ∨ f₂ i ≠ f₁₂ i}, {i | f i ≠ f₂ i ∨ f₁ i ≠ f₁₂ i},
      trivial, trivial, disjoint_left.2 fun i hi hi' => ?_, fun i hi => ?_, fun i hi => ?_,
      fun i hi => ?_, fun i hi => ?_, hp⟩
    · have := h i
      grind
    all_goals
      by_contra hne
      exact hi (by simp [hne])

/-- Value. Finite sets up to their number of elements, of which only the element `i` may change:
the cells are the closed walks between the classes of two sets that differ in `i` alone.  The
members must agree outside the region all at once, not only along each edge. -/
theorem mem_cells_card_iff {i : ι} {A : Finset ι}
    {p : (localChangeGraph (Setoid.ker Finset.card)
      (fun U (A B : Finset ι) => (A : Set ι) \ U = (B : Set ι) \ U) {{i}}).Walk ⟦A⟧ ⟦A⟧} :
    p ∈ localChangeCells (Setoid.ker Finset.card)
      (fun U (A B : Finset ι) => (A : Set ι) \ U = (B : Set ι) \ U) {{i}} {{i}} ⟦A⟧ ↔
      ∃ B : Finset ι, ∃ hB : i ∉ B, ∀ c ∈ p.support, c = ⟦B⟧ ∨ c = ⟦B.cons i hB⟧ := by
  classical
  constructor
  · rintro (⟨_, _, _, _, _, _, rfl, rfl, hd, -⟩ | ⟨_, rfl, l, hl, hp⟩)
    · exact (singleton_ne_empty i (disjoint_self.1 hd)).elim
    · obtain ⟨B, hB⟩ : ∃ B, B ∈ l := by
        have : ⟦A⟧ ∈ l.map (⟦·⟧) := hp ▸ p.start_mem_support
        obtain ⟨B, hB, -⟩ := List.mem_map.1 this
        exact ⟨B, hB⟩
      refine ⟨B.erase i, B.notMem_erase i, fun c hc => ?_⟩
      rw [hp] at hc
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hc
      have h : (C : Set ι) \ {i} = (B : Set ι) \ {i} := hl C hC B hB
      replace h : C.erase i = B.erase i := by exact_mod_cast h
      by_cases hi : i ∈ C
      · right
        rw [Finset.cons_eq_insert, ← h, Finset.insert_erase hi]
      · left
        rw [← h, Finset.erase_eq_of_notMem hi]
  · rintro ⟨B, hB, h⟩
    let r : Quotient (Setoid.ker (Finset.card (α := ι))) → Finset ι := fun c =>
      if c = ⟦B⟧ then B else B.cons i hB
    have hr : ∀ c, r c = B ∨ r c = B.cons i hB := fun c => by
      by_cases hc : c = ⟦B⟧
      · exact .inl (if_pos hc)
      · exact .inr (if_neg hc)
    have ag : ∀ c, (r c : Set ι) \ {i} = (B : Set ι) \ {i} := fun c => by
      rcases hr c with h | h <;> simp [h]
    refine .inr ⟨_, rfl, p.support.map r, ?_, ?_⟩
    · simp only [List.mem_map]
      rintro _ ⟨c, -, rfl⟩ _ ⟨d, -, rfl⟩
      exact (ag c).trans (ag d).symm
    · rw [List.map_map, eq_comm]
      refine List.map_congr_left (g := id) (fun c hc => ?_) |>.trans (List.map_id _)
      by_cases hcB : c = ⟦B⟧
      · exact (congrArg _ (if_pos hcB)).trans hcB.symm
      · exact (congrArg _ (if_neg hcB)).trans ((h c hc).resolve_left hcB).symm

/-- Non-example. One place alone has no cells when no larger region is given. -/
theorem cells_eq_empty [Subsingleton ι] (a : Quotient (⊥ : Setoid (ι → β))) :
    localChangeCells ⊥ (fun U (f g : ι → β) => EqOn f g Uᶜ) (range singleton) ∅ a = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  rcases hp with ⟨_, _, _, _, _, _, ⟨i, rfl⟩, ⟨j, rfl⟩, hd, -⟩ | ⟨_, h, -⟩
  · exact disjoint_singleton.1 hd (Subsingleton.elim i j)
  · exact (notMem_empty _ h).elim

section Surface

open Surface
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S}

/-- Example. The graph of moves on the markings of a surface is a graph of local changes. -/
theorem eq_moveGraph :
    localChangeGraph (Marking.setoid X) Marking.AgreeOutside {U | Marking.IsMovePiece U} =
      moveGraph X := by
  refine congrArg SimpleGraph.fromRel (funext fun a => funext fun b => propext ?_)
  exact ⟨fun ⟨U, hU, M, M', e, e', h⟩ => ⟨M, M', U, e, e', hU, h⟩,
    fun ⟨M, M', U, e, e', hU, h⟩ => ⟨U, hU, M, M', e, e', h⟩⟩

/-- Example. The cells of the complex of markings are the cells of local changes. -/
theorem mem_moveCells_iff {a : MarkingClass X} {p : (moveGraph X).Walk a a}
    {q : (localChangeGraph (Marking.setoid X) Marking.AgreeOutside
      {U | Marking.IsMovePiece U}).Walk a a} (h : p.support = q.support) :
    q ∈ localChangeCells (Marking.setoid X) Marking.AgreeOutside {U | Marking.IsMovePiece U}
      {U | Marking.IsRelationPiece U} a ↔ p ∈ moveCells X a := by
  simp only [localChangeCells, moveCells, mem_ofPred_eq, ← h]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · exact fun ⟨U, hU, l, hl, e⟩ => ⟨U, l, hU, e, hl⟩
  · exact fun ⟨U, l, hU, e, hl⟩ => ⟨U, hU, l, hl, e⟩

end Surface

end FurtherTheory.LocalChangeSanity
