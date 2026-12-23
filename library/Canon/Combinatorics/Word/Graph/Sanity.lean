import Canon.Combinatorics.Word.Graph
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

open FreeMonoid

/-- With `λ ≡ 1` on `{true, false}`, the word `true false true` lies in `W_λ`
(no run longer than one, although `true` occurs twice). -/
theorem FreeMonoid.ofList_tft_mem_runBounded_one :
    ofList [true, false, true] ∈ runBounded (fun _ : Bool ↦ (1 : ℕ∞)) := by
  intro p k h
  have hk : k ≤ 3 := by simpa using h.length_le
  interval_cases k
  · simp
  · simp
  · exact absurd h (by cases p <;> decide)
  · exact absurd h (by cases p <;> decide)

/-- Non-instance: with `λ ≡ 1`, the word `true true` (a run of length two) is not in `W_λ`. -/
theorem FreeMonoid.ofList_tt_not_mem_runBounded_one :
    ofList [true, true] ∉ runBounded (fun _ : Bool ↦ (1 : ℕ∞)) := by
  intro h
  have h2 : ((2 : ℕ) : ℕ∞) ≤ 1 := h true 2 ⟨[], [], rfl⟩
  have : (2 : ℕ) ≤ 1 := by exact_mod_cast h2
  omega

/-- Degenerate: `λ ≡ ∞` imposes nothing, `W_λ` is the whole free monoid; `λ ≡ 0` forbids every
letter. -/
theorem FreeMonoid.runBounded_top_and_zero :
    runBounded (fun _ : Bool ↦ (⊤ : ℕ∞)) = Set.univ ∧
      of true ∉ runBounded (fun _ : Bool ↦ (0 : ℕ∞)) := by
  refine ⟨Set.eq_univ_of_forall fun _ _ _ _ ↦ le_top, fun h ↦ ?_⟩
  have h1 : ((1 : ℕ) : ℕ∞) ≤ 0 := h true 1 ⟨[], [], rfl⟩
  have : (1 : ℕ) ≤ 0 := by exact_mod_cast h1
  omega

/-- Degenerate: the empty word lies in every `W_λ`, even for `λ ≡ 0` (the only run occurring in
it is the empty run). -/
theorem FreeMonoid.one_mem_runBounded {α : Type*} (bound : α → ℕ∞) :
    (1 : FreeMonoid α) ∈ runBounded bound := by
  intro p k h
  have hk : k = 0 := by simpa using h.length_le
  simp [hk]

/-- `Γ_{ℂ², λ ≡ 1}`, letters `Bool`, one edge per letter. -/
abbrev boolGraph : Type := WordGraph (fun _ : Bool ↦ 1) (fun _ : Bool ↦ (1 : ℕ∞))

private theorem of_mem_boolBound (b : Bool) : of b ∈ runBounded (fun _ : Bool ↦ (1 : ℕ∞)) := by
  intro p k h
  have hk : k ≤ 1 := by simpa using h.length_le
  show (k : ℕ∞) ≤ 1
  exact_mod_cast hk

private theorem tf_mem_boolBound :
    of true * of false ∈ runBounded (fun _ : Bool ↦ (1 : ℕ∞)) := by
  intro p k h
  have hk : k ≤ 2 := by simpa using h.length_le
  interval_cases k
  · simp
  · simp
  · exact absurd h (by cases p <;> decide)

/-- The vertex `true` of `boolGraph`. -/
def boolGraphT : boolGraph := ⟨of true, of_mem_boolBound true⟩

/-- The vertex `true false` of `boolGraph`. -/
def boolGraphTF : boolGraph := ⟨of true * of false, tf_mem_boolBound⟩

/-- Characterisation: the edge joins `w` to `w p` (letter appended on the right, arrow pointing
away from the root): there is an arrow from `true` to `true false`. -/
theorem FreeMonoid.WordGraph.nonempty_hom_tf : Nonempty (boolGraphT ⟶ boolGraphTF) :=
  ⟨⟨⟨false, 0⟩, rfl⟩⟩

/-- Test (`A` abelian, `λ ≡ 1`): the root has valence `|M| = 2` (no incoming edge, one outgoing
edge per letter). -/
theorem FreeMonoid.WordGraph.root_valence_boolGraph :
    Nat.card (Σ u : boolGraph, u ⟶ WordGraph.root _ _) +
      Nat.card (Σ w : boolGraph, WordGraph.root _ _ ⟶ w) = Fintype.card Bool := by
  have hin : IsEmpty (Σ u : boolGraph, u ⟶ WordGraph.root _ _) := by
    constructor
    rintro ⟨⟨u, hu⟩, ⟨⟨p, i⟩, h⟩⟩
    have h' := congrArg FreeMonoid.toList h
    simp [WordGraph.root] at h'
  have e : (Σ w : boolGraph, WordGraph.root _ _ ⟶ w) ≃ Bool :=
    { toFun := fun x ↦ (Subtype.val x.2).1
      invFun := fun b ↦ ⟨⟨of b, of_mem_boolBound b⟩, ⟨⟨b, 0⟩, (one_mul (of b)).symm⟩⟩
      left_inv := by
        rintro ⟨⟨w, hw⟩, ⟨⟨p, i⟩, h⟩⟩
        change w = 1 * of p at h
        rw [one_mul] at h
        subst h
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_of_isEmpty, Nat.card_congr e, Nat.card_eq_fintype_card]
  rfl

/-- Test (`A` abelian, `λ ≡ 1`): the vertex `true` has valence `|M| = 2`: one edge from the
root and one edge to `true false` (the edge to `true true` is absent). -/
theorem FreeMonoid.WordGraph.valence_boolGraphT :
    Nat.card (Σ u : boolGraph, u ⟶ boolGraphT) +
      Nat.card (Σ w : boolGraph, boolGraphT ⟶ w) = Fintype.card Bool := by
  have hin : ∀ x : Σ u : boolGraph, u ⟶ boolGraphT,
      x = ⟨WordGraph.root _ _, ⟨⟨true, 0⟩, rfl⟩⟩ := by
    rintro ⟨⟨u, hu⟩, ⟨⟨p, i⟩, h⟩⟩
    change of true = u * of p at h
    have h' := congrArg FreeMonoid.toList h
    simp only [toList_of, toList_mul] at h'
    rcases hl : u.toList with _ | ⟨a, l⟩
    · rw [hl] at h'
      simp only [List.nil_append, List.cons.injEq, and_true] at h'
      have hu1 : u = 1 := FreeMonoid.toList.injective hl
      subst hu1
      subst h'
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    · rw [hl] at h'
      simp at h'
  have hout : ∀ x : Σ w : boolGraph, boolGraphT ⟶ w, x = ⟨boolGraphTF, ⟨⟨false, 0⟩, rfl⟩⟩ := by
    rintro ⟨⟨w, hw⟩, ⟨⟨p, i⟩, h⟩⟩
    change w = of true * of p at h
    subst h
    cases p
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    · have h2 : ((2 : ℕ) : ℕ∞) ≤ 1 := hw true 2 ⟨[], [], rfl⟩
      have : (2 : ℕ) ≤ 1 := by exact_mod_cast h2
      omega
  have c1 : Nat.card (Σ u : boolGraph, u ⟶ boolGraphT) = 1 :=
    Nat.card_eq_one_iff_unique.2
      ⟨⟨fun x y ↦ (hin x).trans (hin y).symm⟩, ⟨⟨WordGraph.root _ _, ⟨⟨true, 0⟩, rfl⟩⟩⟩⟩
  have c2 : Nat.card (Σ w : boolGraph, boolGraphT ⟶ w) = 1 :=
    Nat.card_eq_one_iff_unique.2
      ⟨⟨fun x y ↦ (hout x).trans (hout y).symm⟩, ⟨⟨boolGraphTF, ⟨⟨false, 0⟩, rfl⟩⟩⟩⟩
  rw [c1, c2]
  rfl

/-- One letter with `n = 3` (a `M₃` summand) and `λ ≡ ∞`. -/
abbrev unitGraph : Type := WordGraph (fun _ : Unit ↦ 3) (fun _ : Unit ↦ (⊤ : ℕ∞))

/-- Multiplicity: for a letter `p` with `n_p = 3` there are exactly three edges from the root to
`p`. -/
theorem FreeMonoid.WordGraph.card_hom_root_unitGraph :
    Nat.card (WordGraph.root _ _ ⟶ (⟨of (), fun _ _ _ ↦ le_top⟩ : unitGraph)) = 3 := by
  have e : (WordGraph.root _ _ ⟶ (⟨of (), fun _ _ _ ↦ le_top⟩ : unitGraph)) ≃
      (Σ _ : Unit, Fin 3) :=
    Equiv.subtypeUnivEquiv fun x ↦ (one_mul (of x.1)).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp

/-- For `λ ≡ 1`, a word lies in `W_λ` iff no two consecutive letters are equal. -/
theorem FreeMonoid.mem_runBounded_one_iff {α : Type} (w : FreeMonoid α) :
    w ∈ runBounded (fun _ : α ↦ (1 : ℕ∞)) ↔ List.IsChain (· ≠ ·) w.toList := by
  constructor
  · intro h
    refine List.isChain_iff_forall_rel_of_append_cons_cons.2 fun a b l₁ l₂ e hab ↦ ?_
    subst hab
    have h2 : ((2 : ℕ) : ℕ∞) ≤ 1 := h a 2 ⟨l₁, l₂, by simp [e]⟩
    have : (2 : ℕ) ≤ 1 := by exact_mod_cast h2
    omega
  · intro h p k hk
    by_contra hlt
    have h2 : 2 ≤ k := by
      by_contra h'
      exact hlt (show (k : ℕ∞) ≤ 1 by exact_mod_cast (show k ≤ 1 by omega))
    obtain ⟨s, t, e⟩ := hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h2
    have := (List.isChain_iff_forall_rel_of_append_cons_cons.1 h :
      ∀ ⦃a b : α⦄ ⦃l₁ l₂ : List α⦄, _ → _) (a := p) (b := p) (l₁ := s)
      (l₂ := List.replicate j p ++ t) (by rw [← e]; simp [List.replicate_succ])
    exact this rfl

/-- Test (`A` abelian, `λ ≡ 1`), at every vertex: for any finite alphabet `α` with `n ≡ 1` and
`λ ≡ 1`, every vertex has valence (in-degree + out-degree) `|α|`, so `Γ` is the `|α|`-regular
tree. -/
theorem FreeMonoid.WordGraph.valence_eq_card_of_one {α : Type} [Fintype α] [DecidableEq α]
    (v : WordGraph (fun _ : α ↦ 1) (fun _ : α ↦ (1 : ℕ∞))) :
    Nat.card (Σ u, u ⟶ v) + Nat.card (Σ w, v ⟶ w) = Fintype.card α := by
  obtain ⟨w, hw⟩ := v
  have hc := (mem_runBounded_one_iff w).1 hw
  have eout : (Σ w', (⟨w, hw⟩ : WordGraph (fun _ : α ↦ 1) (fun _ : α ↦ (1 : ℕ∞))) ⟶ w') ≃
      {q : α // List.IsChain (· ≠ ·) (w.toList ++ [q])} :=
    { toFun := fun x ↦ ⟨x.2.1.1, by
        obtain ⟨⟨w', hw'⟩, ⟨⟨q, i⟩, h⟩⟩ := x
        change w' = w * of q at h
        subst h
        simpa using (mem_runBounded_one_iff _).1 hw'⟩
      invFun := fun q ↦
        ⟨⟨w * of q.1, (mem_runBounded_one_iff _).2 (by simpa using q.2)⟩, ⟨⟨q.1, 0⟩, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨w', hw'⟩, ⟨⟨q, i⟩, h⟩⟩
        change w' = w * of q at h
        subst h
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr eout]
  rcases List.eq_nil_or_concat' w.toList with hl | ⟨L, b, hl⟩
  · have hw1 : w = 1 := FreeMonoid.toList.injective hl
    subst hw1
    have hin : IsEmpty
        (Σ u, u ⟶ (⟨1, hw⟩ : WordGraph (fun _ : α ↦ 1) (fun _ : α ↦ (1 : ℕ∞)))) := by
      constructor
      rintro ⟨⟨u, hu⟩, ⟨⟨p, i⟩, h⟩⟩
      have h' := congrArg FreeMonoid.toList h
      simp at h'
    rw [Nat.card_of_isEmpty, zero_add, Nat.card_eq_fintype_card]
    simp [hl]
  · have hL : List.IsChain (· ≠ ·) L := by
      rw [hl] at hc; exact (List.isChain_append.1 hc).1
    have hin : ∀ x : Σ u, u ⟶ (⟨w, hw⟩ : WordGraph (fun _ : α ↦ 1) (fun _ : α ↦ (1 : ℕ∞))),
        x = ⟨⟨ofList L, (mem_runBounded_one_iff _).2 hL⟩, ⟨⟨b, 0⟩, by
          apply FreeMonoid.toList.injective; simp [hl]⟩⟩ := by
      rintro ⟨⟨u, hu⟩, ⟨⟨p, i⟩, h⟩⟩
      change w = u * of p at h
      have h' := congrArg FreeMonoid.toList h
      simp only [toList_mul, toList_of, hl] at h'
      obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
      simp only [List.cons.injEq, and_true] at h2
      subst h2
      have : u = ofList L := FreeMonoid.toList.injective (by simp [h1])
      subst this
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    have c1 : Nat.card (Σ u, u ⟶ (⟨w, hw⟩ : WordGraph (fun _ : α ↦ 1)
        (fun _ : α ↦ (1 : ℕ∞)))) = 1 :=
      Nat.card_eq_one_iff_unique.2
        ⟨⟨fun x y ↦ (hin x).trans (hin y).symm⟩,
          ⟨⟨⟨ofList L, (mem_runBounded_one_iff _).2 hL⟩, ⟨⟨b, 0⟩, by
            apply FreeMonoid.toList.injective; simp [hl]⟩⟩⟩⟩
    have hq : ∀ q, List.IsChain (· ≠ ·) (w.toList ++ [q]) ↔ ¬ q = b := by
      intro q
      have hc' : List.IsChain (· ≠ ·) (L ++ [b]) := hl ▸ hc
      rw [hl, List.isChain_append]
      simp [hc', eq_comm]
    rw [c1, Nat.card_eq_fintype_card, Fintype.card_congr (Equiv.subtypeEquivRight hq),
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨b⟩
    omega

/-- Degenerate (empty `M`): over an empty alphabet the graph has a single vertex, the root. -/
theorem FreeMonoid.WordGraph.eq_root_of_isEmpty {α : Type*} [IsEmpty α] (mult : α → ℕ)
    (bound : α → ℕ∞) (v : WordGraph mult bound) : v = WordGraph.root mult bound := by
  obtain ⟨w, hw⟩ := v
  have hw1 : w = 1 := FreeMonoid.toList.injective (List.eq_nil_of_subset_nil fun a _ ↦
    isEmptyElim a)
  subst hw1
  rfl

/-- Degenerate (`n ≡ 0`, e.g. `p = 0`): with no edge labels there are no arrows at all. -/
theorem FreeMonoid.WordGraph.isEmpty_hom_of_mult_zero {α : Type*} (bound : α → ℕ∞)
    (v w : WordGraph (fun _ : α ↦ 0) bound) : IsEmpty (v ⟶ w) :=
  ⟨fun ⟨⟨_, i⟩, _⟩ ↦ i.elim0⟩

/-- Test (`A` abelian): in `A = ℚ × ℚ` the minimal projection `(1, 0)` has `n_p = 1`. -/
theorem Algebra.projectionMultiplicity_prod :
    Algebra.projectionMultiplicity ℚ ((1, 0) : ℚ × ℚ) = 1 := by
  have h : LinearMap.range (LinearMap.mulLeft ℚ ((1, 0) : ℚ × ℚ)) = ℚ ∙ ((1, 0) : ℚ × ℚ) := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.mulLeft_apply, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.1, by ext <;> simp⟩
    · rintro ⟨c, rfl⟩
      exact ⟨(c, 0), by ext <;> simp⟩
  rw [Algebra.projectionMultiplicity, h, finrank_span_singleton (by simp)]

/-- The first-row matrix units `E₀₀, E₀₁` of `M₂(ℚ)`. -/
def firstRowUnits : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ :=
  ![Matrix.single 0 0 1, Matrix.single 0 1 1]

/-- Test (a matrix summand): in `M₂(ℚ)` the minimal projection `E₀₀` has `n_p = dim(E₀₀ M₂) = 2`
(the first row), not `dim(E₀₀ M₂ E₀₀) = 1`. -/
theorem Algebra.projectionMultiplicity_matrix :
    Algebra.projectionMultiplicity ℚ (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ)) = 2 := by
  have hli : LinearIndependent ℚ firstRowUnits := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ ↦ m 0 0) hg
    have h1 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ ↦ m 0 1) hg
    simp [firstRowUnits, Fin.sum_univ_two] at h0 h1
    fin_cases i <;> simp [h0, h1]
  have hr : LinearMap.range (LinearMap.mulLeft ℚ (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ))) =
      Submodule.span ℚ (Set.range firstRowUnits) := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      have ha : LinearMap.mulLeft ℚ (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ)) a =
          a 0 0 • firstRowUnits 0 + a 0 1 • firstRowUnits 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [firstRowUnits, Matrix.mul_apply, Matrix.single_apply]
      rw [ha]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨firstRowUnits i, ?_⟩
      fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
        simp [firstRowUnits, Matrix.mul_apply, Matrix.single_apply]
  rw [Algebra.projectionMultiplicity, hr, finrank_span_eq_card hli, Fintype.card_fin]

/-- The vertex `p q p` of `Γ_{ℂ², λ ≡ 1}` (letters `Bool`, `n ≡ 1`, `λ ≡ 1`): a word of length
three in which the letter `p = true` occurs twice but never consecutively. Jones's first example
(abelian `A`, `λ ≡ 1`: the regular tree of valence `|M|`). -/
def FreeMonoid.WordGraph.altVertex : WordGraph (fun _ : Bool ↦ 1) (fun _ : Bool ↦ (1 : ℕ∞)) :=
  ⟨ofList [true, false, true], ofList_tft_mem_runBounded_one⟩

/-- The word at `altVertex` has length three and uses both letters. -/
theorem FreeMonoid.WordGraph.altVertex_word :
    (WordGraph.altVertex.word.toList.length = 3) ∧
      true ∈ WordGraph.altVertex.word.toList ∧ false ∈ WordGraph.altVertex.word.toList :=
  ⟨rfl, by decide, by decide⟩

/-- Test (Jones, after Definition 3.1.4): in the model `altVertex` lives in, every vertex has
valence `|M| = 2`; in particular `altVertex` does. -/
theorem FreeMonoid.WordGraph.altVertex_valence :
    Nat.card (Σ u, u ⟶ WordGraph.altVertex) + Nat.card (Σ w, WordGraph.altVertex ⟶ w) = 2 :=
  (WordGraph.valence_eq_card_of_one WordGraph.altVertex).trans Fintype.card_bool

/-- Non-instance: appending `p` to `p q p` gives the run `p p`, so `p q p p ∉ W_λ` for `λ ≡ 1`:
the vertex `altVertex` has no edge towards a word ending in `p p`. -/
theorem FreeMonoid.ofList_tft_mul_true_not_mem_runBounded_one :
    ofList [true, false, true] * of true ∉ runBounded (fun _ : Bool ↦ (1 : ℕ∞)) := by
  intro h
  have h2 : ((2 : ℕ) : ℕ∞) ≤ 1 := h true 2 ⟨[true, false], [], rfl⟩
  have : (2 : ℕ) ≤ 1 := by exact_mod_cast h2
  omega

/-- The vertex `p q p` of `Γ_{A,λ ≡ 1}` with `n ≡ 2` (letters `Bool`; `A = M₂(ℂ) ⊕ M₂(ℂ)`, so
`n_p = dim(pA) = 2` for both minimal projections): the multiplicities are visible as two edges
per letter. -/
def FreeMonoid.WordGraph.altVertexTwo :
    WordGraph (fun _ : Bool ↦ 2) (fun _ : Bool ↦ (1 : ℕ∞)) :=
  ⟨ofList [true, false, true], ofList_tft_mem_runBounded_one⟩

private theorem tftf_mem_boolBound :
    ofList [true, false, true] * of false ∈ runBounded (fun _ : Bool ↦ (1 : ℕ∞)) := by
  intro p k h
  have hk : k ≤ 4 := by simpa using h.length_le
  interval_cases k
  · simp
  · simp
  · exact absurd h (by cases p <;> decide)
  · exact absurd h (by cases p <;> decide)
  · exact absurd h (by cases p <;> decide)

/-- The vertex `p q p q` of the same graph, the target of the edges from `altVertexTwo`
labelled `q`. -/
def FreeMonoid.WordGraph.altVertexTwoF :
    WordGraph (fun _ : Bool ↦ 2) (fun _ : Bool ↦ (1 : ℕ∞)) :=
  ⟨ofList [true, false, true] * of false, tftf_mem_boolBound⟩

/-- Test (Definition 3.1.4, `n_q` edges between `w` and `w q`): there are exactly `n_q = 2`
arrows from `p q p` to `p q p q`. -/
theorem FreeMonoid.WordGraph.card_hom_altVertexTwo :
    Nat.card (WordGraph.altVertexTwo ⟶ WordGraph.altVertexTwoF) = 2 := by
  have e : (WordGraph.altVertexTwo ⟶ WordGraph.altVertexTwoF) ≃ Fin 2 :=
    { toFun := fun x ↦ x.1.2
      invFun := fun i ↦ ⟨⟨false, i⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨p, i⟩, h⟩
        have h' : ofList [true, false, true] * of false = ofList [true, false, true] * of p := h
        have hp : p = false := (of_injective (mul_left_cancel h')).symm
        subst hp
        rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Helper (Figure 3.1.5): `A = ℂp + ℂq`, `λ(p) = 1`, `λ(q) = 2`, with `p = true`, `q = false`. -/
abbrev figureBound : Bool → ℕ∞ := fun b ↦ if b then 1 else 2

/-- The word `q q p` lies in `W_λ` for `λ(p) = 1`, `λ(q) = 2` (its longest run `q q` has
length `2 = λ(q)`). -/
theorem FreeMonoid.ofList_fft_mem_runBounded_figureBound :
    ofList [false, false, true] ∈ runBounded figureBound := by
  intro p k h
  have hk : k ≤ 3 := by simpa using h.length_le
  interval_cases k
  · simp
  · cases p <;> simp [figureBound]
  · cases p
    · simp [figureBound]
    · exact absurd h (by decide)
  · exact absurd h (by cases p <;> decide)

/-- The vertex `q q p` of `Γ_{ℂp + ℂq, λ}` with `λ(p) = 1`, `λ(q) = 2` (Jones's Figure 3.1.5):
a vertex that exists only because the bound is not uniform. -/
def FreeMonoid.WordGraph.figureVertex : WordGraph (fun _ : Bool ↦ 1) figureBound :=
  ⟨ofList [false, false, true], ofList_fft_mem_runBounded_figureBound⟩

/-- Non-instance (Figure 3.1.5): `q q q ∉ W_λ` when `λ(q) = 2`. -/
theorem FreeMonoid.ofList_fff_not_mem_runBounded_figureBound :
    ofList [false, false, false] ∉ runBounded figureBound := by
  intro h
  have h3 : ((3 : ℕ) : ℕ∞) ≤ 2 := by simpa [figureBound] using h false 3 ⟨[], [], rfl⟩
  have : (3 : ℕ) ≤ 2 := by exact_mod_cast h3
  omega

/-- Degenerate: the root `∗` (the empty word) as a vertex of the `n ≡ 2`, `λ ≡ 1` graph. -/
def FreeMonoid.WordGraph.emptyVertex : WordGraph (fun _ : Bool ↦ 2) (fun _ : Bool ↦ (1 : ℕ∞)) :=
  WordGraph.root _ _

namespace FreeMonoid

/-- Agreement (Mathlib alias): Jones's `S(M)`, the free semigroup with identity on a set `M` of
projections of `A`, is Mathlib's `FreeMonoid ↥M`: its elements correspond bijectively to the
finite words in the alphabet `M`, the identity is the empty word, and the product is
concatenation of words.
Catalogue: qt-con-free-monoid. -/
theorem freeMonoid_words_agreement {A : Type*} (M : Set A) :
    Function.Bijective (toList : FreeMonoid M → List M) ∧ toList (1 : FreeMonoid M) = [] ∧
      ∀ a b : FreeMonoid M, toList (a * b) = toList a ++ toList b :=
  ⟨toList.bijective, toList_one, toList_mul⟩

end FreeMonoid

namespace Algebra

/-- The vertex `p` (the one-letter word) of `Γ_{M₂(ℚ),λ ≡ ∞}` with `M = {E₀₀}`. -/
def matrixLetterVertex :
    ProjectionWordGraph ℚ ({Matrix.single 0 0 1} : Set (Matrix (Fin 2) (Fin 2) ℚ))
      (fun _ ↦ ⊤) :=
  ⟨of ⟨Matrix.single 0 0 1, rfl⟩, fun _ _ _ ↦ le_top⟩

/-- Test (Definition 3.1.4 with `n_p = dim(pA)`): in `Γ_{A,λ}` for `A = M₂(ℚ)`, `M = {E₀₀}`,
`λ ≡ ∞`, there are exactly `n_p = dim(E₀₀ M₂) = 2` arrows from the root to the vertex `p`; this
rules out an empty or one-point vertex type and multiplicities other than `dim(pA)`.
Catalogue: qt-def-the-graph-a. -/
theorem card_hom_root_projectionWordGraph_matrix :
    Nat.card ((FreeMonoid.WordGraph.root _ _ :
      ProjectionWordGraph ℚ ({Matrix.single 0 0 1} : Set (Matrix (Fin 2) (Fin 2) ℚ))
        (fun _ ↦ ⊤)) ⟶ matrixLetterVertex) = 2 := by
  have e : ((FreeMonoid.WordGraph.root _ _ :
      ProjectionWordGraph ℚ ({Matrix.single 0 0 1} : Set (Matrix (Fin 2) (Fin 2) ℚ))
        (fun _ ↦ ⊤)) ⟶ matrixLetterVertex) ≃
      (Σ p : ({Matrix.single 0 0 1} : Set (Matrix (Fin 2) (Fin 2) ℚ)),
        Fin (projectionMultiplicity ℚ (p : Matrix (Fin 2) (Fin 2) ℚ))) :=
    Equiv.subtypeUnivEquiv fun x ↦ by
      rw [Subsingleton.elim x.1 ⟨Matrix.single 0 0 1, rfl⟩]
      exact (one_mul _).symm
  rw [Nat.card_congr (e.trans (Equiv.uniqueSigma _)), Nat.card_eq_fintype_card,
    Fintype.card_fin]
  exact projectionMultiplicity_matrix

/-- Agreement with Mathlib's `Module.finrank`: `n_p` is the `K`-dimension, as Mathlib's
`Module.finrank` measures it, of the subspace of `A` spanned by the set `pA = {p a | a ∈ A}`
(the source's `dim(pA)`). See also `projectionMultiplicity_one`.
Catalogue: qt-def-the-graph-a. -/
theorem projectionMultiplicity_eq_finrank_span (K : Type*) {A : Type*} [Field K] [Ring A]
    [Algebra K A] (p : A) :
    projectionMultiplicity K p =
      Module.finrank K (Submodule.span K {x | ∃ a : A, p * a = x}) := by
  have h : LinearMap.range (LinearMap.mulLeft K p) =
      Submodule.span K {x | ∃ a : A, p * a = x} := by
    rw [← Submodule.span_eq (LinearMap.range (LinearMap.mulLeft K p))]
    congr 1
  rw [projectionMultiplicity, h]

/-- Agreement with Mathlib's `Module.finrank` at `p = 1`: `n_1 = dim(1 · A) = finrank_K A`.
Catalogue: qt-def-the-graph-a. -/
theorem projectionMultiplicity_one (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A] :
    projectionMultiplicity K (1 : A) = Module.finrank K A := by
  rw [projectionMultiplicity, LinearMap.mulLeft_one, LinearMap.range_id, finrank_top]

end Algebra
