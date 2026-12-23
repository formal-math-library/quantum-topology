/-
The Neumann moves on plumbing trees.
-/
import Canon.GPPV.BlowUp
import Canon.Lemmas.Plumbing.BlowUpLabel
import Canon.Lemmas.Plumbing.ZhatRelabel
import Mathlib.Logic.Relation

/-!
# The Neumann moves on plumbing trees

Two plumbing trees present one 3-manifold exactly when three moves join them: a vertex of weight
`±1` is put in the middle of an edge or at the end of a new edge, or a vertex of weight `0` between
two vertices is absorbed and these two become one.  `Plumbing.BlowUpEquivalent` allows only the
first two moves, and only with the weight `-1`, along with labels of spinᶜ structures.  Between
negative definite trees nothing is lost by this: the chains of all moves through such trees are the
same, and each of them carries every label along.

## Main definitions

* `NeumannMoves.Move`: the moves of the figure, with both signs, and the renumberings.
* `NeumannMoves.Tree`: the negative definite plumbing trees.

## Main results

* `NeumannMoves.eqvGen_iff`: a chain of moves through negative definite trees exists exactly when
  there is a chain of blow-ups and blow-downs for some labels.
* `NeumannMoves.exists_label`: then every label has a partner.
-/

open Plumbing Plumbing.Graph

namespace Checks.NeumannMoves

variable {s t : ℕ}

/-- The graph `Γ` with a new vertex of weight `ε` in the middle of the edge from `u` to `v`; the
weights of `u` and `v` change by `ε`. -/
def subdivide (Γ : Graph s) (ε : ℤ) (u v : Fin s) : Graph (s + 1) where
  graph := (Γ.graph.deleteEdges {s(u, v)}).map Fin.castSuccEmb ⊔
    SimpleGraph.edge u.castSucc (Fin.last s) ⊔ SimpleGraph.edge v.castSucc (Fin.last s)
  weight := Fin.snoc (fun w ↦ if w = u ∨ w = v then Γ.weight w + ε else Γ.weight w) ε

/-- The graph `Γ` with a new leaf of weight `ε` at the vertex `v`, whose weight changes by `ε`. -/
def addLeaf (Γ : Graph s) (ε : ℤ) (v : Fin s) : Graph (s + 1) where
  graph := Γ.graph.map Fin.castSuccEmb ⊔ SimpleGraph.edge v.castSucc (Fin.last s)
  weight := Fin.snoc (Function.update Γ.weight v (Γ.weight v + ε)) ε

/-- The vertex `w` of `Γ` pulled apart: it keeps the weight `Γ.weight w - m` and the edges to the
vertices outside `B`, a new vertex of weight `m` gets the edges to those in `B`, and between the two
stands a new vertex of weight `0`. -/
def split (Γ : Graph s) (w : Fin s) (B : Set (Fin s)) (m : ℤ) : Graph (s + 1 + 1) where
  graph := ((Γ.graph.deleteEdges ((s(w, ·)) '' B)).map Fin.castSuccEmb ⊔
      SimpleGraph.edge w.castSucc (Fin.last s)).map Fin.castSuccEmb ⊔
    SimpleGraph.edge (Fin.last s).castSucc (Fin.last (s + 1)) ⊔
    SimpleGraph.fromEdgeSet ((fun b : Fin s ↦ s(b.castSucc.castSucc, Fin.last (s + 1))) ''
      {b ∈ B | Γ.graph.Adj w b})
  weight := Fin.snoc (Fin.snoc (Function.update Γ.weight w (Γ.weight w - m)) 0) m

/-- The **Neumann moves** on plumbing graphs, each read towards the graph with more vertices, and
the renumberings of the vertices. -/
inductive Move : {s t : ℕ} → Graph s → Graph t → Prop
  | renumber {s t : ℕ} (Γ : Graph s) (σ : Fin s ≃ Fin t) :
      Move Γ ⟨Γ.graph.map σ.toEmbedding, Γ.weight ∘ σ.symm⟩
  | edge {s : ℕ} (Γ : Graph s) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {u v : Fin s}
      (h : Γ.graph.Adj u v) : Move Γ (subdivide Γ ε u v)
  | leaf {s : ℕ} (Γ : Graph s) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (v : Fin s) :
      Move Γ (addLeaf Γ ε v)
  | split {s : ℕ} (Γ : Graph s) (w : Fin s) (B : Set (Fin s)) (m : ℤ) : Move Γ (split Γ w B m)

/-- The negative definite plumbing trees. -/
abbrev Tree :=
  {X : Σ s, Graph s // X.2.graph.IsTree ∧ X.2.IsNegativeDefinite}

/-- The weights of a negative definite graph are negative. -/
theorem weight_neg {Γ : Graph s} (h : Γ.IsNegativeDefinite) (v : Fin s) : Γ.weight v < 0 := by
  have h1 := h.diag_pos (i := v)
  simpa [linkingMatrix] using h1

/-- A move to a negative definite graph that is no renumbering is a blow-up. -/
theorem isBlowUp_or {Γ : Graph s} {Γ' : Graph t} (h : Move Γ Γ') (hΓ' : Γ'.IsNegativeDefinite) :
    (∃ σ : Fin s ≃ Fin t, Γ' = ⟨Γ.graph.map σ.toEmbedding, Γ.weight ∘ σ.symm⟩) ∨
      ∃ e : t = s + 1, Γ.IsBlowUp (e ▸ Γ') := by
  cases h with
  | renumber _ σ => exact .inl ⟨σ, rfl⟩
  | edge _ hε h =>
    obtain rfl | rfl := hε
    · exact absurd (weight_neg hΓ' (Fin.last _)) (by simp [subdivide])
    · exact .inr ⟨rfl, .inr ⟨_, _, h, rfl⟩⟩
  | leaf _ hε v =>
    obtain rfl | rfl := hε
    · have h1 : (addLeaf Γ 1 v).weight (Fin.last _) = 1 := Fin.snoc_last (α := fun _ ↦ ℤ) _ _
      exact absurd (weight_neg hΓ' (Fin.last _)) (by rw [h1]; decide)
    · exact .inr ⟨rfl, .inl ⟨v, rfl⟩⟩
  | split _ w B m =>
    have h1 : (split Γ w B m).weight (Fin.last _).castSucc = 0 :=
      (Fin.snoc_castSucc (α := fun _ ↦ ℤ) _ _ _).trans (Fin.snoc_last (α := fun _ ↦ ℤ) _ _)
    exact absurd (weight_neg hΓ' (Fin.last _).castSucc) (by rw [h1]; exact lt_irrefl _)

/-- A label of a blow-up comes from a label of the graph. -/
theorem exists_isBlowUpLabel {Γ : Graph s} {Γ' : Graph (s + 1)} (h : Γ.IsBlowUp Γ')
    {b' : Fin (s + 1) → ℤ} (hb' : Γ'.IsSpinCLabel b') : ∃ b, Γ.IsBlowUpLabel Γ' b b' := by
  obtain ⟨χ, hold, hcol, hrow, hnew, -⟩ := h.exists_indicator
  refine ⟨Fin.init b' + b' (Fin.last s) • χ,
    isBlowUpLabel_of_sameSpinCLabel hold hcol hrow hnew h (fun i ↦ ?_) hb' ⟨0, by simp⟩⟩
  obtain ⟨h1, h2⟩ := degree_of_blowUp hold hcol hrow hnew
  obtain ⟨a, ha⟩ := (hb' i.castSucc).dvd
  obtain ⟨c, hc⟩ := (hb' (Fin.last s)).dvd
  obtain ⟨d, hd⟩ := (Int.even_mul_succ_self (χ i)).two_dvd
  refine Int.modEq_iff_dvd.2 ⟨a - d + c * χ i, ?_⟩
  rw [h1] at ha
  rw [h2] at hc
  simp only [Fin.init, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination ha + χ i * hc - hd

/-- A renumbered tree is a tree. -/
theorem isTree_map {G : SimpleGraph (Fin s)} (h : G.IsTree) (σ : Fin s ≃ Fin t) :
    (G.map σ.toEmbedding).IsTree :=
  (SimpleGraph.Iso.map σ G).isTree_iff.1 h

/-- A renumbered graph is negative definite. -/
theorem isNegativeDefinite_renumber {Γ : Graph s} (h : Γ.IsNegativeDefinite) (σ : Fin s ≃ Fin t) :
    (⟨Γ.graph.map σ.toEmbedding, Γ.weight ∘ σ.symm⟩ : Graph t).IsNegativeDefinite := by
  rw [IsNegativeDefinite, linkingMatrix_relabel]
  exact h.submatrix σ.symm.injective

/-- The labels of a renumbered graph. -/
theorem isSpinCLabel_renumber (Γ : Graph s) (σ : Fin s ≃ Fin t) (b : Fin t → ℤ) :
    (⟨Γ.graph.map σ.toEmbedding, Γ.weight ∘ σ.symm⟩ : Graph t).IsSpinCLabel b ↔
      Γ.IsSpinCLabel (b ∘ σ) := by
  simp only [IsSpinCLabel, degree_relabel]
  exact σ.symm.forall_congr (by simp)

/-- The ends of a chain of blow-ups are negative definite trees with labels. -/
theorem ends {Γ : Graph s} {b : Fin s → ℤ} {Γ' : Graph t} {b' : Fin t → ℤ}
    (h : BlowUpEquivalent Γ b Γ' b') :
    ((Γ.graph.IsTree ∧ Γ.IsNegativeDefinite) ∧ Γ.IsSpinCLabel b) ∧
      (Γ'.graph.IsTree ∧ Γ'.IsNegativeDefinite) ∧ Γ'.IsSpinCLabel b' := by
  induction h with
  | relabel Γ b σ ht hn hb =>
    exact ⟨⟨⟨ht, hn⟩, hb⟩, ⟨isTree_map ht σ, isNegativeDefinite_renumber hn σ⟩,
      (isSpinCLabel_renumber Γ σ _).2 (by simpa [Function.comp_assoc] using hb)⟩
  | sameLabel Γ b b' ht hn hb h =>
    obtain ⟨n, hn'⟩ := h
    refine ⟨⟨⟨ht, hn⟩, hb⟩, ⟨ht, hn⟩, fun v ↦ ?_⟩
    have h1 : b' v = b v + 2 * (Γ.linkingMatrix.mulVec n) v := by
      have := congrFun hn' v
      simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at this
      omega
    rw [h1]
    exact (Int.add_mul_emod_self_left _ _ _).trans (hb v)
  | blowUp Γ Γ' b b' ht hn ht' hn' h => exact ⟨⟨⟨ht, hn⟩, h.2.1⟩, ⟨ht', hn'⟩, h.2.2.1⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ⟨ih.1, ih'.2⟩

/-- A move between negative definite trees carries the labels along, in both directions. -/
theorem exists_of_move {Γ : Graph s} {Γ' : Graph t} (h : Move Γ Γ')
    (hΓ : Γ.graph.IsTree ∧ Γ.IsNegativeDefinite) (hΓ' : Γ'.graph.IsTree ∧ Γ'.IsNegativeDefinite) :
    (∀ b, Γ.IsSpinCLabel b → ∃ b', BlowUpEquivalent Γ b Γ' b') ∧
      ∀ b', Γ'.IsSpinCLabel b' → ∃ b, BlowUpEquivalent Γ b Γ' b' := by
  obtain ⟨σ, rfl⟩ | ⟨rfl, h⟩ := isBlowUp_or h hΓ'.2
  · refine ⟨fun b hb ↦ ⟨_, .relabel Γ b σ hΓ.1 hΓ.2 hb⟩, fun b' hb' ↦ ⟨b' ∘ σ, ?_⟩⟩
    convert BlowUpEquivalent.relabel Γ (b' ∘ σ) σ hΓ.1 hΓ.2
      ((isSpinCLabel_renumber Γ σ b').1 hb')
    simp [Function.comp_assoc]
  · exact ⟨fun b hb ↦ (h.exists_isBlowUpLabel hb).imp fun b' h' ↦
        .blowUp Γ Γ' b b' hΓ.1 hΓ.2 hΓ'.1 hΓ'.2 h',
      fun b' hb' ↦ (exists_isBlowUpLabel h hb').imp fun b h' ↦
        .blowUp Γ Γ' b b' hΓ.1 hΓ.2 hΓ'.1 hΓ'.2 h'⟩

/-- **Every label is carried along**: when a chain of moves through negative definite trees joins
two of them, each label of the one has a partner on the other, and conversely. -/
theorem exists_label {X Y : Tree}
    (h : Relation.EqvGen (fun X Y : Tree ↦ Move X.1.2 Y.1.2) X Y) :
    (∀ b, X.1.2.IsSpinCLabel b → ∃ b', BlowUpEquivalent X.1.2 b Y.1.2 b') ∧
      ∀ b', Y.1.2.IsSpinCLabel b' → ∃ b, BlowUpEquivalent X.1.2 b Y.1.2 b' := by
  induction h with
  | rel X Y h => exact exists_of_move h X.2 Y.2
  | refl X =>
    have h (b) (hb : X.1.2.IsSpinCLabel b) : BlowUpEquivalent X.1.2 b X.1.2 b :=
      .sameLabel _ b b X.2.1 X.2.2 hb ⟨0, by simp⟩
    exact ⟨fun b hb ↦ ⟨b, h b hb⟩, fun b hb ↦ ⟨b, h b hb⟩⟩
  | symm X Y _ ih =>
    exact ⟨fun b hb ↦ (ih.2 b hb).imp fun _ ↦ .symm, fun b hb ↦ (ih.1 b hb).imp fun _ ↦ .symm⟩
  | trans X Y Z _ _ ih ih' =>
    constructor
    · intro b hb
      obtain ⟨c, hc⟩ := ih.1 b hb
      obtain ⟨d, hd⟩ := ih'.1 c (ends hc).2.2
      exact ⟨d, hc.trans hd⟩
    · intro d hd
      obtain ⟨c, hc⟩ := ih'.2 d hd
      obtain ⟨b, hb⟩ := ih.2 c (ends hc).1.2
      exact ⟨b, hb.trans hc⟩

/-- **The chains of blow-ups are the chains of all Neumann moves**, as long as both stay among the
negative definite trees. -/
theorem eqvGen_iff (X Y : Tree) :
    Relation.EqvGen (fun X Y : Tree ↦ Move X.1.2 Y.1.2) X Y ↔
      ∃ b b', BlowUpEquivalent X.1.2 b Y.1.2 b' := by
  refine ⟨fun h ↦ ⟨fun v ↦ X.1.2.degree v, (exists_label h).1 _ fun v ↦ rfl⟩, ?_⟩
  rintro ⟨b, b', h⟩
  suffices ∀ {s t : ℕ} {Γ : Graph s} {b : Fin s → ℤ} {Γ' : Graph t} {b' : Fin t → ℤ},
      BlowUpEquivalent Γ b Γ' b' → ∀ hΓ hΓ', Relation.EqvGen
        (fun X Y : Tree ↦ Move X.1.2 Y.1.2) ⟨⟨s, Γ⟩, hΓ⟩ ⟨⟨t, Γ'⟩, hΓ'⟩ from this h X.2 Y.2
  intro s t Γ b Γ' b' h
  induction h with
  | relabel Γ b σ => exact fun hΓ hΓ' ↦ .rel _ _ (.renumber Γ σ)
  | sameLabel => exact fun hΓ hΓ' ↦ .refl _
  | blowUp Γ Γ' b b' _ _ _ _ h =>
    intro hΓ hΓ'
    refine .rel _ _ ?_
    obtain ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩ := h.1
    · exact .leaf Γ (.inr rfl) v
    · exact .edge Γ (.inr rfl) huv
  | symm _ ih => exact fun hΓ hΓ' ↦ .symm _ _ (ih hΓ' hΓ)
  | trans h _ ih ih' => exact fun hΓ hΓ' ↦ .trans _ _ _ (ih hΓ (ends h).2.1) (ih' (ends h).2.1 hΓ')

end Checks.NeumannMoves
