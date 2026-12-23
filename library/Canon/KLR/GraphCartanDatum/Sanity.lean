/-
Tests for the Cartan datum of a graph.
-/
import Canon.KLR.GraphCartanDatum
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Tests for the Cartan datum of a graph

The pairing of `KLRAlgebra.graphCartanDatum G` is the bilinear form of the graph and no other
Cartan datum has this pairing; the path graph gives type `A`; the data that come from a graph
are exactly those with symmetrizers `1` and Cartan entries at least `-1`, so `B₂` and the affine
datum `A₁⁽¹⁾` are not among them; and the graph is recovered from its datum.
-/

namespace KLRAlgebra

open QuantumGroup

universe u

variable {I : Type u} (G : SimpleGraph I)

/-- The diagonal entries of the Cartan matrix of a graph are `2`. -/
theorem graphCartanDatum_cartan_self (i : I) : (graphCartanDatum G).cartan i i = 2 :=
  (graphCartanDatum G).cartan_diag i

/-- The Cartan entry of two vertices joined by an edge is `-1`. -/
theorem graphCartanDatum_cartan_of_adj {i j : I} (h : G.Adj i j) :
    (graphCartanDatum G).cartan i j = -1 := by
  simp [graphCartanDatum, graphForm, G.ne_of_adj h, h]

/-- The Cartan entry of two distinct vertices that are not joined is `0`. -/
theorem graphCartanDatum_cartan_of_not_adj {i j : I} (hij : i ≠ j) (h : ¬ G.Adj i j) :
    (graphCartanDatum G).cartan i j = 0 := by
  simp [graphCartanDatum, graphForm, hij, h]

/-- Every symmetrizer of the Cartan datum of a graph is `1`. -/
theorem graphCartanDatum_d (i : I) : (graphCartanDatum G).d i = 1 := rfl

/-- The pairing of the Cartan datum of a graph is the bilinear form of the graph: `i · i = 2`,
`i · j = -1` on an edge, `i · j = 0` otherwise. -/
theorem graphCartanDatum_pairing (i j : I) :
    (graphCartanDatum G).pairing i j = graphForm G i j := by
  simp [CartanDatum.pairing, graphCartanDatum]

/-- The Cartan datum of a graph is symmetric. -/
theorem graphCartanDatum_isSymmetric : (graphCartanDatum G).IsSymmetric :=
  fun i => graphCartanDatum_d G i

/-- The Cartan matrix of a graph is a symmetric matrix. -/
theorem graphCartanDatum_cartan_comm (i j : I) :
    (graphCartanDatum G).cartan i j = (graphCartanDatum G).cartan j i := by
  have h := (graphCartanDatum G).symm i j
  simpa [graphCartanDatum_d] using h

/-- The Cartan datum of a graph is the only Cartan datum whose pairing is the bilinear form of
the graph. -/
theorem eq_graphCartanDatum_of_pairing (C : CartanDatum I)
    (hC : ∀ i j, C.pairing i j = graphForm G i j) : C = graphCartanDatum G := by
  have hd : ∀ i, C.d i = 1 := fun i => by
    have h := hC i i
    simp only [CartanDatum.pairing, C.cartan_diag, graphForm, if_true] at h
    omega
  have hc : C.cartan = Matrix.of (graphForm G) := by
    ext i j
    have h := hC i j
    simpa [CartanDatum.pairing, hd] using h
  obtain ⟨c, d, h1, h2, h3, h4⟩ := C
  have hd' : d = fun _ => 1 := funext hd
  subst hd'
  subst hc
  rfl

/-- The Cartan matrix of the path graph on `n` vertices is Mathlib's Cartan matrix of type
`A`. -/
theorem graphCartanDatum_pathGraph_cartan (n : ℕ) :
    (graphCartanDatum (SimpleGraph.pathGraph n)).cartan = CartanMatrix.A n := by
  ext i j
  simp only [graphCartanDatum, graphForm, Matrix.of_apply, CartanMatrix.A,
    SimpleGraph.pathGraph_adj]

/-- The Cartan datum of the path graph on `n` vertices is the Cartan datum of type `A`. -/
theorem graphCartanDatum_pathGraph (n : ℕ) :
    graphCartanDatum (SimpleGraph.pathGraph n) = CartanDatum.typeA n :=
  (eq_graphCartanDatum_of_pairing _ _ fun i j => by
    rw [← graphCartanDatum_pairing]
    simp only [CartanDatum.pairing, graphCartanDatum_pathGraph_cartan]
    rfl).symm

/-- The Cartan matrix of a graph without edges is twice the identity matrix. -/
theorem graphCartanDatum_bot_cartan [DecidableEq I] :
    (graphCartanDatum (⊥ : SimpleGraph I)).cartan = 2 • (1 : Matrix I I ℤ) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [graphCartanDatum_cartan_self]
  · rw [graphCartanDatum_cartan_of_not_adj _ h (by simp)]
    simp [Matrix.one_apply_ne h]

/-- A Cartan datum comes from a graph exactly when all its symmetrizers are `1` and all entries
of its Cartan matrix are at least `-1`: these are the simply-laced data. -/
theorem exists_graphCartanDatum_eq_iff (C : CartanDatum I) :
    (∃ G : SimpleGraph I, graphCartanDatum G = C) ↔
      (∀ i, C.d i = 1) ∧ ∀ i j, -1 ≤ C.cartan i j := by
  constructor
  · rintro ⟨G, rfl⟩
    refine ⟨fun i => rfl, fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij
      rw [graphCartanDatum_cartan_self]
      norm_num
    · by_cases h : G.Adj i j
      · rw [graphCartanDatum_cartan_of_adj G h]
      · rw [graphCartanDatum_cartan_of_not_adj G hij h]
        norm_num
  · rintro ⟨hd, hc⟩
    have hsymm : ∀ i j, C.cartan i j = C.cartan j i := fun i j => by
      have h := C.symm i j
      simpa [hd] using h
    refine ⟨⟨fun i j => i ≠ j ∧ C.cartan i j = -1,
      ⟨fun i j h => ⟨h.1.symm, by rw [hsymm j i]; exact h.2⟩⟩, ⟨fun i h => h.1 rfl⟩⟩,
      (eq_graphCartanDatum_of_pairing _ C fun i j => ?_).symm⟩
    simp only [CartanDatum.pairing, hd, Nat.cast_one, one_mul, graphForm]
    by_cases hij : i = j
    · subst hij
      simp [C.cartan_diag]
    · have h1 := C.cartan_nonpos i j hij
      have h2 := hc i j
      rw [if_neg hij]
      by_cases h : C.cartan i j = -1
      · rw [if_pos ⟨hij, h⟩, h]
      · rw [if_neg fun h' => h h'.2]
        omega

/-- The Cartan datum of type `B₂` is not the Cartan datum of a graph. -/
theorem graphCartanDatum_ne_typeB2 (G : SimpleGraph (Fin 2)) :
    graphCartanDatum G ≠ CartanDatum.typeB2 := fun h => by
  have h1 := ((exists_graphCartanDatum_eq_iff CartanDatum.typeB2).1 ⟨G, h⟩).1 1
  revert h1
  decide

/-- The affine Cartan datum `A₁⁽¹⁾` is not the Cartan datum of a graph: a simple graph has no
double edge. -/
theorem graphCartanDatum_ne_affineA1 (G : SimpleGraph (Fin 2)) :
    graphCartanDatum G ≠ CartanDatum.affineA1 := fun h => by
  have h1 := ((exists_graphCartanDatum_eq_iff CartanDatum.affineA1).1 ⟨G, h⟩).2 0 1
  revert h1
  decide

/-- A graph is recovered from its Cartan datum: two vertices are joined exactly when their Cartan
entry is `-1`. -/
theorem adj_iff_graphCartanDatum_cartan (i j : I) :
    G.Adj i j ↔ (graphCartanDatum G).cartan i j = -1 := by
  refine ⟨graphCartanDatum_cartan_of_adj G, fun h => ?_⟩
  by_contra hadj
  by_cases hij : i = j
  · subst hij
    rw [graphCartanDatum_cartan_self] at h
    norm_num at h
  · rw [graphCartanDatum_cartan_of_not_adj G hij hadj] at h
    norm_num at h

/-- Distinct graphs have distinct Cartan data. -/
theorem graphCartanDatum_injective :
    Function.Injective (graphCartanDatum : SimpleGraph I → CartanDatum I) := fun G H h => by
  ext i j
  rw [adj_iff_graphCartanDatum_cartan, adj_iff_graphCartanDatum_cartan, h]

end KLRAlgebra
