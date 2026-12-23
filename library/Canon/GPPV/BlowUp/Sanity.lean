import Canon.GPPV.BlowUp
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-!
# Tests of blow-ups of plumbing trees

The linking matrix of a blow-up is that of the connected sum with `-ℂP²` in the old basis, and a
blow-up is a negative definite tree exactly if the graph is; the characteristic vectors have the
parities of the weights and see conjugation; the labels of a blow-up correspond one to one and have
the source's formulas; the lens space of the vertex `-3`; and the chains of blow-ups run through
negative definite trees with labels, keep the order of the first homology and the canonical spinᶜ
structure, and tell self-conjugate labels from the others and a label from its conjugate.
-/

namespace Plumbing.BlowUpTests

open Matrix Finset

variable {s : ℕ}

/-- The graph with one vertex of weight `w`. -/
def point (w : ℤ) : Graph 1 := ⟨⊥, fun _ => w⟩

/-- The edge with the weights `a` and `b`. -/
def edge (a b : ℤ) : Graph 2 := ⟨⊤, ![a, b]⟩

theorem linkingMatrix_point (w : ℤ) : (point w).linkingMatrix = Matrix.of fun _ _ => w := by
  ext i j
  fin_cases i; fin_cases j
  simp [Graph.linkingMatrix, point]

theorem linkingMatrix_edge (a b : ℤ) : (edge a b).linkingMatrix = !![a, 1; 1, b] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Graph.linkingMatrix, edge]

theorem degree_point (w : ℤ) (v : Fin 1) : (point w).degree v = 0 := by
  simp [Graph.degree, point, SimpleGraph.neighborSet]

theorem degree_edge (a b : ℤ) (v : Fin 2) : (edge a b).degree v = 1 := by
  fin_cases v <;>
    simp only [Graph.degree, edge, Set.ncard_eq_one] <;>
    first
      | (refine ⟨1, ?_⟩; ext x; fin_cases x <;> simp; done)
      | (refine ⟨0, ?_⟩; ext x; fin_cases x <;> simp)

theorem isTree_point (w : ℤ) : (point w).graph.IsTree := SimpleGraph.IsTree.of_subsingleton

theorem isNegativeDefinite_point {w : ℤ} (hw : w < 0) : (point w).IsNegativeDefinite := by
  rw [Graph.IsNegativeDefinite, linkingMatrix_point]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j; fin_cases i; fin_cases j; simp
  · intro x hx
    have h0 : x 0 ≠ 0 := fun h => hx (funext fun i => by fin_cases i; exact h)
    have h1 : (0 : ℚ) < -(w : ℚ) := by exact_mod_cast neg_pos.2 hw
    simp [dotProduct, Matrix.mulVec]
    nlinarith [mul_self_pos.2 h0]

theorem adj_blowUpVertex (Γ : Graph s) (v i j : Fin s) :
    ((Γ.blowUpVertex v).graph.Adj i.castSucc j.castSucc ↔ Γ.graph.Adj i j) ∧
    ((Γ.blowUpVertex v).graph.Adj i.castSucc (Fin.last s) ↔ i = v) ∧
    ((Γ.blowUpVertex v).graph.Adj (Fin.last s) i.castSucc ↔ i = v) := by
  simp only [Graph.blowUpVertex, SimpleGraph.sup_adj, SimpleGraph.map_adj, SimpleGraph.edge_adj,
    Fin.castSuccEmb_apply, ne_eq]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

theorem adj_blowUpEdge (Γ : Graph s) (u v i j : Fin s) :
    ((Γ.blowUpEdge u v).graph.Adj i.castSucc j.castSucc ↔
      Γ.graph.Adj i j ∧ s(i, j) ≠ s(u, v)) ∧
    ((Γ.blowUpEdge u v).graph.Adj i.castSucc (Fin.last s) ↔ i = u ∨ i = v) ∧
    ((Γ.blowUpEdge u v).graph.Adj (Fin.last s) i.castSucc ↔ i = u ∨ i = v) := by
  simp only [Graph.blowUpEdge, SimpleGraph.sup_adj, SimpleGraph.map_adj, SimpleGraph.edge_adj,
    SimpleGraph.deleteEdges_adj, Fin.castSuccEmb_apply, ne_eq]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

theorem weight_blowUpVertex (Γ : Graph s) (v i : Fin s) :
    (Γ.blowUpVertex v).weight i.castSucc = (if i = v then Γ.weight v - 1 else Γ.weight i) ∧
      (Γ.blowUpVertex v).weight (Fin.last s) = -1 := by
  simp only [Graph.blowUpVertex, Fin.snoc_castSucc, Fin.snoc_last, Function.update_apply,
    and_self]

theorem weight_blowUpEdge (Γ : Graph s) (u v i : Fin s) :
    (Γ.blowUpEdge u v).weight i.castSucc =
        (if i = u ∨ i = v then Γ.weight i - 1 else Γ.weight i) ∧
      (Γ.blowUpEdge u v).weight (Fin.last s) = -1 := by
  simp [Graph.blowUpEdge]

/-- In the basis of the old spheres, the form of a blow-up is the old one plus the class `-1` of
the new sphere: `M' i j + M' i e M' j e = M i j`, and `M' e e = -1`. -/
theorem linkingMatrix_blowUp {Γ : Graph s} {Γ' : Graph (s + 1)} (h : Γ.IsBlowUp Γ') :
    (∀ i j : Fin s, Γ'.linkingMatrix i.castSucc j.castSucc +
        Γ'.linkingMatrix i.castSucc (Fin.last s) * Γ'.linkingMatrix j.castSucc (Fin.last s) =
      Γ.linkingMatrix i j) ∧
    Γ'.linkingMatrix (Fin.last s) (Fin.last s) = -1 ∧
    ∀ i : Fin s, Γ'.linkingMatrix (Fin.last s) i.castSucc =
      Γ'.linkingMatrix i.castSucc (Fin.last s) := by
  classical
  rcases h with ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
  · refine ⟨fun i j => ?_, by simp [Graph.linkingMatrix, (weight_blowUpVertex Γ v v).2],
      fun i => ?_⟩
    · simp only [Graph.linkingMatrix, Matrix.of_apply, Fin.castSucc_inj, Fin.castSucc_ne_last,
        if_false, (adj_blowUpVertex Γ v i j).1, (adj_blowUpVertex Γ v i i).2.1,
        (adj_blowUpVertex Γ v j j).2.1, (weight_blowUpVertex Γ v i).1]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = v <;> simp [hi]
      · have hnot : ¬ (i = v ∧ j = v) := fun h' => hij (h'.1.trans h'.2.symm)
        by_cases hi : i = v <;> by_cases hj : j = v <;> simp_all
    · simp only [Graph.linkingMatrix, Matrix.of_apply, Fin.castSucc_ne_last,
        (Fin.castSucc_ne_last _).symm, if_false, (adj_blowUpVertex Γ v i i).2.1,
        (adj_blowUpVertex Γ v i i).2.2]
  · have hne : u ≠ v := huv.ne
    refine ⟨fun i j => ?_, by simp [Graph.linkingMatrix, (weight_blowUpEdge Γ u v v).2],
      fun i => ?_⟩
    · simp only [Graph.linkingMatrix, Matrix.of_apply, Fin.castSucc_inj, Fin.castSucc_ne_last,
        if_false, (adj_blowUpEdge Γ u v i j).1, (adj_blowUpEdge Γ u v i i).2.1,
        (adj_blowUpEdge Γ u v j j).2.1, (weight_blowUpEdge Γ u v i).1]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = u ∨ i = v <;> simp [hi]
      · by_cases hi : i = u <;> by_cases hi' : i = v <;> by_cases hj : j = u <;>
          by_cases hj' : j = v <;> simp_all [huv.symm]
    · simp only [Graph.linkingMatrix, Matrix.of_apply, Fin.castSucc_ne_last,
        (Fin.castSucc_ne_last _).symm, if_false, (adj_blowUpEdge Γ u v i i).2.1,
        (adj_blowUpEdge Γ u v i i).2.2]

/-- The vertex `-3` blown up at itself is the edge `-4, -1`. -/
theorem isBlowUp_point : (point (-3)).IsBlowUp (edge (-4) (-1)) := by
  refine Or.inl ⟨0, ?_⟩
  simp only [edge, point, Graph.blowUpVertex]
  congr 1
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [SimpleGraph.edge_adj]
  · ext i; fin_cases i <;> simp [Fin.snoc]

/-- The weight of the neighbour must drop: the edge `-3, -1` is no blow-up of the vertex `-3`,
and neither is the edge `-2, 1`, the move with the other sign. -/
theorem not_isBlowUp :
    ¬ (point (-3)).IsBlowUp (edge (-3) (-1)) ∧ ¬ (point (-3)).IsBlowUp (edge (-2) 1) := by
  constructor <;>
  · rintro (⟨v, hv⟩ | ⟨u, v, huv, -⟩)
    · have := congrArg (fun G : Graph 2 => (G.weight 0, G.weight 1)) hv
      simp [edge, point, Graph.blowUpVertex, Fin.snoc, Subsingleton.elim v 0] at this
    · exact huv.ne (Subsingleton.elim u v)

/-- Only edges are subdivided: two vertices with no edge between them, joined through a new vertex
of weight `-1`, are no blow-up. -/
theorem not_isBlowUp_of_not_adj :
    ¬ (⟨⊥, ![-2, -3]⟩ : Graph 2).IsBlowUp ((⟨⊥, ![-2, -3]⟩ : Graph 2).blowUpEdge 0 1) := by
  rintro (⟨v, hv⟩ | ⟨u, v, huv, -⟩)
  · have := congrArg (fun G : Graph 3 => (G.weight 0, G.weight 1)) hv
    fin_cases v <;> simp [Graph.blowUpVertex, Graph.blowUpEdge, Fin.snoc] at this
  · exact huv

/-- The new vertex of a blow-up of the vertex `-3` is joined to it and has the weight `-1`, the
old one gets `-4`. -/
theorem blowUpVertex_values :
    ((point (-3)).blowUpVertex 0).graph.Adj 0 1 ∧ ((point (-3)).blowUpVertex 0).weight 1 = -1 ∧
      ((point (-3)).blowUpVertex 0).weight 0 = -4 := by
  refine ⟨?_, by decide, by decide⟩
  simp [Graph.blowUpVertex, point, SimpleGraph.edge_adj]

/-- Blowing up the edge `-2, -3` gives the path `-3, -1, -4`. -/
theorem blowUpEdge_values :
    ((edge (-2) (-3)).blowUpEdge 0 1).weight 2 = -1 ∧
      ((edge (-2) (-3)).blowUpEdge 0 1).weight 0 = -3 ∧
      ((edge (-2) (-3)).blowUpEdge 0 1).weight 1 = -4 ∧
      ((edge (-2) (-3)).blowUpEdge 0 1).graph.Adj 0 2 ∧
      ((edge (-2) (-3)).blowUpEdge 0 1).graph.Adj 1 2 ∧
      ¬ ((edge (-2) (-3)).blowUpEdge 0 1).graph.Adj 0 1 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩ <;>
    simp [Graph.blowUpEdge, edge, SimpleGraph.edge_adj, SimpleGraph.deleteEdges_adj,
      SimpleGraph.map_adj']

theorem isTree_iff_of_retraction {Γ : Graph s} {Γ' : Graph (s + 1)} {w : Fin s}
    (hw : Γ'.graph.Adj w.castSucc (Fin.last s))
    (h1 : ∀ i j, Γ.graph.Adj i j → Γ'.graph.Reachable i.castSucc j.castSucc)
    (h2 : ∀ i j, Γ'.graph.Adj i.castSucc j.castSucc → Γ.graph.Adj i j)
    (h3 : ∀ i, Γ'.graph.Adj i.castSucc (Fin.last s) → Γ.graph.Reachable i w)
    (h4 : Γ'.graph.edgeSet.ncard = Γ.graph.edgeSet.ncard + 1) :
    Γ'.graph.IsTree ↔ Γ.graph.IsTree := by
  have : NeZero s := ⟨w.pos.ne'⟩
  have h5 {i j} (h : Γ.graph.Reachable i j) : Γ'.graph.Reachable i.castSucc j.castSucc := by
    obtain ⟨p⟩ := h
    induction p with
    | nil => rfl
    | cons h _ ih => exact (h1 _ _ h).trans ih
  let f (a : Fin (s + 1)) : Fin s := Fin.lastCases w id a
  have hf i : f i.castSucc = i := by simp [f]
  have hl : f (Fin.last s) = w := by simp [f]
  have h6 {a b} (h : Γ'.graph.Reachable a b) : Γ.graph.Reachable (f a) (f b) := by
    obtain ⟨p⟩ := h
    induction p with
    | nil => rfl
    | @cons a b _ h _ ih =>
      refine .trans ?_ ih
      induction a using Fin.lastCases <;> induction b using Fin.lastCases
      · rfl
      · rw [hf, hl]; exact (h3 _ h.symm).symm
      · rw [hf, hl]; exact h3 _ h
      · rw [hf, hf]; exact (h2 _ _ h).reachable
  simp only [SimpleGraph.isTree_iff_connected_and_card, Nat.card_coe_set_eq, h4, Nat.card_fin,
    add_left_inj]
  refine and_congr_left fun _ => ⟨fun H => ⟨fun i j => ?_⟩, fun H => ⟨fun a b => ?_⟩⟩
  · simpa [hf] using h6 (H.preconnected i.castSucc j.castSucc)
  · have h7 a : Γ'.graph.Reachable a w.castSucc := by
      induction a using Fin.lastCases
      · exact hw.symm.reachable
      · exact h5 (H.preconnected _ _)
    exact (h7 a).trans (h7 b).symm

/-- A blow-up is a tree exactly if the graph is. -/
theorem isTree_iff_of_isBlowUp {Γ : Graph s} {Γ' : Graph (s + 1)} (h : Γ.IsBlowUp Γ') :
    Γ'.graph.IsTree ↔ Γ.graph.IsTree := by
  have hn (w : Fin s) (E : Set (Sym2 (Fin s))) :
      s(w.castSucc, Fin.last s) ∉ Sym2.map Fin.castSucc '' E := by
    rintro ⟨e, -, he⟩
    induction e with
    | _ a b => rcases Sym2.eq_iff.1 he with ⟨-, h⟩ | ⟨h, -⟩ <;> exact Fin.castSucc_ne_last _ h
  have hc (E : Set (Sym2 (Fin s))) : (Sym2.map Fin.castSucc '' E).ncard = E.ncard :=
    Set.ncard_image_of_injective _ (Sym2.map.injective (Fin.castSucc_injective s))
  have hne (w : Fin s) := Fin.castSucc_ne_last w
  rcases h with ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
  · refine isTree_iff_of_retraction ((adj_blowUpVertex Γ v v v).2.1.2 rfl)
      (fun i j h => ((adj_blowUpVertex Γ v i j).1.2 h).reachable)
      (fun i j => (adj_blowUpVertex Γ v i j).1.1)
      (fun i h => by rw [(adj_blowUpVertex Γ v i i).2.1.1 h]) ?_
    rw [Graph.blowUpVertex, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_map,
      SimpleGraph.edgeSet_edge_of_ne (hne v), Set.union_singleton]
    exact (Set.ncard_insert_of_notMem (hn _ _) (Set.toFinite _)).trans (by rw [← hc])
  · have hu := (adj_blowUpEdge Γ u v u u).2.1.2 (.inl rfl)
    have hv := (adj_blowUpEdge Γ u v v v).2.1.2 (.inr rfl)
    refine isTree_iff_of_retraction hu (fun i j h => ?_)
      (fun i j h => ((adj_blowUpEdge Γ u v i j).1.1 h).1) (fun i h => ?_) ?_
    · by_cases hs : s(i, j) = s(u, v)
      · rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hu.reachable.trans hv.symm.reachable
        · exact hv.reachable.trans hu.symm.reachable
      · exact ((adj_blowUpEdge Γ u v i j).1.2 ⟨h, hs⟩).reachable
    · rcases (adj_blowUpEdge Γ u v i i).2.1.1 h with rfl | rfl
      · rfl
      · exact huv.symm.reachable
    · rw [Graph.blowUpEdge, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_sup,
        SimpleGraph.edgeSet_map, SimpleGraph.edgeSet_edge_of_ne (hne u),
        SimpleGraph.edgeSet_edge_of_ne (hne v), Set.union_singleton, Set.union_singleton,
        ← Set.ncard_sdiff_singleton_add_one (Γ.graph.mem_edgeSet.2 huv)]
      refine (Set.ncard_insert_of_notMem ?_).trans
        (congrArg (· + 1) ((Set.ncard_insert_of_notMem (hn _ _)).trans ?_))
      · rintro (h | h)
        · have := Sym2.eq_iff.1 h
          simp [huv.ne', hne] at this
        · exact hn _ _ h
      · rw [← SimpleGraph.edgeSet_deleteEdges, ← hc]

theorem isHermitian_neg_linkingMatrix (Γ : Graph s) :
    (-Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)).IsHermitian := by
  ext i j
  by_cases h : i = j
  · simp [h]
  · have h' := Γ.graph.adj_comm i j
    simp only [Graph.linkingMatrix, conjTranspose_apply, Matrix.neg_apply, map_apply, of_apply]
    split_ifs <;> simp_all

/-- A blow-up is negative definite exactly if the graph is: its form is the old one less a
square. -/
theorem isNegativeDefinite_iff_of_isBlowUp {Γ : Graph s} {Γ' : Graph (s + 1)}
    (h : Γ.IsBlowUp Γ') : Γ'.IsNegativeDefinite ↔ Γ.IsNegativeDefinite := by
  obtain ⟨h1, h2, h3⟩ := linkingMatrix_blowUp h
  let c (i : Fin s) : ℚ := Γ'.linkingMatrix i.castSucc (Fin.last s)
  have hf (x : Fin s → ℚ) (y : ℚ) :
      (Fin.snoc x y : Fin (s + 1) → ℚ) ⬝ᵥ
          -Γ'.linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ Fin.snoc x y =
        x ⬝ᵥ -Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x + (y - c ⬝ᵥ x) ^ 2 := by
    have e : ∑ i, x i * (c i * y) = y * ∑ i, c i * x i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    have e' : ∑ i, x i * (c i * ∑ i, c i * x i) = (∑ i, c i * x i) * ∑ i, c i * x i := by
      rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
    simp only [c] at e e'
    simp [dotProduct, mulVec, Fin.sum_univ_castSucc, h2, h3, mul_add, sum_add_distrib, c, ← h1,
      add_mul, mul_assoc, ← mul_sum, e, e']
    ring
  simp only [Graph.IsNegativeDefinite, posDef_iff_dotProduct_mulVec,
    isHermitian_neg_linkingMatrix, true_and, star_trivial]
  refine ⟨fun H x hx => ?_, fun H x hx => ?_⟩
  · have := @H (Fin.snoc x (c ⬝ᵥ x)) fun h0 => hx (funext fun i => by
      simpa using congrFun h0 i.castSucc)
    rwa [hf, sub_self, zero_pow two_ne_zero, add_zero] at this
  · rw [← Fin.snoc_init_self x, hf]
    by_cases h0 : Fin.init x = 0
    · have : x (Fin.last s) ≠ 0 := fun h1 => hx (by
        rw [← Fin.snoc_init_self x, h0, h1]
        ext i; induction i using Fin.lastCases <;> simp)
      rw [h0]
      simp
      positivity
    · have := H h0
      positivity

/-- The sum of a row of the linking matrix is the weight plus the degree. -/
theorem linkingMatrix_mulVec_one (Γ : Graph s) (v : Fin s) :
    Γ.linkingMatrix.mulVec 1 v = Γ.weight v + Γ.degree v := by
  classical
  have h : ∀ j, Γ.linkingMatrix v j =
      (if j = v then Γ.weight v else 0) + (if Γ.graph.Adj v j then 1 else 0) := by
    intro j
    by_cases hj : j = v
    · subst hj; simp [Graph.linkingMatrix]
    · simp [Graph.linkingMatrix, hj, Ne.symm hj]
  simp [Matrix.mulVec, dotProduct, h, sum_add_distrib, Graph.degree,
    Set.ncard_eq_toFinset_card', SimpleGraph.neighborSet]

/-- The labels are exactly the vectors whose characteristic vector has the parities of the
weights, and a vector with these parities is the characteristic vector of one label. -/
theorem isSpinCLabel_iff (Γ : Graph s) :
    (∀ b, Γ.IsSpinCLabel b ↔
      ∀ v, Γ.characteristicVector b v ≡ Γ.weight v [ZMOD 2]) ∧
    (∀ k : Fin s → ℤ, (∀ v, k v ≡ Γ.weight v [ZMOD 2]) →
      ∃! b, Γ.IsSpinCLabel b ∧ Γ.characteristicVector b = k) := by
  have hiff : ∀ b, Γ.IsSpinCLabel b ↔
      ∀ v, Γ.characteristicVector b v ≡ Γ.weight v [ZMOD 2] := by
    intro b
    refine forall_congr' fun v => ?_
    simp only [Graph.characteristicVector, Pi.add_apply, linkingMatrix_mulVec_one,
      Int.modEq_iff_dvd]
    omega
  refine ⟨hiff, fun k hk => ⟨k - Γ.linkingMatrix.mulVec 1, ⟨?_, ?_⟩, ?_⟩⟩
  · rw [hiff]; simpa [Graph.characteristicVector] using hk
  · simp [Graph.characteristicVector]
  · rintro b ⟨-, rfl⟩; simp [Graph.characteristicVector]

/-- Passing to characteristic vectors respects classes and conjugation. -/
theorem sameSpinCLabel_characteristicVector (Γ : Graph s) (b b' : Fin s → ℤ) :
    (Γ.SameSpinCLabel (Γ.characteristicVector b) (Γ.characteristicVector b') ↔
      Γ.SameSpinCLabel b b') ∧
    Γ.SameSpinCLabel (Γ.characteristicVector (-b)) (-Γ.characteristicVector b) := by
  refine ⟨?_, -1, ?_⟩
  · simp [Graph.SameSpinCLabel, Graph.characteristicVector]
  · simp only [Graph.characteristicVector, mulVec_neg]
    abel

/-- The characteristic vector of the label `2` of the vertex `-3` is `-1`. -/
theorem characteristicVector_point :
    (point (-3)).characteristicVector (fun _ => 2) = fun _ => -1 := by
  ext i; fin_cases i
  simp [Graph.characteristicVector, linkingMatrix_point, mulVec, dotProduct]

/-- The label `2` of the vertex `-3` is the label `(1, 1)` of the edge `-4, -1`. -/
theorem isBlowUpLabel_point :
    (point (-3)).IsBlowUpLabel (edge (-4) (-1)) (fun _ => 2) ![1, 1] := by
  refine ⟨isBlowUp_point, fun v => ?_, fun v => ?_, ![-2, 1], ⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · simp [degree_point, Int.modEq_iff_dvd]
  · fin_cases v <;> simp [degree_edge]
  · ext i; fin_cases i <;>
      simp [Graph.characteristicVector, linkingMatrix_edge, dotProduct]
  · ext i; fin_cases i
    simp [characteristicVector_point, linkingMatrix_edge]

theorem sameSpinCLabel_equivalence (Γ : Graph s) : Equivalence Γ.SameSpinCLabel where
  refl a := ⟨0, by simp⟩
  symm := fun {a b} ⟨n, h⟩ => ⟨-n, by rw [mulVec_neg, smul_neg, ← h]; abel⟩
  trans := fun {a b c} ⟨n, h⟩ ⟨m, h'⟩ => ⟨n + m, by rw [mulVec_add, smul_add, ← h, ← h']; abel⟩

/-- The restriction of a vector of a blow-up to the old spheres. -/
noncomputable def pull (Γ' : Graph (s + 1)) (k : Fin (s + 1) → ℤ) : Fin s → ℤ := fun w =>
  k w.castSucc + Γ'.linkingMatrix w.castSucc (Fin.last s) * k (Fin.last s)

theorem pull_mulVec {Γ : Graph s} {Γ' : Graph (s + 1)} (h : Γ.IsBlowUp Γ')
    (n : Fin (s + 1) → ℤ) :
    pull Γ' (Γ'.linkingMatrix.mulVec n) = Γ.linkingMatrix.mulVec (fun j => n j.castSucc) := by
  obtain ⟨h1, h2, h3⟩ := linkingMatrix_blowUp h
  ext i
  simp only [pull, mulVec, dotProduct, Fin.sum_univ_castSucc, h2, h3, ← h1, add_mul,
    sum_add_distrib]
  rw [mul_add, mul_sum]
  simp only [mul_assoc]
  ring

/-- Labels of a blow-up correspond one to one. -/
theorem sameSpinCLabel_iff_of_isBlowUpLabel {Γ : Graph s} {Γ' : Graph (s + 1)}
    {b c : Fin s → ℤ} {b' c' : Fin (s + 1) → ℤ} (hb : Γ.IsBlowUpLabel Γ' b b')
    (hc : Γ.IsBlowUpLabel Γ' c c') : Γ.SameSpinCLabel b c ↔ Γ'.SameSpinCLabel b' c' := by
  obtain ⟨h, hbl, hbl', k, hk, hkb⟩ := hb
  obtain ⟨-, hcl, hcl', j, hj, hjc⟩ := hc
  have e := sameSpinCLabel_equivalence Γ
  have e' := sameSpinCLabel_equivalence Γ'
  rw [← (sameSpinCLabel_characteristicVector Γ b c).1,
    ← (sameSpinCLabel_characteristicVector Γ' b' c').1]
  have h1 : Γ'.SameSpinCLabel k j → Γ.SameSpinCLabel (pull Γ' k) (pull Γ' j) := by
    rintro ⟨n, hn⟩
    refine ⟨fun i => n i.castSucc, ?_⟩
    rw [← pull_mulVec h]
    ext i
    have hi := congrFun hn i.castSucc
    have hl := congrFun hn (Fin.last s)
    simp only [Pi.sub_apply, Pi.smul_apply] at hi hl ⊢
    simp only [pull, smul_add, ← hi, ← hl, ← mul_smul_comm]
    ring
  have h2 : Γ.SameSpinCLabel (pull Γ' k) (pull Γ' j) → Γ'.SameSpinCLabel k j := by
    rintro ⟨n, hn⟩
    obtain ⟨hM1, hM2, hM3⟩ := linkingMatrix_blowUp h
    have hpar : ∀ (x : Fin (s + 1) → ℤ) (y : Fin (s + 1) → ℤ), Γ'.IsSpinCLabel x →
        Γ'.SameSpinCLabel (Γ'.characteristicVector x) y →
        y (Fin.last s) ≡ Γ'.weight (Fin.last s) [ZMOD 2] := by
      rintro x y hx ⟨m, hm⟩
      have hy := congrFun hm (Fin.last s)
      have hx' := ((isSpinCLabel_iff Γ').1 x).1 hx (Fin.last s)
      simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
        Int.modEq_iff_dvd] at hy hx' ⊢
      omega
    obtain ⟨t, ht⟩ : (2 : ℤ) ∣ j (Fin.last s) - k (Fin.last s) := by
      have hk' := hpar _ _ hbl' hk
      have hj' := hpar _ _ hcl' hj
      exact Int.modEq_iff_dvd.1 (hk'.trans hj'.symm)
    refine ⟨Fin.snoc n (∑ i, Γ'.linkingMatrix i.castSucc (Fin.last s) * n i - t), ?_⟩
    ext i
    induction i using Fin.lastCases with
    | last =>
      simp only [Pi.sub_apply, Pi.smul_apply, mulVec, dotProduct, Fin.sum_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last, hM2, hM3, nsmul_eq_mul, Nat.cast_ofNat]
      linarith
    | cast i =>
      have hi := congrFun hn i
      simp only [pull, Pi.sub_apply, Pi.smul_apply, mulVec, dotProduct, ← hM1, add_mul,
        sum_add_distrib, mul_assoc, ← mul_sum, nsmul_eq_mul, Nat.cast_ofNat,
        Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at hi ⊢
      have h' : Γ'.linkingMatrix i.castSucc (Fin.last s) * j (Fin.last s) -
          Γ'.linkingMatrix i.castSucc (Fin.last s) * k (Fin.last s) =
          Γ'.linkingMatrix i.castSucc (Fin.last s) * (2 * t) := by rw [← ht]; ring
      linarith
  constructor
  · exact fun hbc => e'.trans hk (e'.trans (h2 (e.trans (e.symm hkb) (e.trans hbc hjc)))
      (e'.symm hj))
  · exact fun hbc => e.trans hkb (e.trans (h1 (e'.trans (e'.symm hk) (e'.trans hbc hj)))
      (e.symm hjc))

/-- The other class `(-1, -1)` does not belong to the label `2`. -/
theorem not_isBlowUpLabel_point :
    ¬ (point (-3)).IsBlowUpLabel (edge (-4) (-1)) (fun _ => 2) ![-1, -1] := by
  intro h
  obtain ⟨n, hn⟩ := (sameSpinCLabel_iff_of_isBlowUpLabel isBlowUpLabel_point h).1 ⟨0, by simp⟩
  have h0 := congrFun hn 0
  have h1 := congrFun hn 1
  simp [linkingMatrix_edge, dotProduct] at h0 h1
  omega

/-- The source's formula for a blow-up in the middle of an edge: a `0` at the new vertex. -/
theorem isBlowUpLabel_blowUpEdge (Γ : Graph s) {u v : Fin s} (huv : Γ.graph.Adj u v)
    (b : Fin s → ℤ) (hb : Γ.IsSpinCLabel b)
    (hb' : (Γ.blowUpEdge u v).IsSpinCLabel (Fin.snoc b 0)) :
    Γ.IsBlowUpLabel (Γ.blowUpEdge u v) b (Fin.snoc b 0) := by
  have h : Γ.IsBlowUp (Γ.blowUpEdge u v) := Or.inr ⟨u, v, huv, rfl⟩
  refine ⟨h, hb, hb', (Γ.blowUpEdge u v).characteristicVector (Fin.snoc b 0),
    (sameSpinCLabel_equivalence _).refl _, 0, ?_⟩
  have hp := pull_mulVec h 1
  ext i
  have hi := congrFun hp i
  simp only [pull] at hi
  simp [Graph.characteristicVector, add_assoc, Fin.snoc]
  linarith [show Γ.linkingMatrix.mulVec (fun j => (1 : Fin (s + 1) → ℤ) j.castSucc) i =
    Γ.linkingMatrix.mulVec 1 i from rfl]

/-- Conjugation respects the correspondence. -/
theorem isBlowUpLabel_neg {Γ : Graph s} {Γ' : Graph (s + 1)} {b : Fin s → ℤ}
    {b' : Fin (s + 1) → ℤ} (hb : Γ.IsBlowUpLabel Γ' b b') :
    Γ.IsBlowUpLabel Γ' (-b) (-b') := by
  obtain ⟨h, hl, hl', k, ⟨n, hn⟩, m, hm⟩ := hb
  refine ⟨h, fun v => ?_, fun v => ?_, -k, ⟨-1 - n, ?_⟩, ⟨-1 - m, ?_⟩⟩
  · have := hl v
    simp only [Int.modEq_iff_dvd, Pi.neg_apply] at this ⊢
    omega
  · have := hl' v
    simp only [Int.modEq_iff_dvd, Pi.neg_apply] at this ⊢
    omega
  · rw [mulVec_sub, smul_sub, ← hn]
    simp only [Graph.characteristicVector, mulVec_neg]
    abel
  · rw [mulVec_sub, smul_sub, ← hm]
    ext w
    simp [Graph.characteristicVector, mulVec_neg]
    ring

theorem natAbs_det_blowUp {Γ : Graph s} {Γ' : Graph (s + 1)} (h : Γ.IsBlowUp Γ') :
    Γ'.linkingMatrix.det.natAbs = Γ.linkingMatrix.det.natAbs := by
  obtain ⟨h1, h2, h3⟩ := linkingMatrix_blowUp h
  have hb : (Γ'.linkingMatrix.submatrix finSumFinEquiv finSumFinEquiv) =
      fromBlocks (Γ'.linkingMatrix.submatrix Fin.castSucc Fin.castSucc)
        (Matrix.of fun i (_ : Fin 1) => Γ'.linkingMatrix i.castSucc (Fin.last s))
        (Matrix.of fun (_ : Fin 1) i => Γ'.linkingMatrix (Fin.last s) i.castSucc)
        (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => Γ'.linkingMatrix (Fin.last s) (Fin.last s)) := by
    ext (i | i) (j | j) <;>
      simp [finSumFinEquiv, Fin.castAdd, Fin.natAdd, Fin.castSucc, Fin.last,
        Subsingleton.elim _ (0 : Fin 1)]
  have hD : (Matrix.of fun (_ : Fin 1) (_ : Fin 1) =>
      Γ'.linkingMatrix (Fin.last s) (Fin.last s)) = -1 := by
    ext i j; simp [h2, Subsingleton.elim i j]
  rw [← det_submatrix_equiv_self finSumFinEquiv, hb, hD]
  let : Invertible (-1 : Matrix (Fin 1) (Fin 1) ℤ) := ⟨-1, by simp, by simp⟩
  rw [det_fromBlocks₂₂]
  have hS : Γ'.linkingMatrix.submatrix Fin.castSucc Fin.castSucc -
      (Matrix.of fun i (_ : Fin 1) => Γ'.linkingMatrix i.castSucc (Fin.last s)) *
        ⅟(-1 : Matrix (Fin 1) (Fin 1) ℤ) *
        (Matrix.of fun (_ : Fin 1) (i : Fin s) => Γ'.linkingMatrix (Fin.last s) i.castSucc) =
      Γ.linkingMatrix := by
    ext i j
    change Γ'.linkingMatrix i.castSucc j.castSucc -
      ((Matrix.of fun (i : Fin s) (_ : Fin 1) => Γ'.linkingMatrix i.castSucc (Fin.last s)) *
          (-1 : Matrix (Fin 1) (Fin 1) ℤ) *
        (Matrix.of fun (_ : Fin 1) (i : Fin s) =>
          Γ'.linkingMatrix (Fin.last s) i.castSucc)) i j = _
    simp [Matrix.mul_apply, ← h1, h3]
  rw [hS]
  simp [Int.natAbs_neg]

/-- Renumbering the vertices renumbers the linking matrix. -/
theorem linkingMatrix_relabel {t : ℕ} (Γ : Graph s) (σ : Fin s ≃ Fin t) :
    (⟨Γ.graph.map σ.toEmbedding, Γ.weight ∘ σ.symm⟩ : Graph t).linkingMatrix =
      Γ.linkingMatrix.submatrix σ.symm σ.symm := by
  classical
  ext i j
  obtain ⟨i, rfl⟩ := σ.surjective i
  obtain ⟨j, rfl⟩ := σ.surjective j
  have hadj : (Γ.graph.map σ.toEmbedding).Adj (σ i) (σ j) ↔ Γ.graph.Adj i j :=
    SimpleGraph.map_adj_apply (f := σ.toEmbedding)
  simp only [Equiv.coe_toEmbedding] at hadj
  simp [Graph.linkingMatrix, hadj]

/-- Renumbering the vertices keeps the classes of labels. -/
theorem sameSpinCLabel_relabel {t : ℕ} (Γ : Graph s) (σ : Fin s ≃ Fin t) (a b : Fin s → ℤ) :
    (⟨Γ.graph.map σ.toEmbedding, Γ.weight ∘ σ.symm⟩ : Graph t).SameSpinCLabel (a ∘ σ.symm)
      (b ∘ σ.symm) ↔ Γ.SameSpinCLabel a b := by
  simp only [Graph.SameSpinCLabel, linkingMatrix_relabel, submatrix_mulVec_equiv]
  refine ⟨fun ⟨n, hn⟩ => ⟨n ∘ σ, funext fun i => ?_⟩,
    fun ⟨n, hn⟩ => ⟨n ∘ σ.symm, funext fun i => ?_⟩⟩
  · simpa using congrFun hn (σ i)
  · simpa [Function.comp_assoc] using congrFun hn (σ.symm i)

/-- Along a chain the order `|det M|` of the first homology is kept, and so is being a
self-conjugate label. -/
theorem invariants_of_blowUpEquivalent {t : ℕ} {Γ : Graph s} {b : Fin s → ℤ} {Γ' : Graph t}
    {b' : Fin t → ℤ} (h : BlowUpEquivalent Γ b Γ' b') :
    Γ.linkingMatrix.det.natAbs = Γ'.linkingMatrix.det.natAbs ∧
      (Γ.SameSpinCLabel b (-b) ↔ Γ'.SameSpinCLabel b' (-b')) := by
  induction h with
  | relabel Γ b σ =>
    exact ⟨by rw [linkingMatrix_relabel, det_submatrix_equiv_self],
      (sameSpinCLabel_relabel Γ σ b (-b)).symm⟩
  | sameLabel Γ b b' _ _ _ hbb' =>
    have e := sameSpinCLabel_equivalence Γ
    have hneg : Γ.SameSpinCLabel (-b) (-b') := by
      obtain ⟨n, hn⟩ := hbb'
      exact ⟨-n, by rw [mulVec_neg, smul_neg, ← hn]; abel⟩
    exact ⟨rfl, fun h => e.trans (e.symm hbb') (e.trans h hneg),
      fun h => e.trans hbb' (e.trans h (e.symm hneg))⟩
  | blowUp Γ Γ' b b' _ _ _ _ hl =>
    exact ⟨(natAbs_det_blowUp hl.1).symm,
      sameSpinCLabel_iff_of_isBlowUpLabel hl (isBlowUpLabel_neg hl)⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩

/-- The ends of a chain are negative definite trees with labels. -/
theorem ends_of_blowUpEquivalent {t : ℕ} {Γ : Graph s} {b : Fin s → ℤ} {Γ' : Graph t}
    {b' : Fin t → ℤ} (h : BlowUpEquivalent Γ b Γ' b') :
    (Γ.graph.IsTree ∧ Γ.IsNegativeDefinite ∧ Γ.IsSpinCLabel b) ∧
      Γ'.graph.IsTree ∧ Γ'.IsNegativeDefinite ∧ Γ'.IsSpinCLabel b' := by
  induction h with
  | relabel Γ b σ ht hn hb =>
    refine ⟨⟨ht, hn, hb⟩, (SimpleGraph.Iso.map σ Γ.graph).isTree_iff.1 ht, ?_, ?_⟩
    · rw [Graph.IsNegativeDefinite, linkingMatrix_relabel]
      exact hn.submatrix σ.symm.injective
    · rw [(isSpinCLabel_iff _).1, Graph.characteristicVector] at hb ⊢
      rw [linkingMatrix_relabel, submatrix_mulVec_equiv]
      exact fun v => hb (σ.symm v)
  | sameLabel Γ b b' ht hn hb h =>
    obtain ⟨n, h⟩ := h
    refine ⟨⟨ht, hn, hb⟩, ht, hn, fun v => (Int.modEq_iff_dvd.2 ?_).trans (hb v)⟩
    have hv := congrFun h v
    simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at hv
    exact ⟨-Γ.linkingMatrix.mulVec n v, by linarith⟩
  | blowUp Γ Γ' b b' ht hn ht' hn' h => exact ⟨⟨ht, hn, h.2.1⟩, ht', hn', h.2.2.1⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ⟨ih.1, ih'.2⟩

/-- The label with the characteristic vector `v ↦ -w v - 2`, `w` the weights: the first Chern
class, evaluated on the spheres, of a complex surface in which they are holomorphic curves. -/
noncomputable def canonicalLabel (Γ : Graph s) : Fin s → ℤ :=
  (fun v => -Γ.weight v - 2) - Γ.linkingMatrix.mulVec 1

/-- A blow-up carries the canonical label to the canonical one. -/
theorem isBlowUpLabel_canonicalLabel {Γ : Graph s} {Γ' : Graph (s + 1)} (h : Γ.IsBlowUp Γ') :
    Γ.IsBlowUpLabel Γ' (canonicalLabel Γ) (canonicalLabel Γ') := by
  have hc {s : ℕ} (Γ : Graph s) :
      Γ.characteristicVector (canonicalLabel Γ) = fun v => -Γ.weight v - 2 := by
    simp [Graph.characteristicVector, canonicalLabel]
  have hl {s : ℕ} (Γ : Graph s) : Γ.IsSpinCLabel (canonicalLabel Γ) :=
    ((isSpinCLabel_iff Γ).1 _).2 fun v =>
      Int.modEq_iff_dvd.2 ⟨Γ.weight v + 1, by rw [hc]; ring⟩
  refine ⟨h, hl Γ, hl Γ', _, (sameSpinCLabel_equivalence Γ').refl _, 0, ?_⟩
  rw [hc, hc]
  ext w
  have h1 := (linkingMatrix_blowUp h).1 w w
  have h2 := (linkingMatrix_blowUp h).2.1
  simp only [Graph.linkingMatrix, of_apply, if_true, Fin.castSucc_ne_last, if_false] at h1 h2
  by_cases hw : Γ'.graph.Adj w.castSucc (Fin.last s) <;>
    simp [Graph.linkingMatrix, Fin.castSucc_ne_last, hw, h2] at h1 ⊢ <;> linarith

/-- Along a chain the canonical label stays canonical. -/
theorem sameSpinCLabel_canonicalLabel_iff {t : ℕ} {Γ : Graph s} {b : Fin s → ℤ} {Γ' : Graph t}
    {b' : Fin t → ℤ} (h : BlowUpEquivalent Γ b Γ' b') :
    Γ.SameSpinCLabel (canonicalLabel Γ) b ↔ Γ'.SameSpinCLabel (canonicalLabel Γ') b' := by
  induction h with
  | relabel Γ b σ =>
    rw [← sameSpinCLabel_relabel Γ σ, canonicalLabel, canonicalLabel, linkingMatrix_relabel,
      submatrix_mulVec_equiv]
    rfl
  | sameLabel Γ b b' _ _ _ h =>
    have e := sameSpinCLabel_equivalence Γ
    exact ⟨fun h' => e.trans h' h, fun h' => e.trans h' (e.symm h)⟩
  | blowUp Γ Γ' b b' _ _ _ _ h =>
    exact sameSpinCLabel_iff_of_isBlowUpLabel (isBlowUpLabel_canonicalLabel h.1) h
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

/-- A spinᶜ structure and its conjugate are told apart: no chain joins the labels `2` and `-2` of
the vertex `-3`. -/
theorem not_blowUpEquivalent_neg :
    ¬ BlowUpEquivalent (point (-3)) (fun _ => 2) (point (-3)) fun _ => -2 := by
  intro h
  have hc : canonicalLabel (point (-3)) = fun _ => 4 := by
    ext i; fin_cases i
    simp [canonicalLabel, linkingMatrix_point, mulVec, dotProduct]
    simp [point]
  have hi := sameSpinCLabel_canonicalLabel_iff h
  rw [hc] at hi
  obtain ⟨n, hn⟩ := hi.2 ⟨fun _ => 1, by ext; simp [linkingMatrix_point, mulVec, dotProduct]⟩
  have := congrFun hn 0
  simp [linkingMatrix_point, mulVec, dotProduct] at this
  omega

theorem isNegativeDefinite_edge : (edge (-4) (-1)).IsNegativeDefinite := by
  rw [Graph.IsNegativeDefinite, linkingMatrix_edge]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro x hx
    have h0 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rcases h0 with h | h <;>
      nlinarith [mul_self_pos.2 h, sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]

theorem isTree_edge (a b : ℤ) : (edge a b).graph.IsTree := by
  rw [SimpleGraph.isTree_iff, edge]
  refine ⟨SimpleGraph.connected_top, fun v w hw => ?_⟩
  have h3 := hw.three_le_length
  have := hw.support_nodup.length_le_card
  simp at this
  omega

/-- A chain: the label `2` of the vertex `-3` to the label `(1, 1)` of the edge, and back. -/
theorem blowUpEquivalent_point :
    BlowUpEquivalent (point (-3)) (fun _ => 2) (edge (-4) (-1)) ![1, 1] ∧
      BlowUpEquivalent (edge (-4) (-1)) ![1, 1] (point (-3)) (fun _ => 2) :=
  ⟨.blowUp _ _ _ _ (isTree_point _) (isNegativeDefinite_point (by norm_num)) (isTree_edge _ _)
      isNegativeDefinite_edge isBlowUpLabel_point,
    .symm (.blowUp _ _ _ _ (isTree_point _) (isNegativeDefinite_point (by norm_num))
      (isTree_edge _ _) isNegativeDefinite_edge isBlowUpLabel_point)⟩

/-- Any vertex can be blown down, not only the last: the edge `-1, -4` with the label `(1, 1)` is
joined to the vertex `-3` with the label `2`, by a renumbering and a blow-down. -/
theorem blowUpEquivalent_swap :
    BlowUpEquivalent (edge (-1) (-4)) ![1, 1] (point (-3)) (fun _ => 2) := by
  have hG : (⟨(edge (-4) (-1)).graph.map (Equiv.swap 0 1).toEmbedding,
      (edge (-4) (-1)).weight ∘ (Equiv.swap 0 1).symm⟩ : Graph 2) = edge (-1) (-4) := by
    simp only [edge]
    congr 1
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [SimpleGraph.map_adj', Equiv.swap_apply_def]
    · ext i; fin_cases i <;> rfl
  have hb : (![1, 1] : Fin 2 → ℤ) ∘ (Equiv.swap 0 1).symm = ![1, 1] := by
    ext i; fin_cases i <;> rfl
  have h := BlowUpEquivalent.relabel (edge (-4) (-1)) ![1, 1] (Equiv.swap 0 1) (isTree_edge _ _)
    isNegativeDefinite_edge isBlowUpLabel_point.2.2.1
  rw [hG, hb] at h
  exact h.symm.trans blowUpEquivalent_point.2

/-- No chain joins the vertices `-2` and `-3`, or the labels `0` and `2` of the vertex `-3`. -/
theorem not_blowUpEquivalent :
    ¬ BlowUpEquivalent (point (-2)) (fun _ => 0) (point (-3)) (fun _ => 0) ∧
      ¬ BlowUpEquivalent (point (-3)) (fun _ => 0) (point (-3)) (fun _ => 2) := by
  constructor <;> intro h <;> have hi := invariants_of_blowUpEquivalent h
  · simp [linkingMatrix_point, Matrix.det_unique] at hi
  · obtain ⟨n, hn⟩ := hi.2.1 ⟨0, by ext; simp⟩
    have := congrFun hn 0
    simp [linkingMatrix_point, mulVec, dotProduct] at this
    omega

end Plumbing.BlowUpTests
