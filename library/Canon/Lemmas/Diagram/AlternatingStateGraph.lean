/-
Circles, rank and nullity in the all-B state graph of an alternating planar diagram.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Canon.Diagram.StateGraph
import Canon.Graph.Rank
import Canon.Lemmas.Diagram.AlternatingFaces
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.CircleQuotient
import Canon.Lemmas.Graph.Components
import Canon.Lemmas.Graph.RankValues
import Canon.Lemmas.Graph.TutteSum
import Canon.Lemmas.StateCircles.Basic

/-!
# The state graph of an alternating diagram

For an alternating planar diagram code the faces are the circles of the all-`A` state together
with the circles of the all-`B` state, so the dual state lemma holds with equality.  It follows
that the number of circles of every state is determined by the all-`B` state graph: a state that
gives the `A`-smoothing to the set `S` of crossings has `|S| - v + 2 k(S)` circles, where `v` is
the number of vertices of the graph and `k(S)` the number of components of the subgraph spanned
by `S`.  In the language of graphs: the spanned components and the circles of a state give the
rank and the nullity of `S`.

* `Diagram.PD.aSetEquiv`: states, as sets of `A`-smoothed crossings.
* `Diagram.PD.numCircles_add_natCard_circle`: the circle count of a state.
* `Diagram.PD.rank_nullity_stateGraph_of_alternating`: rank and nullity of a set of crossings;
  `Diagram.PD.rank_nullity_stateGraph` is the case of a connected diagram.
* `Diagram.PD.numCircles_add_numCircles_eq_numComponents`: the all-`A` and the all-`B` state have
  together `n + 2 p` circles, `p` the number of components of the state graph.
-/

/-!
## Specialising the Tutte polynomial at `(-t, -t⁻¹)`

In the Laurent polynomials in `T = t ^ (1 / 2)` put `δ = -T - T⁻¹`.  Then `-t - 1 = T * δ` and
`-t⁻¹ - 1 = T⁻¹ * δ`, so a term `(x - 1) ^ i * (y - 1) ^ j` of a Tutte polynomial becomes
`T ^ (i - j) * δ ^ (i + j)` at `x = -t`, `y = -t⁻¹`.  `LinkPoly.jones_term_eq_tutte_term` compares
one term of the Jones state sum of a diagram with one term of the Tutte polynomial of its state
graph, and `LinkPoly.bracket_term_eq_tutte_term` does the same for the Kauffman bracket, in the
variable `A` with `t = A⁻⁴`, on a graph with any number of components.
-/

namespace LinkPoly

open LaurentPolynomial

/-- `-t - 1 = T * δ`. -/
theorem neg_T_two_sub_one : (-T 2 - 1 : ℤ[T;T⁻¹]) = T 1 * (-T 1 - T (-1)) := by
  rw [mul_sub, mul_neg, ← T_add, ← T_add]
  norm_num

/-- `-t⁻¹ - 1 = T⁻¹ * δ`. -/
theorem neg_T_neg_two_sub_one : (-T (-2) - 1 : ℤ[T;T⁻¹]) = T (-1) * (-T 1 - T (-1)) := by
  rw [mul_sub, mul_neg, ← T_add, ← T_add]
  norm_num
  ring

/-- One term of the Jones state sum against one term of the Tutte polynomial at `(-t, -t⁻¹)`: a
state with `a` of the `n` crossings smoothed one way and `c` circles, on a graph with `V`
vertices in which the chosen crossings span `k` components, where `c + V = a + 2 * k`; `p` and `m`
count the positive and the negative crossings. -/
theorem jones_term_eq_tutte_term (n p m a c k V : ℕ) (ha : a ≤ n) (hk1 : 1 ≤ k) (hkc : k ≤ c)
    (hN : c + V = a + 2 * k) :
    (-1 : ℤ[T;T⁻¹]) ^ n * T 1 ^ p * T (-1) ^ (2 * m) * (T 1 ^ (n - a) * (-T 1 - T (-1)) ^ (c - 1)) =
      C ((-1 : ℤ) ^ n) * T ((p : ℤ) - 2 * m + n - V + 1) *
        ((-T 2 - 1) ^ (k - 1) * (-T (-2) - 1) ^ (c - k)) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkc
  have e1 : a + i - a = i := by omega
  have e2 : 1 + k' + j - 1 = k' + j := by grind
  have e3 : 1 + k' - 1 = k' := by grind
  have e4 : 1 + k' + j - (1 + k') = j := by grind
  rw [e1, e2, e3, e4, neg_T_two_sub_one, neg_T_neg_two_sub_one, mul_pow, mul_pow, T_pow, T_pow,
    T_pow, T_pow, T_pow, map_pow, map_neg, map_one]
  have hV : ((p : ℤ) - 2 * m + ((a + i : ℕ) : ℤ) - V + 1) + (k' * 1 + j * (-1)) =
      p * 1 + (2 * m : ℕ) * (-1) + i * 1 := by
    push_cast at hN ⊢
    linarith
  have hT : T ((p : ℤ) * 1) * T (((2 * m : ℕ) : ℤ) * (-1)) * T ((i : ℤ) * 1) =
      (T ((p : ℤ) - 2 * m + ((a + i : ℕ) : ℤ) - V + 1) * (T ((k' : ℤ) * 1) * T ((j : ℤ) * (-1))) :
        ℤ[T;T⁻¹]) := by
    rw [← T_add, ← T_add, ← T_add, ← T_add, hV]
  calc (-1 : ℤ[T;T⁻¹]) ^ (a + i) * T (p * 1) * T ((2 * m : ℕ) * (-1)) *
        (T (i * 1) * (-T 1 - T (-1)) ^ (k' + j))
      = (-1 : ℤ[T;T⁻¹]) ^ (a + i) * (T (p * 1) * T ((2 * m : ℕ) * (-1)) * T (i * 1)) *
        (-T 1 - T (-1)) ^ (k' + j) := by ring
    _ = (-1 : ℤ[T;T⁻¹]) ^ (a + i) * (T ((p : ℤ) - 2 * m + ((a + i : ℕ) : ℤ) - V + 1) *
          (T (k' * 1) * T (j * (-1)))) * (-T 1 - T (-1)) ^ (k' + j) := by rw [hT]
    _ = _ := by ring

/-- `-A⁴ - 1 = A² * δ`, with `δ = -A² - A⁻²`. -/
theorem neg_T_four_sub_one : (-T 4 - 1 : ℤ[T;T⁻¹]) = T 2 * (-T 2 - T (-2)) := by
  rw [mul_sub, mul_neg, ← T_add, ← T_add]
  norm_num

/-- `-A⁻⁴ - 1 = A⁻² * δ`, with `δ = -A² - A⁻²`. -/
theorem neg_T_neg_four_sub_one : (-T (-4) - 1 : ℤ[T;T⁻¹]) = T (-2) * (-T 2 - T (-2)) := by
  rw [mul_sub, mul_neg, ← T_add, ← T_add]
  norm_num
  ring

/-- One term of the Kauffman state sum against one term of the Tutte polynomial at
`(-A⁻⁴, -A⁴)`: a state with `a` of the `n` crossings given the `A`-smoothing and `c` circles, on
a graph with `V` vertices and `p` components in which the chosen crossings span `k` components,
where `c + V = a + 2 * k`. -/
theorem bracket_term_eq_tutte_term (n a c k V p : ℕ) (ha : a ≤ n) (hpk : p ≤ k) (hkc : k ≤ c)
    (hN : c + V = a + 2 * k) :
    (T 1 : ℤ[T;T⁻¹]) ^ a * T (-1) ^ (n - a) * (-T 1 ^ 2 - T (-1) ^ 2) ^ c =
      T (2 * (V : ℤ) - 2 * p - n) * (-T 2 - T (-2)) ^ p *
        ((-T (-4) - 1) ^ (k - p) * (-T 4 - 1) ^ (c - k)) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hpk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkc
  have e1 : a + i - a = i := by omega
  have e3 : p + k' - p = k' := by omega
  have e4 : p + k' + j - (p + k') = j := by omega
  rw [e1, e3, e4, neg_T_four_sub_one, neg_T_neg_four_sub_one, mul_pow, mul_pow, T_pow, T_pow,
    T_pow, T_pow, T_pow, T_pow]
  have hV : (2 * (V : ℤ) - 2 * p - ((a + i : ℕ) : ℤ)) + ((k' : ℤ) * (-2) + (j : ℤ) * 2) =
      (a : ℤ) * 1 + (i : ℤ) * (-1) := by
    push_cast at hN ⊢
    linarith
  have hT : (T ((a : ℤ) * 1) * T ((i : ℤ) * (-1)) : ℤ[T;T⁻¹]) =
      T (2 * (V : ℤ) - 2 * p - ((a + i : ℕ) : ℤ)) * (T ((k' : ℤ) * (-2)) * T ((j : ℤ) * 2)) := by
    rw [← T_add, ← T_add, ← T_add, hV]
  have e5 : ((2 : ℕ) : ℤ) * 1 = 2 := by norm_num
  have e6 : ((2 : ℕ) : ℤ) * (-1) = -2 := by norm_num
  rw [hT, e5, e6]
  ring

end LinkPoly

/-!
## Counting in the state graph

The circles of a state of a diagram code are the classes of darts under the relation generated by
the arcs and the smoothing arcs, together with the components without crossings.  This part
identifies the vertices of the state graph with these classes and, for the all-`B` state, counts
the connected components of the subgraph spanned by a set of crossings in the language of
`StateCircles`.
-/

namespace Diagram

namespace PD

open StateCircles

/-- The circles of a state are the classes of darts under the relation generated by the arcs and
the smoothing arcs, together with the components without crossings. -/
def circleEquiv (D : PD) (s : D.State) :
    D.Circle s ≃ Quotient (StateCircles.circleSetoid D.edge (D.smooth s)) ⊕ Fin D.loops :=
  (D.circleEquivQuotient s).trans
    (Equiv.sumCongr
      (Quotient.congrRight fun x y =>
        InvolutionPair.circleRel_iff_eqvGen (e := D.edgePerm) (a := D.smoothPerm s) D.edge_edge
          (D.smooth_involutive s) x y)
      (Equiv.refl _))

/-- The identification of circles with classes of darts sends the circle through a dart to the
class of that dart. -/
theorem circleEquiv_dartCircle (D : PD) (s : D.State) (d : D.Dart) :
    D.circleEquiv s (D.dartCircle s d) = Sum.inl (Quotient.mk'' d) :=
  congrArg Sum.inl (Quotient.sound
    ((InvolutionPair.circleRel_iff_eqvGen (e := D.edgePerm) (a := D.smoothPerm s) D.edge_edge
      (D.smooth_involutive s) _ _).1 ((D.circleSetoid s).symm (D.circleRel_circleRoot s d))))

/-- The class of a dart corresponds to the circle through that dart. -/
theorem circleEquiv_symm_inl (D : PD) (s : D.State) (d : D.Dart) :
    (D.circleEquiv s).symm (Sum.inl (Quotient.mk'' d)) = D.dartCircle s d :=
  (Equiv.symm_apply_eq _).2 (D.circleEquiv_dartCircle s d).symm

/-- The number of circles of a state, as a type, in the language of `StateCircles`. -/
theorem natCard_circle (D : PD) (s : D.State) :
    Nat.card (D.Circle s) = StateCircles.numCircles D.edge (D.smooth s) + D.loops := by
  rw [Nat.card_congr (D.circleEquiv s), Nat.card_sum, Nat.card_fin]
  rfl

/-- The number of circles of a state, as a type, is the circle count of the state. -/
theorem natCard_circle_eq_numCircles (D : PD) (s : D.State) :
    Nat.card (D.Circle s) = D.numCircles s := by
  rw [D.natCard_circle, D.numCircles_eq]

/-- In the all-`B` state the two arcs that replace a crossing lie on the circles through a dart
`d` of the crossing and through its `A`-smoothing partner. -/
theorem mk_smooth_false_eq (D : PD) (d : D.Dart) :
    (Quotient.mk'' (D.smooth (fun _ => false) d) :
        Quotient (StateCircles.circleSetoid D.edge (D.smooth fun _ => true))) =
      Quotient.mk'' (D.opp d) := by
  rw [← D.smooth_true_smooth_false d]
  exact Quotient.sound (StateCircles.circleSetoid_apply_right _ _ _)

/-- A dart and its `B`-smoothing partner lie on one circle of the all-`B` state. -/
theorem mk_smooth_true_eq (D : PD) (d : D.Dart) :
    (Quotient.mk'' (D.smooth (fun _ => true) d) :
        Quotient (StateCircles.circleSetoid D.edge (D.smooth fun _ => true))) =
      Quotient.mk'' d :=
  (Quotient.sound (StateCircles.circleSetoid_apply_right _ _ _)).symm

/-- In the all-`B` state, the circles through a dart and through its `A`-smoothing partner are
the circles through the darts `0` and `2` of the same crossing. -/
theorem mk_pair_eq (D : PD) (c : D.Crossing) (d : D.Dart) (hd : d.1 = c) :
    s((Quotient.mk'' d : Quotient (StateCircles.circleSetoid D.edge (D.smooth fun _ => true))),
        Quotient.mk'' (D.smooth (fun _ => false) d)) =
      s(Quotient.mk'' (c, 0), Quotient.mk'' (c, 2)) := by
  have h2 : D.opp (c, 0) = (c, 2) := by simp [opp]
  have h0 : D.opp (c, 2) = (c, 0) := by
    rw [← h2, D.opp_opp]
  rcases D.isSmoothingPair.fibre (c, 0) d hd with h | h | h | h
  · rw [h, D.mk_smooth_false_eq, h2]
  · rw [h, D.smooth_involutive, D.mk_smooth_false_eq, h2, Sym2.eq_swap]
  · rw [h, D.mk_smooth_true_eq, D.smooth_false_smooth_true, h2]
  · rw [h, D.smooth_false_smooth_true, h2, D.mk_smooth_false_eq, h0, Sym2.eq_swap]

/-- The connected components of the subgraph of the all-`B` state graph spanned by a set `T` of
crossings are the components counted by `StateCircles.numComponentsB`, together with the
components of the diagram without crossings. -/
theorem numComponents_restrict_stateGraph (D : PD) (T : Finset (Fin D.numCrossings)) :
    ((D.stateGraph fun _ => true).restrict (T : Set (Fin D.numCrossings))).numComponentsB =
      StateCircles.numComponentsB D.edge (D.smooth fun _ => false) (D.smooth fun _ => true)
        (Prod.fst : D.Dart → D.Crossing) T + D.loops := by
  simp only [Graph.numComponents_eq_natCard]
  rw [Graph.natCard_connectedComponent]
  let G := (D.stateGraph fun _ => true).restrict (T : Set (Fin D.numCrossings))
  let Q := Quotient (StateCircles.circleSetoid D.edge (D.smooth fun _ => true))
  let e : ↥G.vertexSet ≃ Q ⊕ Fin D.loops :=
    (Equiv.subtypeUnivEquiv (fun x => Set.mem_univ x)).trans (D.circleEquiv _)
  let r : Q → Q → Prop := fun p q =>
    ∃ d : D.Dart, d.1 ∈ T ∧ p = Quotient.mk'' d ∧ q = Quotient.mk'' (D.smooth (fun _ => false) d)
  have h1 : ∀ u v : ↥G.vertexSet, G.Adj u v →
      Relation.EqvGen (fun p q : Q ⊕ Fin D.loops => ∃ x y, r x y ∧ p = Sum.inl x ∧ q = Sum.inl y)
        (e u) (e v) := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ ⟨c, hcT, hl⟩
    have hl' : s(u, v) = s(D.dartCircle (fun _ => true) (c, 0),
        D.dartCircle (fun _ => true) (c, 2)) := hl
    have hcT' : c ∈ T := hcT
    have h02 : (Quotient.mk'' (D.smooth (fun _ => false) (c, 0)) : Q) = Quotient.mk'' (c, 2) :=
      D.mk_smooth_false_eq (c, 0)
    have hgen : Relation.EqvGen
        (fun p q : Q ⊕ Fin D.loops => ∃ x y, r x y ∧ p = Sum.inl x ∧ q = Sum.inl y)
        (Sum.inl (Quotient.mk'' (c, 0))) (Sum.inl (Quotient.mk'' (c, 2))) :=
      Relation.EqvGen.rel _ _ ⟨_, _, ⟨(c, 0), hcT', rfl, h02.symm⟩, rfl, rfl⟩
    have he : ∀ (d : D.Dart) (hd : D.dartCircle (fun _ => true) d ∈ G.vertexSet),
        e ⟨D.dartCircle (fun _ => true) d, hd⟩ = Sum.inl (Quotient.mk'' d) :=
      fun d _ => D.circleEquiv_dartCircle _ d
    rcases Sym2.eq_iff.1 hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [he, he]
      exact hgen
    · rw [he, he]
      exact Relation.EqvGen.symm _ _ hgen
  have h2 : ∀ p q : Q ⊕ Fin D.loops, (∃ x y, r x y ∧ p = Sum.inl x ∧ q = Sum.inl y) →
      Relation.EqvGen (fun u v : ↥G.vertexSet => G.Adj u v) (e.symm p) (e.symm q) := by
    rintro _ _ ⟨_, _, ⟨d, hdT, rfl, rfl⟩, rfl, rfl⟩
    refine Relation.EqvGen.rel _ _ ⟨d.1, hdT, ?_⟩
    have h3 := congrArg (Sym2.map fun q : Q => (D.circleEquiv fun _ => true).symm (Sum.inl q))
      (D.mk_pair_eq d.1 d rfl)
    simp only [Sym2.map_mk, D.circleEquiv_symm_inl] at h3
    have hes : ∀ d' : D.Dart, ((e.symm (Sum.inl (Quotient.mk'' d')) : ↥G.vertexSet) :
        D.Circle fun _ => true) = D.dartCircle (fun _ => true) d' :=
      fun d' => D.circleEquiv_symm_inl _ d'
    show s(((e.symm (Sum.inl (Quotient.mk'' d)) : ↥G.vertexSet) : D.Circle fun _ => true),
        ((e.symm (Sum.inl (Quotient.mk'' (D.smooth (fun _ => false) d))) : ↥G.vertexSet) :
          D.Circle fun _ => true)) =
      s(D.dartCircle (fun _ => true) (d.1, 0), D.dartCircle (fun _ => true) (d.1, 2))
    rw [hes, hes]
    exact h3
  have key := Relation.natCard_quotient_eqvGen_congr e h1 h2
  rw [key, Relation.natCard_quotient_eqvGen_sum, Nat.card_fin]
  rfl

end PD

end Diagram

namespace Diagram

namespace PD

open StateCircles

/-- The state that gives the `A`-smoothing exactly to the crossings of `S`. -/
def stateOfASet (D : PD) (S : Finset (Fin D.numCrossings)) : D.State := fun c => !decide (c ∈ S)

/-- The states of a diagram correspond to the sets of crossings with the `A`-smoothing. -/
def aSetEquiv (D : PD) : D.State ≃ Finset (Fin D.numCrossings) where
  toFun s := Finset.univ.filter fun c => s c = false
  invFun S := D.stateOfASet S
  left_inv s := by
    funext c
    simp [stateOfASet]
  right_inv S := by
    ext c
    simp [stateOfASet]

/-- The crossings with the `B`-smoothing are those outside the set of `A`-smoothed crossings. -/
theorem card_filter_true_aSet (D : PD) (s : D.State) :
    (Finset.univ.filter fun c => s c = true).card = D.numCrossings - (D.aSetEquiv s).card := by
  have h : (Finset.univ.filter fun c => s c = true) = (D.aSetEquiv s)ᶜ := by
    ext c
    simp [aSetEquiv]
  rw [h, Finset.card_compl, Fintype.card_fin]

/-- The circle count of a state, in terms of its set of `A`-smoothed crossings. -/
theorem numCircles_eq_aSet (D : PD) (s : D.State) :
    D.numCircles s = StateCircles.numCircles D.edge
      (statePairing (D.smooth fun _ => false) (D.smooth fun _ => true)
        (Prod.fst : D.Dart → D.Crossing) (D.aSetEquiv s)) + D.loops := by
  rw [D.numCircles_eq, D.smooth_eq_statePairing s]
  rfl

/-- For an alternating planar diagram, the all-`A` and the all-`B` state have together as many
circles through crossings as the dual state lemma allows. -/
theorem numCircles_add_numCircles_eq_of_alternating (D : PD) (hp : D.IsPlanar)
    (ha : D.IsAlternating) :
    StateCircles.numCircles D.edge (D.smooth fun _ => false) +
        StateCircles.numCircles D.edge (D.smooth fun _ => true) =
      Fintype.card D.Crossing + 2 * Nat.card (Quotient (connSetoid D.edge
        (D.smooth fun _ => false) (D.smooth fun _ => true))) := by
  have h := ha.numFaces_eq
  unfold IsPlanar at hp
  rw [D.card_connSetoid, Fintype.card_fin]
  grind

/-- **Circles of a state of an alternating diagram.**  In an alternating planar diagram, a state
with `c` circles that gives the `A`-smoothing to the crossings of `S` satisfies
`c + v = |S| + 2 k`, where `v` is the number of circles of the all-`B` state and `k` the number
of connected components of the subgraph of the all-`B` state graph spanned by `S`. -/
theorem numCircles_add_natCard_circle (D : PD) (hp : D.IsPlanar) (ha : D.IsAlternating)
    (s : D.State) :
    D.numCircles s + Nat.card (D.Circle fun _ => true) =
      (D.aSetEquiv s).card + 2 * ((D.stateGraph fun _ => true).restrict
        ((D.aSetEquiv s : Finset (Fin D.numCrossings)) :
          Set (Fin D.numCrossings))).numComponentsB := by
  have h := D.isSmoothingPair.numCircles_add_eq
    (D.numCircles_add_numCircles_eq_of_alternating hp ha) (D.aSetEquiv s)
  rw [D.numCircles_eq_aSet, D.natCard_circle, D.numComponents_restrict_stateGraph]
  omega

/-- Rank and nullity in the all-`B` state graph of an alternating planar diagram, for the set `S`
of `A`-smoothed crossings of a state with `c` circles: if the graph has `p` components and `S`
spans `k` components, then `r(E) - r(S) = k - p` and `n(S) = c - k`, and `p ≤ k ≤ c`.  The
diagram need not be connected. -/
theorem rank_nullity_stateGraph_of_alternating (D : PD) (hp : D.IsPlanar) (ha : D.IsAlternating)
    (s : D.State) :
    ∃ k : ℕ, (D.stateGraph fun _ => true).numComponentsB ≤ k ∧ k ≤ D.numCircles s ∧
      D.numCircles s + Nat.card (D.Circle fun _ => true) = (D.aSetEquiv s).card + 2 * k ∧
      (D.stateGraph fun _ => true).rank Set.univ -
          (D.stateGraph fun _ => true).rank ((D.aSetEquiv s : Finset (Fin D.numCrossings)) :
            Set (Fin D.numCrossings)) = k - (D.stateGraph fun _ => true).numComponentsB ∧
      (D.stateGraph fun _ => true).nullity ((D.aSetEquiv s : Finset (Fin D.numCrossings)) :
        Set (Fin D.numCrossings)) = D.numCircles s - k := by
  have hN := D.numCircles_add_natCard_circle hp ha s
  set G := D.stateGraph fun _ => true with hG
  set A : Set (Fin D.numCrossings) := ((D.aSetEquiv s : Finset (Fin D.numCrossings)) :
    Set (Fin D.numCrossings)) with hA
  have hu : G.restrict Set.univ = G := G.restrict_self
  have hVn : G.vertexSet.ncard = Nat.card (D.Circle fun _ => true) := Set.ncard_univ _
  have hle : (G.restrict A).numComponentsB ≤ Nat.card (D.Circle fun _ => true) := by
    have h1 := (G.restrict A).natCard_connectedComponent_le
    have h2 : Nat.card (G.restrict A).vertexSet = Nat.card (D.Circle fun _ => true) :=
      Nat.card_congr (Equiv.Set.univ _)
    rw [h2] at h1
    rw [Graph.numComponents_eq_natCard]
    exact h1
  have hge : Nat.card (D.Circle fun _ => true) ≤
      (G.restrict A).numComponentsB + (D.aSetEquiv s).card := by
    have h1 := (G.restrict A).natCard_vertexSet_le
    have h2 : Nat.card (G.restrict A).vertexSet = Nat.card (D.Circle fun _ => true) :=
      Nat.card_congr (Equiv.Set.univ _)
    have h3 : Nat.card (G.restrict A).edgeSet = (D.aSetEquiv s).card := by
      have h4 : (G.restrict A).edgeSet = A := Set.univ_inter A
      rw [h4, hA, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [h2, h3] at h1
    rw [Graph.numComponents_eq_natCard]
    exact h1
  have h1k : G.numComponentsB ≤ (G.restrict A).numComponentsB := by
    have h1 := G.natCard_connectedComponent_restrict_le (Set.subset_univ A)
    rw [hu] at h1
    rw [Graph.numComponents_eq_natCard, Graph.numComponents_eq_natCard]
    exact h1
  have hnull : G.nullity A = (D.aSetEquiv s).card - G.rank A := by
    unfold Graph.nullity
    have h4 : G.edgeSet ∩ A = A := Set.univ_inter A
    rw [h4, hA, Set.ncard_coe_finset]
  refine ⟨(G.restrict A).numComponentsB, h1k, ?_, hN, ?_, ?_⟩
  · omega
  · simp only [Graph.rank_eq_sub_numComponents]
    rw [hVn, hu]
    grind
  · rw [hnull]
    simp only [Graph.rank_eq_sub_numComponents]
    rw [hVn]
    grind

/-- In an alternating planar diagram with `n` crossings the all-`A` state and the all-`B` state
have together `n + 2 p` circles, where `p` is the number of components of the all-`B` state
graph. -/
theorem numCircles_add_numCircles_eq_numComponents (D : PD) (hp : D.IsPlanar)
    (ha : D.IsAlternating) :
    D.numCircles (fun _ => false) + D.numCircles (fun _ => true) =
      D.numCrossings + 2 * (D.stateGraph fun _ => true).numComponentsB := by
  have h := D.numCircles_add_natCard_circle hp ha fun _ => false
  have h1 : D.aSetEquiv (fun _ => false) = Finset.univ := by
    ext c
    simp [aSetEquiv]
  have hu : (D.stateGraph fun _ => true).restrict Set.univ = D.stateGraph fun _ => true :=
    Graph.restrict_self _
  rw [h1, Finset.coe_univ, hu, Finset.card_univ, Fintype.card_fin,
    D.natCard_circle_eq_numCircles] at h
  exact h

/-- The all-`B` state graph of a connected alternating planar diagram is connected. -/
theorem numComponents_stateGraph_of_alternating (D : PD) (hp : D.IsPlanar) (hc : D.IsConnected)
    (ha : D.IsAlternating) : (D.stateGraph fun _ => true).numComponentsB = 1 := by
  have hg := D.numCircles_add_numCircles_eq_of_alternating hp ha
  have h := D.isSmoothingPair.numCircles_add_eq hg Finset.univ
  rw [statePairing_univ, Finset.card_univ] at h
  rw [D.card_connSetoid] at hg
  rw [D.isConnected_iff_numPieces_add_loops] at hc
  have hu : (D.stateGraph fun _ => true).restrict
      ((Finset.univ : Finset (Fin D.numCrossings)) : Set (Fin D.numCrossings)) =
        D.stateGraph fun _ => true := by
    rw [Finset.coe_univ]
    exact Graph.restrict_self _
  rw [← hu, D.numComponents_restrict_stateGraph]
  omega

/-- Rank and nullity in the all-`B` state graph of a connected alternating planar diagram, for
the set `S` of `A`-smoothed crossings of a state with `c` circles: if `S` spans `k` components,
then `r(E) - r(S) = k - 1` and `n(S) = c - k`, and `1 ≤ k ≤ c`. -/
theorem rank_nullity_stateGraph (D : PD) (hp : D.IsPlanar) (hc : D.IsConnected)
    (ha : D.IsAlternating) (s : D.State) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ D.numCircles s ∧
      D.numCircles s + Nat.card (D.Circle fun _ => true) = (D.aSetEquiv s).card + 2 * k ∧
      (D.stateGraph fun _ => true).rank Set.univ -
          (D.stateGraph fun _ => true).rank ((D.aSetEquiv s : Finset (Fin D.numCrossings)) :
            Set (Fin D.numCrossings)) = k - 1 ∧
      (D.stateGraph fun _ => true).nullity ((D.aSetEquiv s : Finset (Fin D.numCrossings)) :
        Set (Fin D.numCrossings)) = D.numCircles s - k := by
  have h := D.rank_nullity_stateGraph_of_alternating hp ha s
  rw [D.numComponents_stateGraph_of_alternating hp hc ha] at h
  exact h

end PD

end Diagram
