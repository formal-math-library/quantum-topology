/-
Tests for the enhanced states of a link diagram, the chains of a bidegree and the matrix of the
Khovanov differential.
-/
import Canon.Khovanov.Basic
import Canon.Khovanov.Frobenius
import Canon.Lemmas.Khovanov.AddLoop
import Canon.Lemmas.Khovanov.EdgeMapCommute
import Canon.Lemmas.Khovanov.Frobenius
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.Khovanov.Incidence
import Canon.Diagram.Witnesses.Standard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Tests for enhanced states, the chains of a bidegree and the matrix of the differential

The tests use the diagrams of the unknot with no crossing and with one crossing, the Hopf link,
two overlapping circles, and the diagram
`X[1,5,2,4] X[5,3,6,2] X[3,1,4,6]` of the right-handed trefoil on which Bar-Natan runs his program
(arXiv:math/0201043, Section 4.1).  The values of that run are reproduced: the circles of the
states, the bases of the spaces at the vertices of the cube, the maps `m₁₂`, `Δ₁₃` and `Δ₂₃` of
three edges, the signs of the edges, and the boundaries of the three chains of height `1` and
degree `0`.  In general the enhanced states over a state with `r` crossings smoothed by `1` and
`k` circles have the graded count `qʳ (q + q⁻¹)ᵏ`, and their signed count over the whole cube,
with the shifts of an oriented diagram, is the unnormalized Jones polynomial.  The chains of a
bidegree are tested on basis vectors and by their ranks: the graded dimensions of the chain
groups of the trefoil and, in general, of the chain group of every height.  The maps `m` and `Δ`
are of degree `-1`, and this with commutativity and cocommutativity forces their values up to
scalars; the maps of the edges of a planar diagram commute when they are taken without signs.

An enhanced state is written as a state and the list of the circles that carry the label `x`
(Bar-Natan's `v₋`), each given by a dart on it; all other circles carry the label `1` (his `v₊`).
-/

namespace KhovanovB

namespace BasicSanity

open Diagram Diagram.Example

open scoped DualNumber TensorProduct

/-! ### Writing enhanced states -/

/-- The enhanced state on the state `s` in which the circles through the darts of `xs` and the
free loops of `ls` carry the label `x`, and all other circles the label `1`. -/
def mk (D : PD) (s : D.State) (xs : List D.Dart) (ls : List (Fin D.loops)) : EnhancedState D :=
  ⟨s, fun C => xs.any (fun d => C == D.dartCircle s d) || ls.any (fun l => C == D.loopCircle s l)⟩

/-! ### The diagrams -/

/-- The state of a diagram without crossings. -/
def st0 (k : ℕ) : (unlink k).State := fun c => c.elim0

/-- The free loop of the round circle. -/
def loop : Fin unknot.loops := (0 : Fin 1)

/-- The state of the diagram `kink` with the given smoothing of its crossing. -/
def kst (a : Bool) : kink.State := ![a]

/-- The dart `i` of the crossing of `kink`. -/
def kd (i : ZMod 4) : kink.Dart := ((0 : Fin 1), i)

/-- The state of the diagram `kinkNeg` with the given smoothing of its crossing. -/
def nst (a : Bool) : kinkNeg.State := ![a]

/-- The dart `i` of the crossing of `kinkNeg`. -/
def nd (i : ZMod 4) : kinkNeg.Dart := ((0 : Fin 1), i)

/-- The arcs of the diagram `kinkTurned`: one arc joins the darts `1` and `2`, the other the
darts `3` and `0`. -/
def kinkTurnedEdge : Fin 1 × ZMod 4 → Fin 1 × ZMod 4
  | (0, 0) => (0, 3)
  | (0, 1) => (0, 2)
  | (0, 2) => (0, 1)
  | (0, 3) => (0, 0)

instance : Fact (Diagram.IsPlanarPairing kinkTurnedEdge) := ⟨by decide⟩

/-- The diagram of the unknot with one positive crossing, its darts numbered from a dart of the
overcrossing strand: the diagram `kink` turned by a quarter of a turn. -/
def kinkTurned : PD :=
  ⟨1, kinkTurnedEdge, by decide, by decide, PD.overOfOdd fun _ => false, PD.overOfOdd_rot _, 0⟩

/-- The state of the diagram `kinkTurned` with the given smoothing of its crossing. -/
def tst (a : Bool) : kinkTurned.State := ![a]

/-- The dart `i` of the crossing of `kinkTurned`. -/
def td (i : ZMod 4) : kinkTurned.Dart := ((0 : Fin 1), i)

/-- The diagram of the unknot with one positive crossing, together with a disjoint round
circle. -/
def kinkLoop : PD :=
  ⟨1, kinkEdge, kinkEdge_edge, kinkEdge_ne, PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 1⟩

/-- The state of the diagram `kinkLoop` with the given smoothing of its crossing. -/
def lst (a : Bool) : kinkLoop.State := ![a]

/-- The dart `i` of the crossing of `kinkLoop`. -/
def ld (i : ZMod 4) : kinkLoop.Dart := ((0 : Fin 1), i)

/-- The free loop of `kinkLoop`. -/
def lloop : Fin kinkLoop.loops := (0 : Fin 1)

/-- The state of the Hopf link diagram with the given smoothings of its two crossings. -/
def hst (a b : Bool) : hopf.State := ![a, b]

/-- The dart `i` of the crossing `c` of the Hopf link diagram. -/
def hd (c : Fin 2) (i : ZMod 4) : hopf.Dart := (c, i)

/-- Two round circles, one lying over the other: the Hopf diagram with the crossing `0`
changed. -/
def overlap : PD := hopf.crossingChange (0 : Fin 2)

/-- The state of the diagram `overlap` with the given smoothings of its two crossings. -/
def ost (a b : Bool) : overlap.State := ![a, b]

/-- The arcs of Bar-Natan's diagram `X[1,5,2,4] X[5,3,6,2] X[3,1,4,6]` of the right-handed
trefoil: the dart `i` of the `c`-th crossing carries the `i`-th label of the `c`-th symbol, and an
arc joins the two darts with the same label. -/
def trefoilEdge : Fin 3 × ZMod 4 → Fin 3 × ZMod 4
  | (0, 0) => (2, 1)
  | (0, 1) => (1, 0)
  | (0, 2) => (1, 3)
  | (0, 3) => (2, 2)
  | (1, 0) => (0, 1)
  | (1, 1) => (2, 0)
  | (1, 2) => (2, 3)
  | (1, 3) => (0, 2)
  | (2, 0) => (1, 1)
  | (2, 1) => (0, 0)
  | (2, 2) => (0, 3)
  | (2, 3) => (1, 2)

instance : Fact (Diagram.IsPlanarPairing trefoilEdge) := ⟨by decide⟩

/-- Bar-Natan's diagram `X[1,5,2,4] X[5,3,6,2] X[3,1,4,6]` of the right-handed trefoil: at every
crossing the dart `0` is the incoming end of the lower strand. -/
def trefoil : PD :=
  ⟨3, trefoilEdge, by decide, by decide, PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The state of the trefoil with the given smoothings of the crossings `X[1,5,2,4]`,
`X[5,3,6,2]`, `X[3,1,4,6]`, in this order: `st false true true` is Bar-Natan's vertex `011`. -/
def st (a b c : Bool) : trefoil.State := ![a, b, c]

/-- A dart on the arc of the trefoil with Bar-Natan's label `1`. -/
def arc1 : trefoil.Dart := ((0 : Fin 3), (0 : ZMod 4))

/-- A dart on the arc of the trefoil with Bar-Natan's label `2`. -/
def arc2 : trefoil.Dart := ((0 : Fin 3), (2 : ZMod 4))

/-- A dart on the arc of the trefoil with Bar-Natan's label `3`. -/
def arc3 : trefoil.Dart := ((1 : Fin 3), (1 : ZMod 4))

/-- The enhanced state of the trefoil on the state `s` in which the circles through the listed
darts carry `v₋` and the others `v₊`. -/
def gen (s : trefoil.State) (xs : List trefoil.Dart) : EnhancedState trefoil :=
  mk trefoil s xs []

/-! ### Enhanced states: how many there are -/

/-- Value. The empty diagram has one enhanced state. -/
theorem card_enhancedState_empty : Fintype.card (EnhancedState Example.empty) = 1 := by decide

/-- Value. The round circle has two enhanced states: the circle labelled `1` or `x`. -/
theorem card_enhancedState_unknot : Fintype.card (EnhancedState unknot) = 2 := by decide

/-- Value. Two disjoint circles have four enhanced states. -/
theorem card_enhancedState_unlink_two : Fintype.card (EnhancedState (unlink 2)) = 4 := by decide

/-- Value. The diagram of the unknot with one positive crossing has `4 + 2` enhanced states: its
0-smoothing has two circles and its 1-smoothing one. -/
theorem card_enhancedState_kink : Fintype.card (EnhancedState kink) = 6 := by decide

/-- Value. The Hopf link diagram has `4 + 2 + 2 + 4` enhanced states. -/
theorem card_enhancedState_hopf : Fintype.card (EnhancedState hopf) = 12 := by decide +kernel

/-- Value. Bar-Natan's trefoil has `4 + 3 · 2 + 3 · 4 + 8 = 30` enhanced states, the total rank
of the spaces at the vertices of his cube. -/
theorem card_enhancedState_trefoil : Fintype.card (EnhancedState trefoil) = 30 := by
  decide +kernel

/-- Property. The enhanced states over a state `s` are the labellings of the circles of `s` by two
symbols, so there are `2 ^ k` of them when `s` has `k` circles. -/
theorem card_enhancedState (D : PD) :
    Fintype.card (EnhancedState D) = ∑ s : D.State, 2 ^ Fintype.card (D.Circle s) := by
  rw [Fintype.card_congr (EnhancedState.equivSigma D), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.card_fun, Fintype.card_bool]

/-- Property (the bracket of a diagram with a disjoint circle is `V ⊗` the bracket of the
diagram). The enhanced states of a diagram with a disjoint circle added are the enhanced states
of the diagram together with a label of the added circle, and those in which the added circle is
labelled `1` correspond to the enhanced states of the diagram. -/
theorem card_enhancedState_addLoop (D : PD) :
    Fintype.card (EnhancedState D.addLoop) = 2 * Fintype.card (EnhancedState D) ∧
      (Finset.univ.filter fun S : EnhancedState D.addLoop =>
        S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) = false).card =
          Fintype.card (EnhancedState D) := by
  refine ⟨?_, ?_⟩
  · rw [← Fintype.card_congr (EnhancedState.addLoopEquiv D), Fintype.card_prod, Fintype.card_bool,
      mul_comm]
  · rw [← Fintype.card_subtype]
    exact Fintype.card_congr ⟨fun S => S.1.removeLoop,
      fun x => ⟨x.addLoop false, EnhancedState.loopLabel_addLoop x false⟩,
      fun S => Subtype.ext (by
        have h := EnhancedState.addLoop_removeLoop S.1
        rwa [show S.1.loopLabel = false from S.2] at h),
      fun x => EnhancedState.removeLoop_addLoop x false⟩

/-- Non-example. Two labellings of one state are different enhanced states, and so are equal
labels on different states. -/
theorem mk_ne :
    mk unknot (st0 1) [] [loop] ≠ mk unknot (st0 1) [] [] ∧
      mk kink (kst false) [kd 0] [] ≠ mk kink (kst false) [kd 2] [] ∧
      mk kink (kst false) [] [] ≠ mk kink (kst true) [] [] := by
  decide

/-- Value. The two enhanced states of the round circle: every enhanced state is one of them. -/
theorem enhancedState_unknot (x : EnhancedState unknot) :
    x = mk unknot (st0 1) [] [] ∨ x = mk unknot (st0 1) [] [loop] := by
  revert x
  decide

/-! ### Enhanced states: heights and degrees -/

/-- Value. The circle labelled `1` has degree `1` and the circle labelled `x` degree `-1`, both
at height `0`: the graded rank of the chains of the round circle is `q + q⁻¹`. -/
theorem degree_unknot :
    (mk unknot (st0 1) [] []).height = 0 ∧ (mk unknot (st0 1) [] []).qDegree = 1 ∧
      (mk unknot (st0 1) [] [loop]).height = 0 ∧ (mk unknot (st0 1) [] [loop]).qDegree = -1 := by
  decide

/-- Value. Heights and degrees on the diagram `kink`: over the 0-smoothing, with two circles, the
degrees are `2, 0, 0, -2`; over the 1-smoothing, with one circle, the height is `1` and the
degrees are `1 + 1` and `-1 + 1`. -/
theorem degree_kink :
    (mk kink (kst false) [] []).qDegree = 2 ∧ (mk kink (kst false) [kd 0] []).qDegree = 0 ∧
      (mk kink (kst false) [kd 2] []).qDegree = 0 ∧
      (mk kink (kst false) [kd 0, kd 2] []).qDegree = -2 ∧
      (mk kink (kst true) [] []).qDegree = 2 ∧ (mk kink (kst true) [kd 0] []).qDegree = 0 ∧
      (mk kink (kst false) [] []).height = 0 ∧ (mk kink (kst true) [] []).height = 1 := by
  decide

/-- Value. Over a state with `r` crossings smoothed by `1` and `k` circles the enhanced states
have the generating function `qʳ (q + q⁻¹)ᵏ` by degree: the graded dimension of `V^{⊗k}{r}`, the
polynomial at the vertex of the cube. -/
theorem sum_T_qDegree_of_state (D : PD) (s : D.State) :
    ∑ x ∈ Finset.univ.filter (fun x : EnhancedState D => x.state = s),
        (LaurentPolynomial.T x.qDegree : LaurentPolynomial ℤ) =
      LaurentPolynomial.T ((Finset.univ.filter fun c => s c = true).card : ℤ) *
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ D.numCircles s := by
  classical
  have h := EnhancedStateSum.sum_labellings (D.Circle s) (fun b => if b then -1 else 1)
  simp only [Bool.false_eq_true, if_false, if_true] at h
  rw [← D.card_circle s, ← h, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun ℓ _ => (⟨s, ℓ⟩ : EnhancedState D)) (fun ℓ _ => by simp)
    (fun ℓ _ ℓ' _ h => by simpa using h) (fun x hx => ?_) (fun ℓ _ => ?_)
  · obtain ⟨t, ℓ⟩ := x
    obtain rfl : t = s := by simpa using hx
    exact ⟨ℓ, Finset.mem_univ _, rfl⟩
  · rw [← LaurentPolynomial.T_add, sum_labelDegree]
    congr 1
    unfold EnhancedState.qDegree EnhancedState.height
    ring

/-- Property (Theorem 1 of the source, on the chains). For an oriented diagram with `n₊` positive
and `n₋` negative crossings, the sum of `(-1) ^ (r - n₋) q ^ (j + n₊ - 2 n₋)` over the enhanced
states, of height `r` and degree `j`, is the unnormalized Jones polynomial of the diagram. -/
theorem sum_enhancedState_eq_unnormalizedJones (D : PD) (o : D.Orientation) :
    ∑ x : EnhancedState D,
        (((x.height - (Finset.univ.filter fun c => D.sign o c = -1).card).negOnePow : ℤˣ) : ℤ) •
          (LaurentPolynomial.T (x.qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
            2 * (Finset.univ.filter fun c => D.sign o c = -1).card) : LaurentPolynomial ℤ) =
      LinkPoly.unnormalizedJones D o := by
  rw [← PlanarCube.sum_states_eq_unnormalizedJones D o, ← PlanarCube.sum_enhancedStates D _ _]
  refine Fintype.sum_equiv (EnhancedState.equivSigma D) _ _ fun x => ?_
  rw [height_equivSigma, qDegree_equivSigma]
  congr 2
  ring

/-! ### Bar-Natan's trefoil: bases and degrees -/

/-- Value (Bar-Natan's `Out[3]`, `Out[4]`). The vertex `001` of the cube of the trefoil has one
circle, hence two enhanced states; the vertex `011` has the two circles `c[1]` and `c[3]`, and
the enhanced states over it are `v₋¹v₋³`, `v₋³v₊¹`, `v₋¹v₊³` and `v₊¹v₊³`. -/
theorem enhancedState_trefoil_011 (x : EnhancedState trefoil) :
    (x.state = st false false true ↔
        x ∈ [gen (st false false true) [arc1], gen (st false false true) []]) ∧
      (x.state = st false true true ↔
        x ∈ [gen (st false true true) [arc1, arc3], gen (st false true true) [arc3],
          gen (st false true true) [arc1], gen (st false true true) []]) := by
  revert x
  decide +kernel

/-- Value (`Out[5]`). The enhanced states of degree `2` over the vertex `111`, which has three
circles and height `3`: `v₋²v₋³v₊¹`, `v₋¹v₋³v₊²` and `v₋¹v₋²v₊³`. -/
theorem enhancedState_trefoil_111 (x : EnhancedState trefoil) :
    x.state = st true true true ∧ x.qDegree = 2 ↔
      x ∈ [gen (st true true true) [arc2, arc3], gen (st true true true) [arc1, arc3],
        gen (st true true true) [arc1, arc2]] := by
  revert x
  decide +kernel

/-- Value (Bar-Natan's diagram (2)). The heights and degrees of the thirty enhanced states of the
trefoil: the graded ranks of the chain groups are `q⁻² + 2 + q²` at height `0`, `3 (1 + q²)` at
height `1`, `3 (1 + 2 q² + q⁴)` at height `2` and `1 + 3 q² + 3 q⁴ + q⁶` at height `3`. -/
theorem degrees_trefoil :
    (Finset.univ : Finset (EnhancedState trefoil)).val.map (fun x => (x.height, x.qDegree)) =
      Multiset.replicate 1 (0, -2) + Multiset.replicate 2 (0, 0) + Multiset.replicate 1 (0, 2) +
        Multiset.replicate 3 (1, 0) + Multiset.replicate 3 (1, 2) +
        Multiset.replicate 3 (2, 0) + Multiset.replicate 6 (2, 2) + Multiset.replicate 3 (2, 4) +
        Multiset.replicate 1 (3, 0) + Multiset.replicate 3 (3, 2) + Multiset.replicate 3 (3, 4) +
        Multiset.replicate 1 (3, 6) := by
  decide +kernel

/-- Value (`Out[9]`). The chains of the trefoil of height `1` and degree `0` are spanned by
`v₋¹` at the vertices `001`, `010` and `100`. -/
theorem enhancedState_trefoil_one_zero (x : EnhancedState trefoil) :
    x.height = 1 ∧ x.qDegree = 0 ↔
      x ∈ [gen (st false false true) [arc1], gen (st false true false) [arc1],
        gen (st true false false) [arc1]] := by
  revert x
  decide +kernel

/-! ### The chains of a bidegree -/

/-- Property. The basis vector of an enhanced state is a chain of exactly one bidegree, the
height and the degree of the enhanced state. -/
theorem single_mem_bracketPiece (D : PD) (x : EnhancedState D) (i j : ℤ) :
    Pi.single x (1 : ℤ) ∈ bracketPiece ℤ D i j ↔ x.height = i ∧ x.qDegree = j := by
  constructor
  · intro h
    exact h x (by simp)
  · intro h y hy
    have hyx : y = x := by
      by_contra hne
      exact hy (Pi.single_eq_of_ne hne 1)
    rw [hyx]
    exact h

/-- Value. On the diagram `kink` the basis vector of `1 ⊗ 1` is a chain of height `0` and degree
`2`, and of no other degree or height. -/
theorem single_mem_bracketPiece_kink :
    Pi.single (mk kink (kst false) [] []) (1 : ℤ) ∈ bracketPiece ℤ kink 0 2 ∧
      Pi.single (mk kink (kst false) [] []) (1 : ℤ) ∉ bracketPiece ℤ kink 0 0 ∧
      Pi.single (mk kink (kst false) [] []) (1 : ℤ) ∉ bracketPiece ℤ kink 1 2 := by
  simp only [single_mem_bracketPiece]
  decide

/-- Value. Over the `1`-smoothing of `kink`, which has one circle, the basis vectors of `1` and
`x` are chains of height `1` and of the degrees `1 + 1` and `-1 + 1`: the degrees of `V{1}`. -/
theorem single_mem_bracketPiece_kink_one :
    Pi.single (mk kink (kst true) [] []) (1 : ℤ) ∈ bracketPiece ℤ kink 1 2 ∧
      Pi.single (mk kink (kst true) [kd 0] []) (1 : ℤ) ∈ bracketPiece ℤ kink 1 0 := by
  simp only [single_mem_bracketPiece]
  decide

/-- Value (`Out[9]`, `Out[12]`). The chains of the trefoil of height `1` and degree `0` are the
combinations of the basis vectors of `v₋¹` at the vertices `001`, `010` and `100`. -/
theorem mem_bracketPiece_trefoil (f : EnhancedState trefoil → ℤ) :
    f ∈ bracketPiece ℤ trefoil 1 0 ↔
      ∀ x, f x ≠ 0 → x ∈ [gen (st false false true) [arc1], gen (st false true false) [arc1],
        gen (st true false false) [arc1]] :=
  forall_congr' fun x => imp_congr_right fun _ => enhancedState_trefoil_one_zero x

/-- Non-example. A sum of basis vectors of different degrees is a chain of no bidegree. -/
theorem add_notMem_bracketPiece_kink (i j : ℤ) :
    Pi.single (mk kink (kst false) [] []) (1 : ℤ) +
      Pi.single (mk kink (kst false) [kd 0, kd 2] []) 1 ∉ bracketPiece ℤ kink i j := by
  intro h
  have h1 := h (mk kink (kst false) [] []) (by decide)
  have h2 := h (mk kink (kst false) [kd 0, kd 2] []) (by decide)
  have e1 : (mk kink (kst false) [] []).qDegree = 2 := by decide
  have e2 : (mk kink (kst false) [kd 0, kd 2] []).qDegree = -2 := by decide
  omega

/-- Property. Chains of two different bidegrees meet in zero. -/
theorem bracketPiece_inf_bracketPiece (R : Type) [CommRing R] (D : PD) (i j i' j' : ℤ)
    (h : (i, j) ≠ (i', j')) : bracketPiece R D i j ⊓ bracketPiece R D i' j' = ⊥ := by
  rw [eq_bot_iff]
  rintro f ⟨hf, hf'⟩
  rw [Submodule.mem_bot]
  funext x
  by_contra hx
  obtain ⟨h1, h2⟩ := hf x hx
  obtain ⟨h3, h4⟩ := hf' x hx
  exact h (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))

/-- Property. Every chain is a sum of chains of pure bidegree. -/
theorem iSup_bracketPiece (R : Type) [CommRing R] (D : PD) :
    ⨆ p : ℤ × ℤ, bracketPiece R D p.1 p.2 = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [← Finset.univ_sum_single f]
  refine Submodule.sum_mem _ fun x _ => ?_
  refine Submodule.mem_iSup_of_mem (x.height, x.qDegree) ?_
  intro y hy
  have hyx : y = x := by
    by_contra hne
    exact hy (Pi.single_eq_of_ne hne _)
  rw [hyx]
  exact ⟨rfl, rfl⟩

/-- Property. Over a field the chains of height `i` and degree `j` have as dimension the number
of enhanced states of height `i` and degree `j`. -/
theorem finrank_bracketPiece (F : Type) [Field F] (D : PD) (i j : ℤ) :
    Module.finrank F (bracketPiece F D i j) =
      Nat.card {x : EnhancedState D // x.height = i ∧ x.qDegree = j} :=
  EulerPoincare.finrank_of_mem_iff_supported _ _ fun _ => Iff.rfl

/-- Value (the empty diagram). Over a field the chains of the empty diagram have dimension `1` in
height `0` and degree `0`, and there is no chain in any other bidegree. -/
theorem finrank_bracketPiece_empty (i j : ℤ) :
    Module.finrank ℚ (bracketPiece ℚ Example.empty i j) = if i = 0 ∧ j = 0 then 1 else 0 := by
  have h : ∀ x : EnhancedState Example.empty, x.height = 0 ∧ x.qDegree = 0 := by decide
  rw [finrank_bracketPiece]
  by_cases hij : i = 0 ∧ j = 0
  · rw [if_pos hij, ← card_enhancedState_empty, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun x =>
      ⟨(h x).1.trans hij.1.symm, (h x).2.trans hij.2.symm⟩)
  · rw [if_neg hij]
    have : IsEmpty {x : EnhancedState Example.empty // x.height = i ∧ x.qDegree = j} :=
      ⟨fun x => hij ⟨x.2.1.symm.trans (h x.1).1, x.2.2.symm.trans (h x.1).2⟩⟩
    exact Nat.card_of_isEmpty

/-- Value (diagram (2) of the source). The chain groups of the trefoil have the graded dimensions
`(q + q⁻¹)²`, `3q(q + q⁻¹)`, `3q²(q + q⁻¹)²` and `q³(q + q⁻¹)³`: for instance there are three
chains of height `1` and degree `2`, six of height `2` and degree `2`, and three of height `3`
and degree `4`. -/
theorem finrank_bracketPiece_trefoil :
    Module.finrank ℚ (bracketPiece ℚ trefoil 1 2) = 3 ∧
      Module.finrank ℚ (bracketPiece ℚ trefoil 2 2) = 6 ∧
      Module.finrank ℚ (bracketPiece ℚ trefoil 3 4) = 3 := by
  simp only [finrank_bracketPiece, card_height_qDegree, degrees_trefoil]
  decide

/-- Value. The graded dimension of the chain group of height `i`: the sum over the degrees `j` of
`qʲ` times the dimension of the chains of height `i` and degree `j` is the sum of
`qⁱ (q + q⁻¹)ᵏ` over the states with `i` crossings smoothed by `1`, where `k` is the number of
circles of the state. -/
theorem finsum_finrank_bracketPiece (F : Type) [Field F] (D : PD) (i : ℤ) :
    ∑ᶠ j : ℤ, Module.finrank F (bracketPiece F D i j) •
        (LaurentPolynomial.T j : LaurentPolynomial ℤ) =
      ∑ s ∈ Finset.univ.filter
          (fun s : D.State => ((Finset.univ.filter fun c => s c = true).card : ℤ) = i),
        LaurentPolynomial.T i *
          (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ D.numCircles s := by
  classical
  have h1 : ∀ j : ℤ, Module.finrank F (bracketPiece F D i j) •
      (LaurentPolynomial.T j : LaurentPolynomial ℤ) =
      ∑ x ∈ (Finset.univ.filter fun x : EnhancedState D => x.height = i) with x.qDegree = j,
        LaurentPolynomial.T x.qDegree := by
    intro j
    rw [finrank_bracketPiece, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const,
      Finset.filter_filter]
  simp only [h1]
  rw [finsum_eq_sum_of_support_subset
    (s := (Finset.univ.filter fun x : EnhancedState D => x.height = i).image
      fun x => x.qDegree)]
  · rw [Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem _ hx),
      ← Finset.sum_fiberwise_of_maps_to (g := fun x : EnhancedState D => x.state)
        (t := Finset.univ.filter
          (fun s : D.State => ((Finset.univ.filter fun c => s c = true).card : ℤ) = i))
        (fun x hx => by
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_univ _, hx.2⟩)]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← (Finset.mem_filter.1 hs).2, ← sum_T_qDegree_of_state D s]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    rfl
  · intro j hj
    rw [Function.mem_support] at hj
    obtain ⟨x, hx⟩ := Finset.nonempty_of_sum_ne_zero hj
    rw [Finset.mem_filter] at hx
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx.1, hx.2⟩)

/-- Value (the polynomial under the source's diagram (1)). The alternating sum over the heights
`i` of the graded dimensions of the chain groups of the trefoil, the sum of
`(-1)ⁱ qʲ dim ⟦trefoil⟧ⁱʲ` over all `j`, is `q⁻² + 1 + q² - q⁶`. -/
theorem alternating_sum_finrank_bracketPiece_trefoil :
    ∑ i ∈ Finset.range 4, ∑ᶠ j : ℤ,
      ((-1 : ℤ) ^ i * (Module.finrank ℚ (bracketPiece ℚ trefoil i j) : ℤ)) •
        (LaurentPolynomial.T j : LaurentPolynomial ℤ) =
      LaurentPolynomial.T (-2) + 1 + LaurentPolynomial.T 2 - LaurentPolynomial.T 6 := by
  have hc : ∀ (i : ℕ) (j : ℤ), Module.finrank ℚ (bracketPiece ℚ trefoil i j) =
      Multiset.count ((i : ℤ), j) (Multiset.replicate 1 ((0 : ℤ), (-2 : ℤ)) +
        Multiset.replicate 2 (0, 0) + Multiset.replicate 1 (0, 2) +
        Multiset.replicate 3 (1, 0) + Multiset.replicate 3 (1, 2) +
        Multiset.replicate 3 (2, 0) + Multiset.replicate 6 (2, 2) + Multiset.replicate 3 (2, 4) +
        Multiset.replicate 1 (3, 0) + Multiset.replicate 3 (3, 2) + Multiset.replicate 3 (3, 4) +
        Multiset.replicate 1 (3, 6)) := by
    intro i j
    rw [finrank_bracketPiece, card_height_qDegree, degrees_trefoil]
  have hs : ∀ i : ℕ, (Function.support fun j : ℤ =>
      ((-1 : ℤ) ^ i * (Module.finrank ℚ (bracketPiece ℚ trefoil i j) : ℤ)) •
        (LaurentPolynomial.T j : LaurentPolynomial ℤ)) ⊆ ↑({-2, 0, 2, 4, 6} : Finset ℤ) := by
    intro i j hj
    by_contra hmem
    apply hj
    have h0 : Module.finrank ℚ (bracketPiece ℚ trefoil i j) = 0 := by
      rw [hc]
      refine Multiset.count_eq_zero.2 ?_
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hmem
      simp only [Multiset.mem_add, Multiset.mem_replicate, Prod.mk.injEq]
      tauto
    show _ • _ = 0
    rw [h0]
    simp
  simp only [finsum_eq_sum_of_support_subset _ (hs _)]
  have ht : ∀ i ∈ Finset.range 4, ∀ j ∈ ({-2, 0, 2, 4, 6} : Finset ℤ),
      (Module.finrank ℚ (bracketPiece ℚ trefoil i j) : ℤ) =
        if i = 0 then (if j = -2 ∨ j = 2 then 1 else if j = 0 then 2 else 0)
        else if i = 1 then (if j = 0 ∨ j = 2 then 3 else 0)
        else if i = 2 then (if j = 0 ∨ j = 4 then 3 else if j = 2 then 6 else 0)
        else (if j = 0 ∨ j = 6 then 1 else if j = 2 ∨ j = 4 then 3 else 0) := by
    simp only [hc]
    decide
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [ht i hi j hj]]
  simp [Finset.sum_range_succ]
  ring

/-! ### The structure constants -/

/-- The basis `1`, `x` of Khovanov's algebra over `ℤ`, the dual numbers: `false` is `1` and `true`
is `ε`. -/
def basisElt (b : Bool) : ℤ[ε] := if b then ε else 1

/-- Link. `mulCoeff` holds the structure constants of the product of the dual numbers in the basis
`1`, `ε`; this is Bar-Natan's map `m` of (4), with `v₊ = 1` and `v₋ = ε`. -/
theorem mulCoeff_eq (a b : Bool) :
    basisElt a * basisElt b = ∑ c, mulCoeff a b c • basisElt c := by
  cases a <;> cases b <;> simp [basisElt, mulCoeff]

/-- Link. `comulCoeff` holds the structure constants of the comultiplication `KhovanovB.comul` in
the basis `1`, `ε`; this is Bar-Natan's map `Δ` of (5). -/
theorem comulCoeff_eq (a : Bool) :
    comul ℤ (basisElt a) = ∑ b, ∑ c, comulCoeff a b c • (basisElt b ⊗ₜ[ℤ] basisElt c) := by
  cases a <;> simp [basisElt, comulCoeff, comul_one, comul_eps, add_comm]

/-- Value. The tables of `m` and `Δ`: `m` sends `1 ⊗ 1` to `1`, `1 ⊗ x` and `x ⊗ 1` to `x`, and
`x ⊗ x` to `0`; `Δ` sends `1` to `1 ⊗ x + x ⊗ 1` and `x` to `x ⊗ x`. -/
theorem mulCoeff_comulCoeff_values :
    (∀ a b c, mulCoeff a b c = if c = (a || b) ∧ (a && b) = false then 1 else 0) ∧
      (∀ a b c, comulCoeff a b c = if (b || c) = true ∧ (b && c) = a then 1 else 0) := by
  decide

/-- Property. `m` is commutative, `Δ` is cocommutative, and both lower the number of labels `1`
minus the number of labels `x` by one, so that the maps of the edges preserve the degree. -/
theorem mulCoeff_comulCoeff_comm :
    (∀ a b c, mulCoeff a b c = mulCoeff b a c) ∧ (∀ a b c, comulCoeff a b c = comulCoeff a c b) ∧
      (∀ a b c, mulCoeff a b c ≠ 0 → c = (a || b)) ∧
      (∀ a b c, comulCoeff a b c ≠ 0 → a = (b && c)) := by
  decide

/-- Property (Remark 3.4 of the source). The structure constants are those of a commutative
Frobenius algebra with the unit `1` and the counit `ε(1) = 0`, `ε(x) = 1`: `1` is a unit for `m`,
`m` is associative, `Δ` is coassociative, `ε` is a counit for `Δ`, and
`Δ ∘ m = (m ⊗ id) ∘ (id ⊗ Δ)`. -/
theorem mulCoeff_comulCoeff_frobenius :
    (∀ a c, mulCoeff false a c = if a = c then 1 else 0) ∧
      (∀ a b c d, ∑ e, mulCoeff a b e * mulCoeff e c d = ∑ e, mulCoeff b c e * mulCoeff a e d) ∧
      (∀ a b c d,
        ∑ e, comulCoeff a e d * comulCoeff e b c = ∑ e, comulCoeff a b e * comulCoeff e c d) ∧
      (∀ a c, ∑ b, (if b then 1 else 0) * comulCoeff a b c = if a = c then 1 else 0) ∧
      ∀ a b c d,
        ∑ e, mulCoeff a b e * comulCoeff e c d = ∑ e, comulCoeff b e d * mulCoeff a e c := by
  decide

/-- The degree of a label: the degree of the round circle that carries the label. -/
def labelDegree (a : Bool) : ℤ := (mk unknot (st0 1) [] (if a then [loop] else [])).qDegree

/-- Property (the source, after (5): the requirements on `m` and `Δ`). The label `1` has degree
`1` and the label `x` has degree `-1`.  The maps `m` and `Δ` are of degree `-1`: every nonzero
structure constant of `m` has `deg c = deg a + deg b - 1`, and every nonzero structure constant
of `Δ` has `deg b + deg c = deg a - 1`.  And `m` is commutative and `Δ` is cocommutative. -/
theorem mulCoeff_comulCoeff_degree_comm :
    labelDegree false = 1 ∧ labelDegree true = -1 ∧
      (∀ a b c, mulCoeff a b c ≠ 0 → labelDegree c = labelDegree a + labelDegree b - 1) ∧
      (∀ a b c, comulCoeff a b c ≠ 0 → labelDegree b + labelDegree c = labelDegree a - 1) ∧
      (∀ a b c, mulCoeff a b c = mulCoeff b a c) ∧
      ∀ a b c, comulCoeff a b c = comulCoeff a c b := by
  decide

/-- Property (the source, after (5): these requirements force the values of `m` and `Δ` up to
scalars). Let `m'` be the structure constants of a commutative product of degree `-1` and `Δ'`
those of a cocommutative coproduct of degree `-1`, in the basis `1`, `x`.  Then `m'` is `m` with
the value at `1 ⊗ 1` multiplied by one scalar and the values at `1 ⊗ x` and `x ⊗ 1` by another,
and `Δ'` is `Δ` with the value at `1` multiplied by one scalar and the value at `x` by another. -/
theorem mulCoeff_comulCoeff_forced (m' Δ' : Bool → Bool → Bool → ℤ)
    (hm : ∀ a b c, m' a b c ≠ 0 → labelDegree c = labelDegree a + labelDegree b - 1)
    (hmc : ∀ a b c, m' a b c = m' b a c)
    (hΔ : ∀ a b c, Δ' a b c ≠ 0 → labelDegree b + labelDegree c = labelDegree a - 1)
    (hΔc : ∀ a b c, Δ' a b c = Δ' a c b) :
    (∀ a b c, m' a b c =
        (if a || b then m' false true true else m' false false false) * mulCoeff a b c) ∧
      ∀ a b c, Δ' a b c =
        (if a then Δ' true true true else Δ' false false true) * comulCoeff a b c := by
  have z : ∀ {v : ℤ} {p : Prop}, (v ≠ 0 → p) → ¬ p → v = 0 :=
    fun h hp => by_contra fun hv => hp (h hv)
  refine ⟨fun a b c => ?_, fun a b c => ?_⟩
  · cases a <;> cases b <;> cases c <;> simp [mulCoeff] <;>
      first
        | exact z (hm _ _ _) (by decide)
        | exact hmc _ _ _
  · cases a <;> cases b <;> cases c <;> simp [comulCoeff] <;>
      first
        | exact z (hΔ _ _ _) (by decide)
        | exact hΔc _ _ _

/-! ### The coefficients on diagrams with one crossing -/

/-- Link. `differentialCoeff D x y` is the entry at `y`, `x` of the matrix `incidence D`, which
acts on rows: the first argument of `differentialCoeff` is the enhanced state that occurs, the
second the one whose differential is taken. -/
theorem differentialCoeff_eq_incidence (D : PD) (x y : EnhancedState D) :
    differentialCoeff D x y = incidence D y x :=
  rfl

/-- Value. On the diagram `kink` the edge of the cube merges the circle through the dart `0`
with the circle through the dart `2`, and the differential is `m`: `1 ⊗ 1 ↦ 1`, so that `1` over
the 1-smoothing occurs in the differential of `1 ⊗ 1` with the coefficient `1`. -/
theorem differentialCoeff_kink_one_one :
    differentialCoeff kink (mk kink (kst true) [] []) (mk kink (kst false) [] []) = 1 := by
  decide

/-- Value. `x ⊗ 1 ↦ x` and `1 ⊗ x ↦ x` on the diagram `kink`. -/
theorem differentialCoeff_kink_x_one :
    differentialCoeff kink (mk kink (kst true) [kd 0] []) (mk kink (kst false) [kd 0] []) = 1 ∧
      differentialCoeff kink (mk kink (kst true) [kd 0] [])
        (mk kink (kst false) [kd 2] []) = 1 := by
  decide

/-- Value. `x ⊗ x ↦ 0` on the diagram `kink`: neither `x` nor `1` occurs in the differential of
`x ⊗ x`. -/
theorem differentialCoeff_kink_x_x :
    differentialCoeff kink (mk kink (kst true) [kd 0] [])
        (mk kink (kst false) [kd 0, kd 2] []) = 0 ∧
      differentialCoeff kink (mk kink (kst true) [] [])
        (mk kink (kst false) [kd 0, kd 2] []) = 0 := by
  decide

/-- Value. The other coefficients of `m` vanish: `1 ⊗ 1` has no component on `x`, and `x ⊗ 1`
none on `1`. -/
theorem differentialCoeff_kink_zero :
    differentialCoeff kink (mk kink (kst true) [kd 0] []) (mk kink (kst false) [] []) = 0 ∧
      differentialCoeff kink (mk kink (kst true) [] []) (mk kink (kst false) [kd 0] []) = 0 := by
  decide

/-- Non-example. No coefficient runs against the direction of the edge: `1 ⊗ 1` over the
0-smoothing does not occur in the differential of `1` over the 1-smoothing; and no enhanced state
occurs in its own differential. -/
theorem differentialCoeff_kink_backwards :
    differentialCoeff kink (mk kink (kst false) [] []) (mk kink (kst true) [] []) = 0 ∧
      differentialCoeff kink (mk kink (kst false) [] []) (mk kink (kst false) [] []) = 0 ∧
      differentialCoeff kink (mk kink (kst true) [] []) (mk kink (kst true) [] []) = 0 := by
  decide

/-- Example (the source's marked smoothings of the diagram with one crossing). Over the
0-smoothing of `kink` take the circle through the dart `2` as the special circle. The enhanced
states in which the special circle is marked `1 = v₊` are `1 ⊗ 1` and `x ⊗ 1`, and each of the
two enhanced states over the 1-smoothing occurs in the differential of exactly one of them:
`v₊` is a unit for `m`. -/
theorem enhancedState_kink_special_circle :
    (∀ x : EnhancedState kink,
      x.state = kst false ∧ x.label (kink.dartCircle x.state (kd 2)) = false ↔
        x ∈ [mk kink (kst false) [] [], mk kink (kst false) [kd 0] []]) ∧
      ∀ y : EnhancedState kink, y.state = kst true →
        (Finset.univ.filter fun x : EnhancedState kink =>
          x.label (kink.dartCircle x.state (kd 2)) = false ∧
            differentialCoeff kink y x ≠ 0).card = 1 := by
  decide

/-- Value. On the diagram `kinkNeg` the edge of the cube splits the circle into the circle
through the dart `0` and the circle through the dart `2`, and the differential is `Δ`:
`1 ↦ 1 ⊗ x + x ⊗ 1`, with no component on `1 ⊗ 1` or `x ⊗ x`. -/
theorem differentialCoeff_kinkNeg_one :
    differentialCoeff kinkNeg (mk kinkNeg (nst true) [nd 2] [])
        (mk kinkNeg (nst false) [] []) = 1 ∧
      differentialCoeff kinkNeg (mk kinkNeg (nst true) [nd 0] [])
        (mk kinkNeg (nst false) [] []) = 1 ∧
      differentialCoeff kinkNeg (mk kinkNeg (nst true) [] []) (mk kinkNeg (nst false) [] []) = 0 ∧
      differentialCoeff kinkNeg (mk kinkNeg (nst true) [nd 0, nd 2] [])
        (mk kinkNeg (nst false) [] []) = 0 := by
  decide

/-- Value. `x ↦ x ⊗ x` on the diagram `kinkNeg`, with no other component. -/
theorem differentialCoeff_kinkNeg_x :
    differentialCoeff kinkNeg (mk kinkNeg (nst true) [nd 0, nd 2] [])
        (mk kinkNeg (nst false) [nd 0] []) = 1 ∧
      differentialCoeff kinkNeg (mk kinkNeg (nst true) [nd 0] [])
        (mk kinkNeg (nst false) [nd 0] []) = 0 ∧
      differentialCoeff kinkNeg (mk kinkNeg (nst true) [nd 2] [])
        (mk kinkNeg (nst false) [nd 0] []) = 0 ∧
      differentialCoeff kinkNeg (mk kinkNeg (nst true) [] [])
        (mk kinkNeg (nst false) [nd 0] []) = 0 := by
  decide

/-- Value. The coefficients do not depend on the dart from which the darts of a crossing are
numbered: on the diagram `kinkTurned`, in which the dart `0` lies on the overcrossing strand, the
edge merges the circles through the darts `0` and `2` by `m` again. -/
theorem differentialCoeff_kinkTurned :
    differentialCoeff kinkTurned (mk kinkTurned (tst true) [] [])
        (mk kinkTurned (tst false) [] []) = 1 ∧
      differentialCoeff kinkTurned (mk kinkTurned (tst true) [td 0] [])
        (mk kinkTurned (tst false) [td 0] []) = 1 ∧
      differentialCoeff kinkTurned (mk kinkTurned (tst true) [td 0] [])
        (mk kinkTurned (tst false) [td 2] []) = 1 ∧
      differentialCoeff kinkTurned (mk kinkTurned (tst true) [td 0] [])
        (mk kinkTurned (tst false) [td 0, td 2] []) = 0 := by
  decide

/-- Value. A circle that does not pass through the crossing keeps its label: on the diagram
`kinkLoop` the coefficient of `1 ⊗ 1 ↦ 1` is `1` when the free loop is labelled `x` on both sides
or `1` on both sides, and `0` when its label changes. -/
theorem differentialCoeff_kinkLoop :
    differentialCoeff kinkLoop (mk kinkLoop (lst true) [] [lloop])
        (mk kinkLoop (lst false) [] [lloop]) = 1 ∧
      differentialCoeff kinkLoop (mk kinkLoop (lst true) [] [])
        (mk kinkLoop (lst false) [] []) = 1 ∧
      differentialCoeff kinkLoop (mk kinkLoop (lst true) [] [])
        (mk kinkLoop (lst false) [] [lloop]) = 0 ∧
      differentialCoeff kinkLoop (mk kinkLoop (lst true) [] [lloop])
        (mk kinkLoop (lst false) [] []) = 0 := by
  decide

/-- Property. For a planar diagram every edge of the cube merges two circles or splits one, so
that the zero map of the remaining case is never used: at a state with the `0`-smoothing at `c`,
the darts `(c, 0)` and `(c, 2)` lie on two circles before the smoothing at `c` is changed and on
one circle after, or on one circle before and on two after. -/
theorem merge_or_split_of_isPlanar (D : PD) (h : D.IsPlanar) (s : D.State) (c : D.Crossing)
    (hs : s c = false) :
    (D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2) ∧
        D.dartCircle (Function.update s c true) (c, 0) =
          D.dartCircle (Function.update s c true) (c, 2)) ∨
      (D.dartCircle s (c, 0) = D.dartCircle s (c, 2) ∧
        D.dartCircle (Function.update s c true) (c, 0) ≠
          D.dartCircle (Function.update s c true) (c, 2)) := by
  have key := h.circleRel_merge_or_split s c hs
  simp only [← PD.dartCircle_eq_iff] at key
  rcases key with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

/-- Property. Every diagram is planar (`Diagram.PD.isPlanar`), so every edge of the cube of a
diagram merges two circles or splits one, and the zero of the remaining case is never used. -/
theorem merge_or_split_diagram (D : PD) (s : D.State) (c : D.Crossing) (hs : s c = false) :
    (D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2) ∧
        D.dartCircle (Function.update s c true) (c, 0) =
          D.dartCircle (Function.update s c true) (c, 2)) ∨
      (D.dartCircle s (c, 0) = D.dartCircle s (c, 2) ∧
        D.dartCircle (Function.update s c true) (c, 0) ≠
          D.dartCircle (Function.update s c true) (c, 2)) :=
  merge_or_split_of_isPlanar D D.isPlanar s c hs

/-- Property. No edge of the cube of a diagram carries the zero map of the remaining case: at
every state `s` with the 0-smoothing at the crossing `c`, some enhanced state over the state with
the 1-smoothing at `c` occurs in the differential of an enhanced state over `s`, and its
coefficient is the sign of the edge (all circles labelled `1` if the edge merges two circles, all
labelled `x` if it splits one). -/
theorem exists_differentialCoeff_eq_neg_one_pow (D : PD) (s : D.State) (c : D.Crossing)
    (hs : s c = false) :
    ∃ x y : EnhancedState D, x.state = s ∧ y.state = Function.update s c true ∧
      differentialCoeff D y x = (-1) ^ (Finset.univ.filter fun k => k < c ∧ s k = true).card := by
  have key : ∀ (l : D.Circle s → Bool) (l' : D.Circle (Function.update s c true) → Bool),
      differentialCoeff D ⟨Function.update s c true, l'⟩ ⟨s, l⟩ =
        edgeSign s c *
          edgeIncidence mulCoeff comulCoeff D c ⟨s, l⟩ ⟨Function.update s c true, l'⟩ := by
    intro l l'
    show cubeIncidence mulCoeff comulCoeff D _ _ = _
    unfold cubeIncidence
    refine Finset.sum_eq_single c (fun c' _ hc' => ?_) (fun h => absurd (Finset.mem_univ c) h)
    have hne : ¬ (Function.update s c true = Function.update s c' true) := by
      intro h
      have h1 := congrFun h c
      rw [Function.update_self, Function.update_of_ne (Ne.symm hc'), hs] at h1
      exact absurd h1 (by decide)
    unfold edgeIncidence
    rw [if_neg (fun h => hne h.2.1), mul_zero]
  rcases merge_or_split_diagram D s c hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨⟨s, fun _ => false⟩, ⟨Function.update s c true, fun _ => false⟩, rfl, rfl, ?_⟩
    rw [key]
    unfold edgeIncidence
    rw [if_pos ⟨hs, rfl, fun _ _ _ => rfl, fun _ => rfl⟩, if_pos ⟨h1, h2⟩]
    show edgeSign s c * mulCoeff false false false = _
    rw [show mulCoeff false false false = 1 from by decide, mul_one]
    rfl
  · refine ⟨⟨s, fun _ => true⟩, ⟨Function.update s c true, fun _ => true⟩, rfl, rfl, ?_⟩
    rw [key]
    unfold edgeIncidence
    rw [if_pos ⟨hs, rfl, fun _ _ _ => rfl, fun _ => rfl⟩, if_neg (fun hh => hh.1 h1),
      if_pos ⟨h1, h2⟩]
    show edgeSign s c * comulCoeff true true true = _
    rw [show comulCoeff true true true = 1 from by decide, mul_one]
    rfl

/-! ### The signs of the edges -/

/-- Value. The signs of the twelve edges of the cube of a diagram with three crossings: the sign
is `-1` exactly on the edges `1⋆0`, `10⋆`, `01⋆` and `1⋆1`, the edges that Bar-Natan marks with
little circles in his diagram (3). -/
theorem edgeSign_trefoil :
    edgeSign (st false false false) (0 : Fin 3) = 1 ∧
      edgeSign (st false false false) (1 : Fin 3) = 1 ∧
      edgeSign (st false false false) (2 : Fin 3) = 1 ∧
      edgeSign (st true false false) (1 : Fin 3) = -1 ∧
      edgeSign (st true false false) (2 : Fin 3) = -1 ∧
      edgeSign (st false true false) (0 : Fin 3) = 1 ∧
      edgeSign (st false true false) (2 : Fin 3) = -1 ∧
      edgeSign (st false false true) (0 : Fin 3) = 1 ∧
      edgeSign (st false false true) (1 : Fin 3) = 1 ∧
      edgeSign (st true true false) (2 : Fin 3) = 1 ∧
      edgeSign (st true false true) (1 : Fin 3) = -1 ∧
      edgeSign (st false true true) (0 : Fin 3) = 1 := by
  decide

/-- Value. The signs of the four edges of the cube of a diagram with two crossings: only the edge
`1⋆` has the sign `-1`. -/
theorem edgeSign_hopf :
    edgeSign (hst false false) (0 : Fin 2) = 1 ∧ edgeSign (hst false false) (1 : Fin 2) = 1 ∧
      edgeSign (hst true false) (1 : Fin 2) = -1 ∧ edgeSign (hst false true) (0 : Fin 2) = 1 := by
  decide

/-- Property. Around every square face of the cube of a diagram with two or three crossings the
number of edges with the sign `-1` is odd: the product of the four signs is `-1`. -/
theorem edgeSign_square :
    (∀ (s : hopf.State) (c c' : hopf.Crossing), c ≠ c' → s c = false → s c' = false →
        edgeSign s c * edgeSign (Function.update s c true) c' =
          -(edgeSign s c' * edgeSign (Function.update s c' true) c)) ∧
      ∀ (s : trefoil.State) (c c' : trefoil.Crossing), c ≠ c' → s c = false → s c' = false →
        edgeSign s c * edgeSign (Function.update s c true) c' =
          -(edgeSign s c' * edgeSign (Function.update s c' true) c) := by
  decide

/-! ### Bar-Natan's trefoil: the maps of the edges and the differential -/

/-- The image of the basis vector `x` under the map of the edge of the cube that changes the
crossing `c`, taken without its sign, is the combination `∑ a • y` over the pairs `(y, a)` of the
list `l`. -/
def IsEdgeImage (D : PD) (c : D.Crossing) (x : EnhancedState D)
    (l : List (EnhancedState D × ℤ)) : Prop :=
  ∀ y, edgeIncidence mulCoeff comulCoeff D c x y = ((l.filter fun p => p.1 = y).map Prod.snd).sum

/-- The differential of the basis vector `x` is the combination `∑ a • y` over the pairs `(y, a)`
of the list `l`: the column of `x` in the matrix has the entry `a` at `y`, and zeros elsewhere. -/
def IsBoundary (D : PD) (x : EnhancedState D) (l : List (EnhancedState D × ℤ)) : Prop :=
  ∀ y, differentialCoeff D y x = ((l.filter fun p => p.1 = y).map Prod.snd).sum

/-- The matrix of the differential of `D` squares to zero. -/
def SquareZero (D : PD) : Prop :=
  ∀ x z, ∑ y, differentialCoeff D x y * differentialCoeff D y z = 0

/-- The matrix of the differential of `D` raises the height by one and preserves the degree. -/
def PreservesDegree (D : PD) : Prop :=
  ∀ x y, differentialCoeff D x y ≠ 0 → x.height = y.height + 1 ∧ x.qDegree = y.qDegree

/-- Value (`Out[6]`). The edge `00⋆` of the cube of the trefoil merges the circles `1` and `2`;
its map is `m₁₂`: `v₊¹v₊² ↦ v₊¹`, `v₋²v₊¹ ↦ v₋¹`, `v₋¹v₊² ↦ v₋¹` and `v₋¹v₋² ↦ 0`. -/
theorem edge_trefoil_00x :
    IsEdgeImage trefoil (2 : Fin 3) (gen (st false false false) [])
        [(gen (st false false true) [], 1)] ∧
      IsEdgeImage trefoil (2 : Fin 3) (gen (st false false false) [arc2])
        [(gen (st false false true) [arc1], 1)] ∧
      IsEdgeImage trefoil (2 : Fin 3) (gen (st false false false) [arc1])
        [(gen (st false false true) [arc1], 1)] ∧
      IsEdgeImage trefoil (2 : Fin 3) (gen (st false false false) [arc1, arc2]) [] := by
  unfold IsEdgeImage
  decide +kernel

/-- Value (`Out[7]`). The edge `0⋆1` splits the circle `1` into the circles `1` and `3`; its map
is `Δ₁₃`: `v₊¹ ↦ v₋³v₊¹ + v₋¹v₊³` and `v₋¹ ↦ v₋¹v₋³`. -/
theorem edge_trefoil_0x1 :
    IsEdgeImage trefoil (1 : Fin 3) (gen (st false false true) [])
        [(gen (st false true true) [arc3], 1), (gen (st false true true) [arc1], 1)] ∧
      IsEdgeImage trefoil (1 : Fin 3) (gen (st false false true) [arc1])
        [(gen (st false true true) [arc1, arc3], 1)] := by
  unfold IsEdgeImage
  decide +kernel

/-- Value (`Out[8]`). The edge `1⋆1` splits the circle `2` into the circles `2` and `3`; its map
sends `v₋¹v₋² ↦ v₋¹v₋²v₋³`, `v₋²v₊¹ ↦ v₋²v₋³v₊¹`, `v₋¹v₊² ↦ v₋¹(v₋³v₊² + v₋²v₊³)` and
`v₊¹v₊² ↦ v₊¹(v₋³v₊² + v₋²v₊³)`. -/
theorem edge_trefoil_1x1 :
    IsEdgeImage trefoil (1 : Fin 3) (gen (st true false true) [arc1, arc2])
        [(gen (st true true true) [arc1, arc2, arc3], 1)] ∧
      IsEdgeImage trefoil (1 : Fin 3) (gen (st true false true) [arc2])
        [(gen (st true true true) [arc2, arc3], 1)] ∧
      IsEdgeImage trefoil (1 : Fin 3) (gen (st true false true) [arc1])
        [(gen (st true true true) [arc1, arc3], 1), (gen (st true true true) [arc1, arc2], 1)] ∧
      IsEdgeImage trefoil (1 : Fin 3) (gen (st true false true) [])
        [(gen (st true true true) [arc3], 1), (gen (st true true true) [arc2], 1)] := by
  unfold IsEdgeImage
  decide +kernel

/-- Value. The differential on the diagram `kink`: `1 ⊗ 1 ↦ 1`, `x ⊗ 1 ↦ x`, `1 ⊗ x ↦ x` and
`x ⊗ x ↦ 0`, with no other component. -/
theorem boundary_kink :
    IsBoundary kink (mk kink (kst false) [] []) [(mk kink (kst true) [] [], 1)] ∧
      IsBoundary kink (mk kink (kst false) [kd 0] []) [(mk kink (kst true) [kd 0] [], 1)] ∧
      IsBoundary kink (mk kink (kst false) [kd 2] []) [(mk kink (kst true) [kd 0] [], 1)] ∧
      IsBoundary kink (mk kink (kst false) [kd 0, kd 2] []) [] := by
  unfold IsBoundary
  decide +kernel

/-- Value. The differential on the diagram `kinkNeg`: `1 ↦ 1 ⊗ x + x ⊗ 1` and `x ↦ x ⊗ x`, with
no other component. -/
theorem boundary_kinkNeg :
    IsBoundary kinkNeg (mk kinkNeg (nst false) [] [])
        [(mk kinkNeg (nst true) [nd 2] [], 1), (mk kinkNeg (nst true) [nd 0] [], 1)] ∧
      IsBoundary kinkNeg (mk kinkNeg (nst false) [nd 0] [])
        [(mk kinkNeg (nst true) [nd 0, nd 2] [], 1)] := by
  unfold IsBoundary
  decide +kernel

/-- Value (`Out[10]`). The differentials of the three chains of height `1` and degree `0`:
`d (v₋¹ at 001) = v₋¹v₋² at 101 + v₋¹v₋³ at 011`,
`d (v₋¹ at 010) = v₋¹v₋² at 110 - v₋¹v₋³ at 011` and
`d (v₋¹ at 100) = -v₋¹v₋² at 101 - v₋¹v₋² at 110`. -/
theorem boundary_trefoil :
    IsBoundary trefoil (gen (st false false true) [arc1])
        [(gen (st true false true) [arc1, arc2], 1),
          (gen (st false true true) [arc1, arc3], 1)] ∧
      IsBoundary trefoil (gen (st false true false) [arc1])
        [(gen (st true true false) [arc1, arc2], 1),
          (gen (st false true true) [arc1, arc3], -1)] ∧
      IsBoundary trefoil (gen (st true false false) [arc1])
        [(gen (st true false true) [arc1, arc2], -1),
          (gen (st true true false) [arc1, arc2], -1)] := by
  unfold IsBoundary
  decide +kernel

/-- Value. The differential of `v₊¹v₊²` at the vertex `000` of the trefoil is the sum of its
images under `m₁₂` at the three vertices of height `1`, all with the sign `+`. -/
theorem boundary_trefoil_000 :
    IsBoundary trefoil (gen (st false false false) [])
      [(gen (st true false false) [], 1), (gen (st false true false) [], 1),
        (gen (st false false true) [], 1)] := by
  unfold IsBoundary
  decide +kernel

/-- Value (`Out[11]`). The differentials of the three enhanced states of height `2` that occur
in the boundaries of `Out[10]` are `-w`, `w` and `w`, for the same `w = v₋¹v₋²v₋³` at the vertex
`111`; hence the differentials of the three boundaries vanish. -/
theorem boundary_boundary_trefoil :
    IsBoundary trefoil (gen (st true false true) [arc1, arc2])
        [(gen (st true true true) [arc1, arc2, arc3], -1)] ∧
      IsBoundary trefoil (gen (st false true true) [arc1, arc3])
        [(gen (st true true true) [arc1, arc2, arc3], 1)] ∧
      IsBoundary trefoil (gen (st true true false) [arc1, arc2])
        [(gen (st true true true) [arc1, arc2, arc3], 1)] := by
  unfold IsBoundary
  decide +kernel

/-- Value. The differential on the Hopf link diagram: the two circles of the vertex `00` merge
along both edges, with the sign `+`; the circle of the vertex `10` splits along the edge `1⋆`,
with the sign `-`, and the circle of the vertex `01` splits along the edge `⋆1`, with the sign
`+`. -/
theorem boundary_hopf :
    IsBoundary hopf (mk hopf (hst false false) [] [])
        [(mk hopf (hst true false) [] [], 1), (mk hopf (hst false true) [] [], 1)] ∧
      IsBoundary hopf (mk hopf (hst true false) [] [])
        [(mk hopf (hst true true) [hd 1 0] [], -1), (mk hopf (hst true true) [hd 1 2] [], -1)] ∧
      IsBoundary hopf (mk hopf (hst false true) [] [])
        [(mk hopf (hst true true) [hd 0 0] [], 1), (mk hopf (hst true true) [hd 0 2] [], 1)] := by
  unfold IsBoundary
  decide +kernel

/-- Property (Claim 3.6: the cube is commutative when all maps are taken with no signs). For a
planar diagram the maps of the edges at two different crossings commute: the two ways around a
square face of the cube have the same matrix. -/
theorem edgeIncidence_comm_of_isPlanar (D : PD) (h : D.IsPlanar) (c c' : D.Crossing)
    (hne : c ≠ c') (x z : EnhancedState D) :
    ∑ y, edgeIncidence mulCoeff comulCoeff D c x y * edgeIncidence mulCoeff comulCoeff D c' y z =
      ∑ y, edgeIncidence mulCoeff comulCoeff D c' x y *
        edgeIncidence mulCoeff comulCoeff D c y z :=
  sum_edgeIncidence_mul_comm h hne x z

/-- Property (Claim 3.6). Every diagram is planar, so the maps of the edges of a diagram at two
different crossings commute. -/
theorem edgeIncidence_comm_diagram (D : PD) (c c' : D.Crossing) (hne : c ≠ c')
    (x z : EnhancedState D) :
    ∑ y, edgeIncidence mulCoeff comulCoeff D c x y * edgeIncidence mulCoeff comulCoeff D c' y z =
      ∑ y, edgeIncidence mulCoeff comulCoeff D c' x y *
        edgeIncidence mulCoeff comulCoeff D c y z :=
  BasicSanity.edgeIncidence_comm_of_isPlanar D D.isPlanar c c' hne x z

/-- Property (Claim 3.6). For a planar diagram the matrix squares to zero. -/
theorem squareZero_of_isPlanar (D : PD) (h : D.IsPlanar) : SquareZero D :=
  fun x z => (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans
    (KhovanovB.incidence_comp_self h z x)

/-- Property. For a planar diagram the matrix raises the height by one and preserves the
degree. -/
theorem preservesDegree_of_isPlanar (D : PD) (h : D.IsPlanar) : PreservesDegree D :=
  fun _ _ hxy => KhovanovB.incidence_ne_zero h hxy

/-- Property (Claim 3.6). Every diagram is planar, so the matrix of a diagram squares to zero. -/
theorem squareZero_diagram (D : PD) : SquareZero D :=
  squareZero_of_isPlanar D D.isPlanar

/-- Property. The matrix of a diagram raises the height by one and preserves the degree. -/
theorem preservesDegree_diagram (D : PD) : PreservesDegree D :=
  preservesDegree_of_isPlanar D D.isPlanar

/-! ### Paths of two entries -/

/-- Value (the ladybug configuration of Lipshitz and Sarkar). The state `00` of two overlapping
circles is one circle, and so is the state `11`.  From the first labelled `1` to the second
labelled `x` the matrix has four paths of two nonzero entries: the circle is split at either
crossing into `1 ⊗ x` or `x ⊗ 1`, and merged back at the other. -/
theorem card_between_overlap :
    (Finset.univ.filter fun y : EnhancedState overlap =>
        differentialCoeff overlap y (mk overlap (ost false false) [] []) ≠ 0 ∧
          differentialCoeff overlap (mk overlap (ost true true) [((0 : Fin 2), (0 : ZMod 4))] [])
            y ≠ 0).card = 4 := by
  decide +kernel

/-- Property, on two diagrams. Between two enhanced states of the Hopf link diagram there are no
or two enhanced states joined to both by nonzero entries of the matrix, and between two enhanced
states of two overlapping circles there are none, two or four: an even number, as the matrix
squares to zero. -/
theorem card_between_hopf_overlap :
    (∀ x z : EnhancedState hopf,
        (Finset.univ.filter fun y =>
            differentialCoeff hopf x y ≠ 0 ∧ differentialCoeff hopf y z ≠ 0).card ∈
          ({0, 2} : Finset ℕ)) ∧
      ∀ x z : EnhancedState overlap,
        (Finset.univ.filter fun y =>
            differentialCoeff overlap x y ≠ 0 ∧ differentialCoeff overlap y z ≠ 0).card ∈
          ({0, 2, 4} : Finset ℕ) := by
  decide +kernel

/-! ### The differential as a linear map -/

/-- Link. The linear map `differential R D` on the chains has the matrix `differentialCoeff D`:
the coefficient of the basis vector of `y` in the image of the basis vector of `x` is
`differentialCoeff D y x`, over every commutative ring. -/
theorem differentialCoeff_eq_differential_single (R : Type) [CommRing R] (D : PD)
    (x y : EnhancedState D) :
    (differentialCoeff D y x : R) = differential R D (Pi.single x 1) y := by
  rw [differential_apply, Finset.sum_eq_single x]
  · rw [Pi.single_eq_same, one_mul]
    rfl
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

end BasicSanity

end KhovanovB
