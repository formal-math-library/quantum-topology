/-
Connected pieces and strands of a combinatorial link diagram.
-/
import Canon.Diagram.Basic
import Canon.Lemmas.Diagram.Checkerboard
import Mathlib.Logic.Relation
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Connected pieces and strands of a combinatorial link diagram

Further lemmas on the counts that `Canon.Diagram.Basic` attaches to a diagram code
`D : Diagram.PD`, on top of `Canon.Lemmas.Diagram.Checkerboard`, where the ball of radius
`D.numCrossings` about a crossing is shown to be its class under the relation of being joined by
a chain of arcs.

* Bounds on `D.numPieces`: it is at most `D.numCrossings`, it vanishes exactly when there is no
  crossing, and it is `1` exactly when there is a crossing and any two crossings are joined by a
  chain of arcs.
* The permutation `D.oppPerm * D.edgePerm` follows the strands.  The number of its cycles is even,
  and a diagram with exactly two such cycles (a single strand, run in both directions) has
  exactly one connected piece.
* `Diagram.PD.numComponents_eq_one_iff`: the diagrams with one link component.
-/

namespace Diagram

/-- The number of cycles of a permutation, as the cardinality of the quotient of the underlying
type by the relation of lying on the same cycle. -/
theorem numCycles_eq_card_quotient {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    numCycles σ = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  unfold numCycles
  exact Fintype.card_eq_nat_card

namespace PD

variable (D : PD)

/-- Two crossings have the same ball of radius `D.numCrossings` exactly when they are joined by a
chain of arcs. -/
theorem ball_eq_ball_iff (c c' : D.Crossing) :
    D.ball c D.numCrossings = D.ball c' D.numCrossings ↔ Relation.ReflTransGen D.Adj c c' := by
  constructor
  · intro h
    rw [← D.mem_ball_iff, h]
    exact D.self_mem_ball c' _
  · intro h
    ext x
    rw [D.mem_ball_iff, D.mem_ball_iff]
    exact ⟨fun hx => (D.reflTransGen_adj_symm h).trans hx, fun hx => h.trans hx⟩

/-- There are at most as many connected pieces as crossings. -/
theorem numPieces_le : D.numPieces ≤ D.numCrossings := by
  unfold numPieces
  simpa using Finset.card_image_le (s := (Finset.univ : Finset D.Crossing))
    (f := fun c => D.ball c D.numCrossings)

/-- A diagram has no connected piece with crossings exactly when it has no crossing. -/
theorem numPieces_eq_zero_iff : D.numPieces = 0 ↔ D.numCrossings = 0 := by
  unfold numPieces
  rw [Finset.card_eq_zero, Finset.image_eq_empty, Finset.univ_eq_empty_iff]
  constructor
  · intro h
    by_contra hne
    exact h.false (⟨0, Nat.pos_of_ne_zero hne⟩ : Fin D.numCrossings)
  · intro h
    exact ⟨fun c => absurd c.isLt (by omega)⟩

/-- A diagram with a crossing has at least one connected piece. -/
theorem numPieces_pos_iff : 0 < D.numPieces ↔ 0 < D.numCrossings := by
  rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, Ne, Ne, D.numPieces_eq_zero_iff]

/-- A diagram has exactly one connected piece with crossings when it has a crossing and any two
crossings are joined by a chain of arcs. -/
theorem numPieces_eq_one_of_reachable (h0 : 0 < D.numCrossings)
    (h : ∀ c c' : D.Crossing, Relation.ReflTransGen D.Adj c c') : D.numPieces = 1 := by
  unfold numPieces
  rw [Finset.card_eq_one]
  refine ⟨D.ball ⟨0, h0⟩ D.numCrossings, ?_⟩
  ext s
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact (D.ball_eq_ball_iff _ _).mpr (h _ _)
  · intro hs
    exact ⟨⟨0, h0⟩, hs.symm⟩

/-- In a diagram with exactly one connected piece any two crossings are joined by a chain of
arcs. -/
theorem reachable_of_numPieces_eq_one (h : D.numPieces = 1) (c c' : D.Crossing) :
    Relation.ReflTransGen D.Adj c c' := by
  unfold numPieces at h
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h
  have h1 : D.ball c D.numCrossings = s := by
    have : D.ball c D.numCrossings ∈ ({s} : Finset (Finset D.Crossing)) := by
      rw [← hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
    simpa using this
  have h2 : D.ball c' D.numCrossings = s := by
    have : D.ball c' D.numCrossings ∈ ({s} : Finset (Finset D.Crossing)) := by
      rw [← hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ c')
    simpa using this
  exact (D.ball_eq_ball_iff c c').mp (h1.trans h2.symm)

/-! ### Strands -/

/-- The other end of an arc lies on the strand cycle run in the opposite direction: the map
`D.edge` carries cycles of `D.oppPerm * D.edgePerm` to cycles. -/
theorem sameCycle_strand_edge {a b : D.Dart}
    (h : (D.oppPerm * D.edgePerm).SameCycle a b) :
    (D.oppPerm * D.edgePerm).SameCycle (D.edge a) (D.edge b) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨-k, (CombinatorialMapB.apply_zpow_strand D.edgePerm D.oppPerm D.edge_edge D.opp_opp
    k a).symm⟩

/-- A dart and the other end of its arc lie on different cycles of `D.oppPerm * D.edgePerm`. -/
theorem not_sameCycle_strand_edge (d : D.Dart) :
    ¬ (D.oppPerm * D.edgePerm).SameCycle d (D.edge d) :=
  CombinatorialMapB.not_sameCycle_apply D.edgePerm D.oppPerm D.edge_edge D.edge_ne D.opp_opp
    D.opp_ne d

/-- Reversal of direction, as a permutation of the cycles of `D.oppPerm * D.edgePerm`. -/
def strandFlip : Equiv.Perm (Quotient (Equiv.Perm.SameCycle.setoid (D.oppPerm * D.edgePerm))) where
  toFun := Quotient.map D.edge fun _ _ h => D.sameCycle_strand_edge h
  invFun := Quotient.map D.edge fun _ _ h => D.sameCycle_strand_edge h
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ a => simp [Quotient.map_mk, D.edge_edge]
  right_inv q := by
    induction q using Quotient.inductionOn with
    | _ a => simp [Quotient.map_mk, D.edge_edge]

/-- The cycles of `D.oppPerm * D.edgePerm` come in pairs, a strand run in its two directions, so
their number is even. -/
theorem even_numCycles_strand : Even (numCycles (D.oppPerm * D.edgePerm)) := by
  classical
  rw [numCycles_eq_card_quotient]
  have : Fintype (Quotient (Equiv.Perm.SameCycle.setoid (D.oppPerm * D.edgePerm))) :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  by_contra hodd
  have h2 : ¬ 2 ∣
      Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (D.oppPerm * D.edgePerm))) := by
    rwa [← even_iff_two_dvd]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow : D.strandFlip ^ 2 ^ 1 = 1 := by
    ext q
    induction q using Quotient.inductionOn with
    | _ a => simp [strandFlip, pow_two, Quotient.map_mk, D.edge_edge]
  obtain ⟨q, hq⟩ := Equiv.Perm.exists_fixed_point_of_prime h2 hpow
  induction q using Quotient.inductionOn with
  | _ a =>
    have h3 : (D.oppPerm * D.edgePerm).SameCycle (D.edge a) a := Quotient.exact hq
    exact D.not_sameCycle_strand_edge a h3.symm

/-- There is no strand cycle exactly when there is no crossing. -/
theorem numCycles_strand_eq_zero_iff :
    numCycles (D.oppPerm * D.edgePerm) = 0 ↔ D.numCrossings = 0 := by
  rw [numCycles_eq_card_quotient, Nat.card_eq_zero]
  constructor
  · rintro (h | h)
    · by_contra hne
      exact h.false
        (Quotient.mk _ ((⟨0, Nat.pos_of_ne_zero hne⟩ : Fin D.numCrossings), (0 : ZMod 4)))
    · exact absurd (inferInstance : Finite _) (not_finite_iff_infinite.mpr h)
  · intro h
    left
    refine ⟨fun q => ?_⟩
    induction q using Quotient.inductionOn with
    | _ a => exact absurd a.1.isLt (by omega)

/-- One step along a strand leads to an adjacent crossing. -/
theorem adj_strand_step (d : D.Dart) : D.Adj d.1 ((D.oppPerm * D.edgePerm) d).1 :=
  ⟨d.2, rfl⟩

/-- Two darts on the same strand cycle sit at crossings joined by a chain of arcs. -/
theorem reachable_of_sameCycle_strand {d d' : D.Dart}
    (h : (D.oppPerm * D.edgePerm).SameCycle d d') : Relation.ReflTransGen D.Adj d.1 d'.1 := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact Relation.ReflTransGen.tail ih (D.adj_strand_step _)

/-- If the strand permutation has exactly two cycles, every dart is reached from any other by
running along the strand, after turning round along an arc if necessary. -/
theorem sameCycle_strand_or_of_numCycles_eq_two
    (h2 : numCycles (D.oppPerm * D.edgePerm) = 2) (d d' : D.Dart) :
    (D.oppPerm * D.edgePerm).SameCycle d d' ∨
      (D.oppPerm * D.edgePerm).SameCycle d (D.edge d') := by
  classical
  rw [numCycles_eq_card_quotient] at h2
  by_cases h : (D.oppPerm * D.edgePerm).SameCycle d d'
  · exact Or.inl h
  right
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff'
    (Quotient.mk (Equiv.Perm.SameCycle.setoid (D.oppPerm * D.edgePerm)) d)).mp h2
  have h1 : Quotient.mk (Equiv.Perm.SameCycle.setoid (D.oppPerm * D.edgePerm)) (D.edge d) = y := by
    apply hy
    intro heq
    exact D.not_sameCycle_strand_edge d (Quotient.exact heq).symm
  have h3 : Quotient.mk (Equiv.Perm.SameCycle.setoid (D.oppPerm * D.edgePerm)) d' = y := by
    apply hy
    intro heq
    exact h (Quotient.exact heq).symm
  have h4 : (D.oppPerm * D.edgePerm).SameCycle (D.edge d) d' := Quotient.exact (h1.trans h3.symm)
  have h5 := D.sameCycle_strand_edge h4
  rwa [D.edge_edge] at h5

/-- A diagram whose strand permutation has exactly two cycles (one strand through all crossings,
run in its two directions) has exactly one connected piece. -/
theorem numPieces_eq_one_of_numCycles_strand_eq_two
    (h2 : numCycles (D.oppPerm * D.edgePerm) = 2) : D.numPieces = 1 := by
  have h0 : 0 < D.numCrossings := by
    rw [Nat.pos_iff_ne_zero, Ne, ← D.numCycles_strand_eq_zero_iff, h2]
    exact two_ne_zero
  refine D.numPieces_eq_one_of_reachable h0 fun c c' => ?_
  rcases D.sameCycle_strand_or_of_numCycles_eq_two h2 (c, 0) (c', 0) with h | h
  · exact D.reachable_of_sameCycle_strand h
  · have h1 : Relation.ReflTransGen D.Adj c (D.edge (c', 0)).1 := D.reachable_of_sameCycle_strand h
    have h3 : D.Adj (D.edge (c', 0)).1 c' := D.adj_symm ⟨0, rfl⟩
    exact Relation.ReflTransGen.tail h1 h3

/-- A diagram with exactly one link component is either a single loop without crossings, or has
no loop and exactly one connected piece. -/
theorem numComponents_eq_one_iff :
    D.numComponentsB = 1 ↔
      (D.numCrossings = 0 ∧ D.loops = 1) ∨
        (numCycles (D.oppPerm * D.edgePerm) = 2 ∧ D.loops = 0) := by
  unfold numComponentsB
  obtain ⟨m, hm⟩ := D.even_numCycles_strand
  have hz := D.numCycles_strand_eq_zero_iff
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · left
      exact ⟨hz.mp (by omega), by omega⟩
    · right
      constructor <;> omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have := hz.mpr h1
      omega
    · omega

end PD

end Diagram
