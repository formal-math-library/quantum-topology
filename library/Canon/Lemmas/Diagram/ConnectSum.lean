/-
The connected sum of two diagram codes along two arcs.
-/
import Canon.Lemmas.Diagram.ConnectSumPlanar

/-!
# Connected sum of diagram codes

Two diagram codes `D₁`, `D₂` with a chosen dart `a` of `D₁` and `b` of `D₂` have a connected sum
`D₁.connectSum a D₂ b`: the two codes are put side by side, the arc of `D₁` through `a` and the
arc of `D₂` through `b` are cut, and the four loose ends are joined crosswise, `a` to the far end
of the arc of `b` and `b` to the far end of the arc of `a`.  When `a` and `b` are darts along which
the strands leave their crossings, the directions of the two codes fit together
(`Diagram.PD.Orientation.connectSum`): the sum runs out of `D₁` along `a`, through `D₂`, out of
`D₂` along `b` and back into `D₁`.

## Main definitions

* `Diagram.PD.connectSum`: the connected sum of two codes along two arcs; its darts and arcs are
  those of `Canon.Lemmas.Diagram.ConnectSumArcs`.
* `Diagram.PD.sumInl`, `Diagram.PD.sumInr`: the darts of the sum that come from each summand.
* `Diagram.PD.Orientation.connectSum`: the direction of the sum.
-/

namespace Diagram

namespace PD

variable {D₁ D₂ : PD}

variable (D₁) in
/-- The *connected sum* of the codes `D₁` and `D₂` along the arc of `D₁` through the dart `a` and
the arc of `D₂` through the dart `b`.  Its crossings are those of `D₁` followed by those of `D₂`,
with their darts and their overcrossings; the arc `{a, D₁.edge a}` and the arc `{b, D₂.edge b}`
are replaced by the two arcs `{a, D₂.edge b}` and `{b, D₁.edge a}`, and all other arcs are kept.
The components without crossings of the two codes are kept as well.  The sum is again drawn on
the sphere (`Diagram.PD.faceCount_connectSumArcs`). -/
def connectSum (a : D₁.Dart) (D₂ : PD) (b : D₂.Dart) : PD where
  numCrossings := D₁.numCrossings + D₂.numCrossings
  edge d := sumDart D₁ D₂ (connectSumEdge a b ((sumDart D₁ D₂).symm d))
  edge_edge d := by
    rw [Equiv.symm_apply_apply, connectSumEdge_involutive a b, Equiv.apply_symm_apply]
  edge_ne d h := by
    rw [← Equiv.eq_symm_apply] at h
    exact connectSumEdge_ne a b _ h
  isOver d := Sum.elim D₁.isOver D₂.isOver ((sumDart D₁ D₂).symm d)
  isOver_rot c i := by
    rw [sumDart_symm_add]
    rcases (sumDart D₁ D₂).symm (c, i) with d | d
    · exact D₁.isOver_rot d.1 d.2
    · exact D₂.isOver_rot d.1 d.2
  loops := D₁.loops + D₂.loops
  planar := ⟨⟨connectSumArcs_connectSumArcs a b, faceCount_connectSumArcs a b
    ((isPlanarPairing_iff D₁.edge_edge).1 D₁.planar.out)
    ((isPlanarPairing_iff D₂.edge_edge).1 D₂.planar.out)⟩⟩

variable {a : D₁.Dart} {b : D₂.Dart}

/-- The dart of the connected sum that comes from a dart of the first summand. -/
def sumInl (a : D₁.Dart) (b : D₂.Dart) (d : D₁.Dart) : (D₁.connectSum a D₂ b).Dart :=
  sumDart D₁ D₂ (Sum.inl d)

/-- The dart of the connected sum that comes from a dart of the second summand. -/
def sumInr (a : D₁.Dart) (b : D₂.Dart) (d : D₂.Dart) : (D₁.connectSum a D₂ b).Dart :=
  sumDart D₁ D₂ (Sum.inr d)

/-- The number of crossings of a connected sum. -/
theorem connectSum_numCrossings :
    (D₁.connectSum a D₂ b).numCrossings = D₁.numCrossings + D₂.numCrossings := rfl

/-- The number of components without crossings of a connected sum. -/
theorem connectSum_loops : (D₁.connectSum a D₂ b).loops = D₁.loops + D₂.loops := rfl

/-- The darts of the first summand, by crossing and position. -/
theorem sumInl_mk (c : D₁.Crossing) (i : ZMod 4) :
    sumInl a b (c, i) = (Fin.castAdd D₂.numCrossings c, i) := rfl

/-- The darts of the second summand, by crossing and position. -/
theorem sumInr_mk (c : D₂.Crossing) (i : ZMod 4) :
    sumInr a b (c, i) = (Fin.natAdd D₁.numCrossings c, i) := rfl

/-- Different darts of the first summand are different darts of the sum. -/
theorem sumInl_injective : Function.Injective (sumInl a b) :=
  fun _ _ h => Sum.inl_injective ((sumDart D₁ D₂).injective h)

/-- Different darts of the second summand are different darts of the sum. -/
theorem sumInr_injective : Function.Injective (sumInr a b) :=
  fun _ _ h => Sum.inr_injective ((sumDart D₁ D₂).injective h)

/-- A dart of the first summand is not a dart of the second. -/
theorem sumInl_ne_sumInr (d : D₁.Dart) (d' : D₂.Dart) : sumInl a b d ≠ sumInr a b d' :=
  fun h => Sum.inl_ne_inr ((sumDart D₁ D₂).injective h)

/-- Every dart of a connected sum comes from one of the two summands. -/
theorem exists_sumInl_or_sumInr (d : (D₁.connectSum a D₂ b).Dart) :
    (∃ d₁, d = sumInl a b d₁) ∨ ∃ d₂, d = sumInr a b d₂ := by
  obtain ⟨x, rfl⟩ := (sumDart D₁ D₂).surjective d
  rcases x with d₁ | d₂
  · exact Or.inl ⟨d₁, rfl⟩
  · exact Or.inr ⟨d₂, rfl⟩

/-- Every crossing of a connected sum is a crossing of one of the two summands. -/
theorem exists_castAdd_or_natAdd (c : (D₁.connectSum a D₂ b).Crossing) :
    (∃ c₁ : D₁.Crossing, c = Fin.castAdd D₂.numCrossings c₁) ∨
      ∃ c₂ : D₂.Crossing, c = Fin.natAdd D₁.numCrossings c₂ := by
  obtain ⟨d, hd⟩ | ⟨d, hd⟩ := exists_sumInl_or_sumInr (a := a) (b := b) (c, 0)
  · exact Or.inl ⟨d.1, congrArg Prod.fst hd⟩
  · exact Or.inr ⟨d.1, congrArg Prod.fst hd⟩

/-- The dart across the crossing from a dart of the first summand. -/
theorem opp_sumInl (d : D₁.Dart) :
    (D₁.connectSum a D₂ b).opp (sumInl a b d) = sumInl a b (D₁.opp d) := rfl

/-- The dart across the crossing from a dart of the second summand. -/
theorem opp_sumInr (d : D₂.Dart) :
    (D₁.connectSum a D₂ b).opp (sumInr a b d) = sumInr a b (D₂.opp d) := rfl

/-- The next dart around the crossing from a dart of the first summand. -/
theorem rot_sumInl (d : D₁.Dart) :
    (D₁.connectSum a D₂ b).rot (sumInl a b d) = sumInl a b (D₁.rot d) := rfl

/-- The next dart around the crossing from a dart of the second summand. -/
theorem rot_sumInr (d : D₂.Dart) :
    (D₁.connectSum a D₂ b).rot (sumInr a b d) = sumInr a b (D₂.rot d) := rfl

/-- The arcs of a connected sum, through the darts of the two codes side by side. -/
theorem connectSum_edge_sumDart (x : D₁.Dart ⊕ D₂.Dart) :
    (D₁.connectSum a D₂ b).edge (sumDart D₁ D₂ x) = sumDart D₁ D₂ (connectSumEdge a b x) := by
  show sumDart D₁ D₂ (connectSumEdge a b ((sumDart D₁ D₂).symm (sumDart D₁ D₂ x))) = _
  rw [Equiv.symm_apply_apply]

/-- In a connected sum the arc that leaves the first summand at `a` ends in the second summand,
where the arc through `b` ended. -/
theorem connectSum_edge_sumInl_self :
    (D₁.connectSum a D₂ b).edge (sumInl a b a) = sumInr a b (D₂.edge b) := by
  rw [sumInl, connectSum_edge_sumDart]
  exact congrArg (sumDart D₁ D₂) (by simp [connectSumEdge])

/-- In a connected sum the far end of the arc through `a` is joined to `b`. -/
theorem connectSum_edge_sumInl_edge :
    (D₁.connectSum a D₂ b).edge (sumInl a b (D₁.edge a)) = sumInr a b b := by
  rw [sumInl, connectSum_edge_sumDart]
  exact congrArg (sumDart D₁ D₂) (by simp [connectSumEdge, D₁.edge_ne])

/-- The arcs of the first summand other than the arc through `a` are arcs of the sum. -/
theorem connectSum_edge_sumInl_of_ne {d : D₁.Dart} (h1 : d ≠ a) (h2 : d ≠ D₁.edge a) :
    (D₁.connectSum a D₂ b).edge (sumInl a b d) = sumInl a b (D₁.edge d) := by
  rw [sumInl, connectSum_edge_sumDart]
  exact congrArg (sumDart D₁ D₂) (by simp [connectSumEdge, h1, h2])

/-- In a connected sum the arc that leaves the second summand at `b` ends in the first summand,
where the arc through `a` ended. -/
theorem connectSum_edge_sumInr_self :
    (D₁.connectSum a D₂ b).edge (sumInr a b b) = sumInl a b (D₁.edge a) := by
  rw [sumInr, connectSum_edge_sumDart]
  exact congrArg (sumDart D₁ D₂) (by simp [connectSumEdge])

/-- In a connected sum the far end of the arc through `b` is joined to `a`. -/
theorem connectSum_edge_sumInr_edge :
    (D₁.connectSum a D₂ b).edge (sumInr a b (D₂.edge b)) = sumInl a b a := by
  rw [sumInr, connectSum_edge_sumDart]
  exact congrArg (sumDart D₁ D₂) (by simp [connectSumEdge, D₂.edge_ne])

/-- The arcs of the second summand other than the arc through `b` are arcs of the sum. -/
theorem connectSum_edge_sumInr_of_ne {d : D₂.Dart} (h1 : d ≠ b) (h2 : d ≠ D₂.edge b) :
    (D₁.connectSum a D₂ b).edge (sumInr a b d) = sumInr a b (D₂.edge d) := by
  rw [sumInr, connectSum_edge_sumDart]
  exact congrArg (sumDart D₁ D₂) (by simp [connectSumEdge, h1, h2])

/-- The overcrossings of the first summand are overcrossings of the sum. -/
theorem connectSum_isOver_sumInl (d : D₁.Dart) :
    (D₁.connectSum a D₂ b).isOver (sumInl a b d) = D₁.isOver d := by
  show Sum.elim D₁.isOver D₂.isOver ((sumDart D₁ D₂).symm (sumDart D₁ D₂ (Sum.inl d))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The overcrossings of the second summand are overcrossings of the sum. -/
theorem connectSum_isOver_sumInr (d : D₂.Dart) :
    (D₁.connectSum a D₂ b).isOver (sumInr a b d) = D₂.isOver d := by
  show Sum.elim D₁.isOver D₂.isOver ((sumDart D₁ D₂).symm (sumDart D₁ D₂ (Sum.inr d))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The overcrossing strand at a crossing of the first summand. -/
theorem connectSum_oddOver_castAdd (c : D₁.Crossing) :
    (D₁.connectSum a D₂ b).oddOver (Fin.castAdd D₂.numCrossings c) = D₁.oddOver c :=
  connectSum_isOver_sumInl (c, 1)

/-- The overcrossing strand at a crossing of the second summand. -/
theorem connectSum_oddOver_natAdd (c : D₂.Crossing) :
    (D₁.connectSum a D₂ b).oddOver (Fin.natAdd D₁.numCrossings c) = D₂.oddOver c :=
  connectSum_isOver_sumInr (c, 1)

namespace Orientation

/-- The direction of a connected sum of two directed codes, when the strands leave their crossings
at `a` and at `b` alike (both leave, in the standard use): every dart keeps its direction, and so
does every component without crossings.  The sum then runs out of the first summand along `a`,
through the second summand from the far end of the arc of `b` to `b`, and back. -/
def connectSum (o₁ : D₁.Orientation) (o₂ : D₂.Orientation) (h : o₁.out a = o₂.out b) :
    (D₁.connectSum a D₂ b).Orientation where
  out d := Sum.elim o₁.out o₂.out ((sumDart D₁ D₂).symm d)
  out_edge d := by
    show Sum.elim o₁.out o₂.out ((sumDart D₁ D₂).symm (sumDart D₁ D₂ _)) = _
    rw [Equiv.symm_apply_apply]
    rcases (sumDart D₁ D₂).symm d with d | d
    · by_cases h1 : d = a
      · simp [connectSumEdge, h1, o₂.out_edge, h]
      · by_cases h2 : d = D₁.edge a
        · simp [connectSumEdge, h2, D₁.edge_ne, o₁.out_edge, h]
        · simp [connectSumEdge, h1, h2, o₁.out_edge]
    · by_cases h1 : d = b
      · simp [connectSumEdge, h1, o₁.out_edge, h]
      · by_cases h2 : d = D₂.edge b
        · simp [connectSumEdge, h2, D₂.edge_ne, o₂.out_edge, h]
        · simp [connectSumEdge, h1, h2, o₂.out_edge]
  out_opp d := by
    obtain ⟨c, i⟩ := d
    have key : ∀ (c : Fin (D₁.numCrossings + D₂.numCrossings)) (i : ZMod 4),
        Sum.elim o₁.out o₂.out ((sumDart D₁ D₂).symm (c, i + 2)) =
          !Sum.elim o₁.out o₂.out ((sumDart D₁ D₂).symm (c, i)) := by
      intro c i
      rw [sumDart_symm_add]
      rcases (sumDart D₁ D₂).symm (c, i) with d | d
      · exact o₁.out_opp d
      · exact o₂.out_opp d
    exact key c i
  loopDir := Fin.addCases o₁.loopDir o₂.loopDir

variable {o₁ : D₁.Orientation} {o₂ : D₂.Orientation} {h : o₁.out a = o₂.out b}

/-- The darts of the first summand keep their directions in the sum. -/
theorem connectSum_out_sumInl (d : D₁.Dart) :
    (o₁.connectSum o₂ h).out (sumInl a b d) = o₁.out d := by
  show Sum.elim o₁.out o₂.out ((sumDart D₁ D₂).symm (sumDart D₁ D₂ (Sum.inl d))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The darts of the second summand keep their directions in the sum. -/
theorem connectSum_out_sumInr (d : D₂.Dart) :
    (o₁.connectSum o₂ h).out (sumInr a b d) = o₂.out d := by
  show Sum.elim o₁.out o₂.out ((sumDart D₁ D₂).symm (sumDart D₁ D₂ (Sum.inr d))) = _
  rw [Equiv.symm_apply_apply]
  rfl

end Orientation

end PD

end Diagram
