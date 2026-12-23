/-
Skein triples: two constructions and the writhe power.
-/
import Canon.Diagram.Skein
import Canon.Lemmas.Diagram.SkeinWrithe
import Canon.Lemmas.Diagram.ExampleCodes
import Canon.Lemmas.Diagram.ExamplePlanar
import Mathlib.Tactic.LinearCombination

/-!
# Skein triples

Two ways of producing a skein triple, at a positive and at a negative crossing of an oriented
diagram; the skein relation satisfied by the powers of a unit with the writhe as exponent; a
skein triple of planar diagrams; planarity after a crossing change; and three facts on diagrams
without crossings.
-/

namespace Diagram

namespace PD

/-- Two crossingless diagrams with the same number of circles differ by a relabelling, whatever
the directions. -/
theorem isoCarrying_of_numCrossings_eq_zero (D D' : PD) (h : D.numCrossings = 0)
    (h' : D'.numCrossings = 0) (hl : D.loops = D'.loops) (dir : D.Dart → Bool)
    (dir' : D'.Dart → Bool) : IsoCarrying D D' dir dir' := by
  have : IsEmpty D.Crossing := by rw [Crossing, h]; infer_instance
  have : IsEmpty D'.Crossing := by rw [Crossing, h']; infer_instance
  exact ⟨hl, Equiv.equivOfIsEmpty _ _, fun c => isEmptyElim c, fun c => isEmptyElim c,
    fun c => isEmptyElim c, fun c => isEmptyElim c⟩

/-- A diagram without crossings is planar. -/
theorem isPlanar_of_numCrossings_eq_zero (D : PD) (h : D.numCrossings = 0) : D.IsPlanar := by
  have : IsEmpty D.Crossing := by rw [Crossing, h]; infer_instance
  have : IsEmpty D.Dart := inferInstanceAs (IsEmpty (D.Crossing × ZMod 4))
  have h1 : D.numFaces = 0 := by
    have key : ∀ (β : Type) (inst : Fintype β), IsEmpty β → @Fintype.card β inst = 0 :=
      fun β inst h => @Fintype.card_eq_zero β inst h
    exact key _ _ ⟨fun q => q.inductionOn fun a => isEmptyElim a⟩
  have h2 : D.numPieces = 0 := by
    unfold numPieces
    simp
  unfold IsPlanar
  rw [h1, h2, h]

/-- The crossings reached from a crossing along at most `k` arcs are the same after a crossing
change. -/
theorem crossingChange_ball (D : PD) (c c' : D.Crossing) (k : ℕ) :
    (D.crossingChange c).ball c' k = D.ball c' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (D.crossingChange c).ball c' k ∪ ((D.crossingChange c).ball c' k).biUnion _ =
      D.ball c' k ∪ (D.ball c' k).biUnion _
    rw [ih]
    rfl

/-- A diagram with one crossing changed is planar exactly when the diagram is. -/
theorem crossingChange_isPlanar_iff (D : PD) (c : D.Crossing) :
    (D.crossingChange c).IsPlanar ↔ D.IsPlanar := by
  have h : (D.crossingChange c).numPieces = D.numPieces :=
    congrArg (fun f : D.Crossing → Finset D.Crossing => (Finset.univ.image f).card)
      (funext fun c' => D.crossingChange_ball c c' D.numCrossings)
  unfold IsPlanar
  rw [h]
  rfl

/-- A positive crossing `c` of an oriented diagram gives a skein triple: the diagram, the diagram
with `c` changed, and the smoothing of `c` that respects the directions, with any induced
orientation. -/
theorem isSkeinTriple_of_pos (D : PD) (o : D.Orientation) (c : D.Crossing) (b : Bool)
    (hs : D.sign o c = 1) (hb : D.orientedState o c = b) (o' : (D.resolve c b).Orientation)
    (h : o.IsInduced c b o') :
    IsSkeinTriple ⟨D, o⟩ ⟨D.crossingChange c, o.crossingChange c⟩ ⟨D.resolve c b, o'⟩ := by
  subst hb
  exact ⟨c, hs, rfl, o', h, rfl⟩

/-- Changing a crossing twice gives back the oriented diagram. -/
theorem crossingChange_crossingChange (D : PD) (o : D.Orientation) (c : D.Crossing) :
    (⟨(D.crossingChange c).crossingChange c, (o.crossingChange c).crossingChange c⟩ :
      Σ D : PD, D.Orientation) = ⟨D, o⟩ := by
  obtain ⟨n, e, h1, h2, ov, hov, l⟩ := D
  obtain ⟨out, oe, oo, ld⟩ := o
  have key : ∀ (ov' : Fin n × ZMod 4 → Bool) (hov' : ∀ c i, ov' (c, i + 1) = !ov' (c, i)),
      ov' = ov → (⟨⟨n, e, h1, h2, ov', hov', l⟩, ⟨out, oe, oo, ld⟩⟩ : Σ D : PD, D.Orientation) =
        ⟨⟨n, e, h1, h2, ov, hov, l⟩, ⟨out, oe, oo, ld⟩⟩ := by
    intro ov' hov' h
    subst h
    rfl
  refine key _ _ ?_
  funext d
  change Fin n × ZMod 4 at d
  change Fin n at c
  show (if d.1 = c then !(if d.1 = c then !ov d else ov d) else (if d.1 = c then !ov d else ov d))
    = ov d
  by_cases hd : d.1 = c <;> simp [hd]

/-- A negative crossing `c` of an oriented diagram gives a skein triple in which the diagram is
`L₋`: the diagram with `c` changed, the diagram itself, and the smoothing of `c` that respects
the directions. -/
theorem isSkeinTriple_of_neg (D : PD) (o : D.Orientation) (c : D.Crossing) (b : Bool)
    (hs : D.sign o c = -1)
    (hb : (D.crossingChange c).orientedState (o.crossingChange c) c = b)
    (o' : ((D.crossingChange c).resolve c b).Orientation)
    (h : (o.crossingChange c).IsInduced c b o') :
    IsSkeinTriple ⟨D.crossingChange c, o.crossingChange c⟩ ⟨D, o⟩
      ⟨(D.crossingChange c).resolve c b, o'⟩ := by
  have h1 := isSkeinTriple_of_pos (D.crossingChange c) (o.crossingChange c) c b
    (by rw [sign_crossingChange_self, hs]; rfl) hb o' h
  rwa [crossingChange_crossingChange] at h1

/-- The powers of a unit `x` with the writhe as exponent satisfy a skein relation: for a skein
triple `(L₊, L₋, L₀)` and units `a`, `x` of a commutative ring,
`a * x ^ w(L₊) - a⁻¹ * x ^ w(L₋) = (a * x - a⁻¹ * x⁻¹) * x ^ w(L₀)`. -/
theorem IsSkeinTriple.zpow_writhe {R : Type*} [CommRing R] (a x : Rˣ)
    {P M Z : Σ D : PD, D.Orientation} (h : IsSkeinTriple P M Z) :
    (a : R) * ((x ^ P.1.writhe P.2 : Rˣ) : R) -
        ((a⁻¹ : Rˣ) : R) * ((x ^ M.1.writhe M.2 : Rˣ) : R) =
      ((a : R) * (x : R) - ((a⁻¹ : Rˣ) : R) * ((x⁻¹ : Rˣ) : R)) *
        ((x ^ Z.1.writhe Z.2 : Rˣ) : R) := by
  rw [h.writhe_minus, h.writhe_zero]
  have h2 : x ^ (P.1.writhe P.2 - 2) = x ^ P.1.writhe P.2 * x⁻¹ * x⁻¹ := by
    rw [zpow_sub, mul_assoc, ← mul_inv, ← sq, zpow_ofNat]
  have h1 : x ^ (P.1.writhe P.2 - 1) = x ^ P.1.writhe P.2 * x⁻¹ := by
    rw [zpow_sub, zpow_one]
  rw [h2, h1]
  simp only [Units.val_mul]
  have hx : (x : R) * ((x⁻¹ : Rˣ) : R) = 1 := Units.mul_inv x
  linear_combination (-(a : R) * ((x ^ P.1.writhe P.2 : Rˣ) : R)) * hx

/-- The writhe of a diagram without crossings is zero. -/
theorem writhe_of_numCrossings_eq_zero (D : PD) (o : D.Orientation) (h : D.numCrossings = 0) :
    D.writhe o = 0 := by
  have : IsEmpty D.Crossing := by rw [Crossing, h]; infer_instance
  exact Finset.sum_of_isEmpty _

/-- There is a skein triple of planar diagrams in which `L₊` has writhe `1`: the one at the
crossing of the diagram of the unknot with one positive crossing. -/
theorem exists_isSkeinTriple_isPlanar :
    ∃ P M Z : Σ D : PD, D.Orientation, IsSkeinTriple P M Z ∧ P.1.IsPlanar ∧
      P.1.writhe P.2 = 1 :=
  have key : ∀ (D : PD) (o : D.Orientation) (c : D.Crossing)
      (o' : (D.resolve c false).Orientation), D.sign o c = 1 → D.orientedState o c = false →
      o.IsInduced c false o' → D.IsPlanar → D.writhe o = 1 →
      ∃ P M Z : Σ D : PD, D.Orientation, IsSkeinTriple P M Z ∧ P.1.IsPlanar ∧
        P.1.writhe P.2 = 1 :=
    fun D o c o' hs hb hi hp hw =>
      ⟨⟨D, o⟩, _, _, isSkeinTriple_of_pos D o c false hs hb o' hi, hp, hw⟩
  key ⟨1, Example.kinkEdge, Example.kinkEdge_edge, Example.kinkEdge_ne,
      overOfOdd (fun _ => true), overOfOdd_rot _, 0⟩
    ⟨fun d => decide (d.2 = 1 ∨ d.2 = 2), by decide, by decide, fun i => i.elim0⟩ (0 : Fin 1)
    ⟨fun x => x.1.elim0, fun x => x.1.elim0, fun x => x.1.elim0, fun i => decide (i.1 = 1)⟩
    (by decide) (by decide)
    ⟨fun x => x.1.elim0, fun i h => absurd h (Nat.not_lt_zero i), fun j h => by
      have hj : j = 0 ∨ j = 1 := by
        have h2 : (0 : ℕ) + j < 2 := h
        omega
      rcases hj with rfl | rfl <;> rfl⟩
    (by decide) (by decide)

end PD

end Diagram
