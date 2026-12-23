/-
Flows on the link code of a planar arc diagram without ends whose holes are crossings.
-/
import Canon.Lemmas.BarNatan.PlanarEuler
import Canon.Lemmas.Diagram.Raw.Flows

/-!
# Flows on a planar arc diagram without ends whose holes are crossings

An arc diagram with `n` holes, four marked points on each hole and no marked point on the outer
circle pairs the darts `Fin n × ZMod 4` of `n` crossings: these are the raw data of the code of a
link diagram.

* `BarNatan.ArcDiagram.dartPair`: the pairing of the darts.
* `BarNatan.ArcDiagram.IsDrawable.exists_dart_potential`: when the arc diagram is planar, every
  integer flow on the darts (a function that changes sign along every arc and whose four values
  at each crossing add up to zero) is the difference along the arcs of a rational function that
  is constant around every face.  The statement mentions the pairing of the darts only, so it is
  available before a code of a link diagram has been formed from it.
* `BarNatan.ArcDiagram.IsDrawable.faceCount_dartPair`: hence the pairing of the darts of a planar
  arc diagram satisfies Euler's formula for the sphere, which is the planarity required of the
  arcs of a code of a link diagram.
-/

namespace BarNatan

namespace ArcDiagram

variable {n : ℕ}

/-- The dart at the other end of the arc at the dart `d`, in an arc diagram without marked points
on the outer circle whose holes carry four marked points each. -/
def dartPair (A : ArcDiagram (Fin n) (fun _ => 4) 0) (d : Fin n × ZMod 4) : Fin n × ZMod 4 :=
  Sum.elim (fun q => q.elim0) (fun y => (y.1, y.2)) (A.pair (Sum.inr ⟨d.1, d.2⟩))

/-- The marked point of the dart at the other end of an arc is the other end of the arc. -/
theorem inr_dartPair (A : ArcDiagram (Fin n) (fun _ => 4) 0) (d : Fin n × ZMod 4) :
    (Sum.inr ⟨(A.dartPair d).1, (A.dartPair d).2⟩ : ArcEnd (Fin n) (fun _ => 4) 0) =
      A.pair (Sum.inr ⟨d.1, d.2⟩) := by
  unfold dartPair
  rcases A.pair (Sum.inr ⟨d.1, d.2⟩) with q | ⟨c, p⟩
  · exact q.elim0
  · rfl

/-- The rotation passes from a dart to the next dart counterclockwise at the same crossing. -/
theorem rotPerm_inr_dart (c : Fin n) (p : Fin 4) :
    rotPerm (Fin n) (fun _ => 4) 0 (Sum.inr ⟨c, p⟩) = Sum.inr ⟨c, p + 1⟩ := by
  change (Sum.inr ⟨c, finRotate 4 p⟩ : ArcEnd (Fin n) (fun _ => 4) 0) = _
  rw [finRotate_apply]

/-- On a planar arc diagram without marked points on the outer circle whose holes carry four
marked points each, every integer flow on the darts has a rational face potential: if `z`
changes sign along every arc and its four values at each crossing add up to zero, then there is a
rational function `g` on the darts which is constant around every face, that is, takes the same
value at a dart and at the dart that follows the other end of its arc counterclockwise, and of
which `z` is the difference along the arcs. -/
theorem IsDrawable.exists_dart_potential {A : ArcDiagram (Fin n) (fun _ => 4) 0}
    (hA : A.IsDrawable)
    (z : Fin n × ZMod 4 → ℤ) (hz : ∀ d, z (A.dartPair d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) :
    ∃ g : Fin n × ZMod 4 → ℚ, (∀ d, g ((A.dartPair d).1, (A.dartPair d).2 + 1) = g d) ∧
      ∀ d, (z d : ℚ) = g d - g (A.dartPair d) := by
  -- the flow as a function on the marked points
  let z' : ArcEnd (Fin n) (fun _ => 4) 0 → ℚ :=
    Sum.elim (fun q => q.elim0) fun y => (z (y.1, y.2) : ℚ)
  have hz' : ∀ x, z' (A.pair x) = -z' x := by
    rintro (q | ⟨c, p⟩)
    · exact q.elim0
    · rw [← inr_dartPair A (c, p)]
      change ((z (A.dartPair (c, p)) : ℤ) : ℚ) = -((z (c, p) : ℤ) : ℚ)
      rw [hz, Int.cast_neg]
  have hin : ∀ i, ∑ p : Fin 4, z' (Sum.inr ⟨i, p⟩) = 0 := by
    intro i
    change ∑ p : ZMod 4, ((z (i, p) : ℤ) : ℚ) = 0
    rw [← Int.cast_sum, hc i, Int.cast_zero]
  obtain ⟨g', hg1, hg2⟩ := hA.exists_potential z' hz' (Finset.sum_of_isEmpty _) hin
  refine ⟨fun d => g' (Sum.inr ⟨d.1, d.2⟩), fun d => ?_, fun d => ?_⟩
  · have h := hg1 (Sum.inr ⟨d.1, d.2⟩)
    rw [← inr_dartPair A d] at h
    exact (congrArg g' (rotPerm_inr_dart (A.dartPair d).1 (A.dartPair d).2)).symm.trans h
  · have h := hg2 (Sum.inr ⟨d.1, d.2⟩)
    rw [← inr_dartPair A d] at h
    exact h

/-- Passing twice to the other end of the arc returns to the dart. -/
theorem dartPair_dartPair (A : ArcDiagram (Fin n) (fun _ => 4) 0) (d : Fin n × ZMod 4) :
    A.dartPair (A.dartPair d) = d := by
  have h : (Sum.inr ⟨(A.dartPair (A.dartPair d)).1, (A.dartPair (A.dartPair d)).2⟩ :
      ArcEnd (Fin n) (fun _ => 4) 0) = Sum.inr ⟨d.1, d.2⟩ := by
    rw [inr_dartPair, inr_dartPair, A.pair_pair]
  have h' := congrArg (Sum.elim (fun q : Fin 0 => q.elim0)
    fun y : (_ : Fin n) × Fin 4 => ((y.1, y.2) : Fin n × ZMod 4)) h
  exact h'

/-- The two ends of an arc are different darts. -/
theorem dartPair_ne (A : ArcDiagram (Fin n) (fun _ => 4) 0) (d : Fin n × ZMod 4) :
    A.dartPair d ≠ d := by
  intro h
  apply A.pair_ne (Sum.inr ⟨d.1, d.2⟩)
  rw [← inr_dartPair, h]

/-- The pairing of the darts of a planar arc diagram without marked points on the outer circle
whose holes carry four marked points each satisfies Euler's formula for the sphere: the arcs cut
out two more faces than there are crossings for each connected piece. -/
theorem IsDrawable.faceCount_dartPair {A : ArcDiagram (Fin n) (fun _ => 4) 0}
    (hA : A.IsDrawable) (h : ∀ d, A.dartPair (A.dartPair d) = d) :
    Diagram.faceCount A.dartPair h = n + 2 * Diagram.pieceCount A.dartPair :=
  Diagram.faceCount_eq_of_flows A.dartPair h A.dartPair_ne fun z hz hc =>
    hA.exists_dart_potential z hz hc

end ArcDiagram

end BarNatan
