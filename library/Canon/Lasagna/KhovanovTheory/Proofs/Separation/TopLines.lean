/-
The lines of the two knots whose traces are told apart.
-/
import Canon.Bridge.Proofs.Lasagna.Twist.Ignores
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.KnotBounds
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.LineOnto
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.TubeSign
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.UnknotBounds
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Two

/-!
# The lines of the two knots

Where the dots of all strands are jointly injective two below the lines, the dotted annuli map the
lines of `J(2, -3)` and of the unknot, with framings `-1`, onto the lines of the next cables.

## Main results

* `Lasagna.Theory.IsKhRTwo.exists_topLine_doubleTwist`: `J(2, -3)`.
* `Lasagna.Theory.IsKhRTwo.exists_topLine_unknot`: the unknot.
-/

open scoped Manifold ContDiff DirectSum
open Metric Kirby.ExoticTrace

noncomputable section

namespace Lasagna

variable {F : Type} [Field F] [CharZero F] {A : Theory.{0} F 2}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube L}

/-- **The lines of `J(2, -3)`** go onto one another, given jointly injective dots two below them
and a dot that is not zero towards the first line. -/
theorem Theory.IsKhRTwo.exists_topLine_doubleTwist (hA : A.IsKhRTwo)
    (hK : Knot.IsDoubleTwist 2 (-3) L) (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1)
    {α : Fin 1 → ℤ} (hα : α 0 = 1 ∨ α 0 = -1)
    (hinj : ∀ x, A.IsDot x → ∀ k : Multiplicity α,
      ∀ u ∈ A.cableRow T (addPair k.1 0) (cableSize k.1 + 3),
        (∀ a : Strand (addPair k.1 0), A.strandDot T a x u = 0) → u = 0)
    (hdot : ∀ x, A.IsDot x → ∀ k : Multiplicity α, cableSize k.1 = 1 → ∀ a : Strand k.1,
      ∃ v ∈ A.cableRow T k.1 (3 - 1), A.strandDot T a x v ≠ 0) :
    ∃ x, (∀ k : Multiplicity α, A.cableRow T (addPair k.1 0) (cableSize k.1 + 2 + 3) ≤
        (A.cableRow T k.1 (cableSize k.1 + 3)).map (A.dottedBareMap T x k.1)) ∧
      ∀ k : Multiplicity α, cableSize k.1 = 1 → ∀ a : Strand k.1,
        ∃ v ∈ A.cableRow T k.1 (3 - 1), A.strandDot T a x v ≠ 0 := by
  obtain ⟨x, hx⟩ := Theory.exists_isDot_of_isKhRTwo hA
  have hb := fun k => hA.cableRow_bounds_doubleTwist (T := T) hK hT hα k
  exact ⟨x, Theory.map_dottedBareMap_ge_of_dots hα hA.ignoresFraming (fun k => (hb k).1)
    (fun k => (hb k).2.1) (fun k => (hb k).2.2) (hinj x hx), hdot x hx⟩

/-- **The lines of the unknot** go onto one another, given jointly injective dots two below them, a
dot that is not zero towards the first line and the relations of tubes. -/
theorem Theory.IsKhRTwo.exists_topLine_unknot (hA : A.IsKhRTwo)
    {T : Knot.Tube Knot.SphereTube.greatCircle}
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1)
    (hinj : ∀ x, A.IsDot x → ∀ k : Multiplicity fun _ : Fin 1 => (1 : ℤ),
      ∀ u ∈ A.cableRow T (addPair k.1 0) (cableSize k.1 + 1),
        (∀ a : Strand (addPair k.1 0), A.strandDot T a x u = 0) → u = 0)
    (hdot : ∀ x, A.IsDot x → ∀ k : Multiplicity fun _ : Fin 1 => (1 : ℤ), cableSize k.1 = 1 →
      ∀ a : Strand k.1, ∃ v ∈ A.cableRow T k.1 (1 - 1), A.strandDot T a x v ≠ 0)
    (htube : ∀ x, A.IsDot x → ∀ l : Multiplicity fun _ : Fin 1 => (1 : ℤ),
      A.TubeRelation T l.1 x) :
    ∃ x, A.IsDot x ∧
      (∀ k : Multiplicity fun _ : Fin 1 => (1 : ℤ),
        A.cableRow T (addPair k.1 0) (cableSize k.1 + 2 + 1) ≤
          (A.cableRow T k.1 (cableSize k.1 + 1)).map (A.dottedBareMap T x k.1)) ∧
      (∀ k : Multiplicity fun _ : Fin 1 => (1 : ℤ), cableSize k.1 = 1 → ∀ a : Strand k.1,
        ∃ v ∈ A.cableRow T k.1 (1 - 1), A.strandDot T a x v ≠ 0) ∧
      ∀ l : Multiplicity fun _ : Fin 1 => (1 : ℤ), A.TubeRelation T l.1 x := by
  obtain ⟨x, hx⟩ := Theory.exists_isDot_of_isKhRTwo hA
  have hb := fun k : Multiplicity fun _ : Fin 1 => (1 : ℤ) =>
    hA.cableRow_bounds_unknot (T := T) isotopic_greatCircle_unknot hT (Or.inl rfl) k
  exact ⟨x, hx, Theory.map_dottedBareMap_ge_of_dots (Or.inl rfl) hA.ignoresFraming
    (fun k => (hb k).1) (fun k => (hb k).2.1) (fun k => (hb k).2.2) (hinj x hx), hdot x hx,
    htube x hx⟩

end Lasagna

end
