/-
A diagram in one piece is determined, on the sphere, by its oriented code.
-/
import Canon.Braid.Yamada.Proofs.AgreeInDisc
import Canon.Lemmas.Diagram.Layout.DiscPosition
import Canon.Lemmas.Diagram.SphereKit

/-!
# Diagrams of one code on the sphere

Two plane diagrams that present one oriented code, one of them in one piece, are isotopic on the
sphere: plane isotopies make them agree inside a disc that holds all crossings, and outside such a
disc each consists of disjoint chords.

## Main results

* `Diagram.PD.Presents.sphereIsotopic`: the isotopy.
-/

namespace Diagram.PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D D' : PlaneDiagram k}

/-- **One code, one diagram on the sphere.**  Two diagrams that present one oriented code are
sphere isotopic, if the first is in one piece. -/
theorem Presents.sphereIsotopic (h : P.Presents o D) (h' : P.Presents o D')
    (hc : D.MeetsConnected) : D.SphereIsotopic D' := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rw [PlaneDiagram.ext (D := D) (D' := D') (fun i => i.elim0) fun i => i.elim0]
    exact PlaneDiagram.SphereIsotopic.refl _
  obtain ⟨D₁, D₂, c, ρ, h₁, h₂, hρ, hcr₁, hcr₂, hmeet, hmem, hagree, htrans⟩ :=
    exists_agree_in_disc h h' hc hk
  exact (h₁.sphereIsotopic.trans
    (PlaneDiagram.sphereIsotopic_of_agreeInDisc hρ hcr₁ hcr₂ hmeet hmem hagree htrans)).trans
    h₂.sphereIsotopic.symm

end Diagram.PD
