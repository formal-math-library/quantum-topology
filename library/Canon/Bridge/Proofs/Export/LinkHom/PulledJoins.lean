/-
Links pulled back along relabellings, by the circles that they join.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleColumns
import Canon.Bridge.Proofs.Export.LinkHom.TransferSurface
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MirrorThirdMoveJoins

/-!
# Joins of pulled-back links

Relabellings keep circles, and turning links round keeps what they join.  So links on renumbered
codes that join the same circles span, pulled back, the same surface, also where they are links of
the mirror images turned upside down.

## Main results

* `Export.linkEntry_pulledLink_congr`: links pulled back;
* `Export.linkEntry_pulledLink_mirror_congr`: links of mirror images pulled back.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Export

open Canon Canon.LinkHomology
open Canon.ClarkMorrisonWalker (EndPoint circleJoins circleJoins_of_link circleJoins_of_sameCircle
  circleJoins_le SameCircle mirrorLink)

variable {D D₁ D₂ D' : LinkDiagram}

/-- Turning links round does not change what they join. -/
theorem circleJoins_flip_congr {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)}
    {R S : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
    (h : circleJoins B B' R = circleJoins B B' S) :
    circleJoins B' B (flip R) = circleJoins B' B (flip S) := by
  suffices ∀ R S, circleJoins B B' R ≤ circleJoins B B' S →
      circleJoins B' B (flip R) ≤ circleJoins B' B (flip S) from
    le_antisymm (this R S h.le) (this S R h.ge)
  intro R S h
  refine circleJoins_le (fun _ _ => circleJoins_of_sameCircle) fun p q hpq => ?_
  refine (circleJoins B' B (flip S)).symm ((show circleJoins B B' S ≤
    Setoid.comap Sum.swap (circleJoins B' B (flip S)) from circleJoins_le ?_ fun a b hab =>
      (circleJoins B' B (flip S)).symm (circleJoins_of_link (R := flip S) hab))
    (h (circleJoins_of_link hpq)))
  rintro (a | a) (a' | a') ha <;> exact circleJoins_of_sameCircle ha

variable (M : D.Relabelling D₁) (N : D₂.Relabelling D') {B : Finset (Fin D.numCrossings)}
  {A : Finset (Fin D₂.numCrossings)} {B₁ : Finset (Fin D₁.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)}
  {R S : MarkedPoint D₁.toUnorientedDiagram → MarkedPoint D₂.toUnorientedDiagram → Prop}

/-- Links that join the same circles do so pulled back along relabellings. -/
theorem circleJoins_pulled_congr (hB : B₁ = B.image M.crossing) (hB' : B' = A.image N.crossing)
    (h : circleJoins B₁ A R = circleJoins B₁ A S) :
    circleJoins B B' (fun p q => ∃ q₀, R (M.point p) q₀ ∧ q = N.point q₀) =
      circleJoins B B' (fun p q => ∃ q₀, S (M.point p) q₀ ∧ q = N.point q₀) := by
  subst hB
  subst hB'
  suffices ∀ R S, circleJoins (B.image M.crossing) A R ≤ circleJoins (B.image M.crossing) A S →
      circleJoins B (A.image N.crossing) (fun p q => ∃ q₀, R (M.point p) q₀ ∧ q = N.point q₀) ≤
        circleJoins B (A.image N.crossing) (fun p q => ∃ q₀, S (M.point p) q₀ ∧ q = N.point q₀) from
    le_antisymm (this R S h.le) (this S R h.ge)
  intro R S h
  refine circleJoins_le (fun _ _ => circleJoins_of_sameCircle) ?_
  rintro p q ⟨q₀, hR, rfl⟩
  have hle : circleJoins (B.image M.crossing) A S ≤ Setoid.comap
      (Sum.map M.inverse.point N.point)
      (circleJoins B (A.image N.crossing)
        (fun p q => ∃ q₀, S (M.point p) q₀ ∧ q = N.point q₀)) := by
    refine circleJoins_le ?_ fun a b hab => circleJoins_of_link
      ⟨b, (M.point_point_inverse a).symm ▸ hab, rfl⟩
    rintro (a | a) (a' | a') ha
    · refine circleJoins_of_sameCircle ((M.markedCircle_iff B _ _).1 ?_)
      rw [M.point_point_inverse, M.point_point_inverse]
      exact ha
    · exact ha.elim
    · exact ha.elim
    · exact circleJoins_of_sameCircle ((N.markedCircle_iff A a a').2 ha)
  have := hle (h (circleJoins_of_link hR))
  exact (M.point_inverse_point p) ▸ this

variable {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}

/-- **Links pulled back that join the same circles span the same surface.** -/
theorem linkEntry_pulledLink_congr (hB : B₁ = B.image M.crossing)
    (hB' : B' = A.image N.crossing) (h : circleJoins B₁ A R = circleJoins B₁ A S)
    {P : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
    (hP : ∀ p q, (∃ q₀, S (M.point p) q₀ ∧ q = N.point q₀) ↔ P p q) :
    linkEntry ℤ hD hD' B B' (pulledLink M N (some R)) = linkEntry ℤ hD hD' B B' (some P) :=
  (linkEntry_congr_circleJoins ℤ (circleJoins_pulled_congr M N hB hB' h)).trans
    (congrArg (fun z => linkEntry ℤ hD hD' B B' (some z))
      (funext fun p => funext fun q => propext (hP p q)))

/-- **Links of mirror images turned upside down and pulled back that join the same circles span
the same surface.** -/
theorem linkEntry_pulledLink_mirror_congr (hB : B₁ = B.image M.crossing)
    (hB' : B' = A.image N.crossing)
    {R : MarkedPoint D₂.mirror.toUnorientedDiagram → MarkedPoint D₁.mirror.toUnorientedDiagram →
      Prop}
    {S : MarkedPoint D₂.toUnorientedDiagram → MarkedPoint D₁.toUnorientedDiagram → Prop}
    (h : circleJoins A B₁ (mirrorLink R) = circleJoins A B₁ S)
    {P : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
    (hP : ∀ p q, (∃ q₀, S q₀ (M.point p) ∧ q = N.point q₀) ↔ P p q) :
    linkEntry ℤ hD hD' B B' (pulledLink M N ((mirrorLinks (some R)).map flip)) =
      linkEntry ℤ hD hD' B B' (some P) :=
  linkEntry_pulledLink_congr M N (R := flip (mirrorLink R)) (S := flip S) hB hB'
    (circleJoins_flip_congr h) hP

end Export

end
