/-
The picture of a cross from that of a theta.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.CrossMove.Twist

/-!
# The picture of a cross

The three arcs of a cross are those of a theta with two strands exchanged in their layers below
the finger `1`.  The exchange keeps the cones, so a picture in the used part of the theta gives one
in that of the cross, with the coordinates of the face at the finger `1` twisted by the exchange.

## Main definitions

* `Geometry.SimplicialComplex.ShadowPicture.uncrossedPattern`: the theta in the layers of a cross;
* `Canon.CraneYetter.crossTwist`: what the exchange does to the coordinates at the finger `1`.

## Main results

* `Geometry.SimplicialComplex.ShadowPicture.exists_usedPicture_cross`: the picture;
* `Canon.CraneYetter.crossTwist_slot`: the twist translates the two slots onto each other.
-/

open Set Function
open Canon.CraneYetter

noncomputable section

namespace Canon.CraneYetter

/-- The layers of the columns of a cross. -/
def pairLayer (p : Fin 3) (m : Fin 4) : ℤ :=
  if m = p.castSucc then 1 else if m = p.succ then -1 else 0

theorem isSplitPair_pairLayer (p : Fin 3) : IsSplitPair p (pairLayer p) := by
  revert p; decide

/-- The exchange in a cross in the coordinates along the finger `1`. -/
def crossTwist (p : Fin 3) : ℂ × ℝ → ℂ × ℝ :=
  pairTwist (isSplitPair_pairLayer p)

theorem continuous_crossTwist (p : Fin 3) : Continuous (crossTwist p) :=
  continuous_pairTwist _

/-- The twist is a bijection of the boundary of the cone. -/
theorem bijOn_crossTwist (p : Fin 3) :
    BijOn (crossTwist p) (coneBoundaryModel false) (coneBoundaryModel false) :=
  bijOn_pairTwist _

/-- The twist translates the disc of a slot onto that of the exchanged one. -/
theorem crossTwist_slot (p : Fin 3) (m : Fin 4) {e : ℂ} (he : ‖e‖ ≤ 1) :
    crossTwist p (⟨40 / 3 * ((strandPlace m).1 + tubeRadius * e.re),
        40 / 3 * ((strandPlace m).2 + tubeRadius * e.im)⟩, -1) =
      (⟨40 / 3 * ((strandPlace (Equiv.swap p.castSucc p.succ m)).1 + tubeRadius * e.re),
        40 / 3 * ((strandPlace (Equiv.swap p.castSucc p.succ m)).2 + tubeRadius * e.im)⟩, -1) :=
  pairTwist_slot _ m he

end Canon.CraneYetter

namespace Geometry.SimplicialComplex.ShadowPicture

/-- The theta in the layers of a cross. -/
def uncrossedPattern (high a c : Bool) : BlockPattern where
  endAt := (thetaPattern a c).endAt
  rank := (crossPattern high a c).rank
  layer := (crossPattern high a c).layer
  bijective_endAt := (thetaPattern a c).bijective_endAt
  finger_ne := (thetaPattern a c).finger_ne
  rank_le := (crossPattern high a c).rank_le
  abs_layer_le := (crossPattern high a c).abs_layer_le
  apart := by revert high a c; decide

theorem isPlanarOn_uncrossedPattern (high a c : Bool) :
    (uncrossedPattern high a c).IsPlanarOn {j | j < 3} := by
  simp only [BlockPattern.IsPlanarOn, Set.mem_ofPred_eq]; revert high a c; decide

/-- The lower of the two columns exchanged in a cross. -/
def crossColumn (high c : Bool) : Fin 3 :=
  cond c (cond high 2 1) (cond high 1 0)

private theorem cross_table (high a c : Bool) (j : Fin 10) (hj : j < 3) :
    ∃ m : Fin 4, ((uncrossedPattern high a c).endAt j true = (1, m) ∧
      (crossPattern high a c).endAt j true =
        (1, Equiv.swap (crossColumn high c).castSucc (crossColumn high c).succ m)) ∧
      ((crossPattern high a c).endAt j false = (uncrossedPattern high a c).endAt j false ∧
      ((uncrossedPattern high a c).endAt j false).1 = 0) ∧
      (uncrossedPattern high a c).layer j = pairLayer (crossColumn high c) m := by
  revert hj high a c j; decide

/-- **The picture of a cross**: from one of the theta in its layers, whatever the directions, by a
motion of the sphere fixed far from the finger `1` and above the cones. -/
theorem exists_usedPicture_cross {high a c : Bool} {b : Fin 10 → Bool} {K : Set (Fin 5)}
    {J : Set (Fin 10)} (hJ : ∀ j ∈ J, j < 3) {X : Type*} [TopologicalSpace X] {R : Set X}
    {face : Fin 5 → Set X} {faceCoord : Fin 5 → X → ℂ × ℝ} {rim : Fin 10 → Set X}
    {angle : Fin 10 → X → Circle}
    (P : UsedPicture ((uncrossedPattern high a c).turn b).arcs K J R face faceCoord rim angle) :
    ∃ (P' : UsedPicture ((crossPattern high a c).turn b).arcs K J R face
        (Function.update faceCoord 1 fun y => crossTwist (crossColumn high c) (faceCoord 1 y))
        rim angle) (T : Canon.SphereThree ≃ₜ Canon.SphereThree),
      (∀ y, P'.picture y = T (P.picture y)) ∧
      T Canon.SphereThree.northPole = Canon.SphereThree.northPole ∧
        (∀ q : EuclideanSpace ℝ (Fin 3), 9 ≤ |q 2| ∨ 24 ≤ q 1 →
          T (Canon.toSphereThree q) = Canon.toSphereThree q) ∧
        ∀ j ∈ J, ∃ σ : ℝ → ℝ, ∀ s e, ‖e‖ ≤ 1 →
          ribbonTube (((uncrossedPattern high a c).turn b).arcs.arc j) (s, e) 1 ≤ 383 / 16 →
            T (Canon.toSphereThree (ribbonTube (((uncrossedPattern high a c).turn b).arcs.arc j) (s, e))) =
              Canon.toSphereThree (ribbonTube (((crossPattern high a c).turn b).arcs.arc j) (σ s, e)) := by
  have hp := isSplitPair_pairLayer (crossColumn high c)
  refine exists_usedPicture_move (crossMove hp) (crossMove_keeps hp).1 (crossMove_keeps hp).2
    (fun x => fingerPoint_pairTwist hp x) (fun j hj => ?_) P
  obtain ⟨m, ⟨hu1, hc1⟩, ⟨hc0, hu0⟩, hlayer⟩ := cross_table high a c j (hJ j hj)
  refine shiftsOnto_crossMove hp (m := m) ?_ ?_ ?_ rfl ?_
  · have := endsInColumn_staple _ hu0 hu1
    rwa [hlayer] at this
  · have := endsInColumn_staple (crossPattern high a c) (j := j) (by rw [hc0, hu0]) hc1
    rwa [show (crossPattern high a c).layer j = (uncrossedPattern high a c).layer j from rfl,
      hlayer] at this
  · simp [BlockPattern.staple, hc0]
  · simp [BlockPattern.staple, hc0]

end Geometry.SimplicialComplex.ShadowPicture

end
