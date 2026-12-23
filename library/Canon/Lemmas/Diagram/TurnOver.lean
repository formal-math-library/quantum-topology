/-
A combinatorial link diagram seen from the other side of the sphere.
-/
import Canon.Lemmas.Diagram.Raw.Relabel
import Canon.Lemmas.LinkPoly.Iso

/-!
# Turning a diagram over

A link diagram on the sphere can be looked at from the other side of the sphere.  The picture is
then reflected, so that the four darts of every crossing are met in the opposite cyclic order, and
every crossing is changed, since the strand that was nearer to the eye is now farther from it.
The link has not moved.

## Main definitions

* `Diagram.PD.turnOver D`: the code of the diagram `D` seen from the other side, the dart `a` of a
  crossing taking the name `-a`.
* `Diagram.PD.turnOverBy D r`: the same diagram with the dart `a` of the crossing `c` taking the
  name `r c - a`.

## Main results

* `Diagram.PD.turnOver_isPlanar_iff`: a code can be drawn on the sphere exactly when the code
  turned over can.
* `Diagram.PD.iso_turnOverBy`: the codes `D.turnOver` and `D.turnOverBy r` differ by a relabelling.
* `Diagram.PD.turnOver_numCircles`, `Diagram.PD.turnOver_numComponents`,
  `LinkPoly.kauffmanBracket_turnOver`: every state of the diagram turned over has the same number
  of circles, and the diagram turned over has the same number of components and the same Kauffman
  bracket.
-/

namespace Diagram

/-- A permutation and its inverse have the same number of cycles. -/
theorem numCycles_inv {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    numCycles σ⁻¹ = numCycles σ := by
  rw [numCycles_eq_natCard_sameCycle, numCycles_eq_natCard_sameCycle]
  have h : Equiv.Perm.SameCycle.setoid σ⁻¹ = Equiv.Perm.SameCycle.setoid σ :=
    Setoid.ext fun a b => Equiv.Perm.sameCycle_inv
  rw [h]

namespace PD

/-- The arcs of a diagram seen from the other side of the sphere, the dart `a` of every crossing
taking the name `-a`, are again the arcs of a diagram on the sphere: the faces are the same,
walked round in the opposite direction. -/
theorem isPlanarPairing_turnOver (D : PD) :
    IsPlanarPairing fun d : D.Dart => ((D.edge (d.1, -d.2)).1, -(D.edge (d.1, -d.2)).2) :=
  ⟨fun d => by simp [D.edge_edge],
    planar_of_anticonj D.edge_edge _
      ⟨fun d => (d.1, -d.2), fun d => (d.1, -d.2), fun d => by simp, fun d => by simp⟩
      (Equiv.refl _) (fun _ => rfl) (fun d => Prod.ext rfl (neg_add' d.2 1))
      (fun d => by simp) ((isPlanarPairing_iff D.edge_edge).1 D.planar.out)⟩

/-- The code of a diagram seen from the other side of the sphere: the cyclic order of the darts
at every crossing is reversed and every crossing is changed. -/
abbrev turnOver (D : PD) : PD where
  numCrossings := D.numCrossings
  edge d := ((D.edge (d.1, -d.2)).1, -(D.edge (d.1, -d.2)).2)
  edge_edge d := by simp [D.edge_edge]
  edge_ne d := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    exact D.edge_ne (d.1, -d.2) (Prod.ext h1 (by simpa using congrArg Neg.neg h2))
  isOver d := !D.isOver (d.1, -d.2)
  isOver_rot c i := by
    have h := D.isOver_sub_one c (-i)
    rw [show -(i + 1) = -i - 1 by ring, h, Bool.not_not]
  loops := D.loops
  planar := ⟨D.isPlanarPairing_turnOver⟩

/-- Turning a diagram over twice gives the diagram back. -/
theorem turnOver_turnOver (D : PD) : D.turnOver.turnOver = D := by
  obtain ⟨n, E, h1, h2, o, h3, l⟩ := D
  simp [turnOver]

/-- The faces of the diagram turned over are the faces of the diagram, walked round in the
opposite direction. -/
theorem turnOver_numFaces (D : PD) : D.turnOver.numFaces = D.numFaces := by
  unfold numFaces
  rw [← numCycles_inv (D.rotPerm * D.edgePerm)]
  let f : D.Dart ≃ D.turnOver.Dart :=
    { toFun := fun d => ((D.edge d).1, -(D.edge d).2)
      invFun := fun d => D.edge (d.1, -d.2)
      left_inv := fun d => by simp [D.edge_edge]
      right_inv := fun d => by simp [D.edge_edge] }
  refine (numCycles_eq_of_conj f _ _ fun d => ?_).symm
  have h1 : (D.rotPerm * D.edgePerm)⁻¹ d = D.edge (d.1, d.2 - 1) := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    change d = D.rot (D.edge (D.edge (d.1, d.2 - 1)))
    simp [D.edge_edge, rot]
  rw [h1]
  change D.turnOver.rot (D.turnOver.edge ((D.edge d).1, -(D.edge d).2)) =
    ((D.edge (D.edge (d.1, d.2 - 1))).1, -(D.edge (D.edge (d.1, d.2 - 1))).2)
  simp only [turnOver, rot, neg_neg, Prod.mk.eta, D.edge_edge]
  exact Prod.ext rfl (by ring)

/-- The crossings joined by an arc to a given crossing are not affected by turning the diagram
over. -/
theorem turnOver_image_edge (D : PD) (c : D.Crossing) :
    (Finset.univ.image fun i => (D.turnOver.edge (c, i)).1) =
      Finset.univ.image fun i => (D.edge (c, i)).1 := by
  have h : (Finset.univ.image (Neg.neg : ZMod 4 → ZMod 4)).image
      (fun i => (D.edge (c, i)).1) = Finset.univ.image fun i => (D.edge (c, i)).1 := by
    rw [Finset.image_univ_of_surjective neg_surjective]
  rw [Finset.image_image] at h
  exact h

/-- The crossings reachable from a crossing along at most `k` arcs are not affected by turning the
diagram over. -/
theorem turnOver_ball (D : PD) (c : D.Crossing) (k : ℕ) : D.turnOver.ball c k = D.ball c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ball.eq_2, ball.eq_2, ih]
    congr 1
    exact Finset.biUnion_congr rfl fun c' _ => D.turnOver_image_edge c'

/-- Turning a diagram over keeps the number of its connected pieces. -/
theorem turnOver_numPieces (D : PD) : D.turnOver.numPieces = D.numPieces := by
  unfold numPieces
  congr 1
  exact Finset.image_congr fun c _ => D.turnOver_ball c D.numCrossings

/-- A code can be drawn on the sphere exactly when the code turned over can. -/
theorem turnOver_isPlanar_iff (D : PD) : D.turnOver.IsPlanar ↔ D.IsPlanar := by
  unfold IsPlanar
  rw [turnOver_numFaces, turnOver_numPieces]

/-- The arcs of a diagram seen from the other side of the sphere, the dart `a` of the crossing
`c` taking the name `r c - a`, are again the arcs of a diagram on the sphere: they are the arcs
of the diagram turned over, with the darts renamed. -/
theorem isPlanarPairing_turnOverBy (D : PD) (r : D.Crossing → ZMod 4) :
    IsPlanarPairing fun d : D.Dart => ((D.edge (d.1, r d.1 - d.2)).1,
      r (D.edge (d.1, r d.1 - d.2)).1 - (D.edge (d.1, r d.1 - d.2)).2) :=
  ⟨fun d => by simp [D.edge_edge],
    planar_of_relabel D.turnOver.edge_edge _ (Equiv.refl _) r (fun c i => by
      have h0 : r c - (i + r c) = -i := by ring
      change ((D.edge (c, r c - (i + r c))).1,
        r (D.edge (c, r c - (i + r c))).1 - (D.edge (c, r c - (i + r c))).2) =
        ((D.edge (c, -i)).1, -(D.edge (c, -i)).2 + r (D.edge (c, -i)).1)
      rw [h0, sub_eq_neg_add])
      ((isPlanarPairing_iff D.turnOver.edge_edge).1 D.turnOver.planar.out)⟩

/-- The code of a diagram seen from the other side of the sphere, with the names of the darts
chosen differently: the dart `a` of the crossing `c` of `D` becomes the dart `r c - a`. -/
abbrev turnOverBy (D : PD) (r : D.Crossing → ZMod 4) : PD where
  numCrossings := D.numCrossings
  edge d := ((D.edge (d.1, r d.1 - d.2)).1,
    r (D.edge (d.1, r d.1 - d.2)).1 - (D.edge (d.1, r d.1 - d.2)).2)
  edge_edge d := by simp [D.edge_edge]
  edge_ne d := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rw [h1] at h2
    exact D.edge_ne (d.1, r d.1 - d.2)
      (Prod.ext h1 ((sub_sub_cancel (r d.1) _).symm.trans (congrArg (fun t => r d.1 - t) h2)))
  isOver d := !D.isOver (d.1, r d.1 - d.2)
  isOver_rot c i := by
    have h := D.isOver_sub_one c (r c - i)
    rw [show r c - (i + 1) = r c - i - 1 by ring, h, Bool.not_not]
  loops := D.loops
  planar := ⟨D.isPlanarPairing_turnOverBy r⟩

/-- The two codes of a diagram turned over differ by a relabelling. -/
theorem isIsoVia_turnOverBy (D : PD) (r : D.Crossing → ZMod 4) :
    D.turnOver.IsIsoVia (D.turnOverBy r) (Equiv.refl _) r := by
  refine ⟨rfl, fun c i => ?_, fun c i => ?_⟩
  · have h0 : r c - (i + r c) = -i := by ring
    change ((D.edge (c, r c - (i + r c))).1,
      r (D.edge (c, r c - (i + r c))).1 - (D.edge (c, r c - (i + r c))).2) =
      ((D.edge (c, -i)).1, -(D.edge (c, -i)).2 + r (D.edge (c, -i)).1)
    rw [h0, sub_eq_neg_add]
  · have h0 : r c - (i + r c) = -i := by ring
    change (!D.isOver (c, r c - (i + r c))) = !D.isOver (c, -i)
    rw [h0]

/-- The two codes of a diagram turned over differ by a relabelling. -/
theorem iso_turnOverBy (D : PD) (r : D.Crossing → ZMod 4) : D.turnOver.Iso (D.turnOverBy r) :=
  (iso_iff _ _).2 ⟨_, _, D.isIsoVia_turnOverBy r⟩

/-- A code can be drawn on the sphere exactly when the code turned over can, whatever the names
of the darts. -/
theorem turnOverBy_isPlanar_iff (D : PD) (r : D.Crossing → ZMod 4) :
    (D.turnOverBy r).IsPlanar ↔ D.IsPlanar := by
  rw [← (D.isIsoVia_turnOverBy r).isPlanar_iff, turnOver_isPlanar_iff]

/-! ### Circles of states, components and the Kauffman bracket -/

/-- The reflection of the darts that turns a diagram over. -/
def turnOverDart (D : PD) : D.Dart ≃ D.turnOver.Dart where
  toFun d := (d.1, -d.2)
  invFun d := (d.1, -d.2)
  left_inv d := by simp
  right_inv d := by simp

/-- Turning a diagram over carries arcs to arcs. -/
theorem turnOver_edge_turnOverDart (D : PD) (d : D.Dart) :
    D.turnOver.edge (D.turnOverDart d) = D.turnOverDart (D.edge d) := by
  simp [turnOverDart]

/-- Turning a diagram over carries the smoothing of a state to the smoothing of the same state:
the picture is reflected and the crossings are changed, so an `A`-smoothing stays an
`A`-smoothing. -/
theorem turnOver_smooth_turnOverDart (D : PD) (s : D.State) (d : D.Dart) :
    D.turnOver.smooth s (D.turnOverDart d) = D.turnOverDart (D.smooth s d) := by
  obtain ⟨x, a⟩ := d
  have h1 : -a + 1 = -(a - 1) := by ring
  have h2 : -a - 1 = -(a + 1) := by ring
  by_cases h : D.isOver (x, a) = s x
  · simp [smooth, turnOverDart, h, h2]
  · have h' : (!D.isOver (x, a)) = s x := by
      revert h
      cases D.isOver (x, a) <;> cases s x <;> simp
    simp [smooth, turnOverDart, h, h', h1]

/-- A state of the diagram turned over has as many circles as the same state of the diagram. -/
theorem turnOver_numCircles (D : PD) (s : D.State) : D.turnOver.numCircles s = D.numCircles s := by
  unfold numCircles
  congr 2
  refine (numCycles_eq_of_conj D.turnOverDart _ _ fun d => ?_).symm
  change D.turnOver.smooth s (D.turnOver.edge (D.turnOverDart d)) =
    D.turnOverDart (D.smooth s (D.edge d))
  rw [turnOver_edge_turnOverDart, turnOver_smooth_turnOverDart]

/-- The diagram turned over has as many components as the diagram. -/
theorem turnOver_numComponents (D : PD) : D.turnOver.numComponentsB = D.numComponentsB := by
  unfold numComponentsB
  congr 2
  refine (numCycles_eq_of_conj D.turnOverDart _ _ fun d => ?_).symm
  change D.turnOver.opp (D.turnOver.edge (D.turnOverDart d)) = D.turnOverDart (D.opp (D.edge d))
  rw [turnOver_edge_turnOverDart]
  simp only [opp, turnOverDart, Equiv.coe_fn_mk]
  exact Prod.ext rfl (by ring_nf; rw [show (-2 : ZMod 4) = 2 by decide])

end PD

end Diagram

namespace LinkPoly

open Diagram

/-- A diagram seen from the other side of the sphere has the same Kauffman bracket. -/
theorem kauffmanBracket_turnOver (D : PD) : kauffmanBracket D.turnOver = kauffmanBracket D := by
  unfold kauffmanBracket bracketAt
  exact Finset.sum_congr rfl fun s _ => by rw [PD.turnOver_numCircles]

/-- A diagram seen from the other side of the sphere has the same Kauffman bracket, whatever the
names of the darts. -/
theorem kauffmanBracket_turnOverBy (D : PD) (r : D.Crossing → ZMod 4) :
    kauffmanBracket (D.turnOverBy r) = kauffmanBracket D :=
  (kauffmanBracket_eq_of_isIsoVia (D.isIsoVia_turnOverBy r)).symm.trans (kauffmanBracket_turnOver D)

end LinkPoly
