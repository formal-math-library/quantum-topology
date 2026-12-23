/-
Mirror images of codes of discs, and codes of discs seen from the other side.
-/
import Canon.JonesUnknot.Proofs.Halves.Disc
import Canon.Lemmas.Diagram.PresentsTurnOver
import Canon.Lemmas.LinkPoly.MortonCromwell.MirrorDiagram

/-!
# Symmetries of codes of discs

If a knot has a diagram that is made up of two discs, its mirror image has the diagram in which all
crossings of both discs are changed.  The knot itself has the diagram that is seen from the other
side of the sphere.

## Main definitions and results

* `RefinedNotions.JonesUnknot.Disc.mirror`: the code with all crossings changed.
* `RefinedNotions.JonesUnknot.Disc.turnOver`: the code of the disc seen from the other side.
* `RefinedNotions.JonesUnknot.draws_mirror_iff`, `RefinedNotions.JonesUnknot.draws_turnOver_iff`: these
  codes draw the mirror image and the same knot.
-/

open Diagram
open scoped Manifold

namespace RefinedNotions.JonesUnknot

namespace Disc

/-- The disc with all its crossings changed. -/
def mirror (A : Disc) : Disc := { A with over := A.over.map not }

/-- The name of a dart when the disc is seen from the other side. -/
def turnedDart (d : ℕ) : ℕ := d / 4 * 4 + (4 - d % 4) % 4

/-- The disc seen from the other side: the darts of each crossing are met in the opposite order, and
each crossing is changed. -/
def turnOver (A : Disc) : Disc where
  size := A.size
  over := A.over.map not
  edges := A.edges.map (Prod.map turnedDart turnedDart)
  rim := (A.rim.map turnedDart).reverse

/-- Seen from the other side twice, a dart has its old name. -/
theorem turnedDart_turnedDart (d : ℕ) : turnedDart (turnedDart d) = d := by
  unfold turnedDart
  omega

/-- The darts of the first crossings are their darts from the other side too. -/
theorem turnedDart_lt {d n : ℕ} (h : d < 4 * n) : turnedDart d < 4 * n := by
  unfold turnedDart
  lia

/-- Changing all crossings twice gives the code back. -/
theorem mirror_mirror (A : Disc) : A.mirror.mirror = A := by
  simp [mirror, Function.comp_def]

/-- Turning a code over twice gives the code back. -/
theorem turnOver_turnOver (A : Disc) : A.turnOver.turnOver = A := by
  simp [turnOver, Function.comp_def, turnedDart_turnedDart, Prod.map]

/-- Changing the crossings keeps the rim. -/
theorem length_rim_mirror (A : Disc) : A.mirror.rim.length = A.rim.length := rfl

/-- Turning a disc over keeps the number of arcs that leave it. -/
theorem length_rim_turnOver (A : Disc) : A.turnOver.rim.length = A.rim.length := by
  simp [turnOver]

/-- The crossings may be changed before or after the rim is turned. -/
theorem mirror_rotate (A : Disc) (p : ℕ) : (A.rotate p).mirror = A.mirror.rotate p := rfl

/-- From the other side the rim is turned the other way round. -/
theorem turnOver_rotate (A : Disc) (p : ℕ) :
    (A.rotate p).turnOver = A.turnOver.rotate (A.rim.length - p % A.rim.length) := by
  simp [turnOver, rotate, List.map_rotate, List.reverse_rotate]

variable {A B : Disc} {P : PD} {φ ψ : ℕ → P.Dart}

/-- Changing the crossings keeps a code well-formed. -/
theorem IsWellFormed.mirror (h : A.IsWellFormed) : A.mirror.IsWellFormed :=
  ⟨by simp [Disc.mirror, h.length_over], h.edge_lt, h.rim_lt⟩

/-- Turning a code over keeps it well-formed. -/
theorem IsWellFormed.turnOver (h : A.IsWellFormed) : A.turnOver.IsWellFormed where
  length_over := by simp [Disc.turnOver, h.length_over]
  edge_lt := List.forall_mem_map.2 fun e he =>
    ⟨turnedDart_lt (h.edge_lt e he).1, turnedDart_lt (h.edge_lt e he).2⟩
  rim_lt := by
    change ∀ d ∈ (A.rim.map turnedDart).reverse, d < 4 * A.size
    simpa using fun d hd => turnedDart_lt (h.rim_lt d hd)

/-- The crossings of a placed code may be changed together with those of the diagram. -/
theorem IsPlaced.mirror (h : A.IsPlaced P φ) : A.mirror.IsPlaced P.mirror φ where
  toIsWellFormed := h.toIsWellFormed.mirror
  injective := h.injective
  turn := h.turn
  isOver c b hb := by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map).symm.trans hb)
    exact congrArg not (h.isOver c a ha)
  edge := h.edge

/-- The place of a dart when the diagram is seen from the other side. -/
def turnedPlace (φ : ℕ → P.Dart) (d : ℕ) : P.turnOver.Dart :=
  ((φ (turnedDart d)).1, -(φ (turnedDart d)).2)

/-- The place of a dart, seen from the other side. -/
theorem turnedPlace_turnedDart (φ : ℕ → P.Dart) (d : ℕ) :
    turnedPlace φ (turnedDart d) = ((φ d).1, -(φ d).2) := by
  rw [turnedPlace, turnedDart_turnedDart]

/-- A placed code may be seen from the other side together with the diagram. -/
theorem IsPlaced.turnOver (h : A.IsPlaced P φ) :
    A.turnOver.IsPlaced P.turnOver (turnedPlace φ) := by
  have h0 : ∀ c, turnedDart (4 * c) = 4 * c := fun c => by unfold turnedDart; omega
  have h1 : ∀ c, ∀ i < 4, turnedDart (4 * c + i) = 4 * c + (4 - i) % 4 := fun c i hi => by
    unfold turnedDart; omega
  refine { toIsWellFormed := h.toIsWellFormed.turnOver, injective := fun c hc c' hc' e => ?_,
           turn := fun c hc i hi => ?_, isOver := fun c b hb => ?_, edge := ?_ }
  · simp only [turnedPlace, h0] at e
    exact h.injective c hc c' hc' e
  · rw [turnedPlace, turnedPlace, h0, h1 c i hi, h.turn c hc _ (Nat.mod_lt _ four_pos)]
    have key : ∀ x : ZMod 4, ∀ i < 4, -(x + ((4 - i) % 4 : ℕ)) = -x + (i : ℕ) := by decide
    exact Prod.ext rfl (key _ i hi)
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map).symm.trans hb)
    have hc : c < A.size := h.length_over ▸ (List.getElem?_eq_some_iff.1 ha).1
    rw [← h.isOver c a ha, turnedPlace, h1 c 1 (by norm_num), h.turn c hc _ (by norm_num),
      h.turn c hc 1 (by norm_num)]
    have key : ∀ x : ZMod 4, -(-(x + ((4 - 1) % 4 : ℕ))) = x + (1 : ℕ) + 1 + 1 := by decide
    change (!P.isOver ((φ (4 * c)).1, -(-((φ (4 * c)).2 + ((4 - 1) % 4 : ℕ))))) = _
    rw [key, P.isOver_rot, P.isOver_rot, Bool.not_not]
  · refine List.forall_mem_map.2 fun e he => ?_
    simp only [Prod.map, turnedPlace_turnedDart, neg_neg, Prod.mk.eta, h.edge e he]

/-- The mirror images of the halves of a diagram are the halves of its mirror image. -/
theorem AreHalves.mirror (h : A.AreHalves B P φ ψ) :
    A.mirror.AreHalves B.mirror P.mirror φ ψ where
  left := h.left.mirror
  right := h.right.mirror
  ne := h.ne
  rim := h.rim
  card := h.card

/-- The halves of a diagram, seen from the other side. -/
theorem AreHalves.turnOver (h : A.AreHalves B P φ ψ) :
    A.turnOver.AreHalves B.turnOver P.turnOver (turnedPlace φ) (turnedPlace ψ) where
  left := h.left.turnOver
  right := h.right.turnOver
  ne c hc c' hc' := by
    have h0 : ∀ c, turnedDart (4 * c) = 4 * c := fun c => by unfold turnedDart; lia
    simpa only [turnedPlace, h0] using h.ne c hc c' hc'
  rim := by
    have hB : B.rim.map ψ = (A.rim.map fun d => P.edge (φ d)).reverse := by
      simpa [Function.comp_def] using h.rim
    have h2 := congrArg (List.map fun d : P.Dart => ((d.1, -d.2) : P.turnOver.Dart)) hB
    simp only [List.map_map, List.map_reverse, Function.comp_def] at h2
    simp only [Disc.turnOver, List.map_reverse, List.map_map, Function.comp_def,
      turnedPlace_turnedDart, neg_neg, Prod.mk.eta, List.reverse_reverse, h2]
  card := h.card

end Disc

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {A B : Disc}

/-- The codes with all crossings changed draw the mirror image. -/
theorem Draws.mirror (h : Draws K A B) : Draws K.sphereMirror A.mirror B.mirror := by
  obtain ⟨P, o, φ, ψ, hP, hAB, hmin⟩ := h
  refine ⟨P.mirror, _, φ, ψ, LinkPoly.MortonCromwell.isDiagramOfSphere_mirror hP, hAB.mirror,
    fun Q q hQ => ?_⟩
  have hQ' := LinkPoly.MortonCromwell.isDiagramOfSphere_mirror hQ
  rw [LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq] at hQ'
  obtain ⟨h1, h2⟩ := hmin Q.mirror _ hQ'
  exact ⟨h1, fun h => ⟨Q.mirror_numPieces ▸ (h2 h).1, (h2 h).2⟩⟩

/-- The codes seen from the other side draw the same knot. -/
theorem Draws.turnOver (h : Draws K A B) : Draws K A.turnOver B.turnOver := by
  obtain ⟨P, o, φ, ψ, ⟨L, hL, hP⟩, hAB, hmin⟩ := h
  exact ⟨P.turnOver, _, _, _, ⟨L, hL, hP.turnOver⟩, hAB.turnOver, hmin⟩

/-- A knot is drawn by two codes exactly when its mirror image is drawn by their mirror images. -/
theorem draws_mirror_iff : Draws K.sphereMirror A.mirror B.mirror ↔ Draws K A B := by
  refine ⟨fun h => ?_, Draws.mirror⟩
  have := h.mirror
  rwa [LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq, A.mirror_mirror, B.mirror_mirror]
    at this

/-- A knot is drawn by two codes exactly when it is drawn by these codes turned over. -/
theorem draws_turnOver_iff : Draws K A.turnOver B.turnOver ↔ Draws K A B := by
  refine ⟨fun h => ?_, Draws.turnOver⟩
  have := h.turnOver
  rwa [A.turnOver_turnOver, B.turnOver_turnOver] at this

end RefinedNotions.JonesUnknot
