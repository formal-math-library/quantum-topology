/-
The reading of a closed network labelled by `R` and `Q`: a pairing with face potentials.
-/
import Canon.Lemmas.BMWPlanar.Reader
import Canon.Lemmas.BMWPlanar.ReaderFlow
import Canon.Lemmas.Diagram.Raw.Flows

/-!
# The reading of a closed network

The reader of `Canon/PlanarAlgebra/BMW/LinkReading.lean` follows the strings of a list of slices
and records the pairs of end points of boxes that they join.  This file states what is true of
the reading of a closed network, that is of a valid list of slices without boundary points, with
no names and no strand states left in the statements:

* `PlanarAlgebraB.BMW.partner_partner_of_valid`, `PlanarAlgebraB.BMW.partner_ne_of_valid`: the
  pairs of the reading pair up the end points of the boxes;
* `PlanarAlgebraB.BMW.exists_flow_potential_of_valid`: every integer flow on this pairing has a
  rational face potential;
* `PlanarAlgebraB.BMW.faceCount_partner_of_valid`: hence the pairing satisfies Euler's formula
  for the sphere (`Diagram.faceCount_eq_of_flows`);
* `PlanarAlgebraB.BMW.isPlanarPairing_partner_of_valid`: the pairing can be drawn on the sphere.

Together these are the facts that make the reading the code of a link diagram: an involution
without fixed points of the darts of the crossings, drawn on the sphere.
-/

namespace PlanarAlgebraB

namespace BMW

open Model

/-- The slices of a list named by the numbers from `N` on have admissible names. -/
theorem Model.admissible_nameFrom (N : ℕ) (w : List (Slice Label)) : Admissible (nameFrom N w) :=
  admissible_of_nodup_key (nodup_filterMap_key (by
    rw [map_fst_nameFrom]; exact List.nodup_range'))

/-- The reading of a closed network has the arcs of the strand state of the network with its
slices named by the numbers from `0` on. -/
theorem Model.reads_of_valid {s : Bool} {w : List (Slice Label)} (h : Valid s 0 w 0) :
    Reads (boxNames (nameFrom 0 w)) (w.foldl readSlice ([], [], 0, [], 0))
      (runWord (nameFrom 0 w) init) := by
  have hv : Valid s 0 ((nameFrom 0 w).map Prod.snd) 0 := by rw [map_snd_nameFrom]; exact h
  have hr := reads_foldl_readSlice (admissible_nameFrom 0 w) hv
  rwa [map_snd_nameFrom] at hr

/-- **The pairs read off a closed network form an involution** of the end points of its
boxes. -/
theorem partner_partner_of_valid {s : Bool} {w : List (Slice Label)} (h : Valid s 0 w 0)
    (d : Fin (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length × ZMod 4) :
    partner (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length
      (w.foldl readSlice ([], [], 0, [], 0)).2.1
      (partner (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length
        (w.foldl readSlice ([], [], 0, [], 0)).2.1 d) = d :=
  (reads_of_valid h).partner_partner d

/-- **No end point of a box of a closed network is its own partner** in the pairs read off the
network. -/
theorem partner_ne_of_valid {s : Bool} {w : List (Slice Label)} (h : Valid s 0 w 0)
    (d : Fin (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length × ZMod 4) :
    partner (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length
      (w.foldl readSlice ([], [], 0, [], 0)).2.1 d ≠ d :=
  (reads_of_valid h).partner_ne d

/-- **Every flow on the pairs read off a closed network has a face potential.**  An integer
function `z` on the end points of the boxes that changes sign from each end point to its partner
and whose four values at each box add up to zero is of the form `z d = g d - g (partner d)`, for
a rational function `g` that takes the same value at an end point and at the end point that
follows its partner around the box there.  In terms of diagram codes: the code with the arcs of
the reading is planar. -/
theorem exists_flow_potential_of_valid {s : Bool} {w : List (Slice Label)} (h : Valid s 0 w 0)
    (z : Fin (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length × ZMod 4 → ℤ)
    (hz : ∀ d, z (partner (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length
      (w.foldl readSlice ([], [], 0, [], 0)).2.1 d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) :
    ∃ g : Fin (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length × ZMod 4 → ℚ,
      (∀ d, g ((partner (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length
          (w.foldl readSlice ([], [], 0, [], 0)).2.1 d).1,
        (partner (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length
          (w.foldl readSlice ([], [], 0, [], 0)).2.1 d).2 + 1) = g d) ∧
      ∀ d, (z d : ℚ) = g d - g (partner (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length
        (w.foldl readSlice ([], [], 0, [], 0)).2.1 d) :=
  exists_flow_potential (admissible_nameFrom 0 w) (reads_of_valid h).num (reads_of_valid h).edge
    z hz hc

/-- **The pairs read off a closed network satisfy Euler's formula for the sphere**: with `n`
boxes they cut out two more faces than `n` for each connected piece of the network that has a
box.  So the reading is the code of a link diagram on the sphere. -/
theorem faceCount_partner_of_valid {s : Bool} {w : List (Slice Label)} (h : Valid s 0 w 0) :
    Diagram.faceCount
        (partner (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length
          (w.foldl readSlice ([], [], 0, [], 0)).2.1)
        (partner_partner_of_valid h) =
      (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length +
        2 * Diagram.pieceCount
          (partner (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length
            (w.foldl readSlice ([], [], 0, [], 0)).2.1) :=
  Diagram.faceCount_eq_of_flows _ _ (partner_ne_of_valid h) (exists_flow_potential_of_valid h)

/-- **The pairs read off a closed network can be drawn on the sphere**: they form an involution
of the end points of the boxes that satisfies Euler's formula for the sphere. -/
theorem isPlanarPairing_partner_of_valid {s : Bool} {w : List (Slice Label)}
    (h : Valid s 0 w 0) :
    Diagram.IsPlanarPairing
      (partner (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length
        (w.foldl readSlice ([], [], 0, [], 0)).2.1) :=
  ⟨partner_partner_of_valid h, faceCount_partner_of_valid h⟩

end BMW

end PlanarAlgebraB
