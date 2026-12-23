/-
The darts on the sides of the grids of a blackboard cable.
-/
import Canon.Diagram.Cable

/-!
# The sides of the grids of a cable

On a side of the grid of crossings that replaces a crossing of a diagram, the darts at the
positions `p`, counted counterclockwise, are `Diagram.PD.cableEntry D m d p`.  From the dart
after the one at `p`, counterclockwise at its crossing, an arc of the grid runs to the dart
before the one at `p + 1`, and neither of its two ends lies on a side of a grid.

## Main definitions and results

* `Diagram.PD.cableDart`: the dart of the cable with a given triple.
* `Diagram.PD.cableEntry_inj`: a dart lies at one position of one side only.
* `Diagram.PD.cable_edge_cableDart`: the arcs of the cable on triples.
-/

namespace Diagram

namespace PD

variable (D : PD) (m : D.Component → ℕ)

/-- The dart of the cable at a crossing given by its triple. -/
def cableDart (x : (D.Crossing × ℕ × ℕ) × ZMod 4) (h : D.CableValid m x.1) :
    (D.cable m).Dart :=
  ((D.cableCode m).symm ⟨x.1.1, ⟨x.1.2.1, h.1⟩, ⟨x.1.2.2, h.2⟩⟩, x.2)

variable {D m}

/-- The triple of a cable dart is the given one. -/
theorem cableTriple_cableDart (x : (D.Crossing × ℕ × ℕ) × ZMod 4) (h : D.CableValid m x.1) :
    D.cableTriple m (D.cableDart m x h).1 = x.1 := by
  rw [cableDart, cableTriple, Equiv.apply_symm_apply]

/-- Cable darts with equal triples are equal. -/
theorem cableDart_inj {x y : (D.Crossing × ℕ × ℕ) × ZMod 4} {hx : D.CableValid m x.1}
    {hy : D.CableValid m y.1} : D.cableDart m x hx = D.cableDart m y hy ↔ x = y := by
  refine ⟨fun h => Prod.ext ?_ (congrArg Prod.snd h :), fun h => by subst h; rfl⟩
  rw [← cableTriple_cableDart x hx, ← cableTriple_cableDart y hy, h]

/-- The arcs of the cable, on darts given by triples. -/
theorem cable_edge_cableDart (x : (D.Crossing × ℕ × ℕ) × ZMod 4) (h : D.CableValid m x.1) :
    (D.cable m).edge (D.cableDart m x h) =
      D.cableDart m (D.cableEdge m x) (D.cableEdge_valid m x h) := by
  have e : ((D.cableTriple m (D.cableDart m x h).1, (D.cableDart m x h).2) :
      (D.Crossing × ℕ × ℕ) × ZMod 4) = x := Prod.ext (cableTriple_cableDart x h) rfl
  refine Prod.ext (D.cableTriple_injective m ?_) (congrArg (fun y => (D.cableEdge m y).2) e)
  change D.cableTriple m (D.cableLabel m _ (D.cableEdge m _).1) = _
  rw [e, D.cableTriple_cableLabel m _ _ (D.cableEdge_valid m x h), cableTriple_cableDart]

/-- The four residues modulo four. -/
private theorem four_cases : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

/-- A dart lies at one position of one side of one grid only. -/
theorem cableEntry_inj {d d' : D.Dart} {p p' : ℕ} (hp : p < D.strandMult m d)
    (hp' : p' < D.strandMult m d') (h : D.cableEntry m d p = D.cableEntry m d' p') :
    d = d' ∧ p = p' := by
  have hd : d = d' := Prod.ext
    (by simpa [cableEntry_fst] using congrArg (fun x => x.1.1) h)
    (by simpa [cableEntry_snd] using congrArg Prod.snd h)
  subst hd
  refine ⟨rfl, ?_⟩
  obtain ⟨c, i⟩ := d
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  rcases four_cases i with rfl | rfl | rfl | rfl <;>
    simp [cableEntry, show (1 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 0 by decide,
      show (2 : ZMod 4) ≠ 1 by decide,
      show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
      show (3 : ZMod 4) ≠ 2 by decide] at h <;> omega

/-- The arc from the dart after a position on a side leads to the dart before the next position. -/
theorem cableEdge_side {d : D.Dart} {p : ℕ} (hd : D.InCable m d.1)
    (hp : p + 1 < D.strandMult m d) :
    D.cableEdge m ((D.cableEntry m d p).1, d.2 + 1) = ((D.cableEntry m d (p + 1)).1, d.2 - 1) := by
  obtain ⟨c, i⟩ := d
  obtain ⟨h0, h1⟩ := hd
  dsimp only at h0 h1
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  rcases four_cases i with rfl | rfl | rfl | rfl
  · rw [show (0 : ZMod 4) + 1 = 1 by decide, show (0 : ZMod 4) - 1 = 3 by decide]
    simp [cableEntry, cableEdge, show (1 : ZMod 4) ≠ 0 by decide, hp]
  · rw [show (1 : ZMod 4) + 1 = 2 by decide, show (1 : ZMod 4) - 1 = 0 by decide]
    simp [cableEntry, cableEdge, show (1 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 0 by decide,
      show (2 : ZMod 4) ≠ 1 by decide, hp]
  · rw [show (2 : ZMod 4) + 1 = 3 by decide, show (2 : ZMod 4) - 1 = 1 by decide]
    simp [cableEntry, cableEdge, show (2 : ZMod 4) ≠ 0 by decide,
      show (2 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 0 by decide,
      show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide]
    split_ifs
    · simp only [Prod.mk.injEq, true_and, and_true]
      omega
    · omega
  · rw [show (3 : ZMod 4) + 1 = 0 by decide, show (3 : ZMod 4) - 1 = 2 by decide]
    simp [cableEntry, cableEdge, show (3 : ZMod 4) ≠ 0 by decide,
      show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide]
    split_ifs
    · simp only [Prod.mk.injEq, true_and, and_true]
      omega
    · omega

/-- The two ends of such an arc are on no side of a grid. -/
theorem cableEntry_ne_side {d d' : D.Dart} {p p' : ℕ} (hd : D.InCable m d.1)
    (hp : p + 1 < D.strandMult m d) (hp' : p' < D.strandMult m d') :
    D.cableEntry m d' p' ≠ ((D.cableEntry m d p).1, d.2 + 1) ∧
      D.cableEntry m d' p' ≠ ((D.cableEntry m d (p + 1)).1, d.2 - 1) := by
  obtain ⟨c, i⟩ := d
  obtain ⟨c', i'⟩ := d'
  obtain ⟨h0, h1⟩ := hd
  dsimp only at h0 h1
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  constructor <;> intro h
  · obtain rfl : c' = c := by simpa [cableEntry_fst] using congrArg (fun x => x.1.1) h
    obtain rfl : i' = i + 1 := by simpa only [cableEntry_snd] using congrArg Prod.snd h
    rcases four_cases i with rfl | rfl | rfl | rfl <;>
      simp [cableEntry, show (1 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 0 by decide,
        show (2 : ZMod 4) ≠ 1 by decide,
        show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
        show (3 : ZMod 4) ≠ 2 by decide, show (0 : ZMod 4) + 1 = 1 by decide,
        show (1 : ZMod 4) + 1 = 2 by decide, show (2 : ZMod 4) + 1 = 3 by decide,
        show (3 : ZMod 4) + 1 = 0 by decide] at h hp hp' <;> omega
  · obtain rfl : c' = c := by simpa [cableEntry_fst] using congrArg (fun x => x.1.1) h
    obtain rfl : i' = i - 1 := by simpa only [cableEntry_snd] using congrArg Prod.snd h
    rcases four_cases i with rfl | rfl | rfl | rfl <;>
      simp [cableEntry, show (1 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 0 by decide,
        show (2 : ZMod 4) ≠ 1 by decide,
        show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
        show (3 : ZMod 4) ≠ 2 by decide, show (0 : ZMod 4) - 1 = 3 by decide,
        show (2 : ZMod 4) - 1 = 1 by decide,
        show (3 : ZMod 4) - 1 = 2 by decide] at h hp hp' <;> omega

end PD

end Diagram
