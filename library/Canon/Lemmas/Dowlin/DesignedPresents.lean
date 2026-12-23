/-
The designed grid of a braid word presents the knot of the word.
-/
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Dowlin.DesignedGrid.Word
import Canon.Lemmas.Grid.PresentationExists
import Canon.Lemmas.Grid.Torsion.BlockNormalForm
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror

/-!
# The knot of the designed grid of a braid word

The crossings read off the designed grid of the word `w` are a half twist, the letters of `w`
and the half twist undone (`Grid.BraidGrid.braidLetters_diagram`).  Its braid is therefore
conjugate to the braid of `w`, and a knot with a grid diagram has the designed grid of the braid
word of that diagram as a grid diagram too.

## Main results

* `Grid.BraidGrid.markovEquiv_diagram`: the braid of the designed grid is Markov equivalent to
  the braid of the word.
* `Grid.BraidGrid.presents_diagram_braidWord`: the designed grid of the braid word of a grid
  diagram of a knot is a grid diagram of that knot.
* `Grid.BraidGrid.exists_designed_mirror`: every knot of the 3-sphere has a braid word whose
  designed grid presents the mirror image, the closure diagram of the word with all signs changed
  being a diagram of the knot.
-/

open scoped Manifold

namespace Grid

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The crossings at the right undo those at the left. -/
theorem untwist_eq (m : ℕ) : untwist m = ((twist m).map fun l => (l.1, !l.2)).reverse := by
  rw [twist, untwist, List.map_flatMap, List.reverse_flatMap]
  refine congrArg (List.flatMap · _) (funext fun k => ?_)
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp at h₁
  simp
  omega

/-- The braid of the designed grid is conjugate to the braid of the word. -/
theorem markovEquiv_diagram :
    Braid.MarkovEquiv ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w)⟩
      ⟨(diagram w (crossings w)).braidStrands,
        Braid.BraidGroup.mk _ (FreeGroup.mk (diagram w (crossings w)).braidWord)⟩ := by
  set u : List (Fin (m - 1) × Bool) := finWord m (twist m) with hu
  have hrev : finWord m ((twist m).map fun l => (l.1, !l.2)).reverse =
      FreeGroup.invRev u := by
    simp only [hu, finWord, FreeGroup.invRev, List.filterMap_reverse, List.filterMap_map,
      List.map_filterMap]
    refine congrArg List.reverse (List.filterMap_congr fun l _ => ?_)
    simp only [Function.comp_apply]
    split_ifs <;> rfl
  have hid : finWord m (w.map fun l => (l.1.val, l.2)) = w := by
    rw [finWord, List.filterMap_map]
    refine (List.filterMap_congr fun l _ => ?_).trans List.filterMap_some
    simp [l.1.isLt]
  have hword : (⟨(diagram w (crossings w)).braidStrands,
      Braid.BraidGroup.mk _ (FreeGroup.mk (diagram w (crossings w)).braidWord)⟩ :
        (k : ℕ) × Braid.BraidGroup k) =
      ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk (u ++ w ++ FreeGroup.invRev u))⟩ := by
    change (⟨_, Braid.BraidGroup.mk _ (FreeGroup.mk (finWord
      (diagram w (crossings w)).braidStrands (diagram w (crossings w)).braidLetters))⟩ :
        (k : ℕ) × Braid.BraidGroup k) = _
    rw [braidStrands_diagram, braidLetters_diagram, untwist_eq, Events.finWord_append, Events.finWord_append,
      hid, hrev, hu]
  rw [hword]
  refine Relation.EqvGen.rel _ _ (Or.inl ⟨(Braid.BraidGroup.mk m (FreeGroup.mk u))⁻¹, ?_⟩)
  rw [inv_inv, ← map_inv, ← map_mul, ← map_mul, FreeGroup.inv_mk, FreeGroup.mul_mk,
    FreeGroup.mul_mk]

/-- The designed grid of the braid word of a grid diagram of a knot, with every block showing its
crossing, is a grid diagram of the knot. -/
theorem presents_diagram_braidWord {n : ℕ} {G : Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hG : G.Presents K) :
    (diagram G.braidWord (crossings G.braidWord)).Presents K := by
  obtain ⟨start, hs⟩ := Diagram.presents_iff_exists_presentsAt.1 hG
  have he : ![start 0] = start := funext fun i => by
    rw [Subsingleton.elim i 0]
    rfl
  have hpos : 0 < size G.braidWord := by
    have := G.braidStrands_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (start 0).isLt)
    rw [size]
    omega
  exact Diagram.presents_iff_exists_presentsAt.2
    ⟨_, Diagram.PresentsAt.exists_of_markovEquiv (he ▸ hs) (markovEquiv_diagram _) ⟨0, hpos⟩⟩

/-- **A designed grid for the mirror image of every knot.**  Every knot of the 3-sphere has a
braid word whose designed grid, every block showing its crossing, is a grid diagram of the mirror
image of the knot, while the closure diagram of the word with all signs changed is a diagram of
the knot. -/
theorem exists_designed_mirror
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
      (Braid.closureDiagram (w.map fun a => (a.1, !a.2))).IsDiagramOfSphere
          (Braid.closureOrientation (w.map fun a => (a.1, !a.2))) K ∧
        (diagram w (crossings w)).Presents K.sphereMirror := by
  obtain ⟨n, G, -, hG⟩ := Diagram.exists_presents_of_smooth le_rfl K.sphereMirror
  refine ⟨G.braidStrands, G.braidWord, ?_, presents_diagram_braidWord hG⟩
  obtain ⟨start, L, hL, hiso⟩ := hG
  obtain ⟨C, hC, hLC⟩ := G.exists_isClosedBraid_isotopic L start hL
  have h := LinkPoly.MortonCromwell.isotopic_sphereMirror
    (hiso.symm.trans (Knot.Link.isotopic_toSphere_iff.2 hLC))
  rw [LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq,
    ← LinkPoly.MortonCromwell.toSphere_mirror] at h
  exact ⟨C.mirror, h, hC.mirror.isDiagramOf⟩

end BraidGrid

end Grid
