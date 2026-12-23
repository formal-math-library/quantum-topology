/-
A designed grid of the mirror image of a knot.
-/
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Dowlin.DesignedGrid.Word
import Canon.Lemmas.Grid.PresentationExists
import Canon.Lemmas.Grid.Torsion.BlockNormalForm
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror

/-!
# Designed grids of mirror images

The crossings read off the designed grid of a braid word are a half twist, the letters of the word
and the half twist undone, so its braid is conjugate to the braid of the word.  A grid diagram of
the mirror image of a knot therefore gives a braid word with two properties: its designed grid is
a grid diagram of the mirror image, and the closure of the word with all signs changed is a
diagram of the knot.

## Main results

* `FurtherProofs.TrefoilDetection.exists_braidWord_mirror`: the braid word.
-/

open scoped Manifold
open Grid Grid.BraidGrid LinkPoly.MortonCromwell

namespace FurtherProofs.TrefoilDetection

/-- The letters at the right end of a designed grid undo those at the left end. -/
theorem finWord_untwist (m : ℕ) :
    finWord m (untwist m) = FreeGroup.invRev (finWord m (twist m)) := by
  have h : untwist m = ((twist m).map fun l => (l.1, !l.2)).reverse := by
    rw [twist, untwist, List.map_flatMap, List.reverse_flatMap]
    refine congrArg (List.flatMap · _) (funext fun k =>
      List.ext_getElem (by simp) fun i h₁ h₂ => ?_)
    simp at h₁
    simp
    omega
  simp only [h, finWord, FreeGroup.invRev, List.filterMap_reverse, List.filterMap_map,
    List.map_filterMap]
  refine congrArg List.reverse (List.filterMap_congr fun l _ => ?_)
  simp only [Function.comp_apply]
  split_ifs <;> rfl

/-- The braid of the designed grid of a word is conjugate to the braid of the word. -/
theorem markovEquiv_designed {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    Braid.MarkovEquiv ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w)⟩
      ⟨(diagram w (crossings w)).braidStrands,
        Braid.BraidGroup.mk _ (FreeGroup.mk (diagram w (crossings w)).braidWord)⟩ := by
  set u : List (Fin (m - 1) × Bool) := finWord m (twist m)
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
    rw [braidStrands_diagram, braidLetters_diagram, Events.finWord_append, Events.finWord_append,
      hid, finWord_untwist]
  rw [hword]
  refine Relation.EqvGen.rel _ _ (Or.inl ⟨(Braid.BraidGroup.mk m (FreeGroup.mk u))⁻¹, ?_⟩)
  rw [inv_inv, ← map_inv, ← map_mul, ← map_mul, FreeGroup.inv_mk, FreeGroup.mul_mk,
    FreeGroup.mul_mk]

/-- **A braid word for the mirror image of a knot.**  Every knot of the 3-sphere has a braid word
whose designed grid is a grid diagram of the mirror image, while the closure diagram of the word
with all signs changed is a diagram of the knot. -/
theorem exists_braidWord_mirror
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
      (Braid.closureDiagram (w.map fun a => (a.1, !a.2))).IsDiagramOfSphere
          (Braid.closureOrientation (w.map fun a => (a.1, !a.2))) K ∧
        (diagram w (crossings w)).Presents K.sphereMirror := by
  obtain ⟨n, G, -, hG⟩ := Diagram.exists_presents_of_smooth le_rfl K.sphereMirror
  refine ⟨G.braidStrands, G.braidWord, ?_, ?_⟩
  · obtain ⟨start, L, hL, hiso⟩ := hG
    obtain ⟨C, hC, hLC⟩ := G.exists_isClosedBraid_isotopic L start hL
    have h := isotopic_sphereMirror (hiso.symm.trans (Knot.Link.isotopic_toSphere_iff.2 hLC))
    rw [sphereMirror_sphereMirror_eq, ← toSphere_mirror] at h
    exact ⟨C.mirror, h, hC.mirror.isDiagramOf⟩
  · obtain ⟨start, hs⟩ := Diagram.presents_iff_exists_presentsAt.1 hG
    have he : ![start 0] = start := funext fun i => by
      rw [Subsingleton.elim i 0]
      rfl
    have hpos : 0 < size G.braidWord := by
      have := G.braidStrands_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (start 0).isLt)
      rw [size]
      omega
    exact Diagram.presents_iff_exists_presentsAt.2 ⟨_,
      Diagram.PresentsAt.exists_of_markovEquiv (he ▸ hs) (markovEquiv_designed _) ⟨0, hpos⟩⟩

end FurtherProofs.TrefoilDetection
