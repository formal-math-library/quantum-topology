/-
The link diagrams drawn by a few explicit polygons.
-/
import Canon.Diagram.Polygonal
import Canon.Lemmas.Diagram.ExampleCodes
import Canon.Lemmas.Diagram.ExamplePlanar
import Canon.Lemmas.Diagram.Polygon
import Canon.Lemmas.Diagram.PolygonWitness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Diagrams of explicit polygons

The polygons of `Canon/Lemmas/Diagram/PolygonWitness.lean` are matched with codes built on the arc
tables of `Canon/Lemmas/Diagram/ExampleCodes.lean`, in the sense of
`Diagram.PD.IsDiagramOfPolygons`.  The codes are written out, so that this file does not depend on
the witness files of the diagram library; they are the standard codes `Diagram.Example.kinkNeg`,
`Diagram.Example.kink`, `Diagram.Example.hopf`, `Diagram.Example.trefoilLeft` and
`Diagram.Example.trefoilRight`.

* `skewQuad_isDiagramOfPolygons`: the twisted quadrilateral draws the diagram of the unknot with
  one negative crossing.
* `mirrorQuad_isDiagramOfPolygons`: its mirror image draws the diagram with one positive crossing.
* `hopfPair_isDiagramOfPolygons`: two linked triangles draw the standard diagram of the Hopf link.
* `trefoilHexagon_isDiagramOfPolygons`: a hexagon draws the standard diagram of the left-handed
  trefoil; `trefoilHexagon_not_isDiagramOfPolygons`: it does not draw that of the right-handed
  trefoil.
-/

namespace Diagram

namespace PolygonExamples

open PolygonWitness

/-- The family of vertex lists that consists of the single closed polygon `P`. -/
abbrev single {n : ℕ} (P : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) :
    (j : Fin 1) → Fin ((fun _ => n) j + 1) → EuclideanSpace ℝ (Fin 3) :=
  fun _ => P

/-- A parameter on a family with a single polygon lies on that polygon. -/
theorem param_eta {n : ℕ} (p : (Σ _ : Fin 1, Fin (n + 1)) × ℝ) : p = (⟨0, p.1.2⟩, p.2) := by
  obtain ⟨⟨j, i⟩, s⟩ := p
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rfl

/-! ### Quadrilaterals whose first and third edges cross at their midpoints -/

section Quad

variable (Q : Fin 4 → EuclideanSpace ℝ (Fin 3))

/-- The places of the two passages of a quadrilateral whose first and third edges cross at their
midpoints. -/
theorem quad_places {j : Fin 1} {s : ℝ}
    (hs : s ∈ polygonPlace '' {p : (Σ _ : Fin 1, Fin (3 + 1)) × ℝ |
      (∃ _ : Fin 1, p = (⟨0, (2 : Fin 4)⟩, 1 / 2) ∨ p = (⟨0, (0 : Fin 4)⟩, 1 / 2)) ∧ p.1.1 = j}) :
    s = 1 / 2 ∨ s = 5 / 2 := by
  obtain ⟨p, ⟨⟨-, rfl | rfl⟩, -⟩, rfl⟩ := hs
  · right
    simp [polygonPlace]
    norm_num
  · left
    simp [polygonPlace]

/-- A simple closed quadrilateral, whose only two points with the same shadow are the midpoints of
its first and third edges, and in which the shadow of the first edge crosses that of the third
from left to right, draws a diagram with one crossing: the unknot with one positive crossing if
the first edge passes over the third (`o = true`), with one negative crossing otherwise. -/
theorem quad_isDiagramOfPolygons (o : Bool)
    (hinj : Set.InjOn (polygonPoint (single Q)) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1))
    (hco : ∀ p ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) 1, ∀ q ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint (single Q) p) = polygonShadow (polygonPoint (single Q) q) →
      (p = (⟨0, (0 : Fin 4)⟩, 1 / 2) ∧ q = (⟨0, (2 : Fin 4)⟩, 1 / 2)) ∨
        (p = (⟨0, (2 : Fin 4)⟩, 1 / 2) ∧ q = (⟨0, (0 : Fin 4)⟩, 1 / 2)))
    (hsh : polygonShadow (polygonPoint (single Q) (⟨0, (2 : Fin 4)⟩, 1 / 2)) =
      polygonShadow (polygonPoint (single Q) (⟨0, (0 : Fin 4)⟩, 1 / 2)))
    (hturn : polygonTurn (single Q) ⟨0, (2 : Fin 4)⟩ ⟨0, (0 : Fin 4)⟩ < 0)
    (hover : o = true ↔ polygonPoint (single Q) (⟨0, (2 : Fin 4)⟩, 1 / 2) 2 <
      polygonPoint (single Q) (⟨0, (0 : Fin 4)⟩, 1 / 2) 2) :
    PD.IsDiagramOfPolygons ⟨1, Example.kinkEdge, Example.kinkEdge_edge, Example.kinkEdge_ne,
      PD.overOfOdd (fun _ => o), PD.overOfOdd_rot _, 0⟩ (single Q) := by
  refine ⟨hinj, fun _ => (⟨0, (2 : Fin 4)⟩, 1 / 2), fun _ => (⟨0, (0 : Fin 4)⟩, 1 / 2),
    fun _ => 1, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (Subsingleton.elim x y)
    · simp at h
    · simp at h
    · exact congrArg Sum.inr (Subsingleton.elim x y)
  · intro c
    refine ⟨by norm_num, by norm_num, hsh, hturn.ne, ?_⟩
    rw [← hover]
    simp [PD.oddOver, PD.overOfOdd]
  · intro p hp q hq hne h
    rcases hco p hp q hq hne h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(0 : Fin 1), Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨(0 : Fin 1), Or.inl ⟨rfl, rfl⟩⟩
  · have hs : SignType.sign (polygonTurn (single Q) ⟨0, (2 : Fin 4)⟩ ⟨0, (0 : Fin 4)⟩) = -1 :=
      sign_neg hturn
    have hl : polygonPlace ((⟨0, (0 : Fin 4)⟩, 1 / 2) : (Σ _ : Fin 1, Fin (3 + 1)) × ℝ) = 1 / 2 := by
      simp [polygonPlace]
    have hh : polygonPlace ((⟨0, (2 : Fin 4)⟩, 1 / 2) : (Σ _ : Fin 1, Fin (3 + 1)) × ℝ) = 5 / 2 := by
      simp [polygonPlace]
      norm_num
    have e0 : Example.kinkEdge (0, 0) = (0, 1) := rfl
    have e1 : Example.kinkEdge (0, 1) = (0, 0) := rfl
    have e2 : Example.kinkEdge (0, 2) = (0, 3) := rfl
    have e3 : Example.kinkEdge (0, 3) = (0, 2) := rfl
    rw [forall_dart_iff]
    intro c
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim _ _
    refine ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩⟩
    · dsimp only
      rw [e0, dartDirection_one, dartDirection_zero, hs]
      simp
    · dsimp only
      rw [e0, dartPassage_zero, dartPassage_one, dartDirection_zero]
      refine isNextOnCircle_of_two (fun s hs => quad_places hs) (Or.inl (by simp)) 1 0 0 ?_ ?_ ?_ <;>
        simp only [hl, hh] <;> norm_num
    · dsimp only
      rw [e1, dartDirection_one, dartDirection_zero, hs]
      simp
    · dsimp only
      rw [e1, dartPassage_zero, dartPassage_one, dartDirection_one, hs]
      refine isNextOnCircle_of_two (fun s hs => quad_places hs) (Or.inr (by simp)) (-1) 0 0
        ?_ ?_ ?_ <;> simp only [hl, hh] <;> norm_num
    · dsimp only
      rw [e2, dartDirection_three, dartDirection_two, hs]
      simp
    · dsimp only
      rw [e2, dartPassage_two, dartPassage_three, dartDirection_two]
      refine isNextOnCircle_of_two (fun s hs => quad_places hs) (Or.inr (by simp)) 0 1 0 ?_ ?_ ?_ <;>
        simp only [hl, hh] <;> norm_num
    · dsimp only
      rw [e3, dartDirection_three, dartDirection_two, hs]
      simp
    · dsimp only
      rw [e3, dartPassage_two, dartPassage_three, dartDirection_three, hs]
      refine isNextOnCircle_of_two (fun s hs => quad_places hs) (Or.inl (by simp)) 0 0 (-1)
        ?_ ?_ ?_ <;> simp only [hl, hh] <;> norm_num
  · rfl

end Quad

/-! ### The twisted quadrilateral -/

/-- The only two points of the twisted quadrilateral with the same shadow are the midpoints of its
first and third edges. -/
theorem skewQuad_coincidence {p q : (Σ _ : Fin 1, Fin (3 + 1)) × ℝ}
    (hp : p ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) 1) (hne : p ≠ q)
    (h : polygonShadow (polygonPoint (single skewQuad) p) =
      polygonShadow (polygonPoint (single skewQuad) q)) :
    (p = (⟨0, 0⟩, 1 / 2) ∧ q = (⟨0, 2⟩, 1 / 2)) ∨ (p = (⟨0, 2⟩, 1 / 2) ∧ q = (⟨0, 0⟩, 1 / 2)) := by
  rw [param_eta p, param_eta q] at hne ⊢
  rcases skewQuad_shadow p.1.2 q.1.2 p.2 q.2 hp.2 hq.2 (congrArg Prod.fst h)
    (congrArg Prod.snd h) with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact absurd (by rw [h1, h2]) hne
  · left
    rw [h1, h2, h3, h4]
    exact ⟨rfl, rfl⟩
  · right
    rw [h1, h2, h3, h4]
    exact ⟨rfl, rfl⟩

/-- The height of the midpoint of the third edge of the twisted quadrilateral. -/
theorem skewQuad_height_over :
    polygonPoint (single skewQuad) (⟨0, (2 : Fin 4)⟩, 1 / 2) 2 = 1 :=
  (skewQuad_over 2).trans (by simp)

/-- The height of the midpoint of the first edge of the twisted quadrilateral. -/
theorem skewQuad_height_under :
    polygonPoint (single skewQuad) (⟨0, (0 : Fin 4)⟩, 1 / 2) 2 = 0 :=
  (skewQuad_under 2).trans (by simp)

/-- The twisted quadrilateral is a simple closed polygon. -/
theorem skewQuad_injOn :
    Set.InjOn (polygonPoint (single skewQuad)) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) := by
  intro p hp q hq h
  by_contra hne
  have hz : polygonPoint (single skewQuad) p 2 = polygonPoint (single skewQuad) q 2 := by rw [h]
  rcases skewQuad_coincidence hp hq hne (congrArg polygonShadow h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [skewQuad_height_over, skewQuad_height_under] at hz
    simp at hz
  · rw [skewQuad_height_over, skewQuad_height_under] at hz
    simp at hz

/-- The turn from the third edge of the twisted quadrilateral to the first: the shadow of the
first edge crosses that of the third from left to right. -/
theorem skewQuad_turn : polygonTurn (single skewQuad) ⟨0, (2 : Fin 4)⟩ ⟨0, (0 : Fin 4)⟩ = -8 := by
  have h1 : (0 + 1 : Fin 4) = 1 := rfl
  have h3 : (2 + 1 : Fin 4) = 3 := rfl
  simp [polygonTurn, skewQuad, h1, h3]
  norm_num

/-- The twisted quadrilateral draws the diagram of the unknot with one negative crossing: its
third edge passes over its first edge. -/
theorem skewQuad_isDiagramOfPolygons :
    PD.IsDiagramOfPolygons ⟨1, Example.kinkEdge, Example.kinkEdge_edge, Example.kinkEdge_ne,
      PD.overOfOdd (fun _ => false), PD.overOfOdd_rot _, 0⟩ (single skewQuad) := by
  refine quad_isDiagramOfPolygons skewQuad false skewQuad_injOn
    (fun p hp q hq hne h => skewQuad_coincidence hp hq hne h) ?_ ?_ ?_
  · exact Prod.ext ((skewQuad_over 0).trans (skewQuad_under 0).symm)
      ((skewQuad_over 1).trans (skewQuad_under 1).symm)
  · rw [skewQuad_turn]
    norm_num
  · rw [skewQuad_height_over, skewQuad_height_under]
    norm_num

/-! ### Its mirror image -/

/-- The only two points of the mirrored quadrilateral with the same shadow are the midpoints of
its first and third edges. -/
theorem mirrorQuad_coincidence {p q : (Σ _ : Fin 1, Fin (3 + 1)) × ℝ}
    (hp : p ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) 1) (hne : p ≠ q)
    (h : polygonShadow (polygonPoint (single mirrorQuad) p) =
      polygonShadow (polygonPoint (single mirrorQuad) q)) :
    (p = (⟨0, 0⟩, 1 / 2) ∧ q = (⟨0, 2⟩, 1 / 2)) ∨ (p = (⟨0, 2⟩, 1 / 2) ∧ q = (⟨0, 0⟩, 1 / 2)) := by
  rw [param_eta p, param_eta q] at hne ⊢
  rcases mirrorQuad_shadow p.1.2 q.1.2 p.2 q.2 hp.2 hq.2 (congrArg Prod.fst h)
    (congrArg Prod.snd h) with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact absurd (by rw [h1, h2]) hne
  · left
    rw [h1, h2, h3, h4]
    exact ⟨rfl, rfl⟩
  · right
    rw [h1, h2, h3, h4]
    exact ⟨rfl, rfl⟩

/-- The height of the midpoint of the third edge of the mirrored quadrilateral. -/
theorem mirrorQuad_height_under :
    polygonPoint (single mirrorQuad) (⟨0, (2 : Fin 4)⟩, 1 / 2) 2 = -1 :=
  (mirrorQuad_under 2).trans (by simp)

/-- The height of the midpoint of the first edge of the mirrored quadrilateral. -/
theorem mirrorQuad_height_over :
    polygonPoint (single mirrorQuad) (⟨0, (0 : Fin 4)⟩, 1 / 2) 2 = 0 :=
  (mirrorQuad_over 2).trans (by simp)

/-- The mirrored quadrilateral is a simple closed polygon. -/
theorem mirrorQuad_injOn :
    Set.InjOn (polygonPoint (single mirrorQuad)) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) := by
  intro p hp q hq h
  by_contra hne
  have hz : polygonPoint (single mirrorQuad) p 2 = polygonPoint (single mirrorQuad) q 2 := by
    rw [h]
  rcases mirrorQuad_coincidence hp hq hne (congrArg polygonShadow h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [mirrorQuad_height_over, mirrorQuad_height_under] at hz
    simp at hz
  · rw [mirrorQuad_height_over, mirrorQuad_height_under] at hz
    simp at hz

/-- The turn from the third edge of the mirrored quadrilateral to the first. -/
theorem mirrorQuad_turn :
    polygonTurn (single mirrorQuad) ⟨0, (2 : Fin 4)⟩ ⟨0, (0 : Fin 4)⟩ = -8 := by
  have h1 : (0 + 1 : Fin 4) = 1 := rfl
  have h3 : (2 + 1 : Fin 4) = 3 := rfl
  simp [polygonTurn, mirrorQuad, h1, h3]
  norm_num

/-- The mirror image of the twisted quadrilateral draws the diagram of the unknot with one
positive crossing: its first edge passes over its third edge. -/
theorem mirrorQuad_isDiagramOfPolygons :
    PD.IsDiagramOfPolygons ⟨1, Example.kinkEdge, Example.kinkEdge_edge, Example.kinkEdge_ne,
      PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩ (single mirrorQuad) := by
  refine quad_isDiagramOfPolygons mirrorQuad true mirrorQuad_injOn
    (fun p hp q hq hne h => mirrorQuad_coincidence hp hq hne h) ?_ ?_ ?_
  · exact Prod.ext ((mirrorQuad_under 0).trans (mirrorQuad_over 0).symm)
      ((mirrorQuad_under 1).trans (mirrorQuad_over 1).symm)
  · rw [mirrorQuad_turn]
    norm_num
  · rw [mirrorQuad_height_over, mirrorQuad_height_under]
    norm_num

/-! ### Two linked triangles -/

/-- The family of vertex lists of two linked triangles. -/
abbrev hopfPair : (j : Fin 2) → Fin ((fun _ => 2) j + 1) → EuclideanSpace ℝ (Fin 3) :=
  ![hopfFirst, hopfSecond]

/-- The first passages at the two crossings of the linked triangles: the lower ones. -/
noncomputable abbrev hopfLow : Fin 2 → (Σ j : Fin 2, Fin ((fun _ => 2) j + 1)) × ℝ :=
  ![(⟨1, 2⟩, 2 / 3), (⟨0, 2⟩, 1 / 2)]

/-- The second passages at the two crossings of the linked triangles: the higher ones. -/
noncomputable abbrev hopfHigh : Fin 2 → (Σ j : Fin 2, Fin ((fun _ => 2) j + 1)) × ℝ :=
  ![(⟨0, 1⟩, 1 / 3), (⟨1, 2⟩, 1 / 2)]

/-- Two distinct points of the linked triangles with the same shadow are the two passages of one
of the two crossings. -/
theorem hopfPair_coincidence {p q : (Σ j : Fin 2, Fin ((fun _ => 2) j + 1)) × ℝ}
    (hp : p ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) 1) (hne : p ≠ q)
    (h : polygonShadow (polygonPoint hopfPair p) = polygonShadow (polygonPoint hopfPair q)) :
    ∃ c, (p = hopfLow c ∧ q = hopfHigh c) ∨ (p = hopfHigh c ∧ q = hopfLow c) := by
  obtain ⟨⟨j, i⟩, s⟩ := p
  obtain ⟨⟨j', i'⟩, s'⟩ := q
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  fin_cases j <;> fin_cases j'
  · obtain ⟨rfl, rfl⟩ := hopfFirst_shadow i i' s s' hp.2 hq.2 h0 h1
    exact absurd rfl hne
  · rcases hopf_shadow i i' s s' hp.2 hq.2 h0 h1 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
  · rcases hopf_shadow i' i s' s hq.2 hp.2 h0.symm h1.symm with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
  · obtain ⟨rfl, rfl⟩ := hopfSecond_shadow i i' s s' hp.2 hq.2 h0 h1
    exact absurd rfl hne

/-- The heights of the two passages at each crossing of the linked triangles. -/
theorem hopfPair_height (c : Fin 2) :
    polygonPoint hopfPair (hopfLow c) 2 < polygonPoint hopfPair (hopfHigh c) 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := hopf_passages 2
  fin_cases c
  · show Knot.polygonPath hopfSecond (2, 2 / 3) 2 < Knot.polygonPath hopfFirst (1, 1 / 3) 2
    rw [h1, h2]
    simp
    norm_num
  · show Knot.polygonPath hopfFirst (2, 1 / 2) 2 < Knot.polygonPath hopfSecond (2, 1 / 2) 2
    rw [h3, h4]
    simp

/-- The two passages at each crossing of the linked triangles have the same shadow. -/
theorem hopfPair_shadow (c : Fin 2) :
    polygonShadow (polygonPoint hopfPair (hopfLow c)) =
      polygonShadow (polygonPoint hopfPair (hopfHigh c)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hopf_passages 0
  obtain ⟨k1, k2, k3, k4⟩ := hopf_passages 1
  fin_cases c
  · exact Prod.ext (h2.trans h1.symm) (k2.trans k1.symm)
  · exact Prod.ext (h3.trans h4.symm) (k3.trans k4.symm)

/-- The two linked triangles are simple closed polygons that do not meet. -/
theorem hopfPair_injOn : Set.InjOn (polygonPoint hopfPair) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) := by
  intro p hp q hq h
  by_contra hne
  have hz : polygonPoint hopfPair p 2 = polygonPoint hopfPair q 2 := by rw [h]
  obtain ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hopfPair_coincidence hp hq hne (congrArg polygonShadow h)
  · exact (hopfPair_height c).ne hz
  · exact (hopfPair_height c).ne' hz

/-- At both crossings of the linked triangles the shadow of the higher edge crosses that of the
lower edge from right to left. -/
theorem hopfPair_turn (c : Fin 2) :
    0 < polygonTurn hopfPair (hopfLow c).1 (hopfHigh c).1 := by
  have h1 : (1 + 1 : Fin 3) = 2 := rfl
  have h2 : (2 + 1 : Fin 3) = 0 := rfl
  fin_cases c
  · simp [polygonTurn, hopfFirst, hopfSecond, h1, h2]
    norm_num
  · simp [polygonTurn, hopfFirst, hopfSecond, h2]

/-- The places of the passages on the first of the linked triangles. -/
theorem hopfPair_places_first {s : ℝ}
    (hs : s ∈ polygonPlace '' {p : (Σ j : Fin 2, Fin ((fun _ => 2) j + 1)) × ℝ |
      (∃ c, p = hopfLow c ∨ p = hopfHigh c) ∧ p.1.1 = 0}) :
    s = 4 / 3 ∨ s = 5 / 2 := by
  obtain ⟨p, ⟨⟨c, rfl | rfl⟩, hp⟩, rfl⟩ := hs <;> fin_cases c <;> simp at hp
  · right
    simp [polygonPlace]
    norm_num
  · left
    simp [polygonPlace]
    norm_num

/-- The places of the passages on the second of the linked triangles. -/
theorem hopfPair_places_second {s : ℝ}
    (hs : s ∈ polygonPlace '' {p : (Σ j : Fin 2, Fin ((fun _ => 2) j + 1)) × ℝ |
      (∃ c, p = hopfLow c ∨ p = hopfHigh c) ∧ p.1.1 = 1}) :
    s = 5 / 2 ∨ s = 8 / 3 := by
  obtain ⟨p, ⟨⟨c, rfl | rfl⟩, hp⟩, rfl⟩ := hs <;> fin_cases c <;> simp at hp
  · right
    simp [polygonPlace]
    norm_num
  · left
    simp [polygonPlace]
    norm_num

/-- The two linked triangles draw the standard diagram of the Hopf link: at the first crossing the
first triangle passes over the second, at the second crossing under it. -/
theorem hopfPair_isDiagramOfPolygons :
    PD.IsDiagramOfPolygons ⟨2, Example.hopfEdge, Example.hopfEdge_edge, Example.hopfEdge_ne,
      PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩ hopfPair := by
  refine ⟨hopfPair_injOn, hopfLow, hopfHigh, fun _ => 1, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (x | x) (y | y) h <;> fin_cases x <;> fin_cases y <;> simp at h ⊢ <;> norm_num at h
  · intro c
    refine ⟨?_, ?_, hopfPair_shadow c, (hopfPair_turn c).ne', ?_⟩
    · fin_cases c <;> norm_num
    · fin_cases c <;> norm_num
    · simpa [PD.oddOver, PD.overOfOdd] using hopfPair_height c
  · intro p hp q hq hne h
    exact hopfPair_coincidence hp hq hne h
  · have hd : ∀ d : Fin 2 × ZMod 4, dartDirection hopfPair hopfLow hopfHigh (fun _ => 1) d =
        if d.2 = 0 ∨ d.2 = 1 then 1 else -1 := fun ⟨c, i⟩ => by
      rw [dartDirection_of_pos _ _ _ _ c i (hopfPair_turn c)]
      rfl
    have hdir : ∀ d : Fin 2 × ZMod 4,
        dartDirection hopfPair hopfLow hopfHigh (fun _ => 1) (Example.hopfEdge d) =
          -dartDirection hopfPair hopfLow hopfHigh (fun _ => 1) d := fun d => by
      rw [hd, hd]
      revert d
      decide
    have hd0 : ∀ c, dartDirection hopfPair hopfLow hopfHigh (fun _ => 1) (c, 0) = 1 := fun c => hd _
    have hd1 : ∀ c, dartDirection hopfPair hopfLow hopfHigh (fun _ => 1) (c, 1) = 1 := fun c => hd _
    have hd2 : ∀ c, dartDirection hopfPair hopfLow hopfHigh (fun _ => 1) (c, 2) = -1 := fun c => hd _
    have hd3 : ∀ c, dartDirection hopfPair hopfLow hopfHigh (fun _ => 1) (c, 3) = -1 := fun c => hd _
    have l0 : polygonPlace (hopfLow 0) = 8 / 3 := by
      simp [polygonPlace]
      norm_num
    have l1 : polygonPlace (hopfLow 1) = 5 / 2 := by
      simp [polygonPlace]
      norm_num
    have h0 : polygonPlace (hopfHigh 0) = 4 / 3 := by
      simp [polygonPlace]
      norm_num
    have h1 : polygonPlace (hopfHigh 1) = 5 / 2 := by
      simp [polygonPlace]
      norm_num
    have e00 : Example.hopfEdge (0, 0) = (1, 3) := rfl
    have e01 : Example.hopfEdge (0, 1) = (1, 2) := rfl
    have e02 : Example.hopfEdge (0, 2) = (1, 1) := rfl
    have e03 : Example.hopfEdge (0, 3) = (1, 0) := rfl
    have e10 : Example.hopfEdge (1, 0) = (0, 3) := rfl
    have e11 : Example.hopfEdge (1, 1) = (0, 2) := rfl
    have e12 : Example.hopfEdge (1, 2) = (0, 1) := rfl
    have e13 : Example.hopfEdge (1, 3) = (0, 0) := rfl
    rw [forall_dart_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · refine ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩⟩
      · exact hdir (0, 0)
      · rw [hd0]
        refine isNextOnCircle_of_two (fun s hs => hopfPair_places_second hs) (Or.inl rfl) 1 0 0 ?_ ?_ ?_ <;>
          simp only [dartPassage_zero, dartPassage_three, e00, l0, h1] <;> norm_num
      · exact hdir (0, 1)
      · rw [hd1]
        refine isNextOnCircle_of_two (fun s hs => hopfPair_places_first hs) (Or.inl rfl) 0 0 (-1) ?_ ?_ ?_ <;>
          simp only [dartPassage_one, dartPassage_two, e01, h0, l1] <;> norm_num
      · exact hdir (0, 2)
      · rw [hd2]
        refine isNextOnCircle_of_two (fun s hs => hopfPair_places_second hs) (Or.inr rfl) 0 1 0 ?_ ?_ ?_ <;>
          simp only [dartPassage_two, dartPassage_one, e02, l0, h1] <;> norm_num
      · exact hdir (0, 3)
      · rw [hd3]
        refine isNextOnCircle_of_two (fun s hs => hopfPair_places_first hs) (Or.inr rfl) (-1) 0 0 ?_ ?_ ?_ <;>
          simp only [dartPassage_three, dartPassage_zero, e03, h0, l1] <;> norm_num
    · refine ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩⟩
      · exact hdir (1, 0)
      · rw [hd0]
        refine isNextOnCircle_of_two (fun s hs => hopfPair_places_first hs) (Or.inl rfl) 1 0 0 ?_ ?_ ?_ <;>
          simp only [dartPassage_zero, dartPassage_three, e10, l1, h0] <;> norm_num
      · exact hdir (1, 1)
      · rw [hd1]
        refine isNextOnCircle_of_two (fun s hs => hopfPair_places_second hs) (Or.inl rfl) 0 0 (-1) ?_ ?_ ?_ <;>
          simp only [dartPassage_one, dartPassage_two, e11, h1, l0] <;> norm_num
      · exact hdir (1, 2)
      · rw [hd2]
        refine isNextOnCircle_of_two (fun s hs => hopfPair_places_first hs) (Or.inr rfl) 0 1 0 ?_ ?_ ?_ <;>
          simp only [dartPassage_two, dartPassage_one, e12, l1, h0] <;> norm_num
      · exact hdir (1, 3)
      · rw [hd3]
        refine isNextOnCircle_of_two (fun s hs => hopfPair_places_second hs) (Or.inr rfl) (-1) 0 0 ?_ ?_ ?_ <;>
          simp only [dartPassage_three, dartPassage_zero, e13, h1, l0] <;> norm_num
  · show (0 : ℕ) = _
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    fin_cases j
    · exact (hj 1).1 rfl
    · exact (hj 0).1 rfl

/-! ### A trefoil with six edges -/

/-- A statement about three crossings holds if it holds for each of them. -/
theorem forall_fin_three {P : Fin 3 → Prop} : (∀ c, P c) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ c
    fin_cases c
    · exact h0
    · exact h1
    · exact h2

/-- The first passages at the three crossings of the hexagon: the lower ones. -/
noncomputable abbrev trefoilLow : Fin 3 → (Σ j : Fin 1, Fin ((fun _ => 5) j + 1)) × ℝ :=
  ![(⟨0, 2⟩, 2 / 3), (⟨0, 0⟩, 1 / 2), (⟨0, 4⟩, 2 / 3)]

/-- The second passages at the three crossings of the hexagon: the higher ones. -/
noncomputable abbrev trefoilHigh : Fin 3 → (Σ j : Fin 1, Fin ((fun _ => 5) j + 1)) × ℝ :=
  ![(⟨0, 0⟩, 1 / 3), (⟨0, 4⟩, 1 / 3), (⟨0, 2⟩, 1 / 2)]

/-- Two distinct points of the hexagon with the same shadow are the two passages of one of its
three crossings. -/
theorem trefoilHexagon_coincidence {p q : (Σ j : Fin 1, Fin ((fun _ => 5) j + 1)) × ℝ}
    (hp : p ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) 1) (hne : p ≠ q)
    (h : polygonShadow (polygonPoint (single trefoilHexagon) p) =
      polygonShadow (polygonPoint (single trefoilHexagon) q)) :
    ∃ c, (p = trefoilLow c ∧ q = trefoilHigh c) ∨ (p = trefoilHigh c ∧ q = trefoilLow c) := by
  rw [param_eta p, param_eta q] at hne ⊢
  rcases trefoilHexagon_shadow p.1.2 q.1.2 p.2 q.2 hp.2 hq.2 (congrArg Prod.fst h)
    (congrArg Prod.snd h) with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact absurd (by rw [h1, h2]) hne
  · rw [h1, h2, h3, h4]
    exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  · rw [h1, h2, h3, h4]
    exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  · rw [h1, h2, h3, h4]
    exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
  · rw [h1, h2, h3, h4]
    exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
  · rw [h1, h2, h3, h4]
    exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
  · rw [h1, h2, h3, h4]
    exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩

/-- The heights of the two passages at each crossing of the hexagon. -/
theorem trefoilHexagon_height (c : Fin 3) :
    polygonPoint (single trefoilHexagon) (trefoilLow c) 2 <
      polygonPoint (single trefoilHexagon) (trefoilHigh c) 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := trefoilHexagon_passages 2
  fin_cases c
  · show Knot.polygonPath trefoilHexagon (2, 2 / 3) 2 < Knot.polygonPath trefoilHexagon (0, 1 / 3) 2
    rw [h1, h2]
    simp
  · show Knot.polygonPath trefoilHexagon (0, 1 / 2) 2 < Knot.polygonPath trefoilHexagon (4, 1 / 3) 2
    rw [h3, h4]
    simp
    norm_num
  · show Knot.polygonPath trefoilHexagon (4, 2 / 3) 2 < Knot.polygonPath trefoilHexagon (2, 1 / 2) 2
    rw [h5, h6]
    simp

/-- The two passages at each crossing of the hexagon have the same shadow. -/
theorem trefoilHexagon_shadow_eq (c : Fin 3) :
    polygonShadow (polygonPoint (single trefoilHexagon) (trefoilLow c)) =
      polygonShadow (polygonPoint (single trefoilHexagon) (trefoilHigh c)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := trefoilHexagon_passages 0
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := trefoilHexagon_passages 1
  fin_cases c
  · exact Prod.ext (h1.trans h2.symm) (k1.trans k2.symm)
  · exact Prod.ext (h3.trans h4.symm) (k3.trans k4.symm)
  · exact Prod.ext (h5.trans h6.symm) (k5.trans k6.symm)

/-- The hexagon is a simple closed polygon. -/
theorem trefoilHexagon_injOn :
    Set.InjOn (polygonPoint (single trefoilHexagon)) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) := by
  intro p hp q hq h
  by_contra hne
  have hz : polygonPoint (single trefoilHexagon) p 2 = polygonPoint (single trefoilHexagon) q 2 := by
    rw [h]
  obtain ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
    trefoilHexagon_coincidence hp hq hne (congrArg polygonShadow h)
  · exact (trefoilHexagon_height c).ne hz
  · exact (trefoilHexagon_height c).ne' hz

/-- At each crossing of the hexagon the shadow of the higher edge crosses that of the lower edge
from right to left. -/
theorem trefoilHexagon_turn (c : Fin 3) :
    0 < polygonTurn (single trefoilHexagon) (trefoilLow c).1 (trefoilHigh c).1 := by
  have h0 : (0 + 1 : Fin 6) = 1 := rfl
  have h2 : (2 + 1 : Fin 6) = 3 := rfl
  have h4 : (4 + 1 : Fin 6) = 5 := rfl
  fin_cases c
  · simp [polygonTurn, trefoilHexagon, h0, h2]
    norm_num
  · simp [polygonTurn, trefoilHexagon, h0, h4]
    norm_num
  · simp [polygonTurn, trefoilHexagon, h2, h4]
    norm_num

/-- The places of the six passages on the hexagon. -/
theorem trefoilHexagon_places {j : Fin 1} {s : ℝ}
    (hs : s ∈ polygonPlace '' {p : (Σ j : Fin 1, Fin ((fun _ => 5) j + 1)) × ℝ |
      (∃ c, p = trefoilLow c ∨ p = trefoilHigh c) ∧ p.1.1 = j}) :
    s = 1 / 3 ∨ s = 1 / 2 ∨ s = 5 / 2 ∨ s = 8 / 3 ∨ s = 13 / 3 ∨ s = 14 / 3 := by
  obtain ⟨p, ⟨⟨c, rfl | rfl⟩, -⟩, rfl⟩ := hs <;> fin_cases c <;> simp [polygonPlace] <;> norm_num

/-- The hexagon draws the standard diagram of the left-handed trefoil. -/
theorem trefoilHexagon_isDiagramOfPolygons :
    PD.IsDiagramOfPolygons ⟨3, Example.trefoilEdge, Example.trefoilEdge_edge,
      Example.trefoilEdge_ne, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩
      (single trefoilHexagon) := by
  refine ⟨trefoilHexagon_injOn, trefoilLow, trefoilHigh, fun _ => 1, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (x | x) (y | y) h <;> fin_cases x <;> fin_cases y <;> simp at h ⊢ <;> norm_num at h
  · intro c
    refine ⟨?_, ?_, trefoilHexagon_shadow_eq c, (trefoilHexagon_turn c).ne', ?_⟩
    · fin_cases c <;> norm_num
    · fin_cases c <;> norm_num
    · simpa [PD.oddOver, PD.overOfOdd] using trefoilHexagon_height c
  · intro p hp q hq hne h
    exact trefoilHexagon_coincidence hp hq hne h
  · have hd : ∀ d : Fin 3 × ZMod 4,
        dartDirection (single trefoilHexagon) trefoilLow trefoilHigh (fun _ => 1) d =
          if d.2 = 0 ∨ d.2 = 1 then 1 else -1 := fun ⟨c, i⟩ => by
      rw [dartDirection_of_pos _ _ _ _ c i (trefoilHexagon_turn c)]
      rfl
    have hdir : ∀ d : Fin 3 × ZMod 4,
        dartDirection (single trefoilHexagon) trefoilLow trefoilHigh (fun _ => 1)
            (Example.trefoilEdge d) =
          -dartDirection (single trefoilHexagon) trefoilLow trefoilHigh (fun _ => 1) d := fun d => by
      rw [hd, hd]
      revert d
      decide
    have hd0 : ∀ c, dartDirection (single trefoilHexagon) trefoilLow trefoilHigh (fun _ => 1)
        (c, 0) = 1 := fun c => hd _
    have hd1 : ∀ c, dartDirection (single trefoilHexagon) trefoilLow trefoilHigh (fun _ => 1)
        (c, 1) = 1 := fun c => hd _
    have hd2 : ∀ c, dartDirection (single trefoilHexagon) trefoilLow trefoilHigh (fun _ => 1)
        (c, 2) = -1 := fun c => hd _
    have hd3 : ∀ c, dartDirection (single trefoilHexagon) trefoilLow trefoilHigh (fun _ => 1)
        (c, 3) = -1 := fun c => hd _
    have l0 : polygonPlace (trefoilLow 0) = 8 / 3 := by
      simp [polygonPlace]
      norm_num
    have l1 : polygonPlace (trefoilLow 1) = 1 / 2 := by
      simp [polygonPlace]
    have l2 : polygonPlace (trefoilLow 2) = 14 / 3 := by
      simp [polygonPlace]
      norm_num
    have h0 : polygonPlace (trefoilHigh 0) = 1 / 3 := by
      simp [polygonPlace]
    have h1 : polygonPlace (trefoilHigh 1) = 13 / 3 := by
      simp [polygonPlace]
      norm_num
    have h2 : polygonPlace (trefoilHigh 2) = 5 / 2 := by
      simp [polygonPlace]
      norm_num
    have e00 : Example.trefoilEdge (0, 0) = (1, 3) := rfl
    have e01 : Example.trefoilEdge (0, 1) = (1, 2) := rfl
    have e02 : Example.trefoilEdge (0, 2) = (2, 1) := rfl
    have e03 : Example.trefoilEdge (0, 3) = (2, 0) := rfl
    have e10 : Example.trefoilEdge (1, 0) = (2, 3) := rfl
    have e11 : Example.trefoilEdge (1, 1) = (2, 2) := rfl
    have e12 : Example.trefoilEdge (1, 2) = (0, 1) := rfl
    have e13 : Example.trefoilEdge (1, 3) = (0, 0) := rfl
    have e20 : Example.trefoilEdge (2, 0) = (0, 3) := rfl
    have e21 : Example.trefoilEdge (2, 1) = (0, 2) := rfl
    have e22 : Example.trefoilEdge (2, 2) = (1, 1) := rfl
    have e23 : Example.trefoilEdge (2, 3) = (1, 0) := rfl
    rw [forall_dart_iff, forall_fin_three]
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩⟩
      · exact hdir (0, 0)
      · rw [hd0]
        simp only [dartPassage_zero, dartPassage_three, e00, l0, h1]
        refine isNextOnCircle_up (by norm_num) fun s hs => ?_
        rcases trefoilHexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · exact hdir (0, 1)
      · rw [hd1]
        simp only [dartPassage_one, dartPassage_two, e01, h0, l1]
        refine isNextOnCircle_up (by norm_num) fun s hs => ?_
        rcases trefoilHexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · exact hdir (0, 2)
      · rw [hd2]
        simp only [dartPassage_two, dartPassage_one, e02, l0, h2]
        refine isNextOnCircle_down (by norm_num) fun s hs => ?_
        rcases trefoilHexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · exact hdir (0, 3)
      · rw [hd3]
        simp only [dartPassage_three, dartPassage_zero, e03, h0, l2]
        refine isNextOnCircle_down_wrap (by norm_num) fun s hs => ?_
        rcases trefoilHexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩⟩
      · exact hdir (1, 0)
      · rw [hd0]
        simp only [dartPassage_zero, dartPassage_three, e10, l1, h2]
        refine isNextOnCircle_up (by norm_num) fun s hs => ?_
        rcases trefoilHexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · exact hdir (1, 1)
      · rw [hd1]
        simp only [dartPassage_one, dartPassage_two, e11, h1, l2]
        refine isNextOnCircle_up (by norm_num) fun s hs => ?_
        rcases trefoilHexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · exact hdir (1, 2)
      · rw [hd2]
        simp only [dartPassage_two, dartPassage_one, e12, l1, h0]
        refine isNextOnCircle_down (by norm_num) fun s hs => ?_
        rcases trefoilHexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · exact hdir (1, 3)
      · rw [hd3]
        simp only [dartPassage_three, dartPassage_zero, e13, h1, l0]
        refine isNextOnCircle_down (by norm_num) fun s hs => ?_
        rcases trefoilHexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩⟩
      · exact hdir (2, 0)
      · rw [hd0]
        simp only [dartPassage_zero, dartPassage_three, e20, l2, h0]
        refine isNextOnCircle_up_wrap (by norm_num) fun s hs => ?_
        rcases trefoilHexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · exact hdir (2, 1)
      · rw [hd1]
        simp only [dartPassage_one, dartPassage_two, e21, h2, l0]
        refine isNextOnCircle_up (by norm_num) fun s hs => ?_
        rcases trefoilHexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · exact hdir (2, 2)
      · rw [hd2]
        simp only [dartPassage_two, dartPassage_one, e22, l2, h1]
        refine isNextOnCircle_down (by norm_num) fun s hs => ?_
        rcases trefoilHexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · exact hdir (2, 3)
      · rw [hd3]
        simp only [dartPassage_three, dartPassage_zero, e23, h2, l1]
        refine isNextOnCircle_down (by norm_num) fun s hs => ?_
        rcases trefoilHexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · show (0 : ℕ) = _
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    exact (hj 0).1 (Subsingleton.elim _ _)

/-- The hexagon does not draw the standard diagram of the right-handed trefoil: a code of its
diagram with the arcs of the standard trefoil diagram has the strand of the darts `1` and `3` on
top at some crossing. -/
theorem trefoilHexagon_not_isDiagramOfPolygons :
    ¬ PD.IsDiagramOfPolygons ⟨3, Example.trefoilEdge, Example.trefoilEdge_edge,
      Example.trefoilEdge_ne, PD.overOfOdd (fun _ => false), PD.overOfOdd_rot _, 0⟩
      (single trefoilHexagon) := by
  rintro ⟨-, a, b, ε, hinj, hc, -, hd, -⟩
  have hturn : ∀ c, polygonTurn (single trefoilHexagon) (a c).1 (b c).1 < 0 := by
    intro c
    have hab : a c ≠ b c := fun h =>
      Sum.inl_ne_inr (hinj (a₁ := Sum.inl c) (a₂ := Sum.inr c) h)
    obtain ⟨ha, hb, hsh, -, hover⟩ := hc c
    obtain ⟨c', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := trefoilHexagon_coincidence ⟨trivial, ha.1.le, ha.2⟩
      ⟨trivial, hb.1.le, hb.2⟩ hab hsh
    · rw [h1, h2] at hover
      have := hover.2 (trefoilHexagon_height c')
      simp [PD.oddOver, PD.overOfOdd] at this
    · rw [h1, h2, polygonTurn_swap]
      exact neg_neg_of_pos (trefoilHexagon_turn c')
  have hdir : ∀ c i, dartDirection (single trefoilHexagon) a b ε (c, i) =
      if i = 0 ∨ i = 3 then (ε c : ℤ) else -(ε c : ℤ) :=
    fun c i => dartDirection_of_neg _ _ _ _ c i (hturn c)
  have h0 := (hd (0, 0)).2.1
  have h1 := (hd (1, 0)).2.1
  have h2 := (hd (2, 0)).2.1
  have e0 : Example.trefoilEdge (0, 0) = (1, 3) := rfl
  have e1 : Example.trefoilEdge (1, 0) = (2, 3) := rfl
  have e2 : Example.trefoilEdge (2, 0) = (0, 3) := rfl
  dsimp only at h0 h1 h2
  rw [e0, hdir, hdir] at h0
  rw [e1, hdir, hdir] at h1
  rw [e2, hdir, hdir] at h2
  have hε := Units.ne_zero (ε 0)
  simp at h0 h1 h2
  omega

end PolygonExamples

end Diagram
