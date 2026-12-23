/-
Reidemeister's theorem for codes, in both directions.
-/
import Canon.Lemmas.Checks.CodeMoves.BigonMoves
import Canon.Lemmas.Checks.CodeMoves.TriangleMoves
import Canon.Lemmas.Diagram.CurlDiagramOf
import Canon.Lemmas.Reidemeister.Assembly

/-!
# Codes are joined by Reidemeister moves exactly if their links are equivalent

Every Reidemeister move between oriented codes keeps the links of which they are diagrams.  With
the other half of Reidemeister's theorem, two codes are joined by moves exactly if their links are
equivalent.

## Main results

* `Checks.CodeMoves.isDiagramOf_iff_of_isOrientedMove`: an oriented move keeps the links.
* `Checks.CodeMoves.orientedReidemeisterEquivalent_iff_equivalent`: oriented codes are joined by
  oriented moves exactly if their links are equivalent as oriented links.
* `Checks.CodeMoves.reidemeisterEquivalent_iff_unorientedEquivalent`: codes are joined by moves
  exactly if their links are equivalent as unoriented links.
-/

open Diagram Diagram.PD
open scoped Manifold

noncomputable section

namespace Checks.CodeMoves

variable {k : ℕ} {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}

/-- **An oriented first move keeps the links.** -/
theorem isDiagramOf_iff_of_erasesCarrying_curl {D X : PD} {o : D.Orientation} {oX : X.Orientation}
    {d : D.Dart} (hd : D.edge d = D.rot d) (h : D.ErasesCarrying [d.1] X o.out oX.out) :
    X.IsDiagramOf oX L ↔ D.IsDiagramOf o L := by
  refine ⟨fun hL => hL.of_erasesCarrying_curl hd h, fun hL => ?_⟩
  obtain ⟨k', M, hM⟩ := X.exists_isDiagramOf oX
  have h1 := hM.of_erasesCarrying_curl hd h
  obtain rfl : k' = k := h1.numComponents_eq.symm.trans hL.numComponents_eq
  obtain ⟨σ, hσ⟩ := h1.equivalent hL
  exact (hM.reindex σ).of_isotopic hσ

variable {X Y : Σ D : PD, D.Orientation}

/-- **An oriented Reidemeister move keeps the links.** -/
theorem isDiagramOf_iff_of_isOrientedMove {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    (h : IsOrientedMove τ X Y) : X.1.IsDiagramOf X.2 L ↔ Y.1.IsDiagramOf Y.2 L := by
  rcases τ with ⟨ccw, first⟩ | ⟨par, pos⟩ | ⟨tm, tb, mb⟩
  · obtain ⟨d, hd, -, -, he⟩ := h
    exact isDiagramOf_iff_of_erasesCarrying_curl hd he
  · obtain ⟨⟨a, b, hab, h1, h2, ha, hb, -, -, he⟩, -⟩ := h
    exact isDiagramOf_iff_of_erasesCarrying_bigon hab h1 h2 (by rw [ha, hb]; decide) he
  · obtain ⟨a, b, c, hab, hbc, hac, h1, h2, h3, ha, hc, -, -, -, he⟩ := h
    exact (isDiagramOf_iff_of_flipsAtCarrying hab hbc hac h1 h2 h3
      (fun h => by rw [ha, hc] at h; exact absurd (h.1.trans h.2) (by decide)) he).symm

/-- **Oriented codes joined by oriented moves** are diagrams of the same links. -/
theorem isDiagramOf_iff_of_orientedReidemeisterEquivalent
    {S : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)}
    (h : OrientedReidemeisterEquivalent S X Y) :
    X.1.IsDiagramOf X.2 L ↔ Y.1.IsDiagramOf Y.2 L := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    refine ih.trans ?_
    rcases hs with hi | ⟨τ, -, ⟨hm, -⟩ | ⟨hm, -⟩⟩
    · exact ⟨fun hL => hL.of_isoCarrying hi, fun hL => hL.of_isoCarrying hi.symm⟩
    · exact isDiagramOf_iff_of_isOrientedMove hm
    · exact (isDiagramOf_iff_of_isOrientedMove hm).symm

/-- **Reidemeister's theorem for oriented codes**: two of them are joined by relabellings and
oriented Reidemeister moves exactly if the links of which they are diagrams are equivalent. -/
theorem orientedReidemeisterEquivalent_iff_equivalent (hX : X.1.IsDiagramOf X.2 L)
    (hY : Y.1.IsDiagramOf Y.2 L') :
    OrientedReidemeisterEquivalent Set.univ X Y ↔ L.Equivalent L' := by
  refine ⟨fun h => ((isDiagramOf_iff_of_orientedReidemeisterEquivalent h).1 hX).equivalent hY, ?_⟩
  rintro ⟨σ, hσ⟩
  exact ((hX.reindex σ).of_isotopic hσ).orientedReidemeisterEquivalent hY

/-! ### Codes without directions -/

variable {D D' : PD}

/-- Codes that are diagrams of the same links with one choice of directions each are diagrams of
the same unoriented links. -/
theorem exists_isDiagramOf_iff {o : D.Orientation} {o' : D'.Orientation}
    (h : ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
      D.IsDiagramOf o L ↔ D'.IsDiagramOf o' L) :
    (∃ o, D.IsDiagramOf o L) ↔ ∃ o', D'.IsDiagramOf o' L := by
  have key : ∀ {D D' : PD} {o : D.Orientation} {o' : D'.Orientation},
      (∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
        D.IsDiagramOf o L → D'.IsDiagramOf o' L) →
        (∃ o, D.IsDiagramOf o L) → ∃ o', D'.IsDiagramOf o' L := by
    rintro D D' o o' h ⟨o₁, hL⟩
    obtain ⟨ε, hε⟩ := hL.exists_reorient o
    obtain ⟨o₂, h₂⟩ := Skein.KauffmanSphere.isDiagramOf_reorient (h _ hε) ε
    rw [Knot.Link.reorient_reorient_self] at h₂
    exact ⟨o₂, h₂⟩
  exact ⟨key fun L => (h L).1, key fun L => (h L).2⟩

/-- A relabelling keeps the unoriented links. -/
theorem exists_isDiagramOf_iff_of_iso (h : D.Iso D') :
    (∃ o, D.IsDiagramOf o L) ↔ ∃ o', D'.IsDiagramOf o' L := by
  obtain ⟨hl, e, r, he, hov⟩ := h
  have hvia : D.IsIsoVia D' e r := ⟨hl, he, hov⟩
  obtain ⟨o⟩ := D.nonempty_orientation
  have hi : IsoCarrying D D' o.out (hvia.mapOrientation o).out := ⟨hl, e, r, he, hov, fun c i => by
    rw [← hvia.mapOrientation_out o (c, i), hvia.dartEquiv_apply]⟩
  exact exists_isDiagramOf_iff fun L =>
    ⟨fun hL => hL.of_isoCarrying hi, fun hL => hL.of_isoCarrying hi.symm⟩

/-- **A Reidemeister move keeps the unoriented links.** -/
theorem exists_isDiagramOf_iff_of_isReidemeisterMove (h : D.IsReidemeisterMove D') :
    (∃ o, D.IsDiagramOf o L) ↔ ∃ o', D'.IsDiagramOf o' L := by
  have curl : ∀ {D D' : PD}, (∃ positive, AddsCurl positive D D') →
      ((∃ o, D.IsDiagramOf o L) ↔ ∃ o', D'.IsDiagramOf o' L) := by
    rintro D D' ⟨-, d, hd, -, he⟩
    obtain ⟨o'⟩ := D'.nonempty_orientation
    obtain ⟨o, ho⟩ := he.exists_erasesCarrying o'
    exact exists_isDiagramOf_iff fun L => isDiagramOf_iff_of_erasesCarrying_curl hd ho
  have bigon : ∀ {D D' : PD}, AddsBigon D D' →
      ((∃ o, D.IsDiagramOf o L) ↔ ∃ o', D'.IsDiagramOf o' L) := by
    rintro D D' ⟨a, b, hab, h1, h2, hover, he⟩
    obtain ⟨o'⟩ := D'.nonempty_orientation
    obtain ⟨o, ho⟩ := he.exists_erasesCarrying o'
    exact exists_isDiagramOf_iff fun L =>
      isDiagramOf_iff_of_erasesCarrying_bigon hab h1 h2 hover ho
  have triangle : ∀ {D D' : PD}, D.FlipsTriangle D' →
      ((∃ o, D.IsDiagramOf o L) ↔ ∃ o', D'.IsDiagramOf o' L) := by
    intro D D' h
    obtain ⟨a, b, c, hab, hbc, hac, h1, h2, h3, hover, hiso⟩ := flipsTriangle_iff.1 h
    obtain ⟨o⟩ := D.nonempty_orientation
    let oX : (D.flipTriangle a b c).Orientation := o.conjEdge _ (o.out_trianglePerm h1 h2 h3)
    refine Iff.trans (exists_isDiagramOf_iff (o := o) (o' := oX) fun L => ?_)
      (exists_isDiagramOf_iff_of_iso hiso)
    exact (isDiagramOf_iff_of_flipsAtCarrying hab hbc hac h1 h2 h3 hover
      ((flipsAtCarrying_iff_isoCarrying hab hbc hac h1 h2 h3 _ _).2 (IsoCarrying.refl _ _))).symm
  rcases h with (h | h) | ⟨h | h, -⟩ | h | h
  exacts [curl h, (curl h).symm, bigon h, (bigon h).symm, triangle h, (triangle h).symm]

/-- **Codes joined by Reidemeister moves** are diagrams of the same unoriented links. -/
theorem exists_isDiagramOf_iff_of_reidemeisterEquivalent (h : D.ReidemeisterEquivalent D') :
    (∃ o, D.IsDiagramOf o L) ↔ ∃ o', D'.IsDiagramOf o' L := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    exact ih.trans (hs.elim exists_isDiagramOf_iff_of_iso
      exists_isDiagramOf_iff_of_isReidemeisterMove)

/-- **Reidemeister's theorem for codes**: two of them are joined by relabellings and Reidemeister
moves exactly if the links of which they are diagrams are equivalent as unoriented links. -/
theorem reidemeisterEquivalent_iff_unorientedEquivalent {o : D.Orientation} {o' : D'.Orientation}
    (h : D.IsDiagramOf o L) (h' : D'.IsDiagramOf o' L') :
    D.ReidemeisterEquivalent D' ↔ L.UnorientedEquivalent L' := by
  refine ⟨fun hD => ?_, fun hL => ?_⟩
  · obtain ⟨o₁, h₁⟩ := (exists_isDiagramOf_iff_of_reidemeisterEquivalent hD).1 ⟨o, h⟩
    obtain ⟨ε, hε⟩ := h₁.exists_reorient o'
    exact (Knot.Link.unorientedEquivalent_reorient L ε).trans
      (hε.equivalent h').unorientedEquivalent
  · obtain ⟨o₁, h₁⟩ := Skein.KauffmanSphere.isDiagramOf_of_unorientedEquivalent h hL
    exact h₁.reidemeisterEquivalent h'

end Checks.CodeMoves
