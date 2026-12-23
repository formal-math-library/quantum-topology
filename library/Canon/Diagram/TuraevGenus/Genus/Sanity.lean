import Canon.Diagram.TuraevGenus.Genus
import Canon.Diagram.Witnesses.Standard
import Canon.Knot.TuraevGenus
import Canon.Lemmas.Diagram.AllARibbonGraph
import Canon.Lemmas.Diagram.CircleParity
import Canon.Lemmas.Diagram.ConnectSumAlternating
import Canon.Lemmas.Diagram.DualState
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Diagram.Pieces
import Canon.LinkPoly.KauffmanBracket.Sanity
import Canon.Lemmas.TuraevGenus.RibbonGraph
import Mathlib.Tactic

/-!
# Tests of the Turaev genus
-/

namespace Diagram.PD.TuraevGenusSanity

open Example
open scoped Manifold

/-- A diagram without crossings has genus zero: its Turaev surface is a sphere for each circle. -/
theorem turaevGenus_unlink (k : ℕ) : (unlink k).turaevGenus = 0 := by
  have hp : (unlink k).numPieces = 0 := (unlink k).numPieces_eq_zero_iff.2 rfl
  have h0 : ∀ s, (unlink k).numCircles s = k := by
    intro s
    show Diagram.numCycles _ / 2 + k = k
    have : IsEmpty (unlink k).Dart := ⟨fun d => d.1.elim0⟩
    rw [LinkPoly.KauffmanBracketSanity.numCycles_of_isEmpty]
    omega
  rw [turaevGenus, h0, h0, hp]
  show (2 * (((0 : ℕ) : ℤ) + (k : ℤ)) + ((0 : ℕ) : ℤ) - k - k) / 2 = 0
  omega

/-- The two diagrams of the unknot with one crossing have genus zero. -/
theorem turaevGenus_kink : kink.turaevGenus = 0 ∧ kinkNeg.turaevGenus = 0 := by decide

/-- Standard alternating diagrams have genus zero. -/
theorem turaevGenus_alternating :
    hopf.turaevGenus = 0 ∧ trefoilLeft.turaevGenus = 0 ∧ trefoilRight.turaevGenus = 0 ∧
      figureEight.turaevGenus = 0 := by decide

/-- The Hopf link diagram with one crossing changed, two circles lying one above the other and
crossing twice, has genus one although the unlink has diagrams of genus zero; the diagram of the
unknot with two curls has genus zero although it is not alternating. -/
theorem turaevGenus_changed :
    (hopf.crossingChange ⟨0, by decide⟩).turaevGenus = 1 ∧
      twoCrossingUnknot.turaevGenus = 0 := by decide

/-- The standard diagram of `8_19`, a knot that is not alternating, has genus one. -/
theorem turaevGenus_knot819 : knot819.turaevGenus = 1 := by decide +kernel

/-- The mirror images of these diagrams have the same genus. -/
theorem turaevGenus_mirror :
    trefoilLeft.mirror.turaevGenus = 0 ∧ (hopf.crossingChange ⟨1, by decide⟩).mirror.turaevGenus = 1 := by decide

/-- A trefoil next to a free circle: two pieces, genus zero. -/
theorem turaevGenus_trefoil_circle :
    ({ trefoilLeft with loops := 1 } : PD).turaevGenus = 0 ∧
      ({ hopf.crossingChange ⟨0, by decide⟩ with loops := 2 } : PD).turaevGenus = 1 := by decide

/-- For every diagram the halved number is even and non-negative, so the genus is a natural number
with `2 g = 2 k + c - s_A - s_B`. -/
theorem two_mul_turaevGenus (D : PD) :
    0 ≤ D.turaevGenus ∧
      2 * D.turaevGenus = 2 * ((D.numPieces : ℤ) + D.loops) + D.numCrossings -
        D.numCircles (fun _ => false) - D.numCircles (fun _ => true) := by
  have h1 := D.numCircles_add_numCircles_le
  have h2 := D.isPlanar.numCircles_add_card_mod_two (fun _ => false) fun _ => true
  have ef : (Finset.univ.filter fun _ : D.Crossing => false = true).card = 0 := by simp
  have et : (Finset.univ.filter fun _ : D.Crossing => true = true).card = D.numCrossings := by simp
  rw [ef, et] at h2
  rw [turaevGenus]
  omega

/-- For a connected diagram the genus is half of `2 + c - s_A - s_B`. -/
theorem two_mul_turaevGenus_of_isConnected (D : PD) (h : D.IsConnected) :
    2 * D.turaevGenus = 2 + (D.numCrossings : ℤ) - D.numCircles (fun _ => false) -
      D.numCircles (fun _ => true) := by
  rw [(two_mul_turaevGenus D).2]
  have := D.isConnected_iff_numPieces_add_loops.1 h
  omega

/-- The genus of the diagram is the genus of the oriented ribbon graph of its all-`A` state,
built from any checkerboard colouring, and every diagram has such a colouring. -/
theorem turaevGenus_eq_genus_allARibbonGraph (D : PD) :
    (∃ χ : D.Dart → Bool, D.IsCheckerboardColouring χ) ∧
      ∀ (χ : D.Dart → Bool) (hχ : D.IsCheckerboardColouring χ),
        D.turaevGenus = ((D.allARibbonGraph χ hχ).genus : ℤ) :=
  ⟨D.exists_isCheckerboardColouring, fun _ hχ => (D.genus_allARibbonGraph hχ).symm⟩

/-- The mirror image of every diagram has the same genus: it exchanges the states `A` and `B`. -/
theorem turaevGenus_mirror_eq (D : PD) : D.mirror.turaevGenus = D.turaevGenus := by
  have hA : D.mirror.numCircles (fun _ => false) = D.numCircles (fun _ => true) :=
    LinkPoly.KauffmanBracketSanity.numCircles_mirror D fun _ => false
  have hB : D.mirror.numCircles (fun _ => true) = D.numCircles (fun _ => false) :=
    LinkPoly.KauffmanBracketSanity.numCircles_mirror D fun _ => true
  have hp : D.mirror.numPieces = D.numPieces := by
    show (Finset.univ.image fun c => D.mirror.ball c D.numCrossings).card =
      (Finset.univ.image fun c => D.ball c D.numCrossings).card
    simp only [← reach_edge]
    rfl
  have hl : D.mirror.loops = D.loops := rfl
  have hn : D.mirror.numCrossings = D.numCrossings := rfl
  unfold turaevGenus
  omega

/-- The genus is that of the all-`B` ribbon graph as well, the all-`A` graph of the mirror
image. -/
theorem turaevGenus_eq_genus_allBRibbonGraph (D : PD) :
    ∀ (χ : D.mirror.Dart → Bool) (hχ : D.mirror.IsCheckerboardColouring χ),
      D.turaevGenus = ((D.mirror.allARibbonGraph χ hχ).genus : ℤ) := fun χ hχ => by
  rw [D.mirror.genus_allARibbonGraph hχ, turaevGenus_mirror_eq]

/-- Duality on the Turaev surface: the all-`A` ribbon graph has a vertex for each circle of the
all-`A` state, an edge for each crossing and a face for each circle of the all-`B` state. -/
theorem allARibbonGraph_duality (D : PD) {χ : D.Dart → Bool}
    (hχ : D.IsCheckerboardColouring χ) :
    Nat.card (D.Circle fun _ => false) = D.numCircles (fun _ => false) ∧
      Nat.card (D.allARibbonGraph χ hχ).Edge = D.numCrossings ∧
      (D.allARibbonGraph χ hχ).numBoundary Set.univ = D.numCircles (fun _ => true) := by
  obtain ⟨e, -⟩ := exists_allARibbonGraph_edgeEquiv hχ
  refine ⟨?_, by rw [Nat.card_congr e, Nat.card_fin], ?_⟩
  · rw [Nat.card_eq_fintype_card, card_circle]
  · rw [numBoundary_allARibbonGraph hχ Set.univ Finset.univ (by simp)]
    simp

/-- A connected alternating diagram has genus zero: the Turaev surface is the sphere. -/
theorem turaevGenus_eq_zero_of_isAlternating (D : PD) (hc : D.IsConnected)
    (ha : D.IsAlternating) : D.turaevGenus = 0 :=
  hc.turaevGenus_eq_zero_iff_numCircles.2 (hasMaxCircles_of_isAlternating hc ha).numCircles_add

/-- A prime connected diagram of genus zero is alternating. -/
theorem isAlternating_of_turaevGenus_eq_zero (D : PD) (hc : D.IsConnected) (hp : D.IsPrime)
    (h0 : D.turaevGenus = 0) : D.IsAlternating :=
  hp.isAlternating_of_numCircles_add hc (hc.turaevGenus_eq_zero_iff_numCircles.1 h0)

/-- The genus adds over connected sums of connected diagrams. -/
theorem turaevGenus_connectSum (D₁ D₂ : PD) (a : D₁.Dart) (b : D₂.Dart) (h₁ : D₁.IsConnected)
    (h₂ : D₂.IsConnected) :
    (D₁.connectSum a D₂ b).turaevGenus = D₁.turaevGenus + D₂.turaevGenus := by
  have e := two_mul_turaevGenus_of_isConnected _ (isConnected_connectSum (a := a) (b := b) h₁ h₂)
  have e₁ := two_mul_turaevGenus_of_isConnected D₁ h₁
  have e₂ := two_mul_turaevGenus_of_isConnected D₂ h₂
  have hn : (D₁.connectSum a D₂ b).numCrossings = D₁.numCrossings + D₂.numCrossings := rfl
  have hk := numCircles_connectSum_const_add (a := a) (b := b)
  omega

/-- Two diagrams of `8_19` joined have genus two. -/
theorem turaevGenus_knot819_sum :
    (knot819.connectSum (⟨0, by decide⟩, 0) knot819 (⟨0, by decide⟩, 0)).turaevGenus = 2 := by
  have hc : knot819.IsConnected :=
    (PD.isConnected_iff_numPieces_add_loops _).2 (by decide +kernel)
  rw [turaevGenus_connectSum _ _ _ _ hc hc, turaevGenus_knot819]
  norm_num

/-- The arcs of a diagram of the knot `8_21`, the closure of the braid
`σ₁⁻³ σ₂⁻¹ σ₁² σ₂⁻²`, up to mirror image: at every crossing the darts are `0` below left, `1`
below right, `2` above right and `3` above left. -/
def knot821Edge : Fin 8 × ZMod 4 → Fin 8 × ZMod 4
  | (0, 0) => (5, 3)
  | (0, 1) => (7, 3)
  | (0, 2) => (1, 1)
  | (0, 3) => (1, 0)
  | (1, 0) => (0, 3)
  | (1, 1) => (0, 2)
  | (1, 2) => (2, 1)
  | (1, 3) => (2, 0)
  | (2, 0) => (1, 3)
  | (2, 1) => (1, 2)
  | (2, 2) => (3, 0)
  | (2, 3) => (4, 0)
  | (3, 0) => (2, 2)
  | (3, 1) => (7, 2)
  | (3, 2) => (6, 1)
  | (3, 3) => (4, 1)
  | (4, 0) => (2, 3)
  | (4, 1) => (3, 3)
  | (4, 2) => (5, 1)
  | (4, 3) => (5, 0)
  | (5, 0) => (4, 3)
  | (5, 1) => (4, 2)
  | (5, 2) => (6, 0)
  | (5, 3) => (0, 0)
  | (6, 0) => (5, 2)
  | (6, 1) => (3, 2)
  | (6, 2) => (7, 1)
  | (6, 3) => (7, 0)
  | (7, 0) => (6, 3)
  | (7, 1) => (6, 2)
  | (7, 2) => (3, 1)
  | (7, 3) => (0, 1)

/-- `knot821Edge` exchanges the two ends of every arc. -/
theorem knot821Edge_edge : ∀ d, knot821Edge (knot821Edge d) = d := by decide +kernel

/-- The two ends of an arc of `knot821Edge` are different darts. -/
theorem knot821Edge_ne : ∀ d, knot821Edge d ≠ d := by decide +kernel

/-- A diagram of the knot `8_21`, the source's example. -/
def knot821 : PD :=
  @PD.mk 8 knot821Edge knot821Edge_edge knot821Edge_ne
    (PD.overOfOdd fun c => decide (c.1 = 4 ∨ c.1 = 5)) (PD.overOfOdd_rot _) 0 ⟨by decide +kernel⟩

/-- The source's example `8_21`: eight crossings, three and five circles in the two extreme
states, so Euler characteristic `3 - 8 + 5 = 0` and genus one. -/
theorem turaevGenus_knot821 :
    knot821.numComponentsB = 1 ∧ knot821.numCircles (fun _ => false) = 3 ∧
      knot821.numCircles (fun _ => true) = 5 ∧ knot821.turaevGenus = 1 := by decide +kernel

/-- The Turaev genus of a link is the least genus of its diagrams: some diagram attains it and
none has less. -/
theorem turaevGenus_link_least {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    (∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o L ∧ P.turaevGenus = L.turaevGenus) ∧
      ∀ (P : PD) (o : P.Orientation), P.IsDiagramOf o L → (L.turaevGenus : ℤ) ≤ P.turaevGenus := by
  obtain ⟨P₀, o₀, h₀⟩ := PD.exists_isDiagramOf_link L
  refine ⟨Nat.sInf_mem (s := {g : ℕ | ∃ (P : PD) (o : P.Orientation),
    P.IsDiagramOf o L ∧ P.turaevGenus = (g : ℤ)})
    ⟨P₀.turaevGenus.toNat, P₀, o₀, h₀, (Int.toNat_of_nonneg P₀.turaevGenus_nonneg).symm⟩,
    fun P o h => ?_⟩
  have h0 := P.turaevGenus_nonneg
  have := Nat.sInf_le (s := {g : ℕ | ∃ (P : PD) (o : P.Orientation),
    P.IsDiagramOf o L ∧ P.turaevGenus = (g : ℤ)})
    (show P.turaevGenus.toNat ∈ _ from ⟨P, o, h, (Int.toNat_of_nonneg h0).symm⟩)
  show ((sInf _ : ℕ) : ℤ) ≤ _
  omega

/-- So the knot of the source's diagram of `8_21` has Turaev genus at most one. -/
theorem exists_knot821_link : ∀ o : knot821.Orientation, ∃ (k : ℕ)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
    knot821.IsDiagramOf o L ∧ L.turaevGenus ≤ 1 := fun o => by
  obtain ⟨k, L, hL⟩ := knot821.exists_isDiagramOf o
  refine ⟨k, L, hL, ?_⟩
  have := (turaevGenus_link_least L).2 _ o hL
  have := turaevGenus_knot821.2.2.2
  omega

end Diagram.PD.TuraevGenusSanity
