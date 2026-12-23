/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.ClosedGraph
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.BookRegular
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SpotChart
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.StraightSupport

/-!
# The invariant of the dual graph of an open book

The straight picture of the flips of a word is inside the straight page, so at its book points it
is a graph in space off the closed braid whose image is the dual graph.  When an isotopy of space
brings the braid with this graph to closures of diagrams, the surgery invariant of the dual graph
is the surgery sum of the traces of the diagrams.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.exists_isGraphInvariant_book`: the invariant.
-/

open Set Filter Topology CategoryTheory MonoidalCategory RibbonGraphB DGGPR
open scoped Manifold ContDiff Real
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (bookLayering bookFlips bookWord rowTable bookSchedule)

universe w' v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Presentation

open Cell (bookChart IsStraightening slope straightFigure)
open Coordinates (bookSpot)

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, X)}
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G}
  {d : ReshetikhinTuraev.Component w → G}
  {k : Type v} [Field k] [IsAlgClosed k] {Cat : Type (v + 1)} [Category.{v} Cat] [Preadditive Cat]
  [Linear k Cat] [MonoidalCategory Cat] [MonoidalPreadditive Cat] [MonoidalLinear k Cat]
  [BraidedCategory Cat] [RigidCategory Cat] {θ : 𝟭 Cat ≅ 𝟭 Cat} {D₀ : k}

/-- **The invariant of the dual graph of an open book** from closures of diagrams. -/
theorem exists_isGraphInvariant_book (hθ : TensorCat.IsModular k θ)
    (hD₀ : D₀ ^ 2 = TensorCat.premodularDim k θ) [Fintype (TensorCat.SimpleClass Cat)]
    (P : Presentation φ w t d V.orientation g) [Nonempty V.carrier]
    (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅)
    {S : Fin (bookFlips w).length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {δ : Fin (bookFlips w).length → ℝ}
    (hS : ∀ j, IsStraightening (slope ((bookSchedule w).ratios j)) (δ j) (S j))
    {Cs : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
    (hh : IsHeights (fun j => (bookLayering w).quad j '' innerSquare) Cs h)
    {e : V.carrier ≃ₜ V.carrier}
    {he : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
    {τ : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ}
    {r : Fin (bookFlips w).length × Fin 4 → ℝ}
    (hT : ((bookLayering w).withHeights hh).IsTimed P.isBookMap_bookMap S e τ r)
    (hr : ∀ a, r a < δ a.1) (hl : 0 < (bookFlips w).length)
    (D : ((P.system hh hB).map e he).DualData Cat)
    {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : Manifold.IsSupportedFamily univ Φ)
    (hvert : ∃ ε > 0, ∀ i s, ∀ u ∈ Icc (0 : ℝ) ε,
      Φ 1 (linkStrand P.link i s + (0, 0, u)) = Φ 1 (linkStrand P.link i s) + (0, 0, u))
    {R b μ : ℝ} {box : ℝ → ℝ} (hbox : IsBox R b μ box)
    (A : (Fin P.m → TensorCat.SimpleClass Cat) → Boundary Cat) (hA : ∀ col, (A col).IsCentred)
    (Dg : ∀ col, Diagram (A col) (A col))
    (hDg : ∀ col, ((Dg col).figure ⊔ (A col).cylinder.map (stretchHeight 1 3)).map
        (boxMap R b μ box) =
      (linkFigure P.link (fun j => (col j).out) ⊔
        (straightFigure (centres (bookWord w) ∘ (bookSchedule w).time) (rowTable n) (bookFlips w) S
          (fun m j => D.obj (m, j)) (fun m => Arrow.mk (D.coupon m))
          (((bookLayering w).withHeights hh).colour fun a => D.obj a)).map
            (bookSpot (Stages.allLetters n) w (bookSchedule w).time)).map (Φ 1)) :
    ∃ T' : InManifold Cat V.orientation, T'.figure = D.innerFigure ∧
      ReshetikhinTuraev.IsGraphInvariant k θ D₀ T' 0
        (ReshetikhinTuraev.surgeryFactor k θ D₀
            (ReshetikhinTuraev.braidClosureValue.signature w) P.m *
          ∑ col, (∏ j, TensorCat.ribbonScalarDim k θ (col j).out) *
            TensorCat.endScalar k
              (TensorCat.ribbonTrace θ ((Dg col).presentedVal hθ.1.2 (hA col) (hA col)))) := by
  obtain ⟨T', hT'⟩ := D.exists_inManifold hB (P.isRegular_system_map hB hS hh hT)
    fun _ => Option.some_ne_none _
  obtain ⟨-, -, ε, hε, h₀, h₁⟩ := Cell.time_ends (bookSchedule w)
  set F := straightFigure (centres (bookWord w) ∘ (bookSchedule w).time) (rowTable n) (bookFlips w)
    S (fun m j => D.obj (m, j)) (fun m => Arrow.mk (D.coupon m))
    (((bookLayering w).withHeights hh).colour fun a => D.obj a)
  have hQ := Cell.quot_one P (Stages.monodromy_bookWord w)
  have hP := Cell.straightSupport_mem (bookSchedule w) hS hQ hl
  have hF₁ := fun z hz => hP _ (Cell.fst_straightFigure_mem (bookSchedule w) (S := S)
    (fun m j => D.obj (m, j)) (fun m => Arrow.mk (D.coupon m))
    (((bookLayering w).withHeights hh).colour fun a => D.obj a) z hz)
  have hF₂ := fun z hz u => hP _ (Cell.snd_straightFigure_mem (bookSchedule w) (S := S)
    (fun m j => D.obj (m, j)) (fun m => Arrow.mk (D.coupon m))
    (((bookLayering w).withHeights hh).colour fun a => D.obj a) z hz u)
  have hσ : ContDiff ℝ ∞ (bookSchedule w).time := Stages.contDiff_staircase _ _
  refine ⟨T', hT', isGraphInvariant_closure hθ hD₀ P T'
    (F.map (bookSpot (Stages.allLetters n) w (bookSchedule w).time))
    (Coordinates.fst_bookSpot_ne_linkStrand P hσ hε h₀ h₁ F hF₁)
    (Coordinates.snd_bookSpot_ne_linkStrand P hσ hε h₀ h₁ F hF₂) ?_ hΦ hvert hbox A hA Dg hDg⟩
  rw [Coordinates.image_bookSpot P hσ hε h₀ h₁ F hF₁ hF₂, hT']
  exact P.innerFigure_system_map hB hS hh hT hr D

end DefectTQFT.SurgeryHQFT.OpenBook.Presentation

end
