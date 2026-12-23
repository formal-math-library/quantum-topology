/-
Surgery invariants in open books for categories in any universe.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.ClosedGraph
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.BookRegular
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SpotChart
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.StraightSupport
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.AnyUniverse.ClosureInvariant

/-!
# Invariants in open books, in any universe

The formula for the surgery invariant of a dual graph in an open book through
round closures of diagrams, for a modular category whose objects lie in any universe.  The
version of `Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook` asks for objects in the universe after
that of the field, which its proof does not use.

## Main results

* `FieldTheoryResults.Orbifold.exists_isGraphInvariant_book`: the invariant of a dual graph.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR Manifold DefectTQFT
open scoped Manifold ContDiff Topology Real
open DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (bookLayering bookFlips bookWord rowTable bookSchedule)
open Cell (bookChart IsStraightening slope straightFigure)
open Coordinates (bookSpot)

universe w' v' u v

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D₀ : k}

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}

variable {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, X)}

/-- **The invariant of the dual graph of an open book** from closures of diagrams. -/
theorem exists_isGraphInvariant_book (hθ : TensorCat.IsModular k θ)
    (hD₀ : D₀ ^ 2 = TensorCat.premodularDim k θ) [Fintype (TensorCat.SimpleClass C)]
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
    (D : ((P.system hh hB).map e he).DualData C)
    {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : Manifold.IsSupportedFamily univ Φ)
    (hvert : ∃ ε > 0, ∀ i s, ∀ u ∈ Icc (0 : ℝ) ε,
      Φ 1 (linkStrand P.link i s + (0, 0, u)) = Φ 1 (linkStrand P.link i s) + (0, 0, u))
    {R b μ : ℝ} {box : ℝ → ℝ} (hbox : IsBox R b μ box)
    (A : (Fin P.m → TensorCat.SimpleClass C) → Boundary C) (hA : ∀ col, (A col).IsCentred)
    (Dg : ∀ col, Diagram (A col) (A col))
    (hDg : ∀ col, ((Dg col).figure ⊔ (A col).cylinder.map (stretchHeight 1 3)).map
        (OpenBook.boxMap R b μ box) =
      (linkFigure P.link (fun j => (col j).out) ⊔
        (straightFigure (centres (bookWord w) ∘ (bookSchedule w).time) (rowTable n) (bookFlips w) S
          (fun m j => D.obj (m, j)) (fun m => Arrow.mk (D.coupon m))
          (((bookLayering w).withHeights hh).colour fun a => D.obj a)).map
            (bookSpot (Stages.allLetters n) w (bookSchedule w).time)).map (Φ 1)) :
    ∃ T' : InManifold C V.orientation, T'.figure = D.innerFigure ∧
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

end FieldTheoryResults.Orbifold

end
