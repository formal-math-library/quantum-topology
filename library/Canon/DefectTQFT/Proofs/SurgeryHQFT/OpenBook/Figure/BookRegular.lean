/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookSystem
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.BookDrawn
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.DrawnFigure

/-!
# The regular system of a presentation and its dual graph

For straightenings of the pieces of the flips of the word of a presentation there are heights and
a homeomorphism, fixing the boundaries of the tetrahedra, after which the system of the
presentation is regular and the dual graph of all data on it is the straight picture of the
flips in the straight coordinates of the open book.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.isRegular_system_map`: the system is regular.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.innerFigure_system_map`: the dual graph.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.exists_timed`: heights and homeomorphism exist.
-/

open Set Filter Topology CategoryTheory MonoidalCategory RibbonGraphB DGGPR
open scoped Manifold ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (bookLayering bookFlips bookWord rowTable bookSchedule monodromy_bookWord)

universe w' v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Presentation

open Cell (bookChart IsStraightening slope straightFigure)

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, X)}
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G}
  {d : ReshetikhinTuraev.Component w → G}
  (P : Presentation φ w t d V.orientation g)
  (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅)
  {S : Fin (bookFlips w).length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {δ : Fin (bookFlips w).length → ℝ}
  (hS : ∀ k, IsStraightening (slope ((bookSchedule w).ratios k)) (δ k) (S k))

section Exists

include hS in
/-- **Heights and a timed homeomorphism exist** for all straightenings of the pieces. -/
theorem exists_timed [CompactSpace V.carrier] :
    ∃ (Cs : Fin (bookLayering w).flips → Set (page n)) (h : ℕ → page n → ℝ)
      (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs h)
      (e : V.carrier ≃ₜ V.carrier) (τ : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ)
      (r : Fin (bookFlips w).length × Fin 4 → ℝ),
      ((bookLayering w).withHeights hh).IsTimed P.isBookMap_bookMap S e τ r ∧
        ∀ a, r a < δ a.1 :=
  (bookLayering w).exists_withHeights_isTimed P.isBookMap_bookMap hS

end Exists

variable {Cs : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs h)
  {e : V.carrier ≃ₜ V.carrier}
  {he : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
  {τ : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ}
  {r : Fin (bookFlips w).length × Fin 4 → ℝ}
  (hT : ((bookLayering w).withHeights hh).IsTimed P.isBookMap_bookMap S e τ r)

include hT hS

/-- The system carried by a timed homeomorphism is drawn by the straight coordinates. -/
theorem isDrawn_system_map :
    Cell.IsDrawn ((P.system hh hB).map e he)
      (bookChart P.quot (bookWord w) (bookSchedule w).time)
      (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w) S
      (Equiv.refl (Fin (bookFlips w).length)) τ
      ((bookLayering w).withHeights hh).faceLevel r :=
  Cell.isDrawn_of_isTimed P (bookSchedule w) (Stages.isCovering_bookFlips w)
    (fun _ => (congrFun (Stages.pageMonodromy_bookWord w) _).symm)
    (Stages.bookFlips_closing w) hh (monodromy_bookWord w) P.isBookMap_bookMap
    (fun _ _ => rfl) hT hS fun _ => rfl

/-- **The system carried by a timed homeomorphism is regular.** -/
theorem isRegular_system_map : ((P.system hh hB).map e he).IsRegular :=
  (P.isDrawn_system_map hB hS hh hT).isRegular_bookChart P (monodromy_bookWord w)
    (bookSchedule w) hS fun _ => Option.some_ne_none _

/-- **The dual graph of data on the carried system** is the straight picture of the flips. -/
theorem innerFigure_system_map {Cat : Type u} [Category.{v} Cat] [MonoidalCategory Cat]
    (hr : ∀ a, r a < δ a.1) (D : ((P.system hh hB).map e he).DualData Cat) :
    D.innerFigure = Figure.image (𝓡∂ (2 + 1))
      (bookChart P.quot (bookWord w) (bookSchedule w).time)
      (straightFigure (centres (bookWord w) ∘ (bookSchedule w).time) (rowTable n) (bookFlips w) S
        (fun m j => D.obj (m, j)) (fun m => Arrow.mk (D.coupon m))
        (((bookLayering w).withHeights hh).colour fun a => D.obj a)) := by
  have hD := P.isDrawn_system_map (he := he) hB hS hh hT
  have hW := monodromy_bookWord w
  obtain ⟨h₀, h₁, ε, hε, he₀, he₁⟩ := Cell.time_ends (bookSchedule w)
  have hchart : ∀ p : ℝ × ℝ × ℝ,
      Cell.straightPoint p ∈ Cell.straightDomain
        (centres (bookWord w) ((bookSchedule w).time (Int.fract p.2.2))) →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
        (bookChart P.quot (bookWord w) (bookSchedule w).time) p := fun p hp =>
    (Cell.isLocalDiffeomorphAt_bookChart P hW hε he₀ he₁ (Stages.contDiff_staircase _ _)
      hp).1.mdifferentiableAt (by simp)
  refine hD.innerFigure_eq (Cell.contDiff_centres_time (bookSchedule w))
    (fun a s hs => hchart _ ?_) (P.isRegular_system_map hB hS hh hT)
    (fun _ => Option.some_ne_none _) (fun m s hs => ?_) hS
    (fun m => ?_) hr (fun m => (bookSchedule w).valid m.isLt) (fun i => ?_)
    (fun k p hp => hchart _ (Cell.spider_mem_straightDomain (bookSchedule w)
      (Cell.quot_one P hW) hS k (Cell.piece_subset_openTetrahedron hp)))
    _ (fun k m b hkm h => ?_) fun k m b hmk _ h => ?_
  · obtain ⟨p, i, hp, hspan, ht, hcor⟩ :=
      hD.exists_table hS (fun m => (bookSchedule w).valid m.isLt) a hs
    rw [← hcor]
    exact (Cell.isLocalDiffeomorphAt_bookChart_lane P hW (bookSchedule w) hp i ht hspan).1
  · rw [Cell.centres_time_middle]
    exact Cell.centres_time_of_window _ m hs
  · rw [Cell.centres_time_middle]
    exact (bookSchedule w).coeff_smul_position m
  · obtain ⟨f, hf, b, hb⟩ := Stages.exists_pair w i
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hf
    exact ⟨⟨m, hm⟩, b, hb⟩
  · exact ((bookLayering w).withHeights hh).colour_lowerFace _ k m b hkm h
  · exact ((bookLayering w).withHeights hh).colour_upperFace _
      (fun a => (D.obj_mate a _ rfl).symm) k m b hmk h

end DefectTQFT.SurgeryHQFT.OpenBook.Presentation

end
