/-
The rows of a sliced front picture.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.PlaceWord
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Push
import Canon.Lemmas.RibbonGraph.SectionPlaces
import Canon.Lemmas.RibbonGraph.Surface.Locality.Cut

/-!
# Rows of front pictures

A row at a height lists the passes of the ribbons through it from left to right.  Pushes keep
rows, and at a height where a diagram is vertical in the plane of the centres, framed towards the
viewer, the row is a section with its word of colours and directions.

## Main definitions

* `RibbonGraphB.Diagram.IsRowAt`: a row.
* `RibbonGraphB.Diagram.rowSign`, `RibbonGraphB.Diagram.rowWord`: its directions and its word.

## Main results

* `RibbonGraphB.Diagram.IsRowAt.pushPoint_lt`: pushes keep rows.
* `RibbonGraphB.Diagram.IsRowAt.exists_section`: the section.
-/

open CategoryTheory MonoidalCategory Set Filter
open DefectTQFT.FRS
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The passes of the ribbons through a height, from left to right. -/
structure IsRowAt (D : Diagram A B) (z : ℝ) {n : ℕ} (r : Fin n → Fin D.graph.ribbons)
    (s : Fin n → ℝ) : Prop where
  mem : ∀ i, s i ∈ Icc (0 : ℝ) 1
  height : ∀ i, (D.strand (r i) (s i)).2.2 = z
  ordered : StrictMono fun i => (D.strand (r i) (s i)).2.1
  all : ∀ r', ∀ u ∈ Icc (0 : ℝ) 1, (D.strand r' u).2.2 = z → ∃ i, r' = r i ∧ u = s i

/-- The direction of a ribbon at one of its passes, `true` when it points up there. -/
def rowSign (D : Diagram A B) (r : Fin D.graph.ribbons) (s : ℝ) : Bool :=
  if 0 < (deriv (D.strand r) s).2.2 then D.graph.dir r else !D.graph.dir r

/-- The word of a list of passes. -/
def rowWord (D : Diagram A B) {n : ℕ} (r : Fin n → Fin D.graph.ribbons) (s : Fin n → ℝ) :
    List (C × Bool) :=
  List.ofFn fun i => (D.colouring.ribbon (r i), D.rowSign (r i) (s i))

namespace IsRowAt

variable {D : Diagram A B} {z : ℝ} {n : ℕ} {r : Fin n → Fin D.graph.ribbons} {s : Fin n → ℝ}

/-- A push keeps the order in a row. -/
theorem pushPoint_lt (h : D.IsRowAt z r s) {φ : ℝ → ℝ} {γ : ℝ × ℝ → ℝ}
    (hp : D.IsDepthPush φ γ) :
    StrictMono fun i => (pushPoint φ γ (D.strand (r i) (s i))).2.1 := fun i j hij => by
  have e : ∀ k, (D.strand (r k) (s k)).2 = ((D.strand (r k) (s k)).2.1, z) := fun k =>
    Prod.ext rfl (h.height k)
  show (D.strand _ _).2.1 + γ _ < (D.strand _ _).2.1 + γ _
  rw [e i, e j]
  exact hp.strictMono_slide z (h.ordered hij)

/-- **The section at a row** where the diagram is vertical in the plane of the centres and
framed towards the viewer. -/
theorem exists_section (h : D.IsRowAt z r s) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hcoupon : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ≠ z)
    (hne : ∀ i, (deriv (D.strand (r i)) (s i)).2.2 ≠ 0)
    (hframe : ∀ r' u, D.framing r' u = (1, 0, 0))
    (hfst : ∀ r' u, (D.strand r' u).2.2 = z → (D.strand r' u).1 = 1 / 2)
    (hvert : ∀ i, ∀ᶠ u in 𝓝 (s i), (D.strand (r i) u).1 = 1 / 2 ∧
      (D.strand (r i) u).2.1 = (D.strand (r i) (s i)).2.1) :
    D.toSurface.IsCut z ∧ ∃ W : Boundary C, W.IsCentred ∧
      W.toSurface.IsSection D.toSurface.figure z ∧ W.colWord = D.rowWord r s ∧
        ∀ top i, ∃ hi : i.1 < n, DefectTQFT.FrobeniusNetwork.edgePoints W top i =
          ((D.strand (r ⟨i.1, hi⟩) (s ⟨i.1, hi⟩)).2.1, level top) := by
  have hspeed : ∀ r' u, D.toSurface.speed r' u = (deriv (D.strand r') u).2.2 := fun r' u =>
    ((hasFDerivAt_snd.comp_hasDerivAt u (hasFDerivAt_snd.comp_hasDerivAt u
      ((D.strand_contDiff r').differentiable (by simp) u).hasDerivAt) :) :
      HasDerivAt (fun t => (D.strand r' t).2.2) (deriv (D.strand r') u).2.2 u).deriv
  have hlev : D.toSurface.IsStraightLevel z :=
    { avoid := fun c q hq e => hcoupon c q hq e
      speed_ne := fun r' u hu e => by
        obtain ⟨i, rfl, rfl⟩ := h.all r' u hu e
        exact fun h0 => hne i ((hspeed _ _).symm.trans h0)
      straight := fun r' u hu e => by
        obtain ⟨i, rfl, rfl⟩ := h.all r' u hu e
        filter_upwards [(hvert i).filter_mono nhdsWithin_le_nhds] with t ht
        refine ⟨Prod.ext ?_ ht.2, ?_, ?_⟩
        · exact ht.1.trans (hfst _ _ (h.height i)).symm
        · show (D.framing _ _).1 = (D.framing _ _).1
          rw [hframe, hframe]
        · show (D.framing _ _).2.1 = (D.framing _ _).2.1
          rw [hframe, hframe] }
  refine ⟨hlev.isCut (Ioo_subset_Icc_self hz), ?_⟩
  have hε : ∀ i, D.rowSign (r i) (s i) =
      if 0 < deriv (fun u => (D.strand (r i) u).2.2) (s i) then D.graph.dir (r i)
      else !D.graph.dir (r i) := fun i => by
    rw [show deriv (fun u => (D.strand (r i) u).2.2) (s i) = _ from hspeed (r i) (s i)]
    rfl
  obtain ⟨_, hsec⟩ := exists_isSection_places (D := D)
    (fun r' u e => ⟨hfst r' u e, hframe r' u⟩) hz hlev r s _ (fun i => D.rowSign (r i) (s i))
    (fun i => ⟨h.mem i, Prod.ext rfl (h.height i)⟩) h.all hε h.ordered
  exact ⟨_, isCentred_placeBoundary _ _ _ _, hsec, colWord_placeBoundary _ _ _ _ h.ordered,
    fun top i => edgePoints_placeBoundary _ _ _ _ h.ordered top i⟩

end IsRowAt

end RibbonGraphB.Diagram

end
