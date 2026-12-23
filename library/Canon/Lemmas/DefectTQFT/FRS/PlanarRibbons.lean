/-
The planar ribbons and the columns of a network of a world sheet.
-/
import Canon.DefectTQFT.FRS.Network
import Canon.Lemmas.DefectTQFT.FRS.HalfPlaneMaps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The planar ribbons and the columns of a network

A network of the prescription of Fuchs, Runkel and Schweigert is drawn on the world sheet, apart
from the columns over the bulk insertions: its planar ribbons neither cross nor twist, and the
columns over different insertions do not pass over each other.

## Main results

* `DefectTQFT.FRS.Network.IsPlacedIn.planar_apart`: planar ribbons do not cross in the projection.
* `DefectTQFT.FRS.Network.IsFRS.framing_planar`: they do not twist.
* `DefectTQFT.FRS.Network.IsPlacedIn.vertical_apart`: columns over different insertions are apart.
* `DefectTQFT.FRS.HalfPlane.not_isColumn_fullTurn`: a band which makes a full turn is no column.
-/

open CategoryTheory MonoidalCategory MonObj Set
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

namespace Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {D : Double X} {h : X.carrier → ℝ}

/-- **The planar ribbons are drawn without crossings**: on the world sheet two of them have no
common point, none meets itself, and they meet the coupons only where they are attached. -/
theorem IsPlacedIn.planar_apart (hN : N.IsPlacedIn h) {r : Fin N.graph.ribbons}
    (hr : N.IsPlanar r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∀ r', N.IsPlanar r' → ∀ s' ∈ Icc (0 : ℝ) 1, (N.strand r' s').1 = (N.strand r s).1 →
      r' = r ∧ s' = s) ∧
    ∀ c, ∀ q ∈ RibbonGraphB.unitSquare, N.plaque c q = (N.strand r s).1 →
      ∃ e top, (r, e) ∈ N.graph.legs c top ∧ s = RibbonGraphB.level e ∧
        q.2 = RibbonGraphB.level top :=
  ⟨fun r' hr' s' hs' he => N.strand_injective r' r s' hs' s hs
      (Prod.ext he (((hN.1 r' hr').1 s' hs').trans ((hN.1 r hr).1 s hs).symm)),
    fun c q hq he => N.strand_plaque r c s hs q hq (Prod.ext he.symm ((hN.1 r hr).1 s hs))⟩

/-- **The planar ribbons do not twist**: save on the ribbon of a boundary field, the white side
faces upwards from one end to the other. -/
theorem IsFRS.framing_planar (hN : N.IsFRS D) {r : Fin N.graph.ribbons} (hr : N.IsPlanar r)
    (hb : ∀ b, ¬ N.IsBoundaryLeg b r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    N.framing r s = (0, 1) := by
  have hend : ∀ e, N.framing r (RibbonGraphB.level e) = (0, 1) := fun e => by
    have hf : ¬ N.graph.IsFree (r, e) := fun hf => by
      obtain ⟨-, ⟨p, above, hv⟩ | ⟨b, hl⟩⟩ := (hN.1.2.2.2.2.2 r e).1 hf
      · exact hr p above hv
      · exact hb b hl
    simp only [RibbonGraphB.IsFree, N.annular_eq r, true_and, not_forall, not_not] at hf
    obtain ⟨c, top, hm⟩ := hf
    obtain ⟨xs, -, -, hF⟩ := N.legs_attached c top
    obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.1 hm
    have ha := List.Forall₂.get hF (i := n) hn (hF.length_eq ▸ hn)
    rw [List.get_eq_getElem, he] at ha
    exact ha.2.2
  rcases hs.1.eq_or_lt with rfl | h0
  · exact hend false
  rcases hs.2.eq_or_lt with rfl | h1
  · exact hend true
  · exact hN.2.1.2.1 r hr (fun b hl => absurd hl (hb b)) s ⟨h0, h1⟩

/-- **The columns over different bulk insertions do not pass over each other**, nor over the coupon
of the other field. -/
theorem IsPlacedIn.vertical_apart (hN : N.IsPlacedIn h) {p p' : X.Bulk} (hp : p ≠ p')
    {above : Bool} {r : Fin N.graph.ribbons} (hr : N.IsVertical p above r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (∀ above' r', N.IsVertical p' above' r' → ∀ s' ∈ Icc (0 : ℝ) 1,
      (N.strand r' s').1 ≠ (N.strand r s).1) ∧
    ∀ c, N.kind c = .bulkField p' → ∀ q ∈ RibbonGraphB.unitSquare,
      N.plaque c q ≠ (N.strand r s).1 := by
  obtain ⟨Φ, O, hO, hΦ⟩ := hN.2.2.2
  have hcol : ∀ p above r, N.IsVertical p above r → ∀ s ∈ Icc (0 : ℝ) 1,
      (N.strand r s).1 ∈ Φ p '' O p := fun p above r hr s hs => by
    obtain ⟨-, hsub, -, -, -, -, -, -, -, hcol⟩ := hΦ p
    obtain ⟨g, hg, hg0, hg1, hproj, -⟩ := hcol above r hr
    have hgI : g s ∈ Icc (0 : ℝ) 1 :=
      ⟨hg0 ▸ hg (left_mem_Icc.2 zero_le_one) hs hs.1,
        hg1 ▸ hg hs (right_mem_Icc.2 zero_le_one) hs.2⟩
    rw [hproj s hs]
    refine ⟨_, hsub ⟨⟨mul_nonneg ?_ hgI.1, ?_⟩, hgI.1, by linarith [hgI.2]⟩, rfl⟩
    · split <;> norm_num
    · split <;> linarith [hgI.2]
  have hd := Set.disjoint_left.1 (hO p' p hp.symm)
  refine ⟨fun above' r' hr' s' hs' he =>
      hd (hcol p' above' r' hr' s' hs') (he ▸ hcol p above r hr s hs), fun c hc q hq he => ?_⟩
  obtain ⟨-, hsub, -, -, -, -, -, -, hplaque, -⟩ := hΦ p'
  refine hd ?_ (hcol p above r hr s hs)
  rw [← he, hplaque c hc q hq]
  exact ⟨_, hsub ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1],
    by linarith [hq.2.2]⟩, rfl⟩

end Network

namespace HalfPlane

/-- A descent to the slot of `U` whose band makes a full turn on its way is no column, though at
both ends the band stands as that of a column. -/
theorem not_isColumn_fullTurn :
    ¬ IsColumn (fun _ : EuclideanHalfSpace 2 => (1 : ℝ)) (upperChart (0, 0)) upperChart true
      (fun s => (upperChart (s, s), 1 - s))
      (fun s => (Real.cos (2 * Real.pi * s) • EuclideanSpace.single 1 1,
        Real.sin (2 * Real.pi * s))) := by
  rintro ⟨g, hg, hg0, -, -, -, -, hframe⟩
  have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨a, b, he, hb, -⟩ := hframe _ hs
  have h0 : 0 ≤ g (1 / 2) := hg0 ▸ hg (by simp) (Ioo_subset_Icc_self hs) hs.1.le
  rw [(hasMFDerivAt_upperChart _ (show (0 : ℝ) < g (1 / 2) + 1 by linarith)).mfderiv] at he
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1)
    (show _ = ((1 : ℝ) * b) • L (1, 0) + a • L (0, 1) from he)
  have hc : Real.cos (2 * Real.pi * (1 / 2)) = -1 := by
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
  norm_num [L, hc] at h1
  linarith

end HalfPlane

end DefectTQFT.FRS
