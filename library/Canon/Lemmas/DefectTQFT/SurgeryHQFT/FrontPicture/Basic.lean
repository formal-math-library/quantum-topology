/-
Ribbon diagrams seen from the front.
-/
import Canon.Lemmas.DefectTQFT.FRS.Sketch.DepthFraming
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponLanes
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.PlanarProjection

/-!
# Pictures seen from the front

The picture of a ribbon diagram with upright coupons in the plane of the centres is its projection
to that plane, when no ribbon is seen end on and no ribbon is seen over a coupon outside its
legs.  If the framings stay on the side of the viewer, they can all be turned towards the viewer
without a change of the value.

## Main definitions

* `RibbonGraphB.Diagram.IsFrontPicture`: such diagrams.

## Main results

* `RibbonGraphB.Diagram.IsFrontPicture.exists_frontFramed`: the turned framings.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- A diagram shown by its projection to the plane of the centres. -/
structure IsFrontPicture (D : Diagram A B) : Prop where
  /-- There is no closed ribbon. -/
  annular : ∀ r, D.graph.annular r = false
  /-- The coupons are upright rectangles in the plane of the centres. -/
  upright : ∀ c, ∃ l r b t : ℝ, l < r ∧ b < t ∧
    ∀ q ∈ unitSquare, D.plaque c q = (1 / 2, l + (r - l) * q.1, b + (t - b) * q.2)
  /-- No ribbon is seen end on. -/
  immersed : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2 ≠ 0
  /-- A ribbon is seen over a coupon at its legs alone. -/
  avoids : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
    (D.strand r s).2 = (D.plaque c q).2 →
      ∃ e top, (r, e) ∈ D.graph.legs c top ∧ s = level e ∧ q.2 = level top

/-- Where the framing of a ribbon is seen along the ribbon it points to the viewer: then no
ribbon makes a full turn around its own direction. -/
def IsFramedToViewer (D : Diagram A B) : Prop :=
  ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    (D.framing r s).2.1 * (deriv (D.strand r) s).2.2 =
        (D.framing r s).2.2 * (deriv (D.strand r) s).2.1 →
      0 < viewerPart (deriv (D.strand r) s) (D.framing r s)

/-- Framings on the side of the viewer point to the viewer. -/
theorem isFramedToViewer_of_viewerPart_pos {D : Diagram A B}
    (h : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, 0 < viewerPart (deriv (D.strand r) s) (D.framing r s)) :
    D.IsFramedToViewer :=
  fun r s hs _ => h r s hs

namespace IsFrontPicture

variable {D : Diagram A B}

theorem fderiv_plaque_fst (hD : D.IsFrontPicture) (c : Fin D.graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) (v : ℝ × ℝ) : (fderiv ℝ (D.plaque c) q v).1 = 0 := by
  obtain ⟨l, r, b, t, -, -, hu⟩ := hD.upright c
  obtain ⟨h₁, h₂⟩ := DefectTQFT.FrobeniusNetwork.fderiv_plaque_rectangle hu hq
  have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [e, map_add, map_smul, map_smul, h₁, h₂]
  simp

/-- At a leg a ribbon is in the plane of the centres and parallel to it. -/
theorem leg_fst (hD : D.IsFrontPicture) {c : Fin D.graph.coupons} {top : Bool}
    {b : Fin D.graph.ribbons × Bool} (hb : b ∈ D.graph.legs c top) :
    (D.strand b.1 (level b.2)).1 = 1 / 2 ∧ (deriv (D.strand b.1) (level b.2)).1 = 0 := by
  obtain ⟨xs, -, h2, h3⟩ := D.legs_attached c top
  obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_iff_get.1 hb
  have hi' : i < xs.length := (List.forall₂_iff_get.1 h3).1 ▸ hi
  obtain ⟨hp, ⟨a, β, -, hd⟩, -⟩ := (List.forall₂_iff_get.1 h3).2 i hi hi'
  set x := xs.get ⟨i, hi'⟩
  set b := (D.graph.legs c top).get ⟨i, hi⟩
  have hq : (x, level top) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self (h2 _ (List.get_mem _ _)), by cases top <;> simp [level]⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨l, r, b', t, -, -, hu⟩ := hD.upright c
    rw [hp, hu _ hq]
  · have e := congrArg Prod.fst hd
    simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, hD.fderiv_plaque_fst c hq, mul_zero,
      add_zero] at e
    exact (mul_eq_zero.1 e).resolve_left (neg_ne_zero.2 (outward_ne_zero _))

/-- The framing towards the viewer forms a diagram with the same ribbons and coupons. -/
theorem exists_frontDiagram (hD : D.IsFrontPicture) (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ D' : Diagram A B, D'.shape =
      Shape.mk D.graph D.colouring D.strand (fun _ _ => (1, 0, 0)) D.plaque := by
  refine ⟨{ D with
    framing := fun _ _ => (1, 0, 0)
    framing_contDiff := fun _ => contDiff_const
    framing_independent := fun r s hs => ?_
    annular_periodic := fun r hr => by simp [hD.annular r] at hr
    legs_attached := fun c top => ?_
    free_end := fun b hb => ?_ }, rfl⟩
  · refine linearIndependent_of_viewerPart (hD.immersed r s hs) ?_
    simp only [viewerPart, zero_mul, one_mul, mul_zero, add_zero, sub_zero]
    refine fun h => hD.immersed r s hs (Prod.ext (sq_eq_zero_iff.1 ?_) (sq_eq_zero_iff.1 ?_)) <;>
      linarith [sq_nonneg (deriv (D.strand r) s).2.1, sq_nonneg (deriv (D.strand r) s).2.2]
  · obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
    refine ⟨xs, h1, h2, List.forall₂_iff_get.2
      ⟨(List.forall₂_iff_get.1 h3).1, fun i hi hi' => ?_⟩⟩
    obtain ⟨hp, hd, -⟩ := (List.forall₂_iff_get.1 h3).2 i hi hi'
    refine ⟨hp, hd, ?_⟩
    have hq : (xs.get ⟨i, hi'⟩, level top) ∈ unitSquare :=
      ⟨Ioo_subset_Icc_self (h2 _ (List.get_mem _ _)), by cases top <;> simp [level]⟩
    obtain ⟨l, r, b, t, hlr, hbt, hu⟩ := hD.upright c
    rw [(DefectTQFT.FrobeniusNetwork.fderiv_plaque_rectangle hu hq).1,
      (DefectTQFT.FrobeniusNetwork.fderiv_plaque_rectangle hu hq).2]
    simp [det3]
    exact mul_neg_of_pos_of_neg (sub_pos.2 hlr) (sub_neg.2 hbt)
  · obtain ⟨top, a, ha, hcol, hdir, hpt, -, hev⟩ := D.free_end b hb
    have hc : a.2.1 = (1, 0) := by
      cases top
      · exact (hA a ha).2
      · exact (hB a ha).2
    refine ⟨top, a, ha, hcol, hdir, hpt, ?_, hev.mono fun s hs => ⟨hs.1, hs.2.1, rfl⟩⟩
    rw [hc]

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Framings to the viewer are turned towards the viewer.** -/
theorem exists_frontFramed (hD : D.IsFrontPicture) (hθ : TensorCat.IsRibbon θ)
    (hA : A.IsCentred) (hB : B.IsCentred)
    (hfront : D.IsFramedToViewer) :
    ∃ D' : Diagram A B, D'.shape =
        Shape.mk D.graph D.colouring D.strand (fun _ _ => (1, 0, 0)) D.plaque ∧
      D.presentedVal hθ hA hB = D'.presentedVal hθ hA hB := by
  obtain ⟨D', hD'⟩ := hD.exists_frontDiagram hA hB
  refine ⟨D', hD', DefectTQFT.FRS.presentedVal_eq_of_depthFramed hθ hA hB hD' hD.annular
    (fun c q hq v => hD.fderiv_plaque_fst c hq v) fun r => ⟨0, fun s hs him => ?_⟩⟩
  rw [zero_mul, DefectTQFT.FRS.im_depthCoord, sub_eq_zero] at him
  rw [DefectTQFT.FRS.re_depthCoord]
  refine lt_of_lt_of_eq (hfront r s hs him) ?_
  simp only [viewerPart]
  ring

end IsFrontPicture

end RibbonGraphB.Diagram

end
