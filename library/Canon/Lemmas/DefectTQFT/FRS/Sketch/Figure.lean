/-
The figures of the diagrams of a sketch.
-/
import Canon.Lemmas.DefectTQFT.FRS.Sketch.Basic

/-!
# The figure of a sketch

The diagram of a window of a sketch shows every point of a ribbon between the two cuts once, with
the direction of rising heights and the framing towards the viewer, and the rectangles in between.

## Main results

* `DefectTQFT.FRS.GraphSketch.mem_strandFigure_diagram`: the ribbons.
* `DefectTQFT.FRS.GraphSketch.couponFigure_diagram`: the rectangles.
* `DefectTQFT.FRS.GraphSketch.IsStill.cubeSpeed_eq`: straight ribbons point upwards.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS.GraphSketch

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (S : GraphSketch C)

/-- Between the heights `lo` and `hi` every ribbon stands still in the plane of the centres and
passes from one to the other. -/
def IsStill (lo hi : ℝ) : Prop :=
  ∀ r, ∀ h ∈ Icc (S.start r) (S.finish r), h ∈ Ioo lo hi →
    S.start r ≤ lo ∧ hi ≤ S.finish r ∧
      ∀ h' ∈ Icc lo hi, S.path r h' = S.path r h ∧ S.depth r h' = 1 / 2

variable {S}

/-- Inside such an interval the ribbons point upwards. -/
theorem IsStill.cubeSpeed_eq {lo hi : ℝ} (hs : S.IsStill lo hi) (a b : ℝ) {r : S.Ribbon} {h : ℝ}
    (hh : h ∈ Icc (S.start r) (S.finish r)) (hlt : h ∈ Ioo lo hi) :
    S.cubeSpeed a b r h = (0, 0, (b - a)⁻¹) := by
  have hev : ∀ᶠ h' in 𝓝 h, h' ∈ Icc lo hi :=
    mem_of_superset (Ioo_mem_nhds hlt.1 hlt.2) Ioo_subset_Icc_self
  have h1 : S.path r =ᶠ[𝓝 h] fun _ => S.path r h :=
    hev.mono fun h' hm => ((hs r h hh hlt).2.2 h' hm).1
  have h2 : S.depth r =ᶠ[𝓝 h] fun _ => (1 / 2 : ℝ) :=
    hev.mono fun h' hm => ((hs r h hh hlt).2.2 h' hm).2
  simp only [cubeSpeed, h1.deriv_eq, h2.deriv_eq, deriv_const]

/-- At a cut the ribbons point upwards. -/
theorem IsCut.cubeSpeed_eq {a : ℝ} (ha : S.IsCut a) (l m : ℝ) {r : S.Ribbon}
    (hr : S.start r < a ∧ a < S.finish r) : S.cubeSpeed l m r a = (0, 0, (m - l)⁻¹) := by
  have h := (ha.vertical r hr.1 hr.2).2
  have h1 : S.path r =ᶠ[𝓝 a] fun _ => S.path r a := h.mono fun _ h => h.1
  have h2 : S.depth r =ᶠ[𝓝 a] fun _ => S.depth r a := h.mono fun _ h => h.2
  simp only [cubeSpeed, h1.deriv_eq, h2.deriv_eq, deriv_const]

variable (S) [RightRigidCategory C] {a b : ℝ} (h : S.IsWindow a b)

/-- **The ribbons of the diagram of a window.** -/
theorem mem_strandFigure_diagram {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (S.diagram h).strandFigure ↔
      ∃ r, ∃ t ∈ Icc (S.start r) (S.finish r), t ∈ Icc a b ∧
        ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ γ : ℝ, z = (S.cubePoint a b r t,
          α • S.cubeSpeed a b r t,
          β • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + γ • S.cubeSpeed a b r t, S.colour r) := by
  constructor
  · rintro ⟨r, s, hs, α, hα, β, hβ, γ, rfl⟩
    obtain ⟨r, rfl⟩ := (S.ribbonNo a b).surjective r
    have hm := S.timeHeight_mem h.lt r hs
    have hL := sub_pos.2 (S.span_lt h.lt r.2)
    refine ⟨r, S.timeHeight a b r s, ⟨(le_max_right _ _).trans hm.1,
      hm.2.trans (min_le_right _ _)⟩, ⟨(le_max_left _ _).trans hm.1, hm.2.trans (min_le_left _ _)⟩,
      α * (min b (S.finish r) - max a (S.start r)), mul_pos hα hL, β, hβ,
      γ * (min b (S.finish r) - max a (S.start r)), ?_⟩
    simp only [diagram, graph, Equiv.symm_apply_apply, S.deriv_strand, smul_smul, outward,
      if_true, mul_one]
  · rintro ⟨r, t, ht, hab, α, hα, β, hβ, γ, rfl⟩
    have h1 : S.start r < b := lt_of_le_of_ne (ht.1.trans hab.2) (h.high.ends r).1
    have h2 : a < S.finish r := lt_of_le_of_ne (hab.1.trans ht.2) (h.low.ends r).2.symm
    have hL := sub_pos.2 (S.span_lt h.lt (r := r) ⟨h1, h2⟩)
    set L := min b (S.finish r) - max a (S.start r)
    have hts : S.timeHeight a b r ((t - max a (S.start r)) / L) = t := by
      simp only [timeHeight, L]
      rw [mul_div_cancel₀ _ hL.ne']
      ring
    refine ⟨S.ribbonNo a b ⟨r, h1, h2⟩, (t - max a (S.start r)) / L,
      ⟨div_nonneg (sub_nonneg.2 (max_le hab.1 ht.1)) hL.le,
        (div_le_one hL).2 (sub_le_sub_right (le_min hab.2 ht.2) _)⟩,
      α / L, div_pos hα hL, β, hβ, γ / L, ?_⟩
    simp only [diagram, graph, Equiv.symm_apply_apply, S.deriv_strand, hts, outward, if_true,
      mul_one, smul_smul, show min b (S.finish r) - max a (S.start r) = L from rfl,
      div_mul_cancel₀ _ hL.ne']

/-- **The rectangles of the diagram of a window.** -/
theorem couponFigure_diagram :
    (S.diagram h).couponFigure = (fun c => (unitSquare.domRestrict (S.cubeSquare a b c),
      Arrow.mk (S.morph c))) '' {c | a < S.bot c ∧ S.top c < b} := by
  have key : ∀ c, Arrow.mk ((S.diagram h).colouring.coupon (S.couponNo a b c)) =
      Arrow.mk (S.morph c.1) := fun c => by
    have gen : ∀ c' : S.SpanCoupon a b, c' = c → ∀ {P Q : C}
        (e : P = tensorList ((S.below c'.1).map S.colour))
        (e' : tensorList ((S.above c'.1).map S.colour) = Q),
        Arrow.mk (eqToHom e ≫ S.morph c'.1 ≫ eqToHom e') = Arrow.mk (S.morph c.1) := by
      rintro _ rfl P Q rfl rfl
      simp
    exact gen _ ((S.couponNo a b).symm_apply_apply c) _ _
  ext w
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨c, rfl⟩ := (S.couponNo a b).surjective n
    exact ⟨c.1, c.2, Prod.ext (by simp [diagram]) (key c).symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨S.couponNo a b ⟨c, hc⟩, Prod.ext (by simp [diagram]) (key _)⟩

end DefectTQFT.FRS.GraphSketch

end
