/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.LoopExample

/-!
# Colourings from tracks

A system of tracks of a ribbon graph fixes the degrees of the arcs and the elements at the ends
of the coupons, read along the curves of the boxes.  Colours of these degrees and morphisms of
the resulting rows complete it to a colouring.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.trackDegree`, `trackIn`, `trackOut`: what the tracks determine.
* `FieldTheoryResults.SurgeryHQFT.colouringOfTracks`: the colouring.
-/

open Set CategoryTheory TensorCat DefectTQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- A thickened coupon depends continuously on the parameters of its box. -/
theorem continuous_coupon_comp (c : Fin Γ.coupons) {γ : I → ℝ × ℝ × ℝ} (hγ : Continuous γ)
    (hbox : ∀ s, γ s ∈ box) : Continuous fun s => Γ.coupon c (γ s) := by
  obtain ⟨U, -, hU, hs, -⟩ := Γ.isBoxEmbedding_coupon c
  exact (hs.continuousOn.mono hU).comp_continuous hγ hbox

/-- A thickened arc depends continuously on the parameters of its box. -/
theorem continuous_arc_comp (a : Γ.Arc) {γ : I → ℝ × ℝ × ℝ} (hγ : Continuous γ)
    (hbox : ∀ s, γ s ∈ box) : Continuous fun s => Γ.arc a (γ s) := by
  obtain ⟨U, -, hU, hs, -⟩ := Γ.isBoxEmbedding_arc a
  exact (hs.continuousOn.mono hU).comp_continuous hγ hbox

/-- The middle of the parallel copy of an arc. -/
def arcMiddle (a : Γ.Arc) : ↥Γ.supportᶜ :=
  ⟨Γ.arc a (meridianLoop 0), arc_meridianLoop_notMem Γ a 0⟩

/-- The curve down the parallel copy of an arc to its middle. -/
def armCurve (a : Γ.Arc) : Path (Γ.arcBase a) (arcMiddle a) where
  toFun s := ⟨Γ.arc a (1 / 2, 1 - (s : ℝ) / 2, 1), Γ.arc_notMem a
    ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [s.2.2], by linarith [s.2.1]⟩, by norm_num,
      by norm_num⟩ one_ne_zero⟩
  continuous_toFun := (continuous_arc_comp a (by fun_prop) fun s =>
    ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [s.2.2], by linarith [s.2.1]⟩, by norm_num,
      by norm_num⟩).subtype_mk _
  source' := Subtype.ext (by simp [RibbonGraph.arcBase])
  target' := Subtype.ext (by norm_num [arcMiddle, meridianLoop])

/-- The meridian of an arc at its middle. -/
def meridianCurve (a : Γ.Arc) : Path (arcMiddle a) (arcMiddle a) where
  toFun s := ⟨Γ.arc a (meridianLoop s), arc_meridianLoop_notMem Γ a s⟩
  continuous_toFun := (continuous_arc_comp a (by unfold meridianLoop; fun_prop) fun s =>
    meridianLoop_mem_box s).subtype_mk _
  source' := rfl
  target' := Subtype.ext (by simp [arcMiddle, meridianLoop])

/-- The curve on the parallel copy of a coupon from its middle to the start of an arc. -/
def inCurve (c : Fin Γ.coupons) (i : Fin (Γ.size c)) :
    Path (Γ.couponBase c) (Γ.arcBase ⟨c, i⟩) where
  toFun s := ⟨Γ.coupon c
      ((1 - (s : ℝ)) / 2 + s * portPlace (Γ.size c) i (1 / 2), (1 - (s : ℝ)) / 2, 1),
    Γ.coupon_notMem c ⟨⟨by nlinarith [s.2.1, s.2.2, (Γ.portPlace_mem ⟨c, i⟩).1],
      by nlinarith [s.2.1, s.2.2, (Γ.portPlace_mem ⟨c, i⟩).2]⟩,
      ⟨by linarith [s.2.2], by linarith [s.2.1]⟩, by norm_num, by norm_num⟩ one_ne_zero⟩
  continuous_toFun := (continuous_coupon_comp c (by fun_prop) fun s =>
    ⟨⟨by nlinarith [s.2.1, s.2.2, (Γ.portPlace_mem ⟨c, i⟩).1],
      by nlinarith [s.2.1, s.2.2, (Γ.portPlace_mem ⟨c, i⟩).2]⟩,
      ⟨by linarith [s.2.2], by linarith [s.2.1]⟩, by norm_num, by norm_num⟩).subtype_mk _
  source' := Subtype.ext (by simp [RibbonGraph.couponBase])
  target' := Subtype.ext (by
    obtain ⟨δ, hδ, h⟩ := Γ.arc_start ⟨c, i⟩
    have := h (1 / 2) (by norm_num) 1 (by norm_num) 0 (by simpa using hδ)
    simpa [RibbonGraph.arcBase] using this.symm)

/-- The end of the parallel copy of the arc that ends at an output. -/
def outMiddle (c : Fin Γ.coupons) (j : Fin (Γ.size c)) : ↥Γ.supportᶜ :=
  ⟨Γ.arc (Γ.perm.symm ⟨c, j⟩) (1 / 2, 0, 1), Γ.arc_notMem _
    ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩ one_ne_zero⟩

/-- The curve on the parallel copy of a coupon from its middle to an output. -/
def outCurve (c : Fin Γ.coupons) (j : Fin (Γ.size c)) :
    Path (Γ.couponBase c) (outMiddle c j) where
  toFun s := ⟨Γ.coupon c
      ((1 - (s : ℝ)) / 2 + s * portPlace (Γ.size c) j (1 / 2), (1 + (s : ℝ)) / 2, 1),
    Γ.coupon_notMem c ⟨⟨by nlinarith [s.2.1, s.2.2, (Γ.portPlace_mem ⟨c, j⟩).1],
      by nlinarith [s.2.1, s.2.2, (Γ.portPlace_mem ⟨c, j⟩).2]⟩,
      ⟨by linarith [s.2.1], by linarith [s.2.2]⟩, by norm_num, by norm_num⟩ one_ne_zero⟩
  continuous_toFun := (continuous_coupon_comp c (by fun_prop) fun s =>
    ⟨⟨by nlinarith [s.2.1, s.2.2, (Γ.portPlace_mem ⟨c, j⟩).1],
      by nlinarith [s.2.1, s.2.2, (Γ.portPlace_mem ⟨c, j⟩).2]⟩,
      ⟨by linarith [s.2.1], by linarith [s.2.2]⟩, by norm_num, by norm_num⟩).subtype_mk _
  source' := Subtype.ext (by simp [RibbonGraph.couponBase])
  target' := Subtype.ext (by
    have key : ∀ a b, Γ.perm a = b → Γ.arc a (1 / 2, 0, 1) =
        Γ.coupon b.1 (portPlace (Γ.size b.1) b.2 (1 / 2), 1, 1) := by
      rintro a b rfl
      obtain ⟨δ, hδ, h⟩ := Γ.arc_end a
      simpa using h (1 / 2) (by norm_num) 1 (by norm_num) 0 (by simpa using hδ)
    simpa [outMiddle] using (key _ _ (Γ.perm.apply_symm_apply ⟨c, j⟩)).symm)

/-- The curve up the parallel copy of the arc that ends at an output. -/
def arcCurve (c : Fin Γ.coupons) (j : Fin (Γ.size c)) :
    Path (outMiddle c j) (Γ.arcBase (Γ.perm.symm ⟨c, j⟩)) where
  toFun s := ⟨Γ.arc (Γ.perm.symm ⟨c, j⟩) (1 / 2, (s : ℝ), 1), Γ.arc_notMem _
    ⟨⟨by norm_num, by norm_num⟩, ⟨s.2.1, s.2.2⟩, by norm_num, by norm_num⟩ one_ne_zero⟩
  continuous_toFun := (continuous_arc_comp _ (by fun_prop) fun s =>
    ⟨⟨by norm_num, by norm_num⟩, ⟨s.2.1, s.2.2⟩, by norm_num, by norm_num⟩).subtype_mk _
  source' := Subtype.ext (by simp [outMiddle])
  target' := Subtype.ext (by simp [RibbonGraph.arcBase])

variable (φ : FundamentalGroup.Concat X x ≃* G) (f : C(↥Γ.supportᶜ, X))
  (arcTrack : ∀ a, Path x (f (Γ.arcBase a))) (couponTrack : ∀ c, Path x (f (Γ.couponBase c)))

/-- The degree of an arc along its track. -/
def trackDegree (a : Γ.Arc) : G :=
  φ (FundamentalGroup.Concat.mk (((arcTrack a).trans ((((armCurve a).map f.continuous).trans
    ((meridianCurve a).map f.continuous)).trans ((armCurve a).map f.continuous).symm)).trans
      (arcTrack a).symm))

/-- The element from the track of a coupon to that of the arc at an input. -/
def trackIn (c : Fin Γ.coupons) (i : Fin (Γ.size c)) : G :=
  φ (FundamentalGroup.Concat.mk (((couponTrack c).trans ((inCurve c i).map f.continuous)).trans
    (arcTrack ⟨c, i⟩).symm))

/-- The element from the track of a coupon to that of the arc at an output. -/
def trackOut (c : Fin Γ.coupons) (j : Fin (Γ.size c)) : G :=
  φ (FundamentalGroup.Concat.mk (((couponTrack c).trans (((outCurve c j).map f.continuous).trans
    ((arcCurve c j).map f.continuous))).trans (arcTrack (Γ.perm.symm ⟨c, j⟩)).symm))

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- **The colouring from tracks**, colours of their degrees and morphisms of their rows. -/
def colouringOfTracks (colour : Γ.Arc → C)
    (hcolour : ∀ a, S.grading.component (trackDegree φ f arcTrack a) (colour a))
    (hom : ∀ c,
      rowObj S colour (List.ofFn fun i =>
        (trackIn φ f arcTrack couponTrack c i, (⟨c, i⟩ : Γ.Arc))) ⟶
      rowObj S colour (List.ofFn fun j =>
        (trackOut φ f arcTrack couponTrack c j, Γ.perm.symm ⟨c, j⟩))) :
    Colouring S φ Γ f where
  arcTrack := arcTrack
  couponTrack := couponTrack
  degree := trackDegree φ f arcTrack
  degree_eq a := ⟨_, _, _, fun s => ⟨(armCurve a s).2, rfl⟩,
    fun s => ⟨(meridianCurve a s).2, rfl⟩, rfl⟩
  colour := colour
  colour_mem := hcolour
  inElem := trackIn φ f arcTrack couponTrack
  inElem_eq c i := ⟨_, fun s => ⟨(inCurve c i s).2, rfl⟩, rfl⟩
  outElem := trackOut φ f arcTrack couponTrack
  outElem_eq c j := ⟨_, _, _, fun s => ⟨(outCurve c j s).2, rfl⟩,
    fun s => ⟨(arcCurve c j s).2, rfl⟩, rfl⟩
  hom := hom

end FieldTheoryResults.SurgeryHQFT

end
