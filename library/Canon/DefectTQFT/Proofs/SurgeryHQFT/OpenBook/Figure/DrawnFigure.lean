/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Rays
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Spans

/-!
# The dual graph of a drawn system is the straight picture

The drawing map carries the straight picture to the dual graph of a system that it draws: along
the middle of a piece this is the spider, and the rest of the legs make, with the crossings, the
stretches of the strands from every flip to the times of its faces.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.faceStretch`: a stretch of the strand of a face, drawn.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.IsDrawn.innerFigure_eq`: the dual graph.
-/

open Set Filter Function CategoryTheory MonoidalCategory RibbonGraphB DGGPR
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip after)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex)
open scoped Manifold ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {n N : ℕ} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {P Q : BordismB.ClosedOrientedManifold 2} {V : BordismB P Q}
  {𝒯 : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- A stretch of the strand of the face `a` drawn by `Ψ`, directed away from its tetrahedron when
the face is outgoing. -/
def faceStretch (D : 𝒯.DualData C) (Ψ : ℝ × ℝ × ℝ → V.carrier) (c : ℝ → Fin n → ℂ)
    {l : List (Flip (Vertex n) N)} (idx : Fin 𝒯.card ≃ Fin l.length) (a : Fin 𝒯.card × Fin 4)
    (I : Set ℝ) : BordismFigure C V.carrier :=
  Figure.image (𝓡∂ (2 + 1)) (Ψ ∘ laneMap c (faceCorners l[(idx a.1).1] a.2))
    (axisFigure I (-outward (𝒯.outgoing a) * sense l[(idx a.1).1] a.2) (D.obj a))

variable {D : 𝒯.DualData C} {Ψ : ℝ × ℝ × ℝ → V.carrier} {c : ℝ → Fin n → ℂ}
  {l : List (Flip (Vertex n) N)} {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {idx : Fin 𝒯.card ≃ Fin l.length} {τ : Fin 𝒯.card × Fin 4 → ℝ × ℝ × ℝ → ℝ}
  {L d : Fin 𝒯.card × Fin 4 → ℝ}

theorem faceStretch_union (a : Fin 𝒯.card × Fin 4) (I J : Set ℝ) :
    faceStretch D Ψ c idx a (I ∪ J) =
      faceStretch D Ψ c idx a I ⊔ faceStretch D Ψ c idx a J := by
  simp only [faceStretch, axisFigure_union, image_sup]

theorem leg_eq_faceDiffeo (j : Fin 4) {s : ℝ} (hs : s ∈ Icc 0 (17 / 200 : ℝ)) :
    DualModel.leg j (1 - 20 / 17 * s) = TetraSystem.faceDiffeo j ((0 : ℝ), (0 : ℝ), s) := by
  rw [TetraSystem.leg_eq_inward (by linarith [hs.2]), TetraSystem.faceDiffeo_apply,
    show 17 / 20 * (1 - (1 - 20 / 17 * s)) = s by ring]

/-- A point of a ray is on the piece. -/
theorem ray_mem_piece (j : Fin 4) {s : ℝ} (hs : s ∈ Ioc 0 (17 / 200 : ℝ)) :
    TetraSystem.faceDiffeo j ((0 : ℝ), (0 : ℝ), s) ∈
      DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1 :=
  Or.inr (mem_iUnion.2 ⟨j, _, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
    leg_eq_faceDiffeo j (Ioc_subset_Icc_self hs)⟩)

namespace IsDrawn

variable (hD : IsDrawn 𝒯 Ψ c l S idx τ L d) (hc : ContDiff ℝ ∞ c)
  (hΨlane : ∀ a, ∀ s ∈ Icc 0 (d a), MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Ψ
    (laneMap c (faceCorners l[(idx a.1).1] a.2) (0, 0, τ a (0, 0, s))))

include hD hc hΨlane

omit hD in
theorem mdifferentiableAt_lane (a : Fin 𝒯.card × Fin 4) {t : ℝ}
    (ht : t ∈ (fun s => τ a (0, 0, s)) '' Icc 0 (d a)) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (Ψ ∘ laneMap c (faceCorners l[(idx a.1).1] a.2)) (0, 0, t) := by
  obtain ⟨s, hs, rfl⟩ := ht
  exact (hΨlane a s hs).comp _
    ((contDiff_laneMap hc _).differentiable (by simp) _).mdifferentiableAt

omit hD in
/-- The ends of the legs in a map that next to the faces is the drawn strand at some time. -/
theorem image_legEnds (k : Fin 𝒯.card) (φ : ℝ × ℝ × ℝ → V.carrier)
    (θ : Fin 4 → ℝ × ℝ × ℝ → ℝ)
    (hφ : ∀ j, ∀ s ∈ Ioc 0 (d (k, j)), MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ
      (TetraSystem.faceDiffeo j ((0 : ℝ), (0 : ℝ), s)))
    (hev : ∀ j, ∀ s ∈ Ioc 0 (d (k, j)),
      φ ∘ TetraSystem.faceDiffeo j =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ), s)]
        (Ψ ∘ laneMap c (faceCorners l[(idx k).1] j)) ∘ fun z => (z.1, z.2.1, θ j z))
    (hθ : ∀ j, ∀ s ∈ Ioc 0 (d (k, j)), DifferentiableAt ℝ (θ j) (0, 0, s) ∧
      0 < sense l[(idx k).1] j * fderiv ℝ (θ j) (0, 0, s) (0, 0, 1))
    (hin : ∀ j, (fun s => θ j (0, 0, s)) '' Ioc 0 (d (k, j)) ⊆
      (fun s => τ (k, j) (0, 0, s)) '' Icc 0 (d (k, j))) :
    Figure.image (𝓡∂ (2 + 1)) φ (⨆ j, Figure.map (TetraSystem.faceDiffeo j)
        (axisFigure (Ioc 0 (d (k, j))) (-outward (𝒯.positive k == DualModel.isUpper j))
          (D.obj (k, j)))) =
      ⨆ j, faceStretch D Ψ c idx (k, j) ((fun s => θ j (0, 0, s)) '' Ioc 0 (d (k, j))) := by
  rw [image_iSup]
  refine iSup_congr fun j => ?_
  rw [image_figureMap, image_retime_axisFigure (abs_sense l[(idx k).1] j) _ _ (hev j)
    (fun s hs => mdifferentiableAt_lane hc hΨlane (k, j) (hin j ⟨s, hs, rfl⟩))
    (fun s hs => (hθ j s hs).1) fun s hs => (hθ j s hs).2]
  · rfl
  · rintro z hz
    obtain ⟨s, hs, _, -, _, -, _, rfl⟩ := mem_axisFigure.1 hz
    exact ⟨hφ j s hs, (TetraSystem.faceDiffeo j).contMDiff.contDiff.differentiable (by simp) _⟩

omit hc hΨlane in
/-- In the middle a tetrahedron is its spider. -/
theorem image_middlePiece (k : Fin 𝒯.card) :
    Figure.image (𝓡∂ (2 + 1)) (𝒯.chart k) (middlePiece (𝒯.positive k)
        (fun j => D.obj (k, j)) (Arrow.mk (D.coupon k)) fun j => d (k, j)) =
      Figure.image (𝓡∂ (2 + 1)) (Ψ ∘ spider (c (((idx k).1 + 1 / 2) / l.length)) l[(idx k).1]
        (S (idx k)) l.length (idx k).1) (middlePiece (𝒯.positive k)
        (fun j => D.obj (k, j)) (Arrow.mk (D.coupon k)) fun j => d (k, j)) := by
  have hdk : ∀ j, ∀ s ∈ Ioc 0 (d (k, j)), DualModel.leg j (1 - 20 / 17 * s) =
      TetraSystem.inward j 0 0 s := fun j s hs =>
    (leg_eq_faceDiffeo j ⟨hs.1.le, hs.2.trans (hD.reach (k, j)).2⟩).trans
      (TetraSystem.faceDiffeo_apply _ _)
  refine image_congr_germ (fun z hz => ?_) fun w hw => ?_
  · simp only [middlePiece, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion, curveFigureOn] at hz
    obtain ⟨j, t, ht, _, -, _, -, _, rfl⟩ := hz
    have ht1 : t < 1 := by linarith [ht.2, (hD.reach (k, j)).1]
    refine hD.middle k _ (Or.inr (mem_iUnion.2 ⟨j, t, ⟨ht.1, ht1⟩, rfl⟩)) fun j' s hs e => ?_
    obtain ⟨rfl, rfl⟩ := DualModel.leg_injective ht.1
      (by linarith [hs.2, (hD.reach (k, j')).2]) (e.trans (hdk j' s hs).symm)
    linarith [ht.2, hs.2]
  · obtain rfl : w = _ := hw
    funext q
    have hq : ((q : ℝ × ℝ).1, if 𝒯.positive k then (q : ℝ × ℝ).2 else 1 - (q : ℝ × ℝ).2) ∈
        unitSquare := by
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := q.2
      refine ⟨⟨h₁, h₂⟩, ?_⟩
      split <;> constructor <;> simp only <;> linarith
    refine (hD.middle k _ (Or.inl ⟨_, hq, rfl⟩) fun j' s hs e => ?_).self_of_nhds
    exact DualModel.leg_ne_square (by linarith [hs.2, (hD.reach (k, j')).2]) hq
      ((hdk j' s hs).trans e.symm)

/-- **The piece of a tetrahedron** in its chart and as a spider. -/
theorem image_pieceFigure (hT : 𝒯.IsRegular) (k : Fin 𝒯.card) {r : Ratios} {δ : ℝ}
    (hS : IsStraightening (slope r) δ (S (idx k))) (hdδ : ∀ j, d (k, j) < δ)
    (hcut : IsCut r (flipCorner (c (((idx k).1 + 1 / 2) / l.length)) l[(idx k).1]))
    (hwindow : ∀ t : ℝ, |(l.length : ℝ) * t - ((idx k).1 + 1 / 2)| ≤ 1 / 10 →
      c t = c (((idx k).1 + 1 / 2) / l.length))
    (hΨ : ∀ p ∈ DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Ψ
        (spider (c (((idx k).1 + 1 / 2) / l.length)) l[(idx k).1] (S (idx k)) l.length
          (idx k).1 p)) :
    let M := Figure.image (𝓡∂ (2 + 1)) (Ψ ∘ spider (c (((idx k).1 + 1 / 2) / l.length))
      l[(idx k).1] (S (idx k)) l.length (idx k).1) (middlePiece (𝒯.positive k)
        (fun j => D.obj (k, j)) (Arrow.mk (D.coupon k)) fun j => d (k, j))
    Figure.image (𝓡∂ (2 + 1)) (𝒯.chart k) (DualModel.pieceFigure (𝒯.positive k)
        (fun j => D.obj (k, j)) (Arrow.mk (D.coupon k))) =
      M ⊔ ⨆ j, faceStretch D Ψ c idx (k, j) ((fun s => τ (k, j) (0, 0, s)) '' Ioc 0 (d (k, j))) ∧
    Figure.image (𝓡∂ (2 + 1)) Ψ (Figure.map (spider (c (((idx k).1 + 1 / 2) / l.length))
        l[(idx k).1] (S (idx k)) l.length (idx k).1) (DualModel.pieceFigure l[(idx k).1].positive
        (fun j => D.obj (k, j)) (Arrow.mk (D.coupon k)))) =
      M ⊔ ⨆ j, faceStretch D Ψ c idx (k, j) ((fun s => rayTime l[(idx k).1] (S (idx k)) l.length
        (idx k).1 j (0, 0, s)) '' Ioc 0 (d (k, j))) := by
  intro M
  have hr : ∀ j, ∀ s ∈ Ioc 0 (d (k, j)), TetraSystem.faceDiffeo j ((0 : ℝ), (0 : ℝ), s) ∈
      DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1 :=
    fun j s hs => ray_mem_piece j ⟨hs.1, hs.2.trans (hD.reach (k, j)).2⟩
  have hsm : ContDiff ℝ ∞ (spider (c (((idx k).1 + 1 / 2) / l.length)) l[(idx k).1] (S (idx k))
      l.length (idx k).1) := contDiff_spider _ _ hS.contDiff _ _
  rw [← hD.positive, pieceFigure_eq_sup _ _ _ fun j => hD.reach (k, j)]
  refine ⟨?_, ?_⟩
  · rw [image_sup, hD.image_middlePiece k, image_legEnds hc hΨlane k (𝒯.chart k)
      (fun j => τ (k, j))
      (fun j s hs => (hT.chart_regular k _ (hr j s hs)).1.mdifferentiableAt (by simp))
      (fun j s hs => hD.eventually_face (k, j) hs)
      (fun j s hs => ⟨(hD.contDiffAt_time (k, j) s (Ioc_subset_Icc_self hs)).self_of_nhds
        |>.differentiableAt (by simp), hD.deriv_time (k, j) s (Ioc_subset_Icc_self hs)⟩)
      fun j => image_mono Ioc_subset_Icc_self]
  · rw [image_figureMap, image_sup, image_legEnds hc hΨlane k
      (Ψ ∘ spider (c (((idx k).1 + 1 / 2) / l.length)) l[(idx k).1] (S (idx k)) l.length (idx k).1)
      (fun j => rayTime l[(idx k).1] (S (idx k)) l.length (idx k).1 j)
      (fun j s hs => (hΨ _ (hr j s hs)).comp _
        (hsm.differentiable (by simp) _).mdifferentiableAt)
      (fun j s hs => (eventually_spider_ray l[(idx k).1] hS (idx k).pos hcut hwindow
        ⟨hs.1, hs.2.trans_lt (hdδ j)⟩ (hs.2.trans (hD.reach (k, j)).2)).fun_comp Ψ)
      (fun j s hs => ⟨(contDiff_rayTime _ hS.contDiff).differentiable (by simp) _,
        sense_mul_fderiv_rayTime_pos _ hS (idx k).pos ⟨hs.1, hs.2.trans_lt (hdδ j)⟩⟩)
      fun j => subset_union_right.trans (hD.image_time_eq (k, j) hS (hdδ j)).ge]
    rintro z hz
    rw [← pieceFigure_eq_sup _ _ _ fun j => hD.reach (k, j)] at hz
    obtain ⟨j, t, ht, _, -, _, -, _, rfl⟩ := hz
    exact ⟨hΨ _ (Or.inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩)), hsm.differentiable (by simp) _⟩

/-- **The crossings**: at a common face the crossing is the point of either strand. -/
theorem image_crossFigure {a b : Fin 𝒯.card × Fin 4} (hab : 𝒯.mate a = some b)
    (hout : 𝒯.outgoing a = true) :
    Figure.image (𝓡∂ (2 + 1)) (𝒯.sew a b) (DualModel.crossFigure (D.obj a)) =
        faceStretch D Ψ c idx a {L a} ∧
      faceStretch D Ψ c idx b {L b} = faceStretch D Ψ c idx a {L a} := by
  have hrate : (0 : ℝ) < MoveBall.rate := by norm_num [MoveBall.rate]
  obtain ⟨hse, hsew⟩ := hD.sew a b hab
  have hb : 𝒯.outgoing b = false := by simpa [hout] using 𝒯.outgoing_mate hab
  have hcrossAxis : DualModel.crossFigure (D.obj a) = axisFigure {(0 : ℝ)} 1 (D.obj a) := by
    refine Prod.ext (Set.ext fun z => ?_) rfl
    simp [DualModel.crossFigure, mem_axisFigure, ← Prod.zero_eq_mk]
  have hΛ0 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (Ψ ∘ laneMap c (faceCorners l[(idx a.1).1] a.2)) (0, 0, L a) :=
    mdifferentiableAt_lane hc hΨlane a ⟨0, ⟨le_rfl, (hD.reach a).1.le⟩, by
      simpa [← Prod.zero_eq_mk] using hD.time_zero a⟩
  have hm : ∀ (κ C₀ : ℝ) (s : ℝ), HasFDerivAt (fun z : ℝ × ℝ × ℝ => C₀ + κ * z.2.2)
      (κ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      (0, 0, s) := fun κ C₀ s =>
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.const_mul κ).const_add _
  have hσa : -outward (𝒯.outgoing a) * sense l[(idx a.1).1] a.2 = -sense l[(idx a.1).1] a.2 := by
    simp [hout, outward]
  refine ⟨?_, ?_⟩
  · rw [hcrossAxis]
    set κ := -(sense l[(idx a.1).1] a.2 * (MoveBall.rate / l.length)) with hκ
    have := image_retime_axisFigure (χ := 𝒯.sew a b)
      (Λ := Ψ ∘ laneMap c (faceCorners l[(idx a.1).1] a.2)) (I := {(0 : ℝ)})
      (θ := fun z : ℝ × ℝ × ℝ => L a + κ * z.2.2)
      (ε := -outward (𝒯.outgoing a) * sense l[(idx a.1).1] a.2)
      (by rw [hσa, abs_neg, abs_sense]) 1 (D.obj a)
      (fun s hs => by rw [mem_singleton_iff.1 hs]; exact hD.eventually_sew hab)
      (fun s hs => by rw [mem_singleton_iff.1 hs]; simpa using hΛ0)
      (fun s hs => (hm κ (L a) s).differentiableAt) fun s hs => by
        rw [(hm κ (L a) s).fderiv, hσa, hκ]
        have hee : sense l[(idx a.1).1] a.2 * sense l[(idx a.1).1] a.2 = 1 := by
          rw [← abs_mul_abs_self, abs_sense, one_mul]
        simp
        rw [← mul_assoc, hee, one_mul]
        exact div_pos hrate (Nat.cast_pos.2 (idx a.1).pos)
    simpa [faceStretch, image_singleton] using this
  · have := image_retime_axisFigure (χ := Ψ ∘ laneMap c (faceCorners l[(idx b.1).1] b.2))
      (Λ := Ψ ∘ laneMap c (faceCorners l[(idx a.1).1] a.2)) (I := {L b})
      (θ := fun z : ℝ × ℝ × ℝ => (L a - L b) + 1 * z.2.2) (ε := 1) abs_one
      (-outward (𝒯.outgoing b) * sense l[(idx b.1).1] b.2) (D.obj b)
      (fun s hs => by
        obtain rfl : s = L b := mem_singleton_iff.1 hs
        have ht : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1, z.2.2 - L b))
            (𝓝 (0, 0, L b)) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
        filter_upwards [ht.eventually hsew] with z hz
        simp only [add_sub_cancel] at hz
        simp only [Function.comp_apply, one_mul, ← hz]
        ring_nf)
      (fun s hs => by rw [mem_singleton_iff.1 hs]; simpa using hΛ0)
      (fun s hs => (hm 1 _ s).differentiableAt) fun s hs => by rw [(hm 1 _ s).fderiv]; simp
    have hσ : -outward (𝒯.outgoing b) * sense l[(idx b.1).1] b.2 =
        -outward (𝒯.outgoing a) * sense l[(idx a.1).1] a.2 := by
      rw [hσa, hb, hse]
      simp [outward]
    simp only [faceStretch, hσ, ← D.obj_mate a b hab] at this ⊢
    simpa [image_singleton] using this

/-- A lane over the span of a face is the stretch of that face. -/
theorem image_lane_face (a : Fin 𝒯.card × Fin 4) {r : Ratios} {δ : ℝ}
    (hS : IsStraightening (slope r) δ (S (idx a.1))) (hdδ : d a < δ) (t : Ordered (Vertex n))
    (ht : t.1 = faceCorners l[(idx a.1).1] a.2)
    (hσt : outward t.2 = -outward (𝒯.outgoing a) * sense l[(idx a.1).1] a.2) :
    Figure.image (𝓡∂ (2 + 1)) Ψ
        (lane c t (faceSpan l[(idx a.1).1] l.length (idx a.1).1 a.2 (L a)) (D.obj a)) =
      faceStretch D Ψ c idx a (faceSpan l[(idx a.1).1] l.length (idx a.1).1 a.2 (L a)) := by
  rw [lane_eq_map hc, ht, hσt, image_figureMap]
  · rfl
  rintro z hz
  obtain ⟨s, hs, _, -, _, -, _, rfl⟩ := mem_axisFigure.1 hz
  obtain ⟨s', hs', e⟩ := (hD.image_time_eq a hS hdδ).ge (Or.inl hs)
  refine ⟨?_, (contDiff_laneMap hc _).differentiable (by simp) _⟩
  rw [← e]
  exact hΨlane a s' hs'

/-- The lane before a flip. -/
theorem image_lane_lower (k : Fin 𝒯.card) (b : Bool) {r : Ratios} {δ : ℝ}
    (hS : IsStraightening (slope r) δ (S (idx k)))
    (hdδ : d (k, lowerFace l[(idx k).1].order b) < δ) :
    Figure.image (𝓡∂ (2 + 1)) Ψ (lane c (l[(idx k).1].lower b)
        (Icc (L (k, lowerFace l[(idx k).1].order b))
          ((((idx k).1 : ℝ) + 1 / 2 - MoveBall.rate / 12) / l.length))
        (D.obj (k, lowerFace l[(idx k).1].order b))) =
      faceStretch D Ψ c idx (k, lowerFace l[(idx k).1].order b)
        (faceSpan l[(idx k).1] l.length (idx k).1 (lowerFace l[(idx k).1].order b)
          (L (k, lowerFace l[(idx k).1].order b))) := by
  rw [← hD.image_lane_face hc hΨlane (k, lowerFace l[(idx k).1].order b) hS hdδ
    (l[(idx k).1].lower b) rfl (by
      simp [TetraSystem.outgoing, hD.positive, sense_lowerFace, Flip.lower]
      cases l[(idx k).1].positive <;>
        cases DualModel.isUpper (lowerFace l[(idx k).1].order b) <;> simp [outward])]
  simp [faceSpan, windowEdge, sense_lowerFace]

/-- The lane after a flip. -/
theorem image_lane_upper (k : Fin 𝒯.card) (b : Bool) {r : Ratios} {δ : ℝ}
    (hS : IsStraightening (slope r) δ (S (idx k)))
    (hdδ : d (k, upperFace l[(idx k).1].order b) < δ) :
    Figure.image (𝓡∂ (2 + 1)) Ψ (lane c (l[(idx k).1].upper b)
        (Icc ((((idx k).1 : ℝ) + 1 / 2 + MoveBall.rate / 12) / l.length)
          (L (k, upperFace l[(idx k).1].order b)))
        (D.obj (k, upperFace l[(idx k).1].order b))) =
      faceStretch D Ψ c idx (k, upperFace l[(idx k).1].order b)
        (faceSpan l[(idx k).1] l.length (idx k).1 (upperFace l[(idx k).1].order b)
          (L (k, upperFace l[(idx k).1].order b))) := by
  rw [← hD.image_lane_face hc hΨlane (k, upperFace l[(idx k).1].order b) hS hdδ
    (l[(idx k).1].upper b) rfl (by
      simp [TetraSystem.outgoing, hD.positive, sense_upperFace, Flip.upper])]
  norm_num [faceSpan, windowEdge, sense_upperFace]

/-- **The strands face by face.** -/
theorem image_lanes
    {r : Fin l.length → Ratios} {δ : Fin l.length → ℝ}
    (hS : ∀ m, IsStraightening (slope (r m)) (δ m) (S m))
    (hdδ : ∀ a, d a < δ (idx a.1)) {T : Fin N → Ordered (Vertex n)}
    (hvalid : ∀ m : Fin l.length, l[m.1].Valid (after T (l.take m.1)))
    (hcover : ∀ i, ∃ (m : Fin l.length) (b : Bool), l[m.1].pair b = i)
    (col : ℕ → Fin N → C)
    (hloCol : ∀ (k : ℕ) (m : Fin l.length) b, k ≤ m.1 →
      (∀ p (hp : p < l.length) b', k ≤ p → p < m.1 → l[p].pair b' ≠ l[m.1].pair b) →
      D.obj (idx.symm m, lowerFace l[m.1].order b) = col k (l[m.1].pair b))
    (hhiCol : ∀ (k : ℕ) (m : Fin l.length) b, m.1 < k → k ≤ l.length →
      (∀ p (hp : p < l.length) b', m.1 < p → p < k → l[p].pair b' ≠ l[m.1].pair b) →
      D.obj (idx.symm m, upperFace l[m.1].order b) = col k (l[m.1].pair b)) :
    Figure.image (𝓡∂ (2 + 1)) Ψ (⨆ (k : Fin (l.length + 1)) (i : Fin N),
        lane c (after T (l.take k) i) (laneSpan l k i) (col k i)) =
      ⨆ a, faceStretch D Ψ c idx a
        (faceSpan l[(idx a.1).1] l.length (idx a.1).1 a.2 (L a)) := by
  let G := faceStretch D Ψ c idx
  let I : Fin 𝒯.card × Fin 4 → Set ℝ := fun a =>
    faceSpan l[(idx a.1).1] l.length (idx a.1).1 a.2 (L a)
  show _ = ⨆ a, G a (I a)
  rw [iSup_lane_eq (T := T) c (fun m b => L (idx.symm m, lowerFace l[m.1].order b))
    (fun m b => L (idx.symm m, upperFace l[m.1].order b))
    (fun m b => D.obj (idx.symm m, lowerFace l[m.1].order b))
    (fun m b => D.obj (idx.symm m, upperFace l[m.1].order b)) col hvalid hcover
    (fun m b => by
      obtain ⟨k, rfl⟩ := idx.surjective m
      have h := hD.level_mem (k, lowerFace l[(idx k).1].order b)
      rw [if_pos (sense_lowerFace _ _)] at h
      simpa only [Equiv.symm_apply_apply] using h)
    (fun m b => by
      obtain ⟨k, rfl⟩ := idx.surjective m
      have h := hD.level_mem (k, upperFace l[(idx k).1].order b)
      rw [if_neg (by rw [sense_upperFace]; norm_num)] at h
      simpa only [Equiv.symm_apply_apply] using h)
    (fun m b h => by
      obtain ⟨k, rfl⟩ := idx.surjective m
      simpa only [Equiv.symm_apply_apply] using
        hD.level_start k b fun p hp b' => h p (hp.trans (idx k).2) b' hp)
    (fun m b h => by
      obtain ⟨k, rfl⟩ := idx.surjective m
      simpa only [Equiv.symm_apply_apply] using hD.level_end k b h)
    (fun m m' b b' hlt hp h => by
      obtain ⟨k, rfl⟩ := idx.surjective m
      obtain ⟨k', rfl⟩ := idx.surjective m'
      simpa only [Equiv.symm_apply_apply] using hD.level_next k k' b b' hlt hp h)
    hloCol hhiCol]
  simp only [image_sup, image_iSup]
  refine le_antisymm (sup_le (iSup₂_le fun m b => ?_) (iSup₂_le fun m b => ?_))
    (iSup_le fun ⟨k, j⟩ => ?_)
  · obtain ⟨k, rfl⟩ := idx.surjective m
    simp only [Equiv.symm_apply_apply, hD.image_lane_lower hc hΨlane k b (hS (idx k)) (hdδ _)]
    exact le_iSup (fun a => G a (I a)) (k, _)
  · obtain ⟨k, rfl⟩ := idx.surjective m
    simp only [Equiv.symm_apply_apply, hD.image_lane_upper hc hΨlane k b (hS (idx k)) (hdδ _)]
    exact le_iSup (fun a => G a (I a)) (k, _)
  rcases eq_lowerFace_or_eq_upperFace l[(idx k).1].order j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · refine le_sup_of_le_left (le_iSup₂_of_le (idx k) b ?_)
    simp only [Equiv.symm_apply_apply, hD.image_lane_lower hc hΨlane k b (hS (idx k)) (hdδ _)]
    exact le_rfl
  · refine le_sup_of_le_right (le_iSup₂_of_le (idx k) b ?_)
    simp only [Equiv.symm_apply_apply, hD.image_lane_upper hc hΨlane k b (hS (idx k)) (hdδ _)]
    exact le_rfl

/-- **The dual graph of a drawn system** is the image of the straight picture. -/
theorem innerFigure_eq (hT : 𝒯.IsRegular) (hfree : ∀ a, 𝒯.mate a ≠ none)
    (hwindow : ∀ (m : Fin l.length) (t : ℝ),
      |(l.length : ℝ) * t - ((m : ℕ) + 1 / 2)| ≤ 1 / 10 → c t = c (((m : ℕ) + 1 / 2) / l.length))
    {r : Fin l.length → Ratios} {δ : Fin l.length → ℝ}
    (hS : ∀ m, IsStraightening (slope (r m)) (δ m) (S m))
    (hcut : ∀ m : Fin l.length,
      IsCut (r m) (flipCorner (c (((m : ℕ) + 1 / 2) / l.length)) l[m.1]))
    (hdδ : ∀ a, d a < δ (idx a.1)) {T : Fin N → Ordered (Vertex n)}
    (hvalid : ∀ m : Fin l.length, l[m.1].Valid (after T (l.take m.1)))
    (hcover : ∀ i, ∃ (m : Fin l.length) (b : Bool), l[m.1].pair b = i)
    (hΨ : ∀ k, ∀ p ∈ DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Ψ
        (spider (c (((idx k).1 + 1 / 2) / l.length)) l[(idx k).1] (S (idx k)) l.length (idx k).1 p))
    (col : ℕ → Fin N → C)
    (hloCol : ∀ (k : ℕ) (m : Fin l.length) b, k ≤ m.1 →
      (∀ p (hp : p < l.length) b', k ≤ p → p < m.1 → l[p].pair b' ≠ l[m.1].pair b) →
      D.obj (idx.symm m, lowerFace l[m.1].order b) = col k (l[m.1].pair b))
    (hhiCol : ∀ (k : ℕ) (m : Fin l.length) b, m.1 < k → k ≤ l.length →
      (∀ p (hp : p < l.length) b', m.1 < p → p < k → l[p].pair b' ≠ l[m.1].pair b) →
      D.obj (idx.symm m, upperFace l[m.1].order b) = col k (l[m.1].pair b)) :
    D.innerFigure = Figure.image (𝓡∂ (2 + 1)) Ψ (straightFigure c T l S
      (fun m j => D.obj (idx.symm m, j)) (fun m => Arrow.mk (D.coupon (idx.symm m))) col) := by
  let G := faceStretch D Ψ c idx
  let W : Fin 𝒯.card × Fin 4 → Set ℝ := fun a => (fun s =>
    rayTime l[(idx a.1).1] (S (idx a.1)) l.length (idx a.1).1 a.2 (0, 0, s)) '' Ioc 0 (d a)
  let I : Fin 𝒯.card × Fin 4 → Set ℝ := fun a =>
    faceSpan l[(idx a.1).1] l.length (idx a.1).1 a.2 (L a)
  have hpiece := fun k => hD.image_pieceFigure hc hΨlane (D := D) hT k (hS (idx k))
    (fun j => hdδ (k, j)) (hcut (idx k)) (hwindow (idx k)) (hΨ k)
  have hunion : ∀ a, (fun s => τ a (0, 0, s)) '' Icc 0 (d a) = I a ∪ W a := fun a =>
    hD.image_time_eq a (hS (idx a.1)) (hdδ a)
  -- the strands face by face
  have hlanes := hD.image_lanes hc hΨlane (D := D) hS hdδ hvalid hcover col hloCol hhiCol
  have e : ∀ k, Arrow.mk (D.coupon (idx.symm (idx k))) = Arrow.mk (D.coupon k) := fun k =>
    congrArg (fun i => Arrow.mk (D.coupon i)) (idx.symm_apply_apply k)
  unfold straightFigure
  rw [image_sup, hlanes, image_iSup, ← idx.iSup_comp]
  simp only [Equiv.symm_apply_apply, e, (hpiece _).2, TetraSystem.DualData.innerFigure,
    (hpiece _).1, iSup_sup_eq, sup_assoc]
  congr 1
  have hW : (⨆ k, ⨆ j, G (k, j) (W (k, j))) ⊔ ⨆ a, G a (I a) =
      ⨆ a, G a ((fun s => τ a (0, 0, s)) '' Icc 0 (d a)) := by
    rw [← iSup_prod (f := fun a => G a (W a)), ← iSup_sup_eq]
    exact iSup_congr fun a => by simp only [G]; rw [hunion, faceStretch_union, sup_comm]
  refine Eq.trans ?_ hW.symm
  have hsplit : ∀ a, (fun s => τ a (0, 0, s)) '' Icc 0 (d a) =
      (fun s => τ a (0, 0, s)) '' Ioc 0 (d a) ∪ {L a} := fun a => by
    rw [← Icc_union_Ioc_eq_Icc (le_refl (0 : ℝ)) (hD.reach a).1.le, image_union, Icc_self,
      image_singleton, union_comm]
    simp [← Prod.zero_eq_mk, hD.time_zero]
  simp only [G, hsplit, faceStretch_union, iSup_sup_eq]
  rw [iSup_prod (f := fun a => faceStretch D Ψ c idx a ((fun s => τ a (0, 0, s)) '' Ioc 0 (d a)))]
  congr 1
  refine le_antisymm (iSup₂_le fun a b => iSup_le fun h => ?_) (iSup_le fun ⟨k, j⟩ => ?_)
  · rw [(hD.image_crossFigure hc hΨlane h.1 h.2).1]
    exact le_iSup (fun a => faceStretch D Ψ c idx a {L a}) a
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hfree (k, j))
    cases ho : 𝒯.outgoing (k, j)
    · have hb' : 𝒯.outgoing b = true := by simpa [ho] using 𝒯.outgoing_mate hb
      obtain ⟨h₁, h₂⟩ := hD.image_crossFigure hc hΨlane (D := D) (𝒯.mate_symm _ _ hb) hb'
      exact le_iSup₂_of_le b (k, j) (le_iSup_of_le ⟨𝒯.mate_symm _ _ hb, hb'⟩ (h₂.trans h₁.symm).le)
    · exact le_iSup₂_of_le (k, j) b
        (le_iSup_of_le ⟨hb, ho⟩ (hD.image_crossFigure hc hΨlane hb ho).1.ge)

end IsDrawn

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
