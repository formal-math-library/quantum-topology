/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PlacementColumn
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Lane

/-!
# Stretches of the axis and the ends of the legs

The image of a stretch of the axis under a change of its time is the image of the stretch of the
changed times, and the end of a leg is a stretch of the axis in the coordinates of its face.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.image_retime_axisFigure`: a change of the time.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.pieceFigure_eq_sup`: the ends of the legs.
-/

open Set Filter CategoryTheory MonoidalCategory RibbonGraphB DGGPR
open scoped Manifold ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {C : Type u} [Category.{v} C]

theorem hasDerivAt_axis (s : ℝ) :
    HasDerivAt (fun x : ℝ => ((0 : ℝ), (0 : ℝ), x)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) s :=
  (hasDerivAt_const s (0 : ℝ)).prodMk ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s))

/-- The points of a stretch of the axis. -/
theorem mem_axisFigure {I : Set ℝ} {σ : ℝ} {X : C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (axisFigure I σ X).1 ↔ ∃ s ∈ I, ∃ a > 0, ∃ b > (0 : ℝ), ∃ e : ℝ,
      z = ((0, 0, s), (a * σ) • (0, 0, 1), b • (1, 0, 0) + e • (0, 0, 1), X) := by
  simp only [axisFigure, curveFigureOn, (hasDerivAt_axis _).deriv, mem_ofPred_eq]

theorem axisFigure_union (I J : Set ℝ) (σ : ℝ) (X : C) :
    axisFigure (I ∪ J) σ X = axisFigure I σ X ⊔ axisFigure J σ X :=
  curveFigureOn_union I J _ _ σ X

theorem axisFigure_snd (I : Set ℝ) (σ : ℝ) (X : C) : (axisFigure I σ X).2 = ∅ :=
  rfl

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]

/-- The image of a figure depends only on the germs at its points and the values on its squares. -/
theorem image_congr_germ {φ ψ : ℝ × ℝ × ℝ → Y} {F : Figure C}
    (h₁ : ∀ z ∈ F.1, φ =ᶠ[𝓝 z.1] ψ) (h₂ : ∀ w ∈ F.2, φ ∘ w.1 = ψ ∘ w.1) :
    Figure.image (𝓡∂ (2 + 1)) φ F = Figure.image (𝓡∂ (2 + 1)) ψ F := by
  refine Prod.ext (image_congr fun z hz => figurePoint_ext (h₁ z hz).self_of_nhds
    (DFunLike.congr_fun (h₁ z hz).mfderiv_eq _) (DFunLike.congr_fun (h₁ z hz).mfderiv_eq _) _)
    (Set.ext fun w => ?_)
  exact exists_congr fun w₀ => and_congr_right fun hw => by rw [h₂ w₀ hw]

/-- A change of the time carries the axis to itself. -/
theorem map_retime_axisFigure {θ : ℝ × ℝ × ℝ → ℝ} {s ε σ : ℝ} (hε : |ε| = 1)
    (hθ : DifferentiableAt ℝ θ (0, 0, s)) (h : 0 < ε * fderiv ℝ θ (0, 0, s) (0, 0, 1)) (X : C) :
    Figure.map (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1, θ z)) (axisFigure {s} σ X) =
      axisFigure {θ (0, 0, s)} (σ * ε) X := by
  have hε2 : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  set G := fun z : ℝ × ℝ × ℝ => (z.1, z.2.1, θ z)
  have hG : HasFDerivAt G ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (fderiv ℝ θ (0, 0, s)))) (0, 0, s) :=
    hasFDerivAt_fst.prodMk (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.prodMk hθ.hasFDerivAt)
  set m := fderiv ℝ θ (0, 0, s) (0, 0, 1)
  set p := fderiv ℝ θ (0, 0, s) (1, 0, 0)
  have hm : m ≠ 0 := right_ne_zero_of_mul h.ne'
  have e₁ : fderiv ℝ G (0, 0, s) (0, 0, 1) = m • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    simp [hG.fderiv, m]
  have e₂ : fderiv ℝ G (0, 0, s) (1, 0, 0) =
      ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + p • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    simp [hG.fderiv, p]
  refine Prod.ext (Set.ext fun z => ?_) (by simp [axisFigure_snd, Figure.map])
  simp only [Figure.map, mem_image, mem_axisFigure, mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨_, rfl, a, ha, b, hb, e, rfl⟩, rfl⟩
    refine ⟨_, rfl, a * (ε * m), mul_pos ha h, b, hb, b * p + e * m, ?_⟩
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp only [map_smul, e₁, smul_smul]
      congr 1
      linear_combination (-(a * m * σ)) * hε2
    · simp only [map_add, map_smul, e₁, e₂]
      module
  · rintro ⟨_, rfl, a, ha, b, hb, e, rfl⟩
    refine ⟨_, ⟨s, rfl, a / (ε * m), div_pos ha h, b, hb, (e - b * p) / m, rfl⟩, ?_⟩
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · have hεm : ε * m ≠ 0 := h.ne'
      simp only [map_smul, e₁, smul_smul]
      congr 1
      rw [div_eq_mul_inv, mul_inv, inv_eq_of_mul_eq_one_right hε2]
      field_simp
    · simp only [map_add, map_smul, e₁, e₂, smul_smul, smul_add, add_assoc, ← add_smul]
      rw [div_mul_cancel₀ _ hm, add_sub_cancel]

/-- **A change of the time**: the image of a stretch of the axis is that of the changed times. -/
theorem image_retime_axisFigure {χ Λ : ℝ × ℝ × ℝ → Y} {θ : ℝ × ℝ × ℝ → ℝ} {ε : ℝ}
    (hε : |ε| = 1) {I : Set ℝ} (σ : ℝ) (X : C)
    (hχ : ∀ s ∈ I, χ =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ), s)] Λ ∘ fun z => (z.1, z.2.1, θ z))
    (hΛ : ∀ s ∈ I, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Λ (0, 0, θ (0, 0, s)))
    (hθ : ∀ s ∈ I, DifferentiableAt ℝ θ (0, 0, s))
    (h : ∀ s ∈ I, 0 < ε * fderiv ℝ θ (0, 0, s) (0, 0, 1)) :
    Figure.image (𝓡∂ (2 + 1)) χ (axisFigure I σ X) = Figure.image (𝓡∂ (2 + 1)) Λ
      (axisFigure ((fun s => θ (0, 0, s)) '' I) (σ * ε) X) := by
  have key : ∀ s ∈ I, Figure.image (𝓡∂ (2 + 1)) χ (axisFigure {s} σ X) =
      Figure.image (𝓡∂ (2 + 1)) Λ (axisFigure {θ (0, 0, s)} (σ * ε) X) := fun s hs => by
    rw [← map_retime_axisFigure hε (hθ s hs) (h s hs) X, image_figureMap,
      image_congr_germ (fun z hz => ?_) (by simp [axisFigure_snd])]
    · obtain ⟨s', hs', _, -, _, -, _, rfl⟩ := mem_axisFigure.1 hz
      rw [mem_singleton_iff.1 hs']
      exact hχ s hs
    · rintro z hz
      obtain ⟨s', hs', _, -, _, -, _, rfl⟩ := mem_axisFigure.1 hz
      rw [mem_singleton_iff.1 hs']
      exact ⟨hΛ s hs, differentiableAt_fst.prodMk ((differentiableAt_fst.comp _
        differentiableAt_snd).prodMk (hθ s hs))⟩
  have hsplit : ∀ (J : Set ℝ) (τ : ℝ), axisFigure J τ X = ⨆ s ∈ J, axisFigure {s} τ X := fun J τ => by
    refine Prod.ext (Set.ext fun z => ?_) (by simp [axisFigure_snd, Prod.snd_iSup])
    simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion, mem_axisFigure, mem_singleton_iff,
      exists_prop, exists_eq_left]
  rw [hsplit I, hsplit ((fun s => θ (0, 0, s)) '' I)]
  simp only [image_iSup, iSup_image]
  exact iSup_congr fun s => iSup_congr fun hs => key s hs

/-- The end of a leg in the coordinates of its face. -/
theorem map_inward_axisFigure (j : Fin 4) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) (17 / 200)) (o : ℝ)
    (X : C) :
    Figure.map (TetraSystem.faceDiffeo j) (axisFigure (Ioc 0 d) (-o) X) =
      curveFigureOn (Ico (1 - 20 / 17 * d) 1) (DualModel.leg j) (DualModel.legFraming j) o X := by
  have hdiff : ∀ s, HasDerivAt (fun x => TetraSystem.faceDiffeo j (0, 0, x))
      (-DualModel.leg j 1) s := fun s => by
    simp only [TetraSystem.faceDiffeo_apply, TetraSystem.inward_zero_zero]
    simpa using ((hasDerivAt_id s).const_sub 1).smul_const (DualModel.leg j 1)
  have e₁ : ∀ s, fderiv ℝ (TetraSystem.faceDiffeo j) (0, 0, s) (0, 0, 1) = -DualModel.leg j 1 :=
    fun s => (((TetraSystem.faceDiffeo j).contMDiff.contDiff.differentiable (by simp)
      ((0 : ℝ), (0 : ℝ), s)).hasFDerivAt.comp_hasDerivAt_of_eq s (hasDerivAt_axis s) rfl).unique
        (hdiff s)
  have e₂ : ∀ s, fderiv ℝ (TetraSystem.faceDiffeo j) (0, 0, s) (1, 0, 0) =
      DualModel.vertex (DualModel.firstVertex j) - DualModel.vertex (DualModel.lastVertex j) := by
    intro s
    refine (((TetraSystem.faceDiffeo j).contMDiff.contDiff.differentiable (by simp)
      ((0 : ℝ), (0 : ℝ), s)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (f := fun x : ℝ => (x, (0 : ℝ), s))
        ((hasDerivAt_id 0).prodMk (hasDerivAt_const _ _)) rfl).unique ?_
    have hf : (fun x : ℝ => TetraSystem.faceDiffeo j (x, 0, s)) =
        fun x => x • (DualModel.vertex (DualModel.firstVertex j) -
          DualModel.vertex (DualModel.lastVertex j)) + TetraSystem.faceDiffeo j (0, 0, s) := by
      funext x
      have : DualModel.firstVertex j = j.succAbove 0 ∧
          DualModel.lastVertex j = j.succAbove 2 := by fin_cases j <;> exact ⟨rfl, rfl⟩
      simp only [TetraSystem.faceDiffeo_apply, TetraSystem.inward, this.1, this.2]
      module
    show HasDerivAt (fun x : ℝ => TetraSystem.faceDiffeo j (x, 0, s)) _ 0
    rw [hf]
    exact (((hasDerivAt_id (0 : ℝ)).smul_const _).add_const _).congr_deriv (one_smul ℝ _)
  have hleg : ∀ t ∈ Ico (1 - 20 / 17 * d) 1,
      DualModel.leg j t = TetraSystem.faceDiffeo j (0, 0, 17 / 20 * (1 - t)) ∧
      deriv (DualModel.leg j) t = (17 / 20 : ℝ) • DualModel.leg j 1 ∧
      DualModel.legFraming j t = (2 : ℝ)⁻¹ •
        (DualModel.vertex (DualModel.firstVertex j) - DualModel.vertex (DualModel.lastVertex j)) := by
    intro t ht
    have h9 : 9 / 10 ≤ t := by linarith [ht.1, hd.2]
    refine ⟨TetraSystem.leg_eq_inward (by linarith), ?_, DualModel.legFraming_eq h9⟩
    have hev : DualModel.leg j =ᶠ[𝓝 t] fun u => (3 * (1 / 20 + 17 / 60 * u)) • DualModel.leg j 1 :=
      (eventually_ge_nhds (show (4 / 5 : ℝ) < t by linarith)).mono fun u hu =>
        DualModel.leg_eq_smul hu
    rw [hev.deriv_eq]
    have : HasDerivAt (fun u : ℝ => 3 * (1 / 20 + 17 / 60 * u)) (17 / 20) t := by
      simpa [show (3 : ℝ) * (17 / 60) = 17 / 20 by norm_num] using
        (((hasDerivAt_id t).const_mul (17 / 60 : ℝ)).const_add (1 / 20 : ℝ)).const_mul 3
    exact (this.smul_const _).deriv
  refine Prod.ext (Set.ext fun z => ?_) (by simp [axisFigure_snd, Figure.map, curveFigureOn])
  simp only [Figure.map, mem_image, mem_axisFigure]
  constructor
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
    have ht : 1 - 20 / 17 * s ∈ Ico (1 - 20 / 17 * d) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    obtain ⟨l₁, l₂, l₃⟩ := hleg _ ht
    rw [show 17 / 20 * (1 - (1 - 20 / 17 * s)) = s by ring] at l₁
    refine ⟨_, ht, 20 / 17 * a, by positivity, 2 * b, by positivity, -(20 / 17 * e), ?_⟩
    simp only [l₁, l₂, l₃, map_smul, map_add, e₁, e₂]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> module
  · rintro ⟨t, ht, a, ha, b, hb, e, rfl⟩
    obtain ⟨l₁, l₂, l₃⟩ := hleg t ht
    refine ⟨_, ⟨17 / 20 * (1 - t), ⟨by linarith [ht.2], by linarith [ht.1]⟩, 17 / 20 * a,
      by positivity, b / 2, by positivity, -(17 / 20 * e), rfl⟩, ?_⟩
    simp only [l₁, l₂, l₃, map_smul, map_add, e₁, e₂]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> module

/-- The piece without the ends of its legs beyond the depths `d` below the faces. -/
def middlePiece (pos : Bool) (obj : Fin 4 → C) (f : Arrow C) (d : Fin 4 → ℝ) : Figure C :=
  ((⨆ j, curveFigureOn (Ico 0 (1 - 20 / 17 * d j)) (DualModel.leg j) (DualModel.legFraming j)
      (outward (pos == DualModel.isUpper j)) (obj j)).1,
    (DualModel.pieceFigure pos obj f).2)

/-- **A piece is its middle with the ends of its legs.** -/
theorem pieceFigure_eq_sup (pos : Bool) (obj : Fin 4 → C) (f : Arrow C) {d : Fin 4 → ℝ}
    (hd : ∀ j, d j ∈ Ioc (0 : ℝ) (17 / 200)) :
    DualModel.pieceFigure pos obj f = middlePiece pos obj f d ⊔
      ⨆ j, Figure.map (TetraSystem.faceDiffeo j)
        (axisFigure (Ioc 0 (d j)) (-outward (pos == DualModel.isUpper j)) (obj j)) := by
  simp only [map_inward_axisFigure _ (hd _)]
  refine Prod.ext ?_ (by simp [middlePiece, Prod.snd_iSup])
  have e : ∀ j, Ico (0 : ℝ) 1 = Ico 0 (1 - 20 / 17 * d j) ∪ Ico (1 - 20 / 17 * d j) 1 := fun j =>
    (Ico_union_Ico_eq_Ico (by linarith [(hd j).2]) (by linarith [(hd j).1])).symm
  ext z
  simp only [middlePiece, DualModel.pieceFigure, curveFigureOn, Prod.fst_sup, Prod.fst_iSup,
    sup_eq_union, iSup_eq_iUnion, mem_union, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨j, t, ht, h⟩
    rw [e j] at ht
    exact ht.imp (fun ht => ⟨j, t, ht, h⟩) fun ht => ⟨j, t, ht, h⟩
  · rintro (⟨j, t, ht, h⟩ | ⟨j, t, ht, h⟩) <;> exact ⟨j, t, by rw [e j]; simp [ht], h⟩

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
