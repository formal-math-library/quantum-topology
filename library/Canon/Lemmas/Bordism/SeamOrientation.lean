/-
The two collars of the face of a gluing induce opposite orientations of the face.
-/
import Canon.Bordism.TwoGluing
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.Bordism.FaceCollar

/-!
# Orientations at the seam of a gluing

Let the oriented manifold `X` be a gluing of `A` and `B` along a face `F`, in the sense of
`BordismB.IsSeamGluing`.  Near the face, `X` is the two-sided collar `ℝ × F`, whose negative
half comes from the collar of `F` in `A` and whose positive half from the collar of `F` in `B`.
So the two collars cannot both reverse the product orientation of `[0, ∞) × F`, for one
orientation of `F`: the face would have no points.

## Main results

* `BordismB.IsSeamGluing.isEmpty_of_reverses`: if both collars of the face of a gluing reverse
  the product orientation of `[0, ∞) × F`, the face has no points.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB

namespace IsSeamGluing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
  [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type} [TopologicalSpace H']
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F]
  [IsManifold I ∞ A] [T2Space A] [IsManifold I ∞ B] [T2Space B] [IsManifold I ∞ X]
  {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
  {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
  {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}

/-- **The two collars of the face of a gluing induce opposite orientations.**  If `X` is a
gluing of `A` and `B` along the face `F`, and both the collar of `F` in `A` and the collar of
`F` in `B` reverse the product orientation of `[0, ∞) × F`, for one orientation of `F`, then `F`
has no points. -/
theorem isEmpty_of_reverses (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂)
    (oF : Manifold.Orientation J F)
    (hc₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₁) (hi₁ : Injective c₁)
    (hr₁ : (BordismB.halfLine.prod oF).Reverses oA c₁)
    (hc₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₂) (hi₂ : Injective c₂)
    (hr₂ : (BordismB.halfLine.prod oF).Reverses oB c₂) : IsEmpty F := by
  refine ⟨fun y => ?_⟩
  obtain ⟨-, -, -, hl, hr, hb, -⟩ := h
  have hβ := hb y
  have hbij : Bijective (mfderiv (𝓘(ℝ, ℝ).prod J) I (seamBicollar c₁ c₂ j₁ j₂) ((0 : ℝ), y)) :=
    (hβ.mfderivToContinuousLinearEquiv (by simp)).bijective
  have hC1 : ContMDiffAt (𝓘(ℝ, ℝ).prod J) I 1 (seamBicollar c₁ c₂ j₁ j₂) ((0 : ℝ), y) :=
    hβ.contMDiffAt.of_le (by simp)
  have hdiff : ∀ᶠ q in 𝓝 ((0 : ℝ), y),
      MDifferentiableAt (𝓘(ℝ, ℝ).prod J) I (seamBicollar c₁ c₂ j₁ j₂) q :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hC1).mono fun q hq =>
      hq.mdifferentiableAt (by simp)
  have hline : ContinuousAt (fun s : ℝ => (s, y)) 0 :=
    (continuous_id.prodMk continuous_const).continuousAt
  -- the point of the collars at height `t > 0` over `y` is off the face
  have hoff₁ : ∀ t : ℝ, 0 < t → c₁ (Manifold.halfLineMk t, y) ∉ c₁ '' {p | p.1.1 0 = 0} := by
    rintro t ht ⟨p, hp, hpe⟩
    have h1 : Manifold.halfLineCoord p.1 = Manifold.halfLineCoord (Manifold.halfLineMk t) :=
      congrArg (fun q => Manifold.halfLineCoord q.1) (hi₁ hpe)
    rw [Manifold.halfLineCoord_mk_of_nonneg ht.le] at h1
    exact ht.ne' (h1.symm.trans hp)
  have hoff₂ : ∀ t : ℝ, 0 < t → c₂ (Manifold.halfLineMk t, y) ∉ c₂ '' {p | p.1.1 0 = 0} := by
    rintro t ht ⟨p, hp, hpe⟩
    have h1 : Manifold.halfLineCoord p.1 = Manifold.halfLineCoord (Manifold.halfLineMk t) :=
      congrArg (fun q => Manifold.halfLineCoord q.1) (hi₂ hpe)
    rw [Manifold.halfLineCoord_mk_of_nonneg ht.le] at h1
    exact ht.ne' (h1.symm.trans hp)
  -- the two inclusions after the collars reverse orientation off the face
  have hrev₁ : ∀ t : ℝ, 0 < t → (BordismB.halfLine.prod oF).PreservesAt (-oX) (j₁ ∘ c₁)
      (Manifold.halfLineMk t, y) := fun t ht =>
    Manifold.Orientation.PreservesAt.comp (hl _ (hoff₁ t ht)).2.neg (hr₁ _)
      ((hl _ (hoff₁ t ht)).1.mdifferentiableAt (by simp))
      ((hc₁ _).mdifferentiableAt (by simp))
  have hrev₂ : ∀ t : ℝ, 0 < t → (BordismB.halfLine.prod oF).PreservesAt (-oX) (j₂ ∘ c₂)
      (Manifold.halfLineMk t, y) := fun t ht =>
    Manifold.Orientation.PreservesAt.comp (hr _ (hoff₂ t ht)).2.neg (hr₂ _)
      ((hr _ (hoff₂ t ht)).1.mdifferentiableAt (by simp))
      ((hc₂ _).mdifferentiableAt (by simp))
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.lineOrientation.prod oF) oX hbij
    with hp | hp
  · -- the two-sided collar preserves orientation near the face: look at the side of `B`
    have hev := (hp.eventually hC1).and hdiff
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hline.eventually hev)
    have ht : (0 : ℝ) < ε / 2 := half_pos hε
    have hmem := hball (show dist (ε / 2) 0 < ε by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht]
      exact half_lt_self hε)
    have hcoord : Manifold.halfLineCoord (Manifold.halfLineMk (ε / 2)) = ε / 2 :=
      Manifold.halfLineCoord_mk_of_nonneg ht.le
    have h1 := Manifold.Orientation.PreservesAt.halfCollar (oL := oF) (o := oX)
      (β := seamBicollar c₁ c₂ j₁ j₂) (p := (Manifold.halfLineMk (ε / 2), y))
      (by rw [hcoord]; exact hmem.1) (by rw [hcoord]; exact hmem.2)
    have hopen : IsOpen {q : EuclideanHalfSpace 1 × F | 0 < Manifold.halfLineCoord q.1} :=
      isOpen_lt continuous_const (Manifold.continuous_halfLineCoord.comp continuous_fst)
    have heq : (fun q : EuclideanHalfSpace 1 × F => seamBicollar c₁ c₂ j₁ j₂ (q.1.1 0, q.2))
        =ᶠ[𝓝 (Manifold.halfLineMk (ε / 2), y)] (j₂ ∘ c₂) := by
      filter_upwards [hopen.mem_nhds (show 0 < Manifold.halfLineCoord
        (Manifold.halfLineMk (ε / 2), y).1 by rw [hcoord]; exact ht)] with q hq
      have hq' : ¬ Manifold.halfLineCoord q.1 ≤ 0 := not_le.2 hq
      change (if Manifold.halfLineCoord q.1 ≤ 0 then _ else
        j₂ (c₂ (Manifold.halfLineMk (Manifold.halfLineCoord q.1), q.2))) = _
      rw [if_neg hq', Manifold.halfLineMk_coord]
      rfl
    exact (h1.congr_of_eventuallyEq heq).not_neg (hrev₂ _ ht)
  · -- the two-sided collar reverses orientation near the face: look at the side of `A`
    have hev := (hp.eventually hC1).and hdiff
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hline.eventually hev)
    have ht : (0 : ℝ) < ε / 2 := half_pos hε
    have hmem := hball (show dist (-(ε / 2)) 0 < ε by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht]
      exact half_lt_self hε)
    have hcoord : Manifold.halfLineCoord (Manifold.halfLineMk (ε / 2)) = ε / 2 :=
      Manifold.halfLineCoord_mk_of_nonneg ht.le
    have h1 := Manifold.Orientation.PreservesAt.halfCollar_neg (oL := oF) (o := -oX)
      (β := seamBicollar c₁ c₂ j₁ j₂) (p := (Manifold.halfLineMk (ε / 2), y))
      (by rw [hcoord]; exact hmem.1) (by rw [hcoord]; exact hmem.2)
    have heq : (fun q : EuclideanHalfSpace 1 × F => seamBicollar c₁ c₂ j₁ j₂ (-(q.1.1 0), q.2))
        = j₁ ∘ c₁ := by
      funext q
      have hq' : -Manifold.halfLineCoord q.1 ≤ 0 :=
        neg_nonpos.2 (Manifold.halfLineCoord_nonneg q.1)
      change (if -Manifold.halfLineCoord q.1 ≤ 0 then
        j₁ (c₁ (Manifold.halfLineMk (- -Manifold.halfLineCoord q.1), q.2)) else _) = _
      rw [if_pos hq', neg_neg, Manifold.halfLineMk_coord]
      rfl
    rw [heq, Manifold.Orientation.neg_neg] at h1
    exact h1.not_neg (hrev₁ _ ht)

end IsSeamGluing

end BordismB
