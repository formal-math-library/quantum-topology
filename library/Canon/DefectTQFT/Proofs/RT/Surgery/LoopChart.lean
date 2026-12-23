/-
Charts along a loop with periodic coordinates.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Span.ChartImage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Charts along a loop

Let `T` be coordinates about a loop: the angle along it and two coordinates across it, the first
of which frames it.  An angle and a positive scale that depend on the height make a chart of space
in which the axis of the column runs along the loop.  Straight strands on the axis go to arcs of
the loop, and expressions to expressions between arcs.

## Main definitions

* `DefectTQFT.RT.IsLoopCoords`: the coordinates.
* `DefectTQFT.RT.loopMap`: angle and scale.
* `DefectTQFT.RT.loopArc`: a coloured arc of the loop.

## Main results

* `DefectTQFT.RT.IsLoopCoords.isCubeFamilyIn`: cobordisms showing expressions in such a chart.
* `DefectTQFT.RT.IsLoopCoords.image_columnFigure`: an expression between two arcs.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Function BordismB Filter DGGPR
open DGGPR.Spanning (axisPoints columnFigure figureImage_congr figureImage_map)
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.RT

/-- The angle and the scaled distance from the axis of a point of the column. -/
def loopMap (φ ρ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (φ p.2.2, ρ p.2.2 * (p.1 - 1 / 2), ρ p.2.2 * (p.2.1 - 1 / 2))

theorem contDiffAt_loopMap {φ ρ : ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hφ : ContDiffAt ℝ ∞ φ p.2.2)
    (hρ : ContDiffAt ℝ ∞ ρ p.2.2) : ContDiffAt ℝ ∞ (loopMap φ ρ) p := by
  have ht : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.2) p := by fun_prop
  have hr : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => ρ q.2.2) p := hρ.comp p ht
  exact (hφ.comp p ht).prodMk ((hr.mul (contDiffAt_fst.sub contDiffAt_const)).prodMk
    (hr.mul ((contDiffAt_fst.comp p contDiffAt_snd).sub contDiffAt_const)))

theorem hasFDerivAt_loopMap {φ ρ : ℝ → ℝ} {p : ℝ × ℝ × ℝ} {d e : ℝ}
    (hφ : HasDerivAt φ d p.2.2) (hρ : HasDerivAt ρ e p.2.2) :
    ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ, HasFDerivAt (loopMap φ ρ) L p ∧
      ∀ v, L v = (d * v.2.2, ρ p.2.2 * v.1 + (p.1 - 1 / 2) * (e * v.2.2),
        ρ p.2.2 * v.2.1 + (p.2.1 - 1 / 2) * (e * v.2.2)) := by
  let X : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Y : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Z : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hp := hφ.comp_hasFDerivAt (f := fun q : ℝ × ℝ × ℝ => q.2.2) p Z.hasFDerivAt
  have hr := hρ.comp_hasFDerivAt (f := fun q : ℝ × ℝ × ℝ => q.2.2) p Z.hasFDerivAt
  exact ⟨_, hp.prodMk ((hr.mul (X.hasFDerivAt.sub_const _)).prodMk
    (hr.mul (Y.hasFDerivAt.sub_const _))), fun v => by simp [X, Y, Z]⟩

section Coords

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X]

/-- Coordinates about a loop: smooth and positive, the first an angle along it. -/
structure IsLoopCoords (o : Manifold.Orientation (𝓡∂ (2 + 1)) X)
    (T : ℝ × ℝ × ℝ → X) : Prop where
  /-- The coordinates are smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ T
  /-- They keep the orientation. -/
  preservesAt : ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
    o T p
  /-- Two triples give one point when the angles differ by full turns only. -/
  eq_iff : ∀ p q, T p = T q ↔ (p.1 : Real.Angle) = q.1 ∧ p.2 = q.2

/-- The direction along the loop. -/
def loopTangent (T : ℝ × ℝ × ℝ → X) (θ : ℝ) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (θ, 0, 0) ((1 : ℝ), (0 : ℝ), (0 : ℝ))

/-- The framing of the loop. -/
def loopNormal (T : ℝ × ℝ × ℝ → X) (θ : ℝ) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (θ, 0, 0) ((0 : ℝ), (1 : ℝ), (0 : ℝ))

/-- The arc of the loop over the angles in `J`, of a signed colour. -/
def loopArc {C : Type u} (T : ℝ × ℝ × ℝ → X) (a : C × Bool) (J : Set Real.Angle) :
    Set (Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  {z | ∃ θ : ℝ, (θ : Real.Angle) ∈ J ∧ ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
    z = ⟨T (θ, 0, 0), (x * outward a.2) • loopTangent T θ,
      y • loopNormal T θ + w • loopTangent T θ, a.1⟩}

omit [IsManifold (𝓡∂ (2 + 1)) ∞ X] in
theorem loopArc_union {C : Type u} (T : ℝ × ℝ × ℝ → X) (a : C × Bool) (J J' : Set Real.Angle) :
    loopArc T a (J ∪ J') = loopArc T a J ∪ loopArc T a J' := by
  ext z
  constructor
  · rintro ⟨θ, hθ | hθ, h⟩
    exacts [Or.inl ⟨θ, hθ, h⟩, Or.inr ⟨θ, hθ, h⟩]
  · rintro (⟨θ, hθ, h⟩ | ⟨θ, hθ, h⟩)
    exacts [⟨θ, Or.inl hθ, h⟩, ⟨θ, Or.inr hθ, h⟩]

variable {o : Manifold.Orientation (𝓡∂ (2 + 1)) X} {T : ℝ × ℝ × ℝ → X} (hT : IsLoopCoords o T)

include hT

/-- A full turn changes neither directions nor framings. -/
theorem IsLoopCoords.loopVectors_congr {θ θ' : ℝ} (h : (θ : Real.Angle) = θ') :
    T (θ, 0, 0) = T (θ', 0, 0) ∧ loopTangent T θ = loopTangent T θ' ∧
      loopNormal T θ = loopNormal T θ' := by
  set c : ℝ := θ' - θ
  have hper : T ∘ (fun p : ℝ × ℝ × ℝ => p + (c, 0, 0)) = T := funext fun p =>
    (hT.eq_iff _ _).2 ⟨by simp [c, h], by simp⟩
  have hd : ∀ v : ℝ × ℝ × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (θ, 0, 0) v : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (θ', 0, 0) v := fun v => by
    have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p + (c, 0, 0))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) (θ, 0, 0) := (hasFDerivAt_id _).add_const _
    conv_lhs => rw [← hper]
    rw [mfderiv_comp (θ, ((0 : ℝ), (0 : ℝ))) (hT.contMDiff.mdifferentiableAt (by simp))
      h2.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, h2.fderiv,
      show ((θ, (0 : ℝ), (0 : ℝ)) : ℝ × ℝ × ℝ) + (c, 0, 0) = (θ', 0, 0) by simp [c]]
    rfl
  exact ⟨(hT.eq_iff _ _).2 ⟨h, rfl⟩, hd _, hd _⟩

/-- A point of an arc, by one angle among its representatives. -/
theorem IsLoopCoords.mem_loopArc_image_iff {C : Type u} {a : C × Bool} {I : Set ℝ} {z} :
    z ∈ loopArc T a ((fun t : ℝ => (t : Real.Angle)) '' I) ↔
      ∃ θ ∈ I, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
        z = ⟨T (θ, 0, 0), (x * outward a.2) • loopTangent T θ,
          y • loopNormal T θ + w • loopTangent T θ, a.1⟩ := by
  constructor
  · rintro ⟨θ, ⟨θ', hθ', e⟩, x, hx, y, hy, w, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hT.loopVectors_congr (θ := θ) (θ' := θ') e.symm
    refine ⟨θ', hθ', x, hx, y, hy, w, figurePoint_ext h1 ?_ ?_ _⟩ <;> simp only [h2, h3]
  · rintro ⟨θ, hθ, h⟩
    exact ⟨θ, mem_image_of_mem _ hθ, h⟩

/-- An angle and a scale with values in one turn give an injective chart. -/
theorem IsLoopCoords.injOn_chart {φ ρ : ℝ → ℝ} {I : Set ℝ} (hφ : StrictMonoOn φ I)
    (hρ : ∀ t ∈ I, ρ t ≠ 0) (hI : ∀ s ∈ I, ∀ t ∈ I, φ s - φ t < 2 * π) :
    InjOn (T ∘ loopMap φ ρ) {p | p.2.2 ∈ I} := fun p hp q hq h => by
  obtain ⟨he, h2⟩ := (hT.eq_iff _ _).1 h
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 he
  simp only [loopMap] at hn
  have h3 := hI _ hp _ hq
  have h4 := hI _ hq _ hp
  have hn0 : n = 0 := by
    have h5 : (n : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
    have h6 : (-1 : ℝ) < n := by nlinarith [Real.two_pi_pos]
    norm_cast at h5 h6
    omega
  rw [hn0, Int.cast_zero, mul_zero] at hn
  have ht : p.2.2 = q.2.2 := hφ.injOn hp hq (sub_eq_zero.1 hn)
  simp only [loopMap, Prod.mk.injEq, ht] at h2
  exact Prod.ext (sub_left_injective (mul_left_cancel₀ (hρ _ hq) h2.1))
    (Prod.ext (sub_left_injective (mul_left_cancel₀ (hρ _ hq) h2.2)) ht)

theorem IsLoopCoords.contMDiffOn_chart {φ ρ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hφ : ContDiffOn ℝ ∞ φ I) (hρ : ContDiffOn ℝ ∞ ρ I) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T ∘ loopMap φ ρ) {p | p.2.2 ∈ I} :=
  hT.contMDiff.comp_contMDiffOn (ContDiffOn.contMDiffOn fun _ hp =>
    (contDiffAt_loopMap (hφ.contDiffAt (hI.mem_nhds hp))
      (hρ.contDiffAt (hI.mem_nhds hp))).contDiffWithinAt)

theorem IsLoopCoords.mdifferentiableAt_chart {φ ρ : ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ p.2.2) (hρ : DifferentiableAt ℝ ρ p.2.2) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T ∘ loopMap φ ρ) p := by
  obtain ⟨L, hL, -⟩ := hasFDerivAt_loopMap hφ.hasDerivAt hρ.hasDerivAt
  exact (hT.contMDiff.mdifferentiableAt (by simp)).comp p hL.differentiableAt.mdifferentiableAt

theorem IsLoopCoords.preservesAt_chart {φ ρ : ℝ → ℝ} {p : ℝ × ℝ × ℝ} {d : ℝ}
    (hφ : HasDerivAt φ d p.2.2) (hρ : DifferentiableAt ℝ ρ p.2.2) (hd : 0 < d)
    (hρ0 : ρ p.2.2 ≠ 0) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      o (T ∘ loopMap φ ρ) p := by
  obtain ⟨L, hL, hv⟩ := hasFDerivAt_loopMap hφ hρ.hasDerivAt
  refine (hT.preservesAt _).comp (preservesAt_space_of_det3_pos ?_)
    (hT.contMDiff.mdifferentiableAt (by simp)) hL.differentiableAt.mdifferentiableAt
  rw [hL.fderiv, hv, hv, hv]
  simp only [det3]
  ring_nf
  positivity

/-- **The axis goes to an arc.** -/
theorem IsLoopCoords.image_axisPoints {C : Type u} {φ ρ : ℝ → ℝ} {I : Set ℝ} (a : C × Bool)
    (hφ : ∀ t ∈ I, ∃ d > (0 : ℝ), HasDerivAt φ d t) (hρ : ∀ t ∈ I, DifferentiableAt ℝ ρ t)
    (hρ0 : ∀ t ∈ I, 0 < ρ t) :
    pushPoint (T ∘ loopMap φ ρ) '' axisPoints a I =
      loopArc T a ((fun t => (φ t : Real.Angle)) '' I) := by
  have hpt : ∀ t, (T ∘ loopMap φ ρ) (1 / 2, 1 / 2, t) = T (φ t, 0, 0) := fun t => by
    simp [loopMap]
  have hpush : ∀ t ∈ I, ∃ d > (0 : ℝ), ∀ x y w : ℝ,
      pushPoint (T ∘ loopMap φ ρ) (((1 / 2 : ℝ), (1 / 2 : ℝ), t), (0, 0, x), (y, 0, w), a.1) =
        ⟨T (φ t, 0, 0), (x * d) • loopTangent T (φ t),
          (y * ρ t) • loopNormal T (φ t) + (w * d) • loopTangent T (φ t), a.1⟩ := fun t ht => by
    obtain ⟨d, hd, hφt⟩ := hφ t ht
    obtain ⟨L, hL, hv⟩ :=
      hasFDerivAt_loopMap (p := ((1 / 2 : ℝ), (1 / 2 : ℝ), t)) hφt (hρ t ht).hasDerivAt
    refine ⟨d, hd, fun x y w => ?_⟩
    set M : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (φ t, 0, 0) with hM
    have key : ∀ v, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T ∘ loopMap φ ρ) (1 / 2, 1 / 2, t) v :
        EuclideanSpace ℝ (Fin (2 + 1))) = M (L v) := fun v => by
      rw [mfderiv_comp ((1 / 2 : ℝ), (1 / 2 : ℝ), t) (hT.contMDiff.mdifferentiableAt (by simp))
        hL.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hL.fderiv, hM,
        show loopMap φ ρ (1 / 2, 1 / 2, t) = (φ t, 0, 0) by simp [loopMap]]
      rfl
    refine figurePoint_ext (hpt t) ((key _).trans ?_) ((key _).trans ?_) _
    · rw [hv, show ((d * x, ρ t * 0 + ((1 / 2 : ℝ) - 1 / 2) * (deriv ρ t * x),
        ρ t * 0 + ((1 / 2 : ℝ) - 1 / 2) * (deriv ρ t * x)) : ℝ × ℝ × ℝ) =
          (x * d) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) by simp [mul_comm], map_smul]
      rfl
    · rw [hv, show ((d * w, ρ t * y + ((1 / 2 : ℝ) - 1 / 2) * (deriv ρ t * w),
        ρ t * 0 + ((1 / 2 : ℝ) - 1 / 2) * (deriv ρ t * w)) : ℝ × ℝ × ℝ) =
          (y * ρ t) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + (w * d) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) by
        simp [mul_comm], map_add, map_smul, map_smul]
      rfl
  ext z
  rw [show (fun t => (φ t : Real.Angle)) '' I = (fun t : ℝ => (t : Real.Angle)) '' (φ '' I) from
    (image_image ..).symm, hT.mem_loopArc_image_iff]
  constructor
  · rintro ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    obtain ⟨d, hd, h⟩ := hpush t ht
    exact ⟨φ t, mem_image_of_mem _ ht, x * d, mul_pos hx hd, y * ρ t, mul_pos hy (hρ0 t ht),
      w * d, (h _ _ _).trans (by rw [mul_right_comm])⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, x, hx, y, hy, w, rfl⟩
    obtain ⟨d, hd, h⟩ := hpush t ht
    refine ⟨_, ⟨t, ht, x / d, div_pos hx hd, y / ρ t, div_pos hy (hρ0 t ht), w / d, rfl⟩, ?_⟩
    rw [h, div_mul_eq_mul_div, div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ (hρ0 t ht).ne',
      div_mul_cancel₀ _ hd.ne']

section Expression

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A straight segment is an arc. -/
theorem IsLoopCoords.image_id {φ ρ : ℝ → ℝ} (a : C × Bool)
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ d > (0 : ℝ), HasDerivAt φ d t)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ ρ t) (hρ0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ρ t) :
    Figure.image (𝓡∂ (2 + 1)) (T ∘ loopMap φ ρ)
        (RibbonDiagramB.id (FreeMonoidalCategory.of a)).figure =
      (loopArc T a ((fun t => (φ t : Real.Angle)) '' Icc 0 1), ∅) := by
  refine Prod.ext ?_ (eq_empty_of_forall_notMem fun w ⟨w₀, hw₀, _⟩ => hw₀.elim)
  show pushPoint (T ∘ loopMap φ ρ) '' _ = _
  rw [show (RibbonDiagramB.id (FreeMonoidalCategory.of a)).figure =
    (RibbonDiagramB.boundary (FreeMonoidalCategory.of a)).cylinder from rfl,
    Spanning.cylinder_point, hT.image_axisPoints a hφ hρ hρ0]

/-- A composite, half by half. -/
theorem IsLoopCoords.image_comp {Y₁ Y₂ Y₃ : FreeMonoidalCategory (C × Bool)} {φ ρ : ℝ → ℝ}
    (f : RibbonDiagramB C Y₁ Y₂) (g : RibbonDiagramB C Y₂ Y₃)
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ φ t)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ ρ t) :
    Figure.image (𝓡∂ (2 + 1)) (T ∘ loopMap φ ρ) (f.comp g).figure =
      Figure.image (𝓡∂ (2 + 1))
          (T ∘ loopMap (fun t => φ (t / 2)) fun t => ρ (t / 2)) f.figure ⊔
        Figure.image (𝓡∂ (2 + 1))
          (T ∘ loopMap (fun t => φ ((1 + t) / 2)) fun t => ρ ((1 + t) / 2)) g.figure := by
  rw [Spanning.image_comp_figure f g fun p hp => hT.mdifferentiableAt_chart (hφ _ hp) (hρ _ hp)]
  congr 2
  exact funext fun p => by simp [loopMap, squeeze, level]

/-- **An expression is itself between two arcs.** -/
theorem IsLoopCoords.image_columnFigure {φ ρ : ℝ → ℝ} (a : C × Bool)
    (E : RibbonDiagramB C (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a))
    (hφ : ∀ t ∈ Ioo (-1 : ℝ) 2, ∃ d > (0 : ℝ), HasDerivAt φ d t)
    (hρ : ∀ t ∈ Ioo (-1 : ℝ) 2, DifferentiableAt ℝ ρ t) (hρ0 : ∀ t ∈ Ioo (-1 : ℝ) 2, 0 < ρ t) :
    Figure.image (𝓡∂ (2 + 1)) (T ∘ loopMap φ ρ) (columnFigure E) =
      (loopArc T a ((fun t => (φ t : Real.Angle)) '' (Ioc (-1) 0 ∪ Ico 1 2)), ∅) ⊔
        Figure.image (𝓡∂ (2 + 1)) (T ∘ loopMap φ ρ) E.figure := by
  obtain ⟨F, hF⟩ := RibbonDiagramB.isDrawn E
  have hs : Ioc (-1 : ℝ) 0 ∪ Ico 1 2 ⊆ Ioo (-1) 2 := by
    rintro t (⟨h, h'⟩ | ⟨h, h'⟩) <;> constructor <;> linarith
  rw [Spanning.columnFigure_point E F hF, ← hF, ← hT.image_axisPoints a
    (fun t ht => hφ t (hs ht)) (fun t ht => hρ t (hs ht)) fun t ht => hρ0 t (hs ht)]
  refine Prod.ext (image_union _ _ _) ?_
  show _ = ∅ ∪ _
  rw [empty_union]
  rfl

end Expression

end Coords

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {B : BordismB S.surface S'.surface} {T : ℝ × ℝ × ℝ → B.carrier}

/-- **Cobordisms that show expressions in a chart along a loop form a family.** -/
theorem IsLoopCoords.isCubeFamilyIn (hT : IsLoopCoords B.orientation T) {φ ρ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hsub : Icc (-1 : ℝ) 2 ⊆ I) (hφs : ContDiffOn ℝ ∞ φ I)
    (hρs : ContDiffOn ℝ ∞ ρ I) (hφd : ∀ t ∈ I, ∃ d > (0 : ℝ), HasDerivAt φ d t)
    (hφm : StrictMonoOn φ I) (hρ0 : ∀ t ∈ I, ρ t ≠ 0)
    (hturn : ∀ s ∈ I, ∀ t ∈ I, φ s - φ t < 2 * π) {ι : Type w}
    {Y Y' : FreeMonoidalCategory (C × Bool)}
    (G : ι → CobordismGraph (S := S) (S' := S') B) (n : ℤ) (E : ι → RibbonDiagramB C Y Y')
    {rest : BordismFigure C B.carrier}
    (hr₁ : ∀ z ∈ rest.1, z.1 ∉ (T ∘ loopMap φ ρ) '' Spanning.columnSlab)
    (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ (T ∘ loopMap φ ρ) '' Spanning.column)
    (hG : ∀ i, (G i).figure =
      rest ⊔ Figure.image (𝓡∂ (2 + 1)) (T ∘ loopMap φ ρ) (columnFigure (E i))) :
    Spanning.IsCubeFamilyIn (fun i => (⟨B, G i, n⟩ : DecoratedCobordism S S')) E B
      (T ∘ loopMap φ ρ) {p | p.2.2 ∈ I} rest n where
  isOpen := hI.preimage (continuous_snd.comp continuous_snd)
  column_subset _ hp := hsub ⟨hp.2.1, hp.2.2⟩
  contMDiffOn := hT.contMDiffOn_chart hI hφs hρs
  injOn := hT.injOn_chart hφm hρ0 hturn
  preservesAt p hp := by
    obtain ⟨d, hd, hφ⟩ := hφd _ hp
    exact hT.preservesAt_chart hφ
      ((hρs.contDiffAt (hI.mem_nhds hp)).differentiableAt (by simp)) hd (hρ0 _ hp)
  rest_ribbons := hr₁
  rest_coupons := hr₂
  member i := ⟨Diffeomorph.refl _ _ _, ⟨fun x => B.orientation.preservesAt_id x,
    ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩, rfl,
    (BordismFigure.map_id_eq _).trans (hG i)⟩

end DefectTQFT.RT

end
