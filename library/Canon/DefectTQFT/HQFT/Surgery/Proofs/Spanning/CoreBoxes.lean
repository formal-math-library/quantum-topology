/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.BoxGraphs
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.CoreStep
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.ModelCobordism

/-!
# The core with a coupon as thickened pieces

Inside the box of a tube the core with one coupon is the figure of a graph of thickened pieces:
one coupon along a short stretch of the core and one arc around the rest.

## Main definitions

* `ShortProofs.SurgeryHQFT.coreArc`: the framed points of the core over a set of angles.

## Main results

* `ShortProofs.SurgeryHQFT.coreCouponFigure_fst`: the figure in angles.
* `ShortProofs.SurgeryHQFT.exists_coreBoxes`: the graph.
-/

open scoped Manifold ContDiff Topology Real
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Function HQFT DefectTQFT
open SkeinStructure.GraphBasis FieldTheoryResults.SurgeryHQFT
open DGGPR.Spanning (columnFigure columnSlab axisPoints)

noncomputable section

universe v u

namespace ShortProofs.SurgeryHQFT

/-- The angle along the core at a height of the column about it. -/
def coreAngle (t : ℝ) : ℝ :=
  -1 / 32 + (t - 1 / 2) / 96

/-- The angles of the arc: the coupon left out, once around. -/
def arcAngle (t : ℝ) : ℝ :=
  coreAngle (2 / 3) + t / 96 + (2 * π - 1 / 72) * Real.smoothTransition (2 * t - 1 / 2)

/-- The angle is smooth. -/
theorem contDiff_arcAngle : ContDiff ℝ ∞ arcAngle := by
  unfold arcAngle
  exact (contDiff_const.add (contDiff_id.div_const _)).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))

/-- The angle increases. -/
theorem deriv_arcAngle_pos (t : ℝ) : 0 < deriv arcAngle t := by
  have hs : DifferentiableAt ℝ (fun u : ℝ => Real.smoothTransition (2 * u - 1 / 2)) t :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).comp t (by fun_prop)
  have hmono : Monotone fun u : ℝ => Real.smoothTransition (2 * u - 1 / 2) := fun a b h =>
    Real.smoothTransition.monotone (by linarith)
  have h : HasDerivAt arcAngle
      (1 / 96 + (2 * π - 1 / 72) * deriv (fun u : ℝ => Real.smoothTransition (2 * u - 1 / 2)) t)
      t :=
    (((hasDerivAt_id t).div_const 96).const_add (coreAngle (2 / 3))).add
      (hs.hasDerivAt.const_mul _)
  rw [h.deriv]
  nlinarith [hmono.deriv_nonneg (x := t), Real.pi_gt_three]

/-- The angle is strictly increasing. -/
theorem strictMono_arcAngle : StrictMono arcAngle :=
  strictMono_of_deriv_pos deriv_arcAngle_pos

/-- Near the top the angle is that of the coupon, a turn later. -/
theorem arcAngle_one_add {t : ℝ} (ht : -1 / 4 ≤ t) :
    arcAngle (1 + t) = coreAngle (1 / 3 + t) + 2 * π := by
  rw [arcAngle, Real.smoothTransition.one_of_one_le (by linarith)]
  simp only [coreAngle]
  ring

/-- Near the bottom the angle continues that of the coupon. -/
theorem arcAngle_of_le {t : ℝ} (ht : t ≤ 1 / 4) : arcAngle t = coreAngle (2 / 3 + t) := by
  rw [arcAngle, Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp only [coreAngle]
  ring

section Arc

variable {C : Type u} [Category.{v} C] {M N : BordismB.ClosedOrientedManifold 2} {V : BordismB M N}

/-- A framed point of the core: the position at an angle, a velocity and a frame. -/
def corePoint (τ : Circle × ℂ → V.toOther.carrier) (G : C) (θ a b c : ℝ) :
    Σ x : V.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C :=
  ⟨tubeCoord τ (θ, 0, 0),
    a • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubeCoord τ) (θ, 0, 0) ((1 : ℝ), (0 : ℝ), (0 : ℝ)),
    b • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubeCoord τ) (θ, 0, 0)
        ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      c • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubeCoord τ) (θ, 0, 0)
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)), G⟩

/-- The framed points of the core over a set of angles. -/
def coreArc (τ : Circle × ℂ → V.toOther.carrier) (G : C) (I : Set ℝ) :
    Set (Σ x : V.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  {z | ∃ θ ∈ I, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = corePoint τ G θ a b c}

variable {τ : Circle × ℂ → V.toOther.carrier}
  (hτ : Canon.IsOrientedTube V.toOther.orientation (Canon.coreCircle τ) τ) {r : ℝ}
include hτ

omit [Category.{v} C] in
/-- A point of the tube after a chart of it, with two tangent vectors, read on the core. -/
theorem mk_eq_corePoint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ × ℝ × ℝ} {g' : E →L[ℝ] ℝ × ℝ × ℝ} {y : E} (hg : HasFDerivAt g g' y) (G : C)
    {θ a b c : ℝ} (hgy : g y = (θ, 0, 0)) {v w : E} (hv : g' v = (a, 0, 0))
    (hw : g' w = (c, b, 0)) :
    (⟨(tubeCoord τ ∘ g) y, mfderiv 𝓘(ℝ, E) (𝓡∂ (2 + 1)) (tubeCoord τ ∘ g) y v,
      mfderiv 𝓘(ℝ, E) (𝓡∂ (2 + 1)) (tubeCoord τ ∘ g) y w, G⟩ :
        Σ x : V.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
      corePoint τ G θ a b c := by
  have hd := (contMDiff_tubeCoord hτ).mdifferentiableAt (by simp) (x := (θ, (0 : ℝ), (0 : ℝ)))
  let D : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubeCoord τ) (θ, 0, 0)
  refine Sigma.ext (congrArg (tubeCoord τ) hgy) (heq_of_eq (Prod.ext ?_ (Prod.ext ?_ rfl)))
  · refine (mfderiv_comp_fderiv hg hgy hd v).trans ?_
    show D (g' v) = a • D ((1 : ℝ), (0 : ℝ), (0 : ℝ))
    rw [hv, ← map_smul]
    simp
  · refine (mfderiv_comp_fderiv hg hgy hd w).trans ?_
    show D (g' w) = b • D ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + c • D ((1 : ℝ), (0 : ℝ), (0 : ℝ))
    rw [hw, ← map_smul, ← map_smul, ← map_add]
    simp

omit [Category.{v} C] in
/-- The framed points do not see full turns. -/
theorem corePoint_turn (G : C) (θ : ℝ) (m : ℤ) (a b c : ℝ) :
    corePoint τ G (θ + 2 * π * m) a b c = corePoint τ G θ a b c := by
  let g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => p + (2 * π * (m : ℝ), 0, 0)
  have hg : tubeCoord τ ∘ g = tubeCoord τ := funext fun p => (tubeCoord_eq_iff hτ).2
    ⟨Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨m, by simp [g]⟩, by simp [g]⟩
  have h := mk_eq_corePoint hτ (g := g) (y := (θ, 0, 0))
    ((hasFDerivAt_id _).add_const _) G (θ := θ + 2 * π * m) (v := (a, 0, 0)) (w := (c, b, 0))
    (by simp [g]) rfl rfl
  have h' := mk_eq_corePoint hτ (g := id) (y := (θ, 0, 0)) (hasFDerivAt_id _) G (θ := θ)
    (v := (a, 0, 0)) (w := (c, b, 0)) rfl rfl rfl
  rw [hg] at h
  exact h.symm.trans h'

omit hτ in
/-- The column about the core in coordinates of the tube. -/
theorem coreColumn_eq : coreColumn τ r = tubeCoord τ ∘ fun p : ℝ × ℝ × ℝ =>
    (-1 / 32 + (p.2.2 - 1 / 2) / 96, r * (p.1 - 1 / 2) / 3, r * (p.2.1 - 1 / 2) / 6) :=
  funext fun p => by
    simp only [coreColumn, Function.comp_apply, leftHalf_apply, tradeColumn, loopMap, tradeHeight]
    exact congrArg (tubeCoord τ) (Prod.ext (by ring) (Prod.ext rfl (by ring)))

/-- A point of the core is on the column when its angle is one of the column's. -/
theorem tubeCoord_mem_coreColumn_iff (θ : ℝ) :
    tubeCoord τ (θ, 0, 0) ∈ coreColumn τ r '' columnSlab ↔
      ∃ t ∈ Ioo (-1 : ℝ) 2, ∃ m : ℤ, θ = coreAngle t + 2 * π * m := by
  rw [coreColumn_eq]
  constructor
  · rintro ⟨p, hp, e⟩
    obtain ⟨⟨m, hm⟩, -⟩ :
        (∃ m : ℤ, -1 / 32 + (p.2.2 - 1 / 2) / 96 - θ = 2 * π * m) ∧ _ :=
      ((tubeCoord_eq_iff hτ).1 e).imp_left Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    exact ⟨p.2.2, hp.2, -m, by push_cast [coreAngle]; linarith⟩
  · rintro ⟨t, ht, m, rfl⟩
    refine ⟨(1 / 2, 1 / 2, t), ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, ht⟩,
      (tubeCoord_eq_iff hτ).2 ⟨Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨-m, ?_⟩, ?_⟩⟩
    · simp [coreAngle]
    · simp

variable [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The core is the framed points of all angles. -/
theorem coreFigure_eq_coreArc (G : C) :
    (DGGPR.Spanning.coreFigure (fun q => V.toOtherPoint.symm (τ q)) G).1 = coreArc τ G univ := by
  let g : ℝ × ℂ → ℝ × ℝ × ℝ := fun q => (2 * π * q.1, Complex.reCLM q.2, Complex.imCLM q.2)
  let g' : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℝ := ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))
  have hg : ∀ q, HasFDerivAt g g' q := fun q => g'.hasFDerivAt
  have hF : (fun q => V.toOtherPoint.symm (τ q)) ∘ Canon.Link.tubeCover = tubeCoord τ ∘ g :=
    funext fun q => cover_eq (τ := τ) q
  let D : ℝ → ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) := fun s =>
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (tubeCoord τ ∘ g) (s, 0)
  have key : ∀ s a b c : ℝ,
      (⟨(tubeCoord τ ∘ g) (s, 0), a • D s ((1 : ℝ), (0 : ℂ)),
        b • D s ((0 : ℝ), (1 : ℂ)) + c • D s ((1 : ℝ), (0 : ℂ)), G⟩ :
          Σ x : V.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
        corePoint τ G (2 * π * s) (2 * π * a) b (2 * π * c) := fun s a b c => by
    refine Eq.trans ?_ (mk_eq_corePoint hτ (hg (s, 0)) G (θ := 2 * π * s) (a := 2 * π * a)
      (b := b) (c := 2 * π * c) (v := a • ((1 : ℝ), (0 : ℂ)))
      (w := b • ((0 : ℝ), (1 : ℂ)) + c • ((1 : ℝ), (0 : ℂ))) (by simp [g]) ?_ ?_)
    · exact congrArg (Sigma.mk _) (Prod.ext (map_smul (D s) _ _).symm (Prod.ext
        ((map_add (D s) _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))).symm rfl))
    · simp [g', mul_comm]
    · simp [g', mul_comm]
  unfold DGGPR.Spanning.coreFigure
  rw [hF]
  ext z
  constructor
  · rintro ⟨s, a, ha, b, hb, c, rfl⟩
    exact ⟨2 * π * s, mem_univ _, 2 * π * a, by positivity, b, hb, 2 * π * c, key s a b c⟩
  · rintro ⟨θ, -, a, ha, b, hb, c, rfl⟩
    refine ⟨θ / (2 * π), a / (2 * π), by positivity, b, hb, c / (2 * π), ?_⟩
    refine Eq.trans ?_ (key (θ / (2 * π)) (a / (2 * π)) b (c / (2 * π))).symm
    congr 1 <;> field_simp

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The axis of the column shows the framed points of its angles. -/
theorem image_axisPoints_eq_coreArc (hr : 0 < r) (G : C) (T : Set ℝ) :
    pushPoint (coreColumn τ r) '' axisPoints (G, true) T = coreArc τ G (coreAngle '' T) := by
  let g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    (-1 / 32 + (p.2.2 - 1 / 2) / 96, r * (p.1 - 1 / 2) / 3, r * (p.2.1 - 1 / 2) / 6)
  let X : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Y : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Z : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hg : ∀ p, HasFDerivAt g
      (((96 : ℝ)⁻¹ • Z).prod (((r / 3) • X).prod ((r / 6) • Y))) p := fun p => by
    have e : g = fun p : ℝ × ℝ × ℝ => (((96 : ℝ)⁻¹ • Z).prod (((r / 3) • X).prod ((r / 6) • Y))) p
        + (-1 / 32 - 1 / 192, -r / 6, -r / 12) := funext fun q => by
      simp [g, X, Y, Z]
      exact ⟨by ring, by ring, by ring⟩
    rw [e]
    exact (ContinuousLinearMap.hasFDerivAt _).add_const _
  have key : ∀ t x y w : ℝ, pushPoint (coreColumn τ r)
      (((1 / 2 : ℝ), (1 / 2 : ℝ), t), ((0 : ℝ), (0 : ℝ), x * outward true), (y, (0 : ℝ), w), G) =
        corePoint τ G (coreAngle t) (x / 96) (r * y / 3) (w / 96) := fun t x y w => by
    refine Eq.trans ?_ (mk_eq_corePoint hτ (hg ((1 / 2 : ℝ), (1 / 2 : ℝ), t)) G
      (θ := coreAngle t) (a := x / 96) (b := r * y / 3) (c := w / 96)
      (v := ((0 : ℝ), (0 : ℝ), x * outward true)) (w := (y, (0 : ℝ), w))
      (by simp [g, coreAngle]) ?_ ?_)
    · rw [coreColumn_eq]
      rfl
    · simp [X, Y, Z, outward]
      ring
    · simp [X, Y, Z]
      exact ⟨by ring, by ring⟩
  ext z
  constructor
  · rintro ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, x / 96, by positivity, r * y / 3, by positivity, w / 96,
      key t x y w⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, a, ha, b, hb, c, rfl⟩
    refine ⟨_, ⟨t, ht, 96 * a, by positivity, 3 * b / r, by positivity, 96 * c, rfl⟩, ?_⟩
    rw [key]
    congr 1 <;> field_simp

omit hτ in
/-- The ribbons of the column of a coupon on one strand. -/
theorem columnFigure_strandCoupon_fst {G : C} (g : G ⟶ G) :
    (columnFigure (RibbonDiagramB.coupon (FreeMonoidalCategory.of (G, true))
      (FreeMonoidalCategory.of (G, true)) g)).1 =
      axisPoints (G, true) (Ioc (-1) (1 / 3) ∪ Ico (2 / 3) 2) := by
  obtain ⟨F, hF⟩ := RibbonDiagramB.isDrawn
    (RibbonDiagramB.coupon (FreeMonoidalCategory.of (G, true))
      (FreeMonoidalCategory.of (G, true)) g)
  rw [DGGPR.Spanning.columnFigure_point _ F hF]
  show axisPoints (G, true) _ ∪ F.figure.1 = _
  rw [show F.figure.1 = (RibbonDiagramB.coupon (FreeMonoidalCategory.of (G, true))
    (FreeMonoidalCategory.of (G, true)) g).figure.1 from congrArg Prod.fst hF]
  have hleg : ∀ (top : Bool) z, z ∈ (RibbonDiagramB.legFigure top Block.one (G, true)).1 ↔
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
        z = (((1 / 2 : ℝ), (1 / 2 : ℝ), (if top then 2 / 3 else 0) + s / 3),
          ((0 : ℝ), (0 : ℝ), x * outward true), (y, (0 : ℝ), w), G) := fun top z => by
    have hl : RibbonDiagramB.leg top (Block.one.app ((1 / 2 : ℝ), (1 / 2 : ℝ))).2 =
        fun s => ((1 / 2 : ℝ), (1 / 2 : ℝ), (if top then (2 : ℝ) / 3 else 0) + s / 3) := by
      funext s
      norm_num [RibbonDiagramB.leg, Block.one, Block.app_rect, Block.app]
    have hder : ∀ s : ℝ, deriv
        (fun s : ℝ => ((1 / 2 : ℝ), (1 / 2 : ℝ), (if top then (2 : ℝ) / 3 else 0) + s / 3)) s =
          ((0 : ℝ), (0 : ℝ), (1 / 3 : ℝ)) := fun s =>
      ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk
        (((hasDerivAt_id s).div_const 3).const_add _))).deriv
    simp only [RibbonDiagramB.legFigure, hl, hder, mem_ofPred_eq]
    constructor
    · rintro ⟨s, hs, x, hx, b, hb, c, rfl⟩
      exact ⟨s, hs, x / 3, by positivity, b, hb, c / 3, by simp [outward]; ring_nf; trivial⟩
    · rintro ⟨s, hs, x, hx, y, hy, w, rfl⟩
      exact ⟨s, hs, 3 * x, by positivity, y, hy, 3 * w, by simp [outward]; ring_nf; trivial⟩
  ext z
  simp only [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends, List.zip_cons_cons,
    List.zip_nil_left, List.mem_singleton, iSup_iSup_eq_left]
  show z ∈ axisPoints (G, true) _ ∪ (_ ∪ _ ∪ ∅) ↔ _
  rw [union_empty, mem_union, mem_union, hleg, hleg]
  constructor
  · rintro (⟨t, ht, x, hx, y, hy, w, rfl⟩ | ⟨s, hs, x, hx, y, hy, w, rfl⟩ |
      ⟨s, hs, x, hx, y, hy, w, rfl⟩)
    · exact ⟨t, ht.imp (fun h => ⟨h.1, by linarith [h.2]⟩) (fun h => ⟨by linarith [h.1], h.2⟩),
        x, hx, y, hy, w, rfl⟩
    · exact ⟨_, Or.inl ⟨by simp; linarith [hs.1], by simp; linarith [hs.2]⟩, x, hx, y, hy, w, rfl⟩
    · exact ⟨_, Or.inr ⟨by simp; linarith [hs.1], by simp; linarith [hs.2]⟩, x, hx, y, hy, w, rfl⟩
  · rintro ⟨t, ⟨ht, ht'⟩ | ⟨ht, ht'⟩, x, hx, y, hy, w, rfl⟩
    · rcases le_or_gt t 0 with h0 | h0
      · exact Or.inl ⟨t, Or.inl ⟨ht, h0⟩, x, hx, y, hy, w, rfl⟩
      · exact Or.inr (Or.inl ⟨3 * t, ⟨by linarith, by linarith⟩, x, hx, y, hy, w, by simp⟩)
    · rcases le_or_gt 1 t with h1 | h1
      · exact Or.inl ⟨t, Or.inr ⟨h1, ht'⟩, x, hx, y, hy, w, rfl⟩
      · exact Or.inr (Or.inr ⟨3 * (t - 2 / 3), ⟨by linarith, by linarith⟩, x, hx, y, hy, w,
          by simp⟩)

/-- **The core with a coupon in angles**: the framed points of one turn without the coupon. -/
theorem coreCouponFigure_fst (hr : 0 < r) {G : C} (g : G ⟶ G) :
    (coreCouponFigure τ r g).1 =
      coreArc τ G (Icc (coreAngle (2 / 3)) (coreAngle (1 / 3) + 2 * π)) := by
  have hfig : (coreCouponFigure τ r g).1 =
      {z ∈ coreArc τ G univ | z.1 ∉ coreColumn τ r '' columnSlab} ∪
        coreArc τ G (coreAngle '' (Ioc (-1) (1 / 3) ∪ Ico (2 / 3) 2)) := by
    rw [← coreFigure_eq_coreArc hτ, ← image_axisPoints_eq_coreArc hτ hr,
      ← columnFigure_strandCoupon_fst g]
    rfl
  rw [hfig]
  have hπ := Real.pi_gt_three
  have hturn : ∀ {θ : ℝ} (m : ℤ), θ + 2 * π * m ∈ Icc (coreAngle (2 / 3))
      (coreAngle (1 / 3) + 2 * π) → ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ c,
        corePoint τ G θ a b c ∈
          coreArc τ G (Icc (coreAngle (2 / 3)) (coreAngle (1 / 3) + 2 * π)) :=
    fun m hm a b ha hb c => ⟨_, hm, a, ha, b, hb, c, (corePoint_turn hτ G _ m a b c).symm⟩
  ext z
  constructor
  · rintro (⟨⟨θ, -, a, ha, b, hb, c, rfl⟩, hz⟩ | ⟨_, ⟨t, ht, rfl⟩, a, ha, b, hb, c, rfl⟩)
    · obtain ⟨hl, hu⟩ := toIcoMod_mem_Ico (Real.two_pi_pos) (coreAngle (1 / 3)) θ
      have hm : θ + 2 * π * ((-toIcoDiv Real.two_pi_pos (coreAngle (1 / 3)) θ : ℤ) : ℝ) =
          toIcoMod Real.two_pi_pos (coreAngle (1 / 3)) θ := by
        rw [toIcoMod, zsmul_eq_mul]
        push_cast
        ring
      set v := toIcoMod Real.two_pi_pos (coreAngle (1 / 3)) θ with hv
      refine hturn (-toIcoDiv Real.two_pi_pos (coreAngle (1 / 3)) θ) ?_ ha hb c
      rw [hm]
      refine ⟨le_of_not_gt fun h => hz ((tubeCoord_mem_coreColumn_iff hτ θ).2
        ⟨96 * (v + 1 / 32) + 1 / 2, ⟨?_, ?_⟩,
          toIcoDiv Real.two_pi_pos (coreAngle (1 / 3)) θ, ?_⟩), hu.le⟩
      · simp only [coreAngle] at hl
        linarith
      · simp only [coreAngle] at h
        linarith
      · rw [← hm]
        push_cast [coreAngle]
        ring
    · rcases ht with ht | ht
      · exact hturn 1 ⟨by simp only [coreAngle]; push_cast; linarith [ht.1],
          by simp only [coreAngle]; push_cast; linarith [ht.2]⟩ ha hb c
      · exact hturn 0 ⟨by simp only [coreAngle]; push_cast; linarith [ht.1],
          by simp only [coreAngle]; push_cast; linarith [ht.2]⟩ ha hb c
  · rintro ⟨θ, hθ, a, ha, b, hb, c, rfl⟩
    by_cases hz : tubeCoord τ (θ, 0, 0) ∈ coreColumn τ r '' columnSlab
    · obtain ⟨t, ht, m, rfl⟩ := (tubeCoord_mem_coreColumn_iff hτ θ).1 hz
      refine Or.inr ⟨coreAngle t, ⟨t, ?_, rfl⟩, a, ha, b, hb, c, corePoint_turn hτ G _ m a b c⟩
      by_contra hn
      simp only [mem_union, mem_Ioc, mem_Ico, not_or, not_and_or, not_le, not_lt] at hn
      have h1 : 1 / 3 < t := hn.1.resolve_left (not_le.2 ht.1)
      have h2 : t < 2 / 3 := hn.2.resolve_right (not_le.2 ht.2)
      obtain ⟨hθ₁, hθ₂⟩ := hθ
      simp only [coreAngle] at hθ₁ hθ₂
      rcases le_or_gt m 0 with hm | hm
      · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
        nlinarith
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith
    · exact Or.inl ⟨⟨θ, mem_univ _, a, ha, b, hb, c, rfl⟩, hz⟩

omit hτ in
/-- The one coupon of the figure. -/
theorem mem_coreCouponFigure_snd {G : C} (g : G ⟶ G)
    (w : (unitSquare → V.carrier) × Arrow C) :
    w ∈ (coreCouponFigure τ r g).2 ↔ w.2 = Arrow.mk g ∧
      IsSameCoupon (coreColumn τ r ∘ unitSquare.domRestrict RibbonDiagramB.square) w.1 := by
  have hE : (RibbonDiagramB.coupon (FreeMonoidalCategory.of (G, true))
      (FreeMonoidalCategory.of (G, true)) g).figure.2 =
      {(unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk g)} := by
    simp [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends,
      RibbonDiagramB.legFigure, RibbonDiagramB.rowIso]
    exact congrArg Arrow.mk ((Category.id_comp _).trans (Category.comp_id g))
  constructor
  · rintro (h | ⟨w₀, hw₀, h, hs⟩)
    · exact absurd h (notMem_empty w)
    · obtain rfl : w₀ = _ := (hE.subset hw₀ :)
      exact ⟨h, hs⟩
  · exact fun ⟨h, hs⟩ => Or.inr ⟨_, hE.symm.subset rfl, h, hs⟩

end Arc

section Graph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M N : BordismB.ClosedOrientedManifold 2} [IsEmpty M.carrier] {V : BordismB M N}
  {B : Set N.carrier}
  {hB : ∀ m : N.carrier, ∃! p, p ∈ B ∧ p ∈ connectedComponent m}
  {τ : Circle × ℂ → V.toOther.carrier}
  (hτ : Canon.IsOrientedTube V.toOther.orientation (Canon.coreCircle τ) τ) {r : ℝ}
include hτ

/-- A chart of the tube with positive determinant, injective on an open set around the box, is a
box embedding. -/
theorem isBoxEmbedding_tubeCoord {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hbox : box ⊆ U) (hg : ContDiff ℝ ∞ g) (hi : InjOn (tubeCoord τ ∘ g) U)
    (hd : ∀ p, 0 < det3 (fderiv ℝ g p (1, 0, 0)) (fderiv ℝ g p (0, 1, 0))
      (fderiv ℝ g p (0, 0, 1))) :
    IsBoxEmbedding (bareOfBordism V B hB).toCobordism (tubeCoord τ ∘ g) := by
  have hp : ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      V.orientation (tubeCoord τ ∘ g) p := fun p =>
    (preservesAt_tubeCoord hτ _).comp (preservesAt_space_of_det3_pos (hd p))
      ((contMDiff_tubeCoord hτ).mdifferentiableAt (by simp))
      (hg.differentiable (by simp) p).mdifferentiableAt
  have hsm := (contMDiff_tubeCoord hτ).comp hg.contMDiff
  refine ⟨U, hU, hbox, hsm.contMDiffOn, hi, fun p _ => ?_, fun p _ => ?_⟩
  · obtain ⟨L, hL, -⟩ := hp p
    refine MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv
      (hsm.mdifferentiableAt (by simp)) (fun w => ?_) BoundarylessManifold.isInteriorPoint
    obtain ⟨v, rfl⟩ := L.surjective w
    exact ⟨v, (hL v).symm⟩
  · show (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (SphereCobordism.ofOrientation V.orientation).toOrientation _ p
    rw [SphereCobordism.toOrientation_ofOrientation]
    exact hp p

/-- The chart of the coupon. -/
private def couponChart (r : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (coreAngle (1 / 3) + p.2.1 * (1 / 288), p.2.2 * (r / 6), (p.1 - 1 / 2) * (r / 12))

/-- The chart of the arc. -/
private def arcChart (r : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (arcAngle p.2.1, p.2.2 * (r / 6), (p.1 - 1 / 2) * (r / 36))

/-- **The core boxes.**  The core with a coupon is the figure of thickened pieces inside the box
of the tube. -/
theorem exists_coreBoxes (hr : 0 < r) {G : C} (g : G ⟶ G) :
    ∃ (Γ : RibbonGraph (bareOfBordism V B hB).toCobordism) (γ : GraphColours Γ C),
      γ.figure = coreCouponFigure τ r g ∧ boxSet Γ ⊆ tubeBox τ r := by
  have hπ := Real.pi_gt_three
  have hc : ContDiff ℝ ∞ (couponChart r) := by unfold couponChart; fun_prop
  have ha : ContDiff ℝ ∞ (arcChart r) := by
    have := contDiff_arcAngle
    unfold arcChart
    fun_prop
  let X : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Y : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Z : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hda : ∀ p, HasFDerivAt (arcChart r) ((deriv arcAngle p.2.1 • Y).prod
      (((r / 6) • Z).prod ((r / 36) • X))) p := fun p => by
    have h : HasFDerivAt (arcChart r) _ p :=
      (((contDiff_arcAngle.differentiable (by simp) p.2.1).hasDerivAt).comp_hasFDerivAt p
        (Y.hasFDerivAt (x := p))).prodMk (((Z.hasFDerivAt (x := p)).mul_const (r / 6)).prodMk
          (((X.hasFDerivAt (x := p)).sub_const (1 / 2)).mul_const (r / 36)))
    exact h
  have hdc : ∀ p, 0 < det3 (fderiv ℝ (couponChart r) p (1, 0, 0))
      (fderiv ℝ (couponChart r) p (0, 1, 0)) (fderiv ℝ (couponChart r) p (0, 0, 1)) := fun p => by
    have h : HasFDerivAt (couponChart r) _ p :=
      (((Y.hasFDerivAt (x := p)).mul_const (1 / 288 : ℝ)).const_add (coreAngle (1 / 3))).prodMk
        (((Z.hasFDerivAt (x := p)).mul_const (r / 6)).prodMk
          (((X.hasFDerivAt (x := p)).sub_const (1 / 2)).mul_const (r / 12)))
    rw [h.fderiv]
    simp [det3, X, Y, Z]
    positivity
  have hia : InjOn (tubeCoord τ ∘ arcChart r)
      (univ ×ˢ Ioo (-1 / 12) (13 / 12) ×ˢ univ) := by
    rintro ⟨s, t, z⟩ ⟨-, ht, -⟩ ⟨s', t', z'⟩ ⟨-, ht', -⟩ e
    obtain ⟨hθ, hyz⟩ := (tubeCoord_eq_iff hτ).1 e
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hθ
    simp only [arcChart] at hm hyz
    have hlo : arcAngle (-1 / 12) = coreAngle (2 / 3 + -1 / 12) := arcAngle_of_le (by norm_num)
    have hhi : arcAngle (13 / 12) = coreAngle (1 / 3 + 1 / 12) + 2 * π := by
      rw [← arcAngle_one_add (t := 1 / 12) (by norm_num)]
      norm_num
    simp only [coreAngle] at hlo hhi
    have h1 := strictMono_arcAngle ht.1
    have h2 := strictMono_arcAngle ht.2
    have h3 := strictMono_arcAngle ht'.1
    have h4 := strictMono_arcAngle ht'.2
    have hm0 : m = 0 := by
      rcases lt_trichotomy m 0 with hm' | hm' | hm'
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        nlinarith
      · exact hm'
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm'
        nlinarith
    subst hm0
    simp only [Int.cast_zero, mul_zero, sub_eq_zero] at hm
    simp only [Prod.mk.injEq] at hyz
    obtain rfl := strictMono_arcAngle.injective hm
    have hz := mul_right_cancel₀ (by positivity : r / 6 ≠ 0) hyz.1
    have hs := mul_right_cancel₀ (by positivity : r / 36 ≠ 0) hyz.2
    exact Prod.ext (by linarith) (Prod.ext rfl hz)
  have hic : InjOn (tubeCoord τ ∘ couponChart r) (univ ×ˢ Ioo (-1) 2 ×ˢ univ) := by
    rintro ⟨s, t, z⟩ ⟨-, ht, -⟩ ⟨s', t', z'⟩ ⟨-, ht', -⟩ e
    obtain ⟨hθ, hyz⟩ := (tubeCoord_eq_iff hτ).1 e
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hθ
    simp only [couponChart] at hm hyz
    have hm0 : m = 0 := by
      rcases lt_trichotomy m 0 with hm' | hm' | hm'
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        nlinarith [ht.1, ht.2, ht'.1, ht'.2]
      · exact hm'
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm'
        nlinarith [ht.1, ht.2, ht'.1, ht'.2]
    subst hm0
    simp only [Prod.mk.injEq] at hyz
    have hz := mul_right_cancel₀ (by positivity : r / 6 ≠ 0) hyz.1
    have hs := mul_right_cancel₀ (by positivity : r / 12 ≠ 0) hyz.2
    simp only [Int.cast_zero, mul_zero] at hm
    exact Prod.ext (by linarith) (Prod.ext (by linarith) hz)
  have hUc : box ⊆ univ ×ˢ Ioo (-1 : ℝ) 2 ×ˢ univ := fun p hp =>
    ⟨trivial, ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩, trivial⟩
  have hUa : box ⊆ univ ×ˢ Ioo (-1 / 12 : ℝ) (13 / 12) ×ˢ univ := fun p hp =>
    ⟨trivial, ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩, trivial⟩
  have hport : ∀ s : ℝ, portPlace 1 0 s = (1 + s) / 3 := fun s => by
    norm_num [portPlace]
  let Γ : RibbonGraph (bareOfBordism V B hB).toCobordism :=
    { coupons := 1
      size := fun _ => 1
      size_pos := fun _ => one_pos
      perm := 1
      coupon := fun _ => tubeCoord τ ∘ couponChart r
      arc := fun _ => tubeCoord τ ∘ arcChart r
      isBoxEmbedding_coupon := fun _ => isBoxEmbedding_tubeCoord hτ
        (isOpen_univ.prod (isOpen_Ioo.prod isOpen_univ)) hUc hc hic hdc
      isBoxEmbedding_arc := fun _ => isBoxEmbedding_tubeCoord hτ
        (isOpen_univ.prod (isOpen_Ioo.prod isOpen_univ)) hUa ha hia fun p => by
          rw [(hda p).fderiv]
          simp [det3, X, Y, Z]
          have := deriv_arcAngle_pos p.2.1
          positivity
      arc_start := by
        rintro ⟨c, i⟩
        obtain rfl : i = 0 := Subsingleton.elim _ _
        refine ⟨1 / 4, by norm_num, fun s _ z _ t ht => (tubeCoord_eq_iff hτ).2 ⟨?_, ?_⟩⟩
        · refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨1, ?_⟩
          simp only [arcChart, couponChart]
          rw [arcAngle_one_add (by linarith [(abs_lt.1 ht).1])]
          simp only [coreAngle]
          push_cast
          ring
        · simp only [arcChart, couponChart, Fin.val_zero, hport]
          exact Prod.ext rfl (by ring)
      arc_end := by
        rintro ⟨c, i⟩
        obtain rfl : i = 0 := Subsingleton.elim _ _
        refine ⟨1 / 4, by norm_num, fun s _ z _ t ht => (tubeCoord_eq_iff hτ).2 ⟨?_, ?_⟩⟩
        · refine congrArg _ ?_
          simp only [arcChart, couponChart]
          rw [arcAngle_of_le (by linarith [(abs_lt.1 ht).2])]
          simp only [coreAngle]
          ring
        · simp only [arcChart, couponChart, Equiv.Perm.coe_one, id_eq, Fin.val_zero, hport]
          exact Prod.ext rfl (by ring)
      coupon_disjoint := fun c c' h => absurd (Subsingleton.elim c c') h
      arc_disjoint := fun a a' h => absurd (by
        obtain ⟨c, i⟩ := a
        obtain ⟨c', i'⟩ := a'
        obtain rfl : c = c' := Subsingleton.elim _ _
        obtain rfl : i = i' := Subsingleton.elim _ _
        rfl) h
      arc_coupon := fun a c p hp q hq e => by
        obtain ⟨hθ, -⟩ := (tubeCoord_eq_iff hτ).1 e
        obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hθ
        simp only [arcChart, couponChart] at hm
        have h0 : arcAngle 0 = coreAngle (2 / 3) := by
          rw [arcAngle_of_le (by norm_num), add_zero]
        have h1 : arcAngle 1 = coreAngle (1 / 3) + 2 * π := by
          simpa using arcAngle_one_add (t := 0) (by norm_num)
        have hl := strictMono_arcAngle.monotone hp.2.1.1
        have hu := strictMono_arcAngle.monotone hp.2.1.2
        have hc' : c = a.1 := Subsingleton.elim _ _
        simp only [coreAngle] at h0 h1 hm
        rcases le_or_gt m 0 with hm' | hm'
        · refine Or.inr ⟨strictMono_arcAngle.injective (le_antisymm ?_ hl), Subsingleton.elim _ _⟩
          have : (m : ℝ) ≤ 0 := by exact_mod_cast hm'
          nlinarith [hq.2.1.2]
        · refine Or.inl ⟨strictMono_arcAngle.injective (le_antisymm hu ?_), hc'⟩
          have : (1 : ℝ) ≤ m := by exact_mod_cast hm'
          nlinarith [hq.2.1.1] }
  have hrow : ∀ n : ℕ, n = 1 → RibbonGraphB.tensorList (List.ofFn fun _ : Fin n => G) = G := by
    rintro n rfl
    simp [RibbonGraphB.tensorList]
  let γ : GraphColours Γ C :=
    { colour := fun _ => G
      hom := fun _ => eqToHom (hrow 1 rfl) ≫ g ≫ eqToHom (hrow 1 rfl).symm }
  refine ⟨Γ, γ, Prod.ext ?_ ?_, ?_⟩
  · rw [coreCouponFigure_fst hτ hr g]
    have key : ∀ a s α β ε,
        (⟨midline Γ a s,
          (α • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
            ((0 : ℝ), (1 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))),
          (β • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
              ((0 : ℝ), (0 : ℝ), (1 : ℝ)) +
            ε • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
              ((0 : ℝ), (1 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))), G⟩ :
          Σ p : V.carrier, TangentSpace (𝓡∂ (2 + 1)) p × TangentSpace (𝓡∂ (2 + 1)) p × C) =
        corePoint τ G (arcAngle s) (α * deriv arcAngle s) (β * (r / 6))
          (ε * deriv arcAngle s) := fun a s α β ε => by
      let D : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubeCoord τ ∘ arcChart r) (1 / 2, s, 0)
      refine Eq.trans ?_ (mk_eq_corePoint hτ (hda ((1 / 2 : ℝ), s, (0 : ℝ))) G
        (θ := arcAngle s) (a := α * deriv arcAngle s) (b := β * (r / 6))
        (c := ε * deriv arcAngle s) (v := α • ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
        (w := β • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) + ε • ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
        (by simp [arcChart]) (by simp [X, Y, Z, mul_comm]) (by simp [X, Y, Z, mul_comm]))
      exact congrArg (Sigma.mk _) (Prod.ext (map_smul D _ _).symm (Prod.ext
        ((map_add D _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))).symm rfl))
    have h0 : arcAngle 0 = coreAngle (2 / 3) := by rw [arcAngle_of_le (by norm_num), add_zero]
    have h1 : arcAngle 1 = coreAngle (1 / 3) + 2 * π := by
      simpa using arcAngle_one_add (t := 0) (by norm_num)
    ext z
    constructor
    · rintro ⟨a, s, hs, α, hα, β, hβ, ε, rfl⟩
      exact ⟨arcAngle s, ⟨h0 ▸ strictMono_arcAngle.monotone hs.1,
        h1 ▸ strictMono_arcAngle.monotone hs.2⟩, _, mul_pos hα (deriv_arcAngle_pos s), _,
          by positivity, _, key a s α β ε⟩
    · rintro ⟨θ, hθ, a, ha', b, hb, c, rfl⟩
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one
        contDiff_arcAngle.continuous.continuousOn (show θ ∈ Icc (arcAngle 0) (arcAngle 1) by
          rwa [h0, h1])
      have hd := deriv_arcAngle_pos s
      refine ⟨⟨0, 0⟩, s, hs, a / deriv arcAngle s, div_pos ha' hd, b / (r / 6), by positivity,
        c / deriv arcAngle s, ?_⟩
      refine Eq.trans ?_ (key ⟨0, 0⟩ s _ _ _).symm
      rw [div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ (by positivity)]
  · have hsq : ∀ c q, square Γ c q = coreColumn τ r (RibbonDiagramB.square q) := fun c q => by
      rw [coreColumn_eq]
      exact congrArg (tubeCoord τ)
        (Prod.ext (by simp [couponChart, RibbonDiagramB.square, coreAngle]; ring)
        (Prod.ext (by simp [couponChart, RibbonDiagramB.square])
          (by simp [couponChart, RibbonDiagramB.square]; ring)))
    ext w
    refine Iff.trans ?_ (mem_coreCouponFigure_snd g w).symm
    have hres : ∀ c, unitSquare.domRestrict (square Γ c) =
        coreColumn τ r ∘ unitSquare.domRestrict RibbonDiagramB.square := fun c =>
      funext fun q => hsq c q
    constructor
    · rintro ⟨c, hw, hs⟩
      exact ⟨hw.trans (arrow_mk_eqToHom_comp _ _ _), hres c ▸ hs⟩
    · rintro ⟨hw, hs⟩
      exact ⟨0, hw.trans (arrow_mk_eqToHom_comp _ _ _).symm, (hres 0).symm ▸ hs⟩
  · rintro _ (h | h) <;> simp only [mem_iUnion, mem_image] at h <;> obtain ⟨-, p, hp, rfl⟩ := h
    all_goals
      obtain ⟨⟨hs, hs'⟩, -, hz, hz'⟩ := hp
      refine tubeCoord_mem_tubeBox hτ (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩)
      all_goals (simp only [couponChart, arcChart]; nlinarith)

end Graph

end ShortProofs.SurgeryHQFT

end
