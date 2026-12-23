/-
Small motions of a compact surface in every direction, made of moves supported in charts.
-/
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.BoundaryChart
import Canon.Other.Proofs.Lemmas.Skein.StatedClosed.Columns
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.BoundaryChart
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.EndSlide
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Small motions of a surface in every direction

A motion of a surface with parameters in a normed space is a smooth family of diffeomorphisms,
the identity at the parameter zero.  On a compact surface there is a motion with finitely many
parameters whose velocities at zero span every tangent plane at the interior points and the
tangent line of the boundary at the boundary points.  It is composed of elementary moves, each
supported in a chart.

## Main definitions and results

* `Skein.MarkedBridge.IsMotion`: motions.
* `Skein.MarkedBridge.pushVec`: their velocities at the parameter zero.
* `Skein.MarkedBridge.exists_spanning_motion`: existence of a spanning motion.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

/-- For a compactly supported function `u` of the plane and small `a` the map
`v ↦ v + a u(v) e` is bijective, with bijective derivatives. -/
theorem exists_pos_forall_bijective_add_smul {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (e : EuclideanSpace ℝ (Fin 2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, |a| ≤ δ → Bijective (fun v => v + (a * u v) • e) ∧
      ∀ v, Bijective (fderiv ℝ (fun v => v + (a * u v) • e) v) := by
  obtain ⟨K, hK⟩ := hu.lipschitzWith_of_hasCompactSupport hc (by simp)
  refine ⟨1 / (2 * ((K : ℝ) + 1) * (‖e‖ + 1)), by positivity, fun a ha => ?_⟩
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hb : ∀ r s : ℝ, |r - s| ≤ K * 1 → ‖(a * r) • e - (a * s) • e‖ ≤ 1 / 2 := by
    intro r s h
    rw [← sub_smul, ← mul_sub, norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [le_div_iff₀ (by positivity)] at ha
    nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg a) (norm_nonneg e)),
      abs_nonneg a, norm_nonneg e, mul_nonneg (abs_nonneg a) (norm_nonneg e),
      mul_nonneg (mul_nonneg (abs_nonneg a) hK0) (norm_nonneg e)]
  have hlip : ∀ v w, ‖(a * u v) • e - (a * u w) • e‖ ≤ 1 / 2 * ‖v - w‖ := by
    intro v w
    have h := hK.dist_le_mul v w
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at h
    rcases eq_or_ne v w with rfl | hne
    · simp
    have hp : 0 < ‖v - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have := hb (u v / ‖v - w‖) (u w / ‖v - w‖) (by
      rw [← sub_div, abs_div, abs_of_pos hp, mul_one, div_le_iff₀ hp]
      exact h)
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_smul, ← sub_div, norm_smul, norm_div,
      Real.norm_of_nonneg hp.le, div_mul_eq_mul_div, div_le_iff₀ hp, ← norm_smul, sub_smul] at this
    exact this
  refine ⟨⟨fun v w h => ?_, fun w => ?_⟩, fun v => ?_⟩
  · have h' : v - w = -((a * u v) • e - (a * u w) • e) := by
      simp only at h
      rw [neg_sub, sub_eq_sub_iff_add_eq_add, h, add_comm]
    have := hlip v w
    rw [← norm_neg, ← h'] at this
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _)))
  · have hcw : ContractingWith (1 / 2 : NNReal) fun v => w - (a * u v) • e := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
      exact (hlip p q).trans_eq (by norm_num)
    refine ⟨hcw.fixedPoint, ?_⟩
    have := hcw.fixedPoint_isFixedPt
    rw [IsFixedPt] at this
    show hcw.fixedPoint + _ = w
    exact eq_sub_iff_add_eq.1 this.symm
  · have hd : HasFDerivAt (fun v => v + (a * u v) • e) (ContinuousLinearMap.id ℝ _ +
        (a • fderiv ℝ u v).smulRight e) v :=
      (hasFDerivAt_id v).add
        ((((hu.differentiable (by simp)) v).hasFDerivAt.const_mul a).smul_const e)
    have hinj : Injective (fderiv ℝ (fun v => v + (a * u v) • e) v) := by
      rw [hd.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      simp only [add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul] at hx
      rcases eq_or_ne x 0 with hx0 | hx0
      · exact hx0
      have hp : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hn : |fderiv ℝ u v x| ≤ K * ‖x‖ :=
        ((fderiv ℝ u v).le_opNorm x).trans (mul_le_mul_of_nonneg_right
          (norm_fderiv_le_of_lipschitz ℝ hK) (norm_nonneg x))
      have hb' := hb (fderiv ℝ u v x / ‖x‖) 0 (by
        rw [sub_zero, abs_div, abs_of_pos hp, mul_one, div_le_iff₀ hp]
        exact hn)
      rw [mul_zero, zero_smul, sub_zero, ← mul_div_assoc, norm_smul, norm_div,
        Real.norm_of_nonneg hp.le, div_mul_eq_mul_div, div_le_iff₀ hp, ← norm_smul,
        eq_neg_of_add_eq_zero_right hx, norm_neg] at hb'
      linarith
    exact ⟨hinj, LinearMap.surjective_of_injective
      (f := (fderiv ℝ (fun v => v + (a * u v) • e) v).toLinearMap) hinj⟩

/-- A bounded step with derivative one at zero. -/
def step (δ s : ℝ) : ℝ := δ * (s / (1 + s ^ 2))

theorem contDiff_step (δ : ℝ) : ContDiff ℝ ∞ (step δ) :=
  contDiff_const.mul (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2))
    fun s => ne_of_gt (by positivity))

@[simp] theorem step_zero (δ : ℝ) : step δ 0 = 0 := by simp [step]

theorem hasDerivAt_step_zero (δ : ℝ) : HasDerivAt (step δ) δ 0 := by
  have := ((hasDerivAt_id (0 : ℝ)).div (((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1)
    (by simp)).const_mul δ
  show HasDerivAt (fun s => δ * (s / (1 + s ^ 2))) δ 0
  simp at this
  exact this

theorem abs_step_le {δ : ℝ} (hδ : 0 ≤ δ) (s : ℝ) : |step δ s| ≤ δ := by
  rw [step, abs_mul, abs_of_nonneg hδ]
  refine mul_le_of_le_one_right hδ ?_
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + s ^ 2), div_le_one (by positivity)]
  nlinarith [sq_nonneg (|s| - 1), sq_abs s]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

section Motion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A motion of a surface: a smooth family of diffeomorphisms, the identity at parameter zero. -/
structure IsMotion (P : V × F → F) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, V).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ P
  zero : ∀ x, P (0, x) = x
  exists_diffeomorph : ∀ v, ∃ Φ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F, ∀ x, Φ x = P (v, x)

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- The velocity of a motion at a point, as a function of the direction of the parameter, in the
coordinates of the chart of the point. -/
def pushVec (P : V × F → F) (x : F) : V →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  differential 𝓘(ℝ, V) (𝓡∂ 2) (fun v => P (v, x)) 0

namespace IsMotion

variable {P : V × F → F}

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem contMDiff_orbit (hP : IsMotion P) (x : F) :
    ContMDiff 𝓘(ℝ, V) (𝓡∂ 2) ∞ fun v => P (v, x) :=
  hP.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem isBoundaryPoint_iff (hP : IsMotion P) (v : V) (x : F) :
    (𝓡∂ 2).IsBoundaryPoint (P (v, x)) ↔ (𝓡∂ 2).IsBoundaryPoint x := by
  obtain ⟨Φ, hΦ⟩ := hP.exists_diffeomorph v
  rw [← hΦ x]
  exact isBoundaryPoint_diffeomorph Φ x

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- At a boundary point the velocities are tangent to the boundary. -/
theorem pushVec_apply_zero (hP : IsMotion P) {x : F} (hx : (𝓡∂ 2).IsBoundaryPoint x) (u : V) :
    pushVec P x u 0 = 0 := by
  set f : V → ℝ := fun v => extChartAt (𝓡∂ 2) x (P (v, x)) 0 with hf
  have hd : MDifferentiableAt 𝓘(ℝ, V) (𝓡∂ 2) (fun v => P (v, x)) 0 :=
    (hP.contMDiff_orbit x).mdifferentiableAt (by simp)
  have hmin : IsLocalMin f 0 := by
    refine Eventually.of_forall fun v => ?_
    simp only [hf, hP.zero]
    rw [extChartAt_zero_of_isBoundaryPoint hx]
    exact (chartAt (EuclideanHalfSpace 2) x (P (v, x))).2
  have h1 : HasFDerivAt (fun v => extChartAt (𝓡∂ 2) x (P (v, x)))
      (pushVec P x : V →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
    have h2 := hd.hasMFDerivAt.2
    simp only [writtenInExtChartAt, hP.zero, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id,
      Function.comp_id, id_eq] at h2
    exact hasFDerivWithinAt_univ.1 h2
  have h3 := ((EuclideanSpace.proj (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp (0 : V) h1)
  exact DFunLike.congr_fun (hmin.hasFDerivAt_eq_zero h3) u

end IsMotion

/-- The velocities of a motion span the plane at an interior point and are not all zero at a
boundary point. -/
def IsSpanningAt (P : V × F → F) (x : F) : Prop :=
  ((𝓡∂ 2).IsInteriorPoint x → Surjective (pushVec P x)) ∧ ∃ v, pushVec P x v ≠ 0

end Motion

variable [T2Space F] [IsManifold (𝓡∂ 2) ∞ F]

/-- An elementary move: a family of maps of a chart domain, extended by the identity. -/
theorem exists_move {M H' E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [Nonempty M] {ψ : M → F}
    (hψo : Topology.IsOpenEmbedding ψ) (hψs : ContMDiff J (𝓡∂ 2) ∞ ψ)
    (hψd : ∀ p, Bijective (mfderiv J (𝓡∂ 2) ψ p)) {g : ℝ → M → M}
    (hg : ContMDiff (𝓘(ℝ).prod J) J ∞ fun p : ℝ × M => g p.1 p.2)
    (hbij : ∀ s, Bijective (g s)) (hd : ∀ s p, Bijective (mfderiv J J (g s) p)) {C : Set M}
    (hC : IsCompact C) (hgC : ∀ s p, p ∉ C → g s p = p) (h0 : g 0 = id) :
    ∃ P : ℝ × F → F, IsMotion P ∧ ∀ p, pushVec P (ψ p) 1 =
      differential J (𝓡∂ 2) ψ p (differential 𝓘(ℝ) J (fun s => g s p) 0 1) := by
  obtain ⟨Φ, hΦ, hΦψ, hΦid, -⟩ := exists_diffeomorph_extend hψo hψs hψd hg hbij hd hC hgC
  refine ⟨fun z => Φ z.1 z.2, ⟨hΦ, hΦid 0 h0, fun v => ⟨Φ v, fun _ => rfl⟩⟩, fun p => ?_⟩
  have hgd : ContMDiff 𝓘(ℝ) J ∞ fun s => g s p := hg.comp (contMDiff_id.prodMk contMDiff_const)
  have h := mfderiv_comp (0 : ℝ) (f := fun s => g s p)
    ((hψs _).mdifferentiableAt (by simp)) (hgd.mdifferentiableAt (by simp))
  have hp : g 0 p = p := congrFun h0 p
  show differential 𝓘(ℝ) (𝓡∂ 2) (fun s => Φ s (ψ p)) 0 1 = _
  rw [show (fun s => Φ s (ψ p)) = ψ ∘ fun s => g s p from funext fun s => hΦψ s p]
  show mfderiv 𝓘(ℝ) (𝓡∂ 2) (ψ ∘ fun s => g s p) 0 1 = _
  rw [h]
  show differential J (𝓡∂ 2) ψ (g 0 p) (differential 𝓘(ℝ) J (fun s => g s p) 0 1) = _
  rw [hp]

/-- A bump of the plane, one on a square. -/
def squareBump (v : EuclideanSpace ℝ (Fin 2)) : ℝ := slideBump (v 0) * slideBump (v 1)

theorem contDiff_squareBump : ContDiff ℝ ∞ squareBump :=
  (slideBump.contDiff.comp (contDiff_piLp_apply 2)).mul
    (slideBump.contDiff.comp (contDiff_piLp_apply 2))

theorem squareBump_eq_zero {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4) : squareBump v = 0 := by
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
  have hsq := EuclideanSpace.norm_sq_eq v
  rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs] at hsq
  have h : ∀ x : ℝ, 2 ≤ |x| → slideBump x = 0 := fun x hx =>
    slideBump.zero_of_le_dist (by simpa [slideBump, Real.dist_eq] using hx)
  rcases le_or_gt 2 |v 0| with h0 | h0
  · simp [squareBump, h _ h0]
  rcases le_or_gt 2 |v 1| with h1 | h1
  · simp [squareBump, h _ h1]
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]

theorem squareBump_eq_one {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : squareBump v = 1 := by
  have h : ∀ i, slideBump (v i) = 1 := fun i => slideBump.one_of_mem_closedBall <| by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (PiLp.norm_apply_le v i).trans (le_trans (by simpa using hv) (by simp [slideBump]))
  simp [squareBump, h]

/-- Moves in a plane chart in a given direction. -/
theorem exists_planeMove {ψ : EuclideanSpace ℝ (Fin 2) → F} (hψo : Topology.IsOpenEmbedding ψ)
    (hψs : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ) (hψd : ∀ p, Bijective (mfderiv (𝓡 2) (𝓡∂ 2) ψ p))
    (e : EuclideanSpace ℝ (Fin 2)) :
    ∃ (δ : ℝ) (P : ℝ × F → F), 0 < δ ∧ IsMotion P ∧
      ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        pushVec P (ψ p) 1 = differential (𝓡 2) (𝓡∂ 2) ψ p (δ • e) := by
  obtain ⟨δ, hδ, hb⟩ := exists_pos_forall_bijective_add_smul contDiff_squareBump
    (HasCompactSupport.intro (isCompact_closedBall 0 4) fun v hv => squareBump_eq_zero hv) e
  set g : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun s v => v + (step δ s * squareBump v) • e
  have hg : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => g p.1 p.2 :=
    contDiff_snd.add ((((contDiff_step δ).comp contDiff_fst).mul
      (contDiff_squareBump.comp contDiff_snd)).smul contDiff_const)
  obtain ⟨P, hP, hPv⟩ := exists_move (g := g) hψo hψs hψd
    (hg.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))
    (fun s => (hb _ (abs_step_le hδ.le s)).1)
    (fun s p => by rw [mfderiv_eq_fderiv]; exact (hb _ (abs_step_le hδ.le s)).2 p)
    (isCompact_closedBall 0 4) (fun s p hp => by simp [g, squareBump_eq_zero hp])
    (by funext v; simp [g])
  refine ⟨δ, P, hδ, hP, fun p hp => (hPv p).trans (congrArg _ ?_)⟩
  have hd : HasDerivAt (fun s => g s p) (δ • e) 0 := by
    have := (((hasDerivAt_step_zero δ).mul_const (squareBump p)).smul_const e).const_add p
    simpa [g, squareBump_eq_one hp] using this
  show differential 𝓘(ℝ) 𝓘(ℝ, _) (fun s => g s p) 0 1 = _
  rw [differential, mfderiv_eq_fderiv]
  exact hd.deriv ▸ (fderiv_apply_one_eq_deriv (f := fun s => g s p) (x := (0 : ℝ)))

/-- Moves in a half plane chart in a direction `e` by an amount whose component across the edge
vanishes on the edge. -/
theorem exists_halfPlaneMove {ψ : EuclideanHalfSpace 2 → F} (hψo : Topology.IsOpenEmbedding ψ)
    (hψs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ)
    (hψd : ∀ p, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ p)) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hu4 : ∀ v, v ∉ Metric.closedBall 0 4 → u v = 0)
    (e : EuclideanSpace ℝ (Fin 2)) {k : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ v, u v * e 0 = v 0 * k v) (hk1 : ∀ v, |k v| ≤ 1) :
    ∃ (δ : ℝ) (P : ℝ × F → F), 0 < δ ∧ IsMotion P ∧
      ∀ p, pushVec P (ψ p) 1 =
        differential (𝓡∂ 2) (𝓡∂ 2) ψ p ((δ * u ((𝓡∂ 2) p)) • e) := by
  obtain ⟨δ₀, hδ₀, hb⟩ := exists_pos_forall_bijective_add_smul hu
    (HasCompactSupport.intro (isCompact_closedBall 0 4) hu4) e
  set δ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hbs : ∀ s, |step δ s| ≤ δ₀ := fun s => (abs_step_le hδ.le s).trans (min_le_left _ _)
  set f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun s v => v + (step δ s * u v) • e
  have hf : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => f p.1 p.2 :=
    contDiff_snd.add ((((contDiff_step δ).comp contDiff_fst).mul
      (hu.comp contDiff_snd)).smul contDiff_const)
  have hsign : ∀ s v, (0 ≤ f s v 0 ↔ 0 ≤ v 0) := by
    intro s v
    have e0 : f s v 0 = v 0 * (1 + step δ s * k v) := by
      simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination step δ s * hk v
    have hpos : 0 < 1 + step δ s * k v := by
      have h1 : |step δ s * k v| ≤ 1 / 2 * 1 := by
        rw [abs_mul]
        exact mul_le_mul ((abs_step_le hδ.le s).trans (min_le_right _ _)) (hk1 v) (abs_nonneg _)
          (by norm_num)
      linarith [neg_abs_le (step δ s * k v)]
    rw [e0]
    exact mul_nonneg_iff_of_pos_right hpos
  have hm : ∀ s, MapsTo (f s) (range (𝓡∂ 2)) (range (𝓡∂ 2)) := fun s v hv => by
    rw [range_modelWithCornersEuclideanHalfSpace] at hv ⊢
    exact (hsign s v).2 hv
  set g : ℝ → EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun s => halfPlaneMap (f s)
  have hgv : ∀ s p, (𝓡∂ 2) (g s p) = f s ((𝓡∂ 2) p) := fun s p => coe_halfPlaneMap (hm s) p
  have hgbij : ∀ s, Bijective (g s) := fun s => by
    have hbs' := (hb _ (hbs s)).1
    refine ⟨fun x y h => (𝓡∂ 2).injective (hbs'.1 ?_), fun y => ?_⟩
    · show f s ((𝓡∂ 2) x) = f s ((𝓡∂ 2) y)
      rw [← hgv, h, hgv]
    · obtain ⟨v, hv⟩ := hbs'.2 ((𝓡∂ 2) y)
      have hv0 : 0 ≤ v 0 := (hsign s v).1 (by
        show 0 ≤ (v + (step δ s * u v) • e) 0
        rw [show v + (step δ s * u v) • e = (𝓡∂ 2) y from hv]
        exact y.2)
      exact ⟨⟨v, hv0⟩, (𝓡∂ 2).injective ((hgv s _).trans hv)⟩
  obtain ⟨P, hP, hPv⟩ := exists_move (g := g) hψo hψs hψd (contMDiff_halfPlaneMap hf hm) hgbij
    (fun s p => by
      rw [mfderiv_halfPlaneMap (g := f s) (show ContDiff ℝ ∞ (f s) from
        hf.comp (contDiff_const.prodMk contDiff_id)) (hm s)]
      exact (hb _ (hbs s)).2 _)
    ((𝓡∂ 2).isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 4))
    (fun s p hp => (𝓡∂ 2).injective ((hgv s p).trans (by
      show (𝓡∂ 2) p + (step δ s * u ((𝓡∂ 2) p)) • e = (𝓡∂ 2) p
      rw [hu4 ((𝓡∂ 2) p) hp]
      simp)))
    (funext fun p => (𝓡∂ 2).injective ((hgv 0 p).trans (by simp [f])))
  refine ⟨δ, P, hδ, hP, fun p => (hPv p).trans (congrArg _ ?_)⟩
  have hd : HasDerivAt (fun s => f s ((𝓡∂ 2) p)) ((δ * u ((𝓡∂ 2) p)) • e) 0 :=
    (((hasDerivAt_step_zero δ).mul_const _).smul_const e).const_add _
  have hgd : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun s => g s p) 0 :=
    ((contMDiff_halfPlaneMap hf hm).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have h0 : g 0 p = p := (𝓡∂ 2).injective ((hgv 0 p).trans (by simp [f]))
  have h1 : HasFDerivAt (fun s => f s ((𝓡∂ 2) p))
      (differential 𝓘(ℝ) (𝓡∂ 2) (fun s => g s p) 0) 0 := by
    have h2 := hgd.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id,
      Function.comp_id, id_eq, h0] at h2
    refine (hasFDerivWithinAt_univ.1 h2).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    show f s _ = (𝓡∂ 2) (g s p)
    exact (hgv s p).symm
  rw [h1.unique hd.hasFDerivAt]
  simp

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Finitely many motions compose to one which restricts to each of them. -/
theorem exists_motion_of_moves {N : ℕ} (l : Fin N → ℝ × F → F) (hl : ∀ k, IsMotion (l k)) :
    ∃ P : (Fin N → ℝ) × F → F, IsMotion P ∧ ∀ k x s, P (Pi.single k s, x) = l k (s, x) := by
  induction N with
  | zero =>
    exact ⟨fun z => z.2, ⟨contMDiff_snd, fun _ => rfl,
      fun _ => ⟨Diffeomorph.refl _ _ _, fun _ => rfl⟩⟩, fun k => k.elim0⟩
  | succ N ih =>
    obtain ⟨P, hP, hPl⟩ := ih (fun k => l k.succ) fun k => hl k.succ
    refine ⟨fun z => l 0 (z.1 0, P (fun i => z.1 i.succ, z.2)), ⟨?_, fun x => ?_, fun v => ?_⟩,
      fun k x s => ?_⟩
    · have h0 : ContMDiff (𝓘(ℝ, Fin (N + 1) → ℝ).prod (𝓡∂ 2)) 𝓘(ℝ) ∞
          fun z : (Fin (N + 1) → ℝ) × F => z.1 0 :=
        (contDiff_apply ℝ ℝ (0 : Fin (N + 1))).contMDiff.comp contMDiff_fst
      have h1 : ContMDiff (𝓘(ℝ, Fin (N + 1) → ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, Fin N → ℝ) ∞
          fun z : (Fin (N + 1) → ℝ) × F => fun i : Fin N => z.1 i.succ :=
        (contDiff_pi.2 fun i : Fin N =>
          contDiff_apply ℝ ℝ (Fin.succ i)).contMDiff.comp contMDiff_fst
      exact (hl 0).contMDiff.comp (h0.prodMk (hP.contMDiff.comp (h1.prodMk contMDiff_snd)))
    · show l 0 ((0 : ℝ), P (0, x)) = x
      rw [hP.zero, (hl 0).zero]
    · obtain ⟨Φ, hΦ⟩ := hP.exists_diffeomorph fun i => v i.succ
      obtain ⟨Ψ, hΨ⟩ := (hl 0).exists_diffeomorph (v 0)
      exact ⟨Φ.trans Ψ, fun x => by simp [hΦ, hΨ]⟩
    · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
      · have e : (fun i : Fin N => (Pi.single (0 : Fin (N + 1)) s : _ → ℝ) i.succ) = 0 :=
          funext fun i => by simp [Fin.succ_ne_zero]
        show l 0 ((Pi.single (0 : Fin (N + 1)) s : _ → ℝ) 0,
          P (fun i => (Pi.single (0 : Fin (N + 1)) s : _ → ℝ) i.succ, x)) = _
        rw [e, hP.zero, Pi.single_eq_same]
      · have e : (fun i : Fin N => (Pi.single k.succ s : _ → ℝ) i.succ) = Pi.single k s :=
          funext fun i => by
            rcases eq_or_ne i k with rfl | h
            · simp
            · simp [h]
        simp [e, hPl, (Fin.succ_ne_zero k).symm, (hl 0).zero]

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity in the direction of one of the composed moves is that of the move. -/
theorem pushVec_single {N : ℕ} {l : Fin N → ℝ × F → F} {P : (Fin N → ℝ) × F → F}
    (hP : IsMotion P) (h : ∀ k x s, P (Pi.single k s, x) = l k (s, x)) (k : Fin N) (x : F) :
    pushVec P x (Pi.single k 1) = pushVec (l k) x 1 := by
  let L : ℝ →L[ℝ] (Fin N → ℝ) :=
    ContinuousLinearMap.toSpanSingleton ℝ (Pi.single k 1)
  have hL : ∀ s, L s = Pi.single k s := fun s => by
    ext i
    rcases eq_or_ne i k with rfl | hi
    · simp [L]
    · simp [L, hi]
  have hc := mfderiv_comp (0 : ℝ) (g := fun v => P (v, x)) (f := L)
    (((hP.contMDiff_orbit x) _).mdifferentiableAt (by simp))
    (L.differentiableAt.mdifferentiableAt)
  rw [show (fun v => P (v, x)) ∘ L = fun s => l k (s, x) from funext fun s => by
      simp [Function.comp_apply, hL, h], map_zero, mfderiv_eq_fderiv, L.fderiv] at hc
  show differential _ _ (fun v => P (v, x)) 0 (Pi.single k 1) =
    differential _ _ (fun s => l k (s, x)) 0 1
  rw [show (Pi.single k 1 : Fin N → ℝ) = L 1 from (hL 1).symm]
  exact (DFunLike.congr_fun hc (1 : ℝ)).symm

/-- **A compact surface has a motion with finitely many parameters spanning at every point.** -/
theorem exists_spanning_motion [CompactSpace F] (o : ManifoldOrientation (𝓡∂ 2) F) :
    ∃ (N : ℕ) (P : (Fin N → ℝ) × F → F), IsMotion P ∧ ∀ x, IsSpanningAt P x := by
  have key : ∀ x : F, ∃ (O : Set F) (l : Fin 2 → ℝ × F → F), O ∈ 𝓝 x ∧ (∀ k, IsMotion (l k)) ∧
      ∀ y ∈ O, ((𝓡∂ 2).IsInteriorPoint y →
        ∀ w, ∃ r : Fin 2 → ℝ, r 0 • pushVec (l 0) y 1 + r 1 • pushVec (l 1) y 1 = w) ∧
        pushVec (l 1) y 1 ≠ 0 := by
    intro x
    rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x with hx | hx
    · obtain ⟨ψ, hψ, hψ0⟩ := StatedClosed.exists_isPositivePlaneChart (o := o) hx
      have hd : ∀ p, Bijective (mfderiv (𝓡 2) (𝓡∂ 2) ψ p) := fun p =>
        StatedClosed.IsPositivePlaneChart.bijective_differential hψ p
      obtain ⟨δ₀, P₀, hδ₀, hP₀, hv₀⟩ :=
        exists_planeMove hψ.1 hψ.2.1 hd (EuclideanSpace.single 0 1)
      obtain ⟨δ₁, P₁, hδ₁, hP₁, hv₁⟩ :=
        exists_planeMove hψ.1 hψ.2.1 hd (EuclideanSpace.single 1 1)
      refine ⟨ψ '' Metric.ball 0 1, ![P₀, P₁], ?_, by
        intro k; fin_cases k <;> assumption, ?_⟩
      · exact (hψ.1.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨0, by simp, hψ0⟩
      rintro _ ⟨p, hp, rfl⟩
      have hp' := Metric.ball_subset_closedBall hp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hv₀ p hp', hv₁ p hp']
      refine ⟨fun _ w => ?_, fun h => ?_⟩
      · obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 2), mfderiv (𝓡 2) (𝓡∂ 2) ψ p v = w :=
          (hd p).2 w
        refine ⟨![v 0 / δ₀, v 1 / δ₁], ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← map_smul, ← map_add, smul_smul,
          div_mul_cancel₀ _ hδ₀.ne', div_mul_cancel₀ _ hδ₁.ne']
        refine Eq.trans (congrArg _ ?_) hv
        ext i
        fin_cases i <;> simp
      · have : δ₁ • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) = 0 :=
          (hd p).1 (h.trans (map_zero _).symm)
        exact hδ₁.ne' ((smul_eq_zero.1 this).resolve_right (by simp))
    · obtain ⟨ψ, hψ, hψ0, -⟩ := exists_isPositiveHalfPlaneChart (o := o) hx (W := univ) univ_mem
      have hd : ∀ p, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ p) :=
        hψ.bijective_differential
      obtain ⟨δ₁, P₁, hδ₁, hP₁, hv₁⟩ := exists_halfPlaneMove hψ.1 hψ.2.1 hd
        contDiff_squareBump (fun v hv => squareBump_eq_zero hv)
        (EuclideanSpace.single 1 1) (k := fun _ => 0) (fun v => by simp) (fun v => by simp)
      have hb1 : ∀ v, |squareBump v| ≤ 1 := fun v => by
        rw [squareBump, abs_mul, abs_of_nonneg slideBump.nonneg, abs_of_nonneg slideBump.nonneg]
        exact mul_le_one₀ slideBump.le_one slideBump.nonneg slideBump.le_one
      obtain ⟨δ₀, P₀, hδ₀, hP₀, hv₀⟩ := exists_halfPlaneMove hψ.1 hψ.2.1 hd
        (u := fun v => v 0 * squareBump v) ((contDiff_piLp_apply 2).mul contDiff_squareBump)
        (fun v hv => by simp [squareBump_eq_zero hv])
        (EuclideanSpace.single 0 1) (k := squareBump) (fun v => by simp) hb1
      refine ⟨ψ '' ((𝓡∂ 2) ⁻¹' Metric.ball 0 1), ![P₀, P₁], ?_, by
        intro k; fin_cases k <;> assumption, ?_⟩
      · refine (hψ.1.isOpenMap _ (Metric.isOpen_ball.preimage (𝓡∂ 2).continuous)).mem_nhds
          ⟨halfPlanePoint 0, ?_, hψ0⟩
        have h00 : (halfPlanePoint 0).1 = 0 := by
          rw [val_halfPlanePoint (by simp)]
          ext i
          fin_cases i <;> simp
        show (halfPlanePoint 0).1 ∈ Metric.ball _ _
        simp [h00]
      rintro _ ⟨p, hp, rfl⟩
      have hb : squareBump ((𝓡∂ 2) p) = 1 :=
        squareBump_eq_one (Metric.ball_subset_closedBall hp)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hv₀ p, hv₁ p, hb, mul_one]
      refine ⟨fun hint w => ?_, fun h => ?_⟩
      · have hp0 : ((𝓡∂ 2) p) 0 ≠ 0 := fun h0 =>
          ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 (hψ.isBoundaryPoint h0) hint
        obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 2), mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ p v = w :=
          (hd p).2 w
        refine ⟨![v 0 / (δ₀ * (𝓡∂ 2) p 0), v 1 / δ₁], ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← map_smul, ← map_add, smul_smul,
          div_mul_cancel₀ _ hδ₁.ne', div_mul_cancel₀ _ (mul_ne_zero hδ₀.ne' hp0)]
        refine Eq.trans (congrArg _ ?_) hv
        ext i
        fin_cases i <;> simp
      · have : δ₁ • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) = 0 :=
          (hd p).1 (h.trans (map_zero _).symm)
        exact hδ₁.ne' ((smul_eq_zero.1 this).resolve_right (by simp))
  choose O l hO hl hspan using key
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover O fun x _ => hO x
  let e := Fintype.equivFin (t × Fin 2)
  obtain ⟨P, hP, hPl⟩ :=
    exists_motion_of_moves (fun k => l (e.symm k).1 (e.symm k).2) fun k => hl _ _
  refine ⟨_, P, hP, fun y => ?_⟩
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  have hk : ∀ i, pushVec P y (Pi.single (e (⟨x, hx⟩, i)) 1) = pushVec (l x i) y 1 := fun i => by
    rw [pushVec_single hP hPl]
    simp
  obtain ⟨h1, h2⟩ := hspan x y hy
  refine ⟨fun hint w => ?_, ⟨Pi.single (e (⟨x, hx⟩, 1)) 1, by rwa [hk]⟩⟩
  obtain ⟨r, hr⟩ := h1 hint w
  exact ⟨r 0 • Pi.single (e (⟨x, hx⟩, 0)) 1 + r 1 • Pi.single (e (⟨x, hx⟩, 1)) 1, by
    rw [map_add, map_smul, map_smul, hk, hk, hr]⟩

end Skein.MarkedBridge
