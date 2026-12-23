/-
The points at which the orbits through the sides of a box cross a slice.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.FlowEnd
import Canon.Other.Proofs.Lemmas.Manifold.BorromeanTubes
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowBox
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceModel
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ExchangeCircles

/-!
# Feet of the sides of a box

The points `(u, w)` with `‖u‖ = 1`, `‖w‖ < 1` of a box are parametrised by the open solid torus,
its disc squeezed. When their orbits cross a slice whose orbit map is an injective local
diffeomorphism, the crossing points are a tube in the slice and the times are smooth.

## Main definitions and results

* `BordismPresentation.Signature.orbitPoint`, `sidePoint`, `sideCoord`.
* `BordismPresentation.Signature.isLocalDiffeomorph_sideCoord_snd`: the tube.
* `BordismPresentation.Signature.flow_sidePoint`: from a side to the other one.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module
open Canon
open Canon.FlowHandle (boxFlow boxDomain boxOrbits boxExtend IsFlowBox)
open Canon.RokhlinTrace (handleTube handleChart)
open Canon.BorromeanTubes (squeeze)

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace BordismPresentation.Signature

/-- The factor by which the squeeze into the unit disc multiplies a point of the given norm. -/
def squeezeScale (r : ℝ) : ℝ := (√(1 + r ^ 2))⁻¹

/-- The factor is positive. -/
theorem squeezeScale_pos (r : ℝ) : 0 < squeezeScale r := inv_pos.2 (Real.sqrt_pos.2 (by positivity))

/-- The squeeze into the unit disc is this multiplication. -/
theorem squeeze_one (w : ℂ) : squeeze 1 w = squeezeScale ‖w‖ • w := by
  simp [squeeze, OpenPartialHomeomorph.univUnitBall_apply, squeezeScale]

/-- The point of the side of a box at a point of the solid torus. -/
def sidePoint (q : Circle × ℂ) : ℂ × ℂ := ((q.1 : ℂ), squeeze 1 q.2)

/-- The side in its two norms. -/
theorem norm_sidePoint (q : Circle × ℂ) : ‖(sidePoint q).1‖ = 1 ∧ ‖(sidePoint q).2‖ < 1 :=
  ⟨Circle.norm_coe _, Canon.BorromeanTubes.norm_squeeze_lt one_pos _⟩

/-- The side lies in the box. -/
theorem sidePoint_mem (q : Circle × ℂ) : sidePoint q ∈ boxDomain :=
  ⟨(norm_sidePoint q).1.trans_lt one_lt_two, (norm_sidePoint q).2.trans one_lt_two⟩

/-- The side lies among the points brought into the box. -/
theorem sidePoint_mem_orbits (q : Circle × ℂ) : sidePoint q ∈ boxOrbits := by
  show ‖(sidePoint q).1‖ * ‖(sidePoint q).2‖ < 1
  rw [(norm_sidePoint q).1, one_mul]
  exact (norm_sidePoint q).2

/-- The side is parametrised injectively. -/
theorem injective_sidePoint : Injective sidePoint := fun q q' h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  exact Prod.ext (Circle.ext h₁) (Canon.BorromeanTubes.injective_squeeze one_ne_zero h₂)

/-- The parametrisation is smooth. -/
theorem contMDiff_sidePoint :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ sidePoint := by
  have hz : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ) :=
    contMDiff_coe_sphere (n := 1)
  exact (hz.comp contMDiff_fst).prodMk_space
    ((Canon.BorromeanTubes.isLocalDiffeomorph_squeeze one_ne_zero).contMDiff.comp contMDiff_snd)

/-- The tube coordinates of a point moved along the linear flow from the side. -/
theorem handleTube_boxFlow_sidePoint (s : ℝ) (q : Circle × ℂ) :
    (handleTube (boxFlow s (sidePoint q))).1 = (q.1, squeeze 1 q.2) := by
  simp only [Canon.FlowHandle.boxFlow_apply, sidePoint, handleTube, Complex.real_smul]
  refine Prod.ext (Canon.circleDir_mul (Real.exp_pos _) _) ?_
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- The time in which the orbit of a side point off the core reaches the other side. -/
def crossTime (q : Circle × ℂ) : ℝ := -Real.log ‖squeeze 1 q.2‖

/-- Off the core the flow carries a side point to the exchanged point of the other side. -/
theorem boxFlow_sidePoint {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    boxFlow (crossTime q) (sidePoint q) = (sidePoint (exchangeCircles q)).swap := by
  have hm := squeezeScale_pos ‖q.2‖
  have hn : ‖squeeze 1 q.2‖ = squeezeScale ‖q.2‖ * ‖q.2‖ := by
    rw [squeeze_one, norm_smul, Real.norm_of_nonneg hm.le]
  have hpos : 0 < ‖squeeze 1 q.2‖ := hn ▸ mul_pos hm (norm_pos_iff.2 hq)
  simp only [Canon.FlowHandle.boxFlow_apply, crossTime, neg_neg, Real.exp_log hpos, Real.exp_neg,
    sidePoint, Prod.swap_prod_mk]
  refine Prod.ext ?_ ?_
  · rw [squeeze_one (exchangeCircles q).2, Canon.norm_exchangeCircles_snd, hn]
    simp only [exchangeCircles, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  · rw [hn, squeeze_one, smul_smul, mul_inv, mul_comm _ (squeezeScale _), ← mul_assoc,
      mul_inv_cancel₀ hm.ne', one_mul]
    show ‖q.2‖⁻¹ • q.2 = ((Circle.exp q.2.arg : Circle) : ℂ)
    rw [Complex.real_smul, Complex.ofReal_inv, Circle.coe_exp,
      inv_mul_eq_iff_eq_mul₀ (by simpa using hq)]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {V : X → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → X → X}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [Nonempty Y] {κ : Y → X} {c : ℂ × ℂ → X}

omit [IsManifold (𝓡 4) ∞ X] in
/-- Off the core the flow carries a side to the other one. -/
theorem flow_sidePoint (hc : IsFlowBox φ c) {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    φ (crossTime q) (c (sidePoint q)) = c (sidePoint (exchangeCircles q)).swap := by
  have hd : boxFlow (crossTime q) (sidePoint q) ∈ boxDomain := by
    rw [boxFlow_sidePoint hq]
    exact ⟨(sidePoint_mem _).2, (sidePoint_mem _).1⟩
  rw [hc.flow_eq _ (sidePoint_mem q) _ hd, boxFlow_sidePoint hq]

/-- The point of an orbit of a slice at a time. -/
def orbitPoint (φ : ℝ → X → X) (κ : Y → X) (p : ℝ × Y) : X := φ p.1 (κ p.2)

/-- The time and the point at which the slice is left for a side point. -/
def sideCoord (φ : ℝ → X → X) (κ : Y → X) (c : ℂ × ℂ → X) (q : Circle × ℂ) : ℝ × Y :=
  invFun (orbitPoint φ κ) (c (sidePoint q))

omit [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 3) ∞ Y] in
/-- The inverse of an injective orbit map is smooth on the orbits. -/
theorem contMDiffAt_invFun_orbitPoint
    (hE : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitPoint φ κ))
    (hi : Injective (orbitPoint φ κ)) {x : X} (hx : x ∈ range (orbitPoint φ κ)) :
    ContMDiffAt (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (invFun (orbitPoint φ κ)) x :=
  (hE.toPartialDiffeomorphOfInjective hi).symm.contMDiffOn_toFun.contMDiffAt
    (hE.isOpen_range.mem_nhds hx)

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The slice, moved for that time, is at the side point. -/
theorem orbitPoint_sideCoord {q : Circle × ℂ}
    (hm : c (sidePoint q) ∈ range (orbitPoint φ κ)) :
    φ (sideCoord φ κ c q).1 (κ (sideCoord φ κ c q).2) = c (sidePoint q) :=
  invFun_eq hm

variable (hφ : IsFlowOf φ V)
  (hE : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitPoint φ κ))
  (hi : Injective (orbitPoint φ κ)) (hc : IsFlowBox φ c)
  (hm : ∀ q, c (sidePoint q) ∈ range (orbitPoint φ κ))

omit [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 3) ∞ Y] in
include hE hi hc hm in
/-- The time and the foot are smooth. -/
theorem contMDiff_sideCoord :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (sideCoord φ κ c) := fun q =>
  (contMDiffAt_invFun_orbitPoint hE hi (hm q)).comp q
    ((hc.isLocalDiffeomorphAt _ (sidePoint_mem q)).contMDiffAt.comp q (contMDiff_sidePoint q))

include hφ hE hi hc hm in
/-- The feet are a local diffeomorphism of the solid torus. -/
theorem isLocalDiffeomorph_sideCoord_snd :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ fun q => (sideCoord φ κ c q).2 := by
  intro q₀
  have hsm : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ fun q => (sideCoord φ κ c q).2 :=
    contMDiff_snd.comp (contMDiff_sideCoord hE hi hc hm)
  refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
    BoundarylessManifold.isInteriorPoint univ_mem hsm.contMDiffOn ?_
  set t₀ := (sideCoord φ κ c q₀).1
  set y₀ := (sideCoord φ κ c q₀).2
  have hp := sidePoint_mem_orbits q₀
  have hb := hc.isLocalDiffeomorphAt_boxExtend hφ hp
  have hx : orbitPoint φ κ (t₀, y₀) = boxExtend φ c (sidePoint q₀) :=
    (orbitPoint_sideCoord (hm q₀)).trans (hc.boxExtend_of_mem hφ hp (sidePoint_mem q₀)).symm
  let F : Y → Circle × ℂ := fun y => (handleTube (hb.localInverse (orbitPoint φ κ (t₀, y)))).1
  have hF : ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ F y₀ := by
    have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞
        (fun y => hb.localInverse (orbitPoint φ κ (t₀, y))) y₀ := by
      refine ContMDiffAt.comp y₀ ?_
        ((hE (t₀, y₀)).contMDiffAt.comp y₀ (contMDiffAt_const.prodMk contMDiffAt_id))
      exact hx.symm ▸ hb.localInverse_contMDiffAt
    refine contMDiffAt_fst.comp y₀ (ContMDiffAt.comp y₀ (g := handleTube)
      (I'' := ((𝓡 1).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ?_ h1)
    rw [hx, hb.localInverse_left_inv hb.localInverse_mem_target]
    refine handleChart.contMDiffOn_toFun.contMDiffAt (handleChart.open_source.mem_nhds ?_)
    exact norm_ne_zero_iff.1 (by rw [(norm_sidePoint q₀).1]; exact one_ne_zero)
  have hev : F ∘ (fun q => (sideCoord φ κ c q).2) =ᶠ[𝓝 q₀]
      fun q => (q.1, squeeze 1 q.2) := by
    have hcont : ContinuousAt
        (fun q => boxFlow (t₀ - (sideCoord φ κ c q).1) (sidePoint q)) q₀ := by
      have h1 : ContinuousAt (fun q => t₀ - (sideCoord φ κ c q).1) q₀ :=
        continuousAt_const.sub
          (continuous_fst.comp (contMDiff_sideCoord hE hi hc hm).continuous).continuousAt
      simp only [Canon.FlowHandle.boxFlow_apply]
      exact (h1.neg.rexp.smul contMDiff_sidePoint.continuous.fst.continuousAt).prodMk
        (h1.rexp.smul contMDiff_sidePoint.continuous.snd.continuousAt)
    have hmem : hb.localInverse.target ∈
        𝓝 (boxFlow (t₀ - (sideCoord φ κ c q₀).1) (sidePoint q₀)) := by
      rw [sub_self, show boxFlow 0 (sidePoint q₀) = sidePoint q₀ by simp]
      exact hb.localInverse.open_target.mem_nhds hb.localInverse_mem_target
    filter_upwards [hcont.preimage_mem_nhds hmem] with q hq
    have he : orbitPoint φ κ (t₀, (sideCoord φ κ c q).2) =
        boxExtend φ c (boxFlow (t₀ - (sideCoord φ κ c q).1) (sidePoint q)) := by
      rw [← hc.flow_boxExtend hφ (sidePoint_mem_orbits q),
        hc.boxExtend_of_mem hφ (sidePoint_mem_orbits q) (sidePoint_mem q),
        ← orbitPoint_sideCoord (hm q), ← hφ.map_add, sub_add_cancel]
      rfl
    show (handleTube (hb.localInverse (orbitPoint φ κ (t₀, (sideCoord φ κ c q).2)))).1 = _
    rw [he, hb.localInverse_left_inv hq, handleTube_boxFlow_sidePoint]
  have hS : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (fun q : Circle × ℂ => (q.1, squeeze 1 q.2)) q₀ :=
    ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph q₀.1).prodMap
      (Canon.BorromeanTubes.isLocalDiffeomorph_squeeze one_ne_zero q₀.2)
  have hinj : Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3)
      (fun q => (sideCoord φ κ c q).2) q₀) := by
    refine Injective.of_comp (f := mfderiv (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) F y₀) ?_
    rw [← ContinuousLinearMap.coe_comp, ← mfderiv_comp q₀ (hF.mdifferentiableAt (by simp))
      ((hsm q₀).mdifferentiableAt (by simp)), hev.mfderiv_eq]
    exact (hS.mfderivToContinuousLinearEquiv (by simp)).injective
  let B : (EuclideanSpace ℝ (Fin 1) × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun q => (sideCoord φ κ c q).2) q₀
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B.toLinearMap)
    (by simp [Complex.finrank_real_complex])).1 hinj⟩

omit [IsManifold (𝓡 4) ∞ X] in
include hc in
/-- A box read in the reversed flow with its two planes exchanged. -/
theorem _root_.Canon.FlowHandle.IsFlowBox.swap : IsFlowBox (fun t => φ (-t)) (c ∘ Prod.swap) where
  isLocalDiffeomorphAt p hp :=
    ((ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toDiffeomorph.isLocalDiffeomorph p).comp (𝓡 4) X
      (hc.isLocalDiffeomorphAt _ ⟨hp.2, hp.1⟩)
  injOn p hp q hq h := Prod.swap_injective (hc.injOn ⟨hp.2, hp.1⟩ ⟨hq.2, hq.1⟩ h)
  flow_eq p hp t ht := by
    have e : boxFlow (-t) p.swap = (boxFlow t p).swap := by simp
    show φ (-t) (c p.swap) = c (boxFlow t p).swap
    rw [hc.flow_eq _ ⟨hp.2, hp.1⟩ (-t) (e ▸ ⟨ht.2, ht.1⟩), e]

end BordismPresentation.Signature

end
