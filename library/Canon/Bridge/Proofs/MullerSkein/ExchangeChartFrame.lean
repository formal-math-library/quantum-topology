import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.MullerSkein.ExchangeChartPlane
import Canon.Lemmas.Skein.Cut.Shrink
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Box
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PlaneWindow
import Canon.Skein.Stated

/-!
# A chart from a map of a small half-square into a boundary box

A map of a small half-square into the coordinates of a box at a boundary point, injective and
with positive determinant, becomes after shrinking the half-plane into the half-square a global
oriented chart of the marked surface.

## Main definitions and results

* `Canon.MarkedSurface.shrinkHalfPlane ε`: multiplication by `ε` on `|zᵢ| ≤ 9`, values below
  `12 ε`;
* `Canon.MarkedSurface.BoundaryBox.exists_chart`: the chart.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

/-- The plane shrunk into a square of half-side `12 ε`, by `ε` on the square of half-side `9`. -/
def shrinkHalfPlane (ε : ℝ) (z : (EuclideanSpace ℝ (Fin 2))) : (EuclideanSpace ℝ (Fin 2)) :=
  (3 * ε) • _root_.Skein.squareCompress 1 ((3 : ℝ)⁻¹ • z)

/-- The coordinates of a shrunk point. -/
lemma shrinkHalfPlane_apply (ε : ℝ) (z : (EuclideanSpace ℝ (Fin 2))) (k : Fin 2) :
    shrinkHalfPlane ε z k = 3 * ε * _root_.Skein.compressLine 1 (z k / 3) := by
  simp [shrinkHalfPlane, _root_.Skein.squareCompress_apply, inv_mul_eq_div]

/-- On the square of half-side `9` the shrinking is multiplication by `ε`. -/
lemma shrinkHalfPlane_eq (ε : ℝ) {z : (EuclideanSpace ℝ (Fin 2))} (hz : ∀ k, |z k| ≤ 9) :
    shrinkHalfPlane ε z = ε • z := by
  ext k
  rw [shrinkHalfPlane_apply, _root_.Skein.compressLine_of_abs_le one_pos, PiLp.smul_apply,
    smul_eq_mul]
  · ring
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_iff₀ (by norm_num)]
    linarith [hz k]

/-- The shrinking is smooth. -/
lemma contDiff_shrinkHalfPlane (ε : ℝ) : ContDiff ℝ ∞ (shrinkHalfPlane ε) :=
  ((_root_.Skein.contDiff_squareCompress 1).comp (contDiff_id.const_smul (3 : ℝ)⁻¹)).const_smul
    (3 * ε)

/-- The shrinking has a derivative with positive determinant. -/
lemma exists_hasFDerivAt_shrinkHalfPlane {ε : ℝ} (hε : 0 < ε) (z : (EuclideanSpace ℝ (Fin 2))) :
    ∃ D : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)),
        HasFDerivAt (shrinkHalfPlane ε) D z ∧
      0 < LinearMap.det (D : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨_, (((_root_.Skein.contDiff_squareCompress 1).differentiable (by simp)
    _).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul (3 : ℝ)⁻¹)).const_smul (3 * ε), ?_⟩
  rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id, LinearMap.det_smul,
    LinearMap.det_id]
  exact mul_pos (by positivity) (mul_pos
    (_root_.Skein.det_fderiv_squareCompress_pos one_pos _) (by positivity))

/-- The shrinking is injective. -/
lemma injective_shrinkHalfPlane {ε : ℝ} (hε : 0 < ε) : Function.Injective (shrinkHalfPlane ε) := by
  intro z w e
  ext k
  have h := congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v k) e
  simp only [shrinkHalfPlane_apply] at h
  have := (_root_.Skein.strictMono_compressLine one_pos).injective
    (mul_left_cancel₀ (by positivity) h)
  linarith

/-- The shrinking carries the half-plane into the half-square. -/
lemma shrinkHalfPlane_mem {ε ρ : ℝ} (hε : 0 < ε) (hρ : 12 * ε ≤ ρ) {z : (EuclideanSpace ℝ (Fin 2))}
    (hz : 0 ≤ z 0) :
    shrinkHalfPlane ε z ∈ edgeSquare ρ ∧ (shrinkHalfPlane ε z 0 = 0 ↔ z 0 = 0) := by
  have hb : ∀ k, |shrinkHalfPlane ε z k| ≤ ρ := fun k => by
    rw [shrinkHalfPlane_apply, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * ε)]
    refine le_trans ?_ hρ
    nlinarith [(_root_.Skein.abs_compressLine_lt one_pos (z k / 3)).le]
  have hm := _root_.Skein.strictMono_compressLine (ε := 1) one_pos
  have h0 : _root_.Skein.compressLine 1 0 = 0 :=
    _root_.Skein.compressLine_of_abs_le one_pos (by norm_num)
  refine ⟨⟨⟨?_, (le_abs_self _).trans (hb 0)⟩, hb 1⟩, ?_⟩
  · rw [shrinkHalfPlane_apply]
    exact mul_nonneg (by positivity) (h0 ▸ hm.monotone (div_nonneg hz (by norm_num)))
  · rw [shrinkHalfPlane_apply, mul_eq_zero, or_iff_right (by positivity : 3 * ε ≠ 0)]
    exact ⟨fun e => by simpa using hm.injective (e.trans h0.symm), fun e => by simp [e, h0]⟩

variable {S : MarkedSurface} {p : S.carrier}

/-- A map of the half-plane whose coordinates in a box have positive determinant preserves the
orientation. -/
lemma BoundaryBox.preservesAt_of_det_pos (B : BoundaryBox S p)
    {f : EuclideanHalfSpace 2 → S.carrier} {x : EuclideanHalfSpace 2}
    (hf : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f x) (hx : f x ∈ B.nbhd)
        {D : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2))}
    (hD : HasMFDerivAt (𝓡∂ 2) (𝓡 2) (fun y => B.coord (f y)) x D)
    (hdet : 0 < LinearMap.det (D : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)))) :
    _root_.Skein.halfPlaneOrientation.PreservesAt
      (_root_.Manifold.Orientation.ofOther S.orientation) f x := by
  set A : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)) := mfderiv (𝓡∂ 2)
      (𝓡∂ 2) f x with hA
  have hc : MDifferentiableAt (𝓡∂ 2) (𝓡 2) B.coord (f x) :=
    (B.contMDiffOn_coord.contMDiffAt (B.isOpen_nbhd.mem_nhds hx)).mdifferentiableAt (by simp)
  have hcomp : ∀ v, differential (𝓡∂ 2) (𝓡 2) B.coord (f x) (A v) = D v := fun v =>
    congrArg (fun L : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)) => L v)
        (((mfderiv_comp x hc hf).symm).trans hD.mfderiv)
  have hinj : Function.Injective A := fun v w e => by
    refine (LinearMap.equivOfDetNeZero
        (D : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))) hdet.ne').injective ?_
    show D v = D w
    rw [← hcomp, ← hcomp, e]
  have hframe : IsPositiveFrame (f x) (A (EuclideanSpace.single 0 1))
      (A (EuclideanSpace.single 1 1)) := by
    rw [B.isPositiveFrame_iff _ hx, hcomp, hcomp]
    rwa [_root_.Skein.HalfPlaneBoundary.det_eq] at hdet
  set b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm) with hb
  have hv : Canon.IsPositiveFrame (_root_.Skein.halfPlaneOrientation.toFun x) b := by
    have e : _root_.Skein.halfPlaneOrientation.toFun x = b.orientation :=
      (Module.Basis.orientation_reindex _ _).symm
    rw [e]
    exact isPositiveFrame_orientation_self b
  rw [_root_.Manifold.Orientation.preservesAt_iff_other]
  refine preservesOrientation_of_isPositiveFrame ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (A : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))))).1 hinj⟩ hv rfl ?_
  have e : (fun i => ![A (EuclideanSpace.single 0 1), A (EuclideanSpace.single 1 1)]
      (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i)) =
      frameMap (differential (𝓡∂ 2) (𝓡∂ 2) f x).toLinearMap rfl b := by
    funext i
    obtain ⟨j, rfl⟩ : ∃ j : Fin 2,
        Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm j = i :=
      ⟨Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i, by simp⟩
    fin_cases j <;> simp [frameMap, hb, hA, differential, EuclideanSpace.basisFun_apply] <;> rfl
  rw [← e]
  exact hframe

/-- **The chart of a map of a half-square into a box.** -/
theorem BoundaryBox.exists_chart (B : BoundaryBox S p) {ρ ε : ℝ}
    {Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hs : ContDiffOn ℝ ∞ Φ (edgeSquare ρ)) (hinj : InjOn Φ (edgeSquare ρ))
    (hdet : ∀ z ∈ edgeSquare ρ, ∃ D : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)),
        HasFDerivWithinAt Φ D (edgeSquare ρ) z ∧
      0 < LinearMap.det (D : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))))
    (hedge : ∀ z ∈ edgeSquare ρ, 0 ≤ Φ z 0 ∧ (Φ z 0 = 0 ↔ z 0 = 0))
    (hle : ∀ z ∈ edgeSquare ρ, ∀ i, |Φ z i| ≤ 2) (hε : 0 < ε) (hερ : 12 * ε ≤ ρ) :
    ∃ f : EuclideanHalfSpace 2 → S.carrier, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f ∧
      _root_.Skein.halfPlaneOrientation.Preserves
        (_root_.Manifold.Orientation.ofOther S.orientation) f ∧
      Function.Injective f ∧ (∀ x, f x ∈ (𝓡∂ 2).boundary S.carrier ↔ x.1 0 = 0) ∧
      ∀ x, f x = B.point (Φ (shrinkHalfPlane ε x.1)) := by
  set G : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) := fun z =>
      Φ (shrinkHalfPlane ε z) with hG
  set H : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ z 0}
  have hmaps : MapsTo (shrinkHalfPlane ε) H (edgeSquare ρ) := fun z hz =>
    (shrinkHalfPlane_mem hε hερ hz).1
  have himg : ∀ x : EuclideanHalfSpace 2, G x.1 ∈ B.coord '' B.nbhd := fun x =>
    B.mem_image _ (hedge _ (hmaps x.2)).1 (hle _ (hmaps x.2))
  refine ⟨fun x => B.point (G x.1), ?_, fun x => ?_, fun x y e => ?_, fun x => ?_, fun _ => rfl⟩
  · exact B.contMDiffOn_point.comp_contMDiff ((hs.comp (contDiff_shrinkHalfPlane ε).contDiffOn
      hmaps).contMDiffOn.comp_contMDiff (𝓡∂ 2).contMDiff fun x => x.2) himg
  · have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun x : EuclideanHalfSpace 2 => B.point (G x.1) :=
      B.contMDiffOn_point.comp_contMDiff ((hs.comp (contDiff_shrinkHalfPlane ε).contDiffOn
        hmaps).contMDiffOn.comp_contMDiff (𝓡∂ 2).contMDiff fun x => x.2) himg
    obtain ⟨D, hD, hDpos⟩ := exists_hasFDerivAt_shrinkHalfPlane hε x.1
    obtain ⟨D', hD', hD'pos⟩ := hdet _ (hmaps x.2)
    have hGd : HasFDerivWithinAt G (D'.comp D) H x.1 :=
      hD'.comp x.1 hD.hasFDerivWithinAt hmaps
    refine B.preservesAt_of_det_pos ((hsm x).mdifferentiableAt (by simp))
      (B.point_mem (himg x)).1 (D := D'.comp D) ?_ ?_
    · have hval : HasMFDerivAt (𝓡∂ 2) (𝓡 2) (fun y : EuclideanHalfSpace 2 => y.1) x
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := (𝓡∂ 2).hasMFDerivAt
      have h := hasMFDerivWithinAt_univ.1
        (hGd.hasMFDerivWithinAt.comp x hval.hasMFDerivWithinAt fun y _ => (y.2 : 0 ≤ y.1 0))
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun y =>
        (B.point_mem (himg y)).2)).congr_mfderiv (ContinuousLinearMap.comp_id _)
    · rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      exact mul_pos hD'pos hDpos
  · have h := congrArg B.coord e
    rw [(B.point_mem (himg x)).2, (B.point_mem (himg y)).2] at h
    exact Subtype.ext (injective_shrinkHalfPlane hε (hinj (hmaps x.2) (hmaps y.2) h))
  · rw [← (shrinkHalfPlane_mem hε hερ x.2).2, ← (hedge _ (hmaps x.2)).2]
    have h := (B.coord_zero_iff _ (B.point_mem (himg x)).1).symm
    rw [(B.point_mem (himg x)).2] at h
    exact h

end Canon.MarkedSurface
