/-
The keys of the 3-sphere over a half of the unit disc.
-/
import Canon.Lemmas.Manifold3.CuspSeifertPiece
import Canon.Lemmas.Manifold3.SeifertFibred.RegimeModels
import Canon.Lemmas.StableMappingClass.Moduli.Necks.FiniteCover
import Canon.FurtherTheorems.GraphKnot.Proofs.StandardPair

/-!
# Circles over a part of the disc

The points `(z, w)` of the 3-sphere with `w` in an open subset `W` of the open unit disc form the
product of `W` with a circle.  So they have a Seifert fibration, and they are connected if `W` is.

## Main results

* `FurtherTheorems.GraphKnot.nonempty_seifertFibration_secondCoord`,
  `FurtherTheorems.GraphKnot.isConnected_secondCoord`;
* `FurtherTheorems.GraphKnot.isConnected_halfKeys`: both, for a half disc less finitely many points.
-/

noncomputable section

open Set Topology Metric
open Canon Canon.SphereThree
open Manifold3

namespace FurtherTheorems.GraphKnot

/-- The compression of the plane to the open unit disc. -/
theorem isOpenEmbedding_unitBall :
    IsOpenEmbedding fun v : ℂ => (Homeomorph.unitBall v : ball (0 : ℂ) 1).1 :=
  isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding

/-- The points of the 3-sphere over a part `W` of the open unit disc, in the coordinates of the
standard solid torus. -/
theorem image_sphereTube {W : Set ℂ} (hW : ∀ w ∈ W, ‖w‖ < 1) :
    (fun p : ℂ × Circle => sphereTube (p.2, p.1)) ''
        (Prod.fst ⁻¹' {v | (Homeomorph.unitBall v : ball (0 : ℂ) 1).1 ∈ W}) =
      {y : SphereThree | secondCoord y ∈ W} := by
  ext y
  constructor
  · rintro ⟨⟨v, θ⟩, hv, rfl⟩
    exact hv
  · intro hy
    obtain ⟨u, v, rfl⟩ := exists_sphereTube_eq (x := y) fun h => by
      have h1 := norm_sq_firstCoord_add y
      have h2 := hW _ hy
      rw [h, norm_zero] at h1
      nlinarith [norm_nonneg (secondCoord y)]
    exact ⟨(v, u), hy, rfl⟩

/-- The points of the 3-sphere over an open part `W` of the open unit disc have a Seifert
fibration. -/
theorem nonempty_seifertFibration_secondCoord {W : Set ℂ} (hWo : IsOpen W)
    (hW : ∀ w ∈ W, ‖w‖ < 1) :
    Nonempty (SeifertFibration ↥{y : SphereThree | secondCoord y ∈ W}) := by
  obtain ⟨S⟩ := nonempty_seifertFibration_preimage_fst CuspSeifertPiece.hasDiscNhds_complex
    isOrientableManifold_complex_prod_circle (hWo.preimage isOpenEmbedding_unitBall.continuous)
  have he : IsEmbedding fun p : ℂ × Circle => sphereTube (p.2, p.1) :=
    isOpenEmbedding_sphereTube.isEmbedding.comp (Homeomorph.prodComm ℂ Circle).isEmbedding
  exact ⟨S.map ((he.homeomorphImage _).trans (Homeomorph.setCongr (image_sphereTube hW)))⟩

/-- The points of the 3-sphere over a connected part `W` of the open unit disc are connected. -/
theorem isConnected_secondCoord {W : Set ℂ} (hWc : IsConnected W) (hW : ∀ w ∈ W, ‖w‖ < 1) :
    IsConnected {y : SphereThree | secondCoord y ∈ W} := by
  have h : IsConnected {v | (Homeomorph.unitBall v : ball (0 : ℂ) 1).1 ∈ W} :=
    hWc.preimage_of_isOpenMap isOpenEmbedding_unitBall.injective isOpenEmbedding_unitBall.isOpenMap
      fun w hw => ⟨Homeomorph.unitBall.symm ⟨w, mem_ball_zero_iff.2 (hW w hw)⟩, by simp⟩
  rw [← image_sphereTube hW, ← prod_univ]
  exact (h.prod isConnected_univ).image _ (isOpenEmbedding_sphereTube.continuous.comp
    (continuous_snd.prodMk continuous_fst)).continuousOn

/-- **The keys over a half disc.**  The points of the 3-sphere over one side of a chord of the unit
disc, less finitely many points, are connected and have a Seifert fibration. -/
theorem isConnected_halfKeys {Z : Set ℂ} (hZ : Z.Finite) (u : Circle) {s : ℝ} (hs : s ^ 2 < 1) :
    IsConnected {y : SphereThree | secondCoord y ∈ {w : ℂ | ‖w‖ < 1 ∧ s < (u * w).re} \ Z} ∧
      Nonempty (SeifertFibration
        ↥{y : SphereThree | secondCoord y ∈ {w : ℂ | ‖w‖ < 1 ∧ s < (u * w).re} \ Z}) := by
  have hs2 : s < 1 := (abs_lt.1 ((sq_lt_one_iff_abs_lt_one s).1 hs)).2
  set A : Set ℂ := {w : ℂ | ‖w‖ < 1 ∧ s < (u * w).re}
  have hAo : IsOpen A := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.mul continuous_id)))
  have hAc : Convex ℝ A := by
    have h1 : A = ball 0 1 ∩ {w : ℂ | s < (u * w).re} := by
      ext w
      simp [A]
    rw [h1]
    exact (convex_ball 0 1).inter (convex_halfSpace_gt ⟨fun x y => by rw [mul_add, Complex.add_re],
      fun c x => by rw [mul_smul_comm, Complex.smul_re]⟩ s)
  have hA : ∀ w ∈ A \ Z, ‖w‖ < 1 := fun w hw => hw.1.1
  have hne : (A \ Z).Nonempty := by
    obtain ⟨t, ht1, ht2⟩ := exists_between (max_lt hs2 (show (-1 : ℝ) < 1 by norm_num))
    have ht : (u⁻¹ : Circle) * (t : ℂ) ∈ A := by
      refine ⟨?_, ?_⟩
      · rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨(le_max_right _ _).trans_lt ht1, ht2⟩
      · rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul,
          Complex.ofReal_re]
        exact (le_max_left _ _).trans_lt ht1
    exact ((infinite_of_mem_nhds _ (hAo.mem_nhds ht)).sdiff hZ).nonempty
  exact ⟨isConnected_secondCoord ⟨hne,
    StableMappingClass.Moduli.Necks.isPreconnected_sdiff_finite hAc hAo hZ⟩ hA,
    nonempty_seifertFibration_secondCoord (hAo.sdiff hZ.isClosed) hA⟩

end FurtherTheorems.GraphKnot
