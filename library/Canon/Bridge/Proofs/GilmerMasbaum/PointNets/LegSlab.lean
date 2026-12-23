/-
The plane coordinates along the legs thickened to coordinates of space.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.LegPlane
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.ThinSlab

/-!
# The slab along the legs

Let a smooth map of space read the plane, for the slopes in a slot, as the points of the rays at
the depths `w - t`, and rise off it.  Blended with the vertical translations by the change over, it
thickens the plane coordinates along the legs to a map of space with positive Jacobian at every
point of the plane of a slot, and at the points below the holes of every slope; it is the given map
from the time `-1 / 2` on.

## Main definitions

* `Canon.BHMVPlanar.legSlab C g w`: the map.
* `Canon.BHMVPlanar.IsRimMap C g w`: what is asked of the given map.

## Main results

* `Canon.BHMVPlanar.det_fderiv_legSlab_pos`
-/

noncomputable section

open Set Function Real
open GilmerMasbaum (rimRadius sectorHeight sectorPoint)
open Canon.Skein.LineKink (Space)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g : ℕ} {w : ℝ} {C : Space → Space}

/-- A point of the flat slab. -/
def slabPoint (s t z : ℝ) : Space := !₂[s, t, z]

/-- The plane coordinates thickened by the blend of a given map with the vertical translations. -/
def legSlab (C : Space → Space) (g : ℕ) (w : ℝ) (q : Space) : Space :=
  planePoint (legPlane g w (q 0) (q 1)) + q 2 • EuclideanSpace.single 2 1 +
    planeShare (q 1) • (C q - C (slabPoint (q 0) (q 1) 0) - q 2 • EuclideanSpace.single 2 1)

/-- A map which reads the plane over a slot as the rays at their depths and rises off it. -/
structure IsRimMap (C : Space → Space) (g : ℕ) (w : ℝ) : Prop where
  /-- It is smooth. -/
  smooth : ContDiff ℝ ∞ C
  /-- In the plane over a slot it is the point of the ray at its depth. -/
  plane : ∀ s ∈ Icc (slopeBase g) (slopeBase g + slopeSpan g), ∀ t,
    C (slabPoint s t 0) = sectorPoint s (sectorHeight g (w - t) s)
  /-- It rises off the plane. -/
  rises : ∀ s ∈ Icc (slopeBase g) (slopeBase g + slopeSpan g), ∀ t,
    0 < fderiv ℝ C (slabPoint s t 0) (EuclideanSpace.single 2 1) 2

theorem legSlab_plane (s t : ℝ) :
    legSlab C g w (slabPoint s t 0) = planePoint (legPlane g w s t) := by
  simp [legSlab, slabPoint]

theorem contDiff_planePoint : ContDiff ℝ ∞ planePoint :=
  contDiff_piLp' 2 fun k => by fin_cases k <;> simp [planePoint] <;> fun_prop

theorem contDiff_slabPlane (hC : ContDiff ℝ ∞ C) :
    ContDiff ℝ ∞ fun q : Space => C (slabPoint (q 0) (q 1) 0) :=
  hC.comp (contDiff_piLp' 2 fun k => by fin_cases k <;> simp [slabPoint] <;> fun_prop)

/-- The slab is smooth. -/
theorem contDiff_legSlab (hC : ContDiff ℝ ∞ C) :
    ContDiff ℝ ∞ (legSlab C g w) := by
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : Space => q k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  exact ((contDiff_planePoint.comp ((contDiff_legPlane w).comp ((hp 0).prodMk (hp 1)))).add
    ((hp 2).smul contDiff_const)).add ((contDiff_planeShare.comp (hp 1)).smul
      ((hC.sub (contDiff_slabPlane hC)).sub ((hp 2).smul contDiff_const)))

/-- From the time `-1 / 2` on, in a slot, the slab is the given map. -/
theorem legSlab_of_ge (hC : IsRimMap C g w)
    (hw : ∀ d ≤ w + 1, (3 * (g : ℝ) + 2) ^ 2 - crossWindow g < rimRadius g d ^ 2) {q : Space}
    (hs : q 0 ∈ Icc (slopeBase g) (slopeBase g + slopeSpan g)) (ht : -(1 / 2) ≤ q 1) :
    legSlab C g w q = C q := by
  have habs := (GilmerMasbaum.abs_sectorHeight_sub_lt hs (hw (w - q 1) (by linarith))).le
  have e : planePoint (legPlane g w (q 0) (q 1)) = C (slabPoint (q 0) (q 1) 0) := by
    rw [hC.plane _ hs, legPlane, planeHeight_of_ge ht, legLevel_of_abs_le habs]
    rfl
  rw [legSlab, planeShare_eq_one ht, e, one_smul]
  abel

/-- The derivative of the slab straight up from the plane. -/
theorem fderiv_legSlab_vertical_eq (hC : ContDiff ℝ ∞ C) (s t : ℝ) :
    fderiv ℝ (legSlab C g w) (slabPoint s t 0) (EuclideanSpace.single 2 1) =
      EuclideanSpace.single 2 1 + planeShare t • (fderiv ℝ C (slabPoint s t 0)
        (EuclideanSpace.single 2 1) - EuclideanSpace.single 2 1) := by
  have hz : HasDerivAt (fun τ : ℝ => τ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single 2 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hline : HasDerivAt (fun τ : ℝ => slabPoint s t τ) (EuclideanSpace.single 2 1) 0 := by
    refine (hz.const_add (slabPoint s t 0)).congr_of_eventuallyEq (.of_forall fun τ => ?_)
    ext k
    fin_cases k <;> simp [slabPoint]
  have hc := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := C)
    (hC.differentiable (by simp) (slabPoint s t 0)).hasFDerivAt hline
  refine (HasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((contDiff_legSlab hC).differentiable (by simp) _).hasFDerivAt hline).unique
      ((((hz.const_add (planePoint (legPlane g w s t))).add
        (((hc.sub_const (C (slabPoint s t 0))).sub hz).const_smul (planeShare t)))
          ).congr_of_eventuallyEq (.of_forall fun τ => ?_))
  simp [legSlab, slabPoint]

/-- Where the slab is blended only over slots it rises off the plane. -/
theorem vertical_legSlab_pos (hC : IsRimMap C g w) {s t : ℝ}
    (h : t ≤ -(9 / 10) ∨ s ∈ Icc (slopeBase g) (slopeBase g + slopeSpan g)) :
    0 < fderiv ℝ (legSlab C g w) (slabPoint s t 0) (EuclideanSpace.single 2 1) 2 := by
  rw [fderiv_legSlab_vertical_eq hC.smooth]
  obtain ⟨h0, h1⟩ := planeShare_mem t
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply,
    if_true, smul_eq_mul]
  rcases h with h | h
  · rw [planeShare_eq_zero h]; norm_num
  · have := hC.rises s h t
    rcases h0.eq_or_lt with e | e
    · rw [← e]; norm_num
    · nlinarith [mul_pos e this]

/-- Below the change over the slab rises vertically off the plane. -/
theorem fderiv_legSlab_vertical (hC : ContDiff ℝ ∞ C) {s t : ℝ} (h : t ≤ -(9 / 10)) :
    fderiv ℝ (legSlab C g w) (slabPoint s t 0) (EuclideanSpace.single 2 1) =
      EuclideanSpace.single 2 1 := by
  simp [fderiv_legSlab_vertical_eq hC, planeShare_eq_zero h]

/-- **The slab has positive Jacobian** in the plane wherever it is blended only over slots. -/
theorem det_fderiv_legSlab_pos (hC : IsRimMap C g w) {s t : ℝ} (ht : t ≤ 1)
    (h : t ≤ -(9 / 10) ∨ s ∈ Icc (slopeBase g) (slopeBase g + slopeSpan g)) :
    0 < LinearMap.det (fderiv ℝ (legSlab C g w) (slabPoint s t 0)).toLinearMap := by
  set q := slabPoint s t 0 with hq
  have hP := (contDiff_legSlab hC.smooth (g := g) (w := w)).differentiable (by simp) q
  set D := fderiv ℝ (legSlab C g w) q
  have hy := contDiff_planeHeight (g := g) w
  set ys := deriv (fun x => planeHeight g w x t) s
  set yt := deriv (planeHeight g w s) t
  set y := planeHeight g w s t
  set H' := deriv (legLevel g) y
  have hline : ∀ v : Space, HasDerivAt (fun τ : ℝ => q + τ • v) v 0 := fun v => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have hD : ∀ v i, HasDerivAt (fun τ : ℝ => legSlab C g w (q + τ • v) i) (D v i) 0 := by
    intro v i
    have h0 : HasFDerivAt (legSlab C g w) D (q + (0 : ℝ) • v) := by simpa using hP.hasFDerivAt
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (h0.comp_hasDerivAt (0 : ℝ) (hline v))
  have hlev := (contDiff_legLevel g).differentiable (by simp)
  have hys : HasDerivAt (fun τ => planeHeight g w (s + τ) t) ys 0 := by
    have : HasDerivAt (fun x => planeHeight g w x t) ys (s + 0) := by
      rw [add_zero]
      exact ((hy.comp (contDiff_id.prodMk (contDiff_const (c := t)))).differentiable (by simp)
        s).hasDerivAt
    exact this.comp_const_add s 0
  have hyt : HasDerivAt (fun τ => planeHeight g w s (t + τ)) yt 0 := by
    have : HasDerivAt (planeHeight g w s) yt (t + 0) := by
      rw [add_zero]
      exact ((hy.comp ((contDiff_const (c := s)).prodMk contDiff_id)).differentiable (by simp)
        t).hasDerivAt
    exact this.comp_const_add t 0
  have es : ∀ τ : ℝ, legSlab C g w (q + τ • EuclideanSpace.single 0 1) =
      planePoint (legPlane g w (s + τ) t) := fun τ => by
    rw [← legSlab_plane (C := C), hq]
    congr 1
    ext k
    fin_cases k <;> simp [slabPoint]
  have et : ∀ τ : ℝ, legSlab C g w (q + τ • EuclideanSpace.single 1 1) =
      planePoint (legPlane g w s (t + τ)) := fun τ => by
    rw [← legSlab_plane (C := C), hq]
    congr 1
    ext k
    fin_cases k <;> simp [slabPoint]
  have hL : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' 0 → f 0 = y →
      HasDerivAt (fun τ => legLevel g (f τ)) (H' * f') 0 := fun {f f'} hf he => by
    have hl : HasDerivAt (legLevel g) H' (f 0) := by rw [he]; exact (hlev y).hasDerivAt
    exact hl.comp 0 hf
  have h00 : D (EuclideanSpace.single 0 1) 0 = legLevel g y + s * (H' * ys) := by
    refine (hD _ 0).unique ?_
    simp only [es, planePoint, legPlane, PiLp.toLp_apply, Matrix.cons_val_zero]
    exact (((hasDerivAt_id (0 : ℝ)).const_add s).mul (hL hys (by simp [y]))).congr_deriv
      (by simp [y])
  have h10 : D (EuclideanSpace.single 0 1) 1 = ys := by
    refine (hD _ 1).unique ?_
    simp only [es, planePoint, legPlane, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact hys
  have h01 : D (EuclideanSpace.single 1 1) 0 = s * (H' * yt) := by
    refine (hD _ 0).unique ?_
    simp only [et, planePoint, legPlane, PiLp.toLp_apply, Matrix.cons_val_zero]
    exact (hL hyt (by simp [y])).const_mul s
  have h11 : D (EuclideanSpace.single 1 1) 1 = yt := by
    refine (hD _ 1).unique ?_
    simp only [et, planePoint, legPlane, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact hyt
  have h20 : D (EuclideanSpace.single 0 1) 2 = 0 := by
    refine (hD _ 2).unique ?_
    simp only [es, planePoint]
    simpa using hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)
  have h21 : D (EuclideanSpace.single 1 1) 2 = 0 := by
    refine (hD _ 2).unique ?_
    simp only [et, planePoint]
    simpa using hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)
  have h22 : 0 < D (EuclideanSpace.single 2 1) 2 := vertical_legSlab_pos hC h
  have hpos : 0 < legLevel g y * yt :=
    mul_pos (legLevel_pos g y) (deriv_planeHeight_pos ht)
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, h00, h10, h01, h11, h20, h21]
  exact (mul_pos hpos h22).trans_eq (by ring)

end Canon.BHMVPlanar

end
