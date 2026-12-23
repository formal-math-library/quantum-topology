/-
Twisted rings around the origin of the thickened plane.
-/
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.Framing
import Canon.Lemmas.Skein.TwistedBand

/-!
# Twisted rings in the thickened plane

The bands with `k` full twists around the unit circle of space, as bands of the thickened plane.
They go around the vertical line over the origin, and all have the unit circle as an edge.  Their
framing in space is `k`.

## Main definitions and results

* `Checks.TwistedRing.toSpace`: the thickened plane as space.
* `Checks.TwistedRing.twistedRing k`: the ring with `k` full twists.
* `Checks.TwistedRing.isBandFamily_twistedRing`, `Checks.TwistedRing.fst_twistedRing_ne`: it is an
  annulus off the line over the origin.
* `Checks.TwistedRing.framingIntegral_twistedRing`: its framing integral is `4 * π * k`.
-/

noncomputable section

namespace Checks.TwistedRing

open Set Skein
open scoped Manifold ContDiff

/-- The thickened plane as space, the height as last coordinate. -/
def toSpace : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1 0, p.1 1, p.2]
      invFun := fun y => (!₂[y 0, y 1], y 2)
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun a b => by ext i; fin_cases i <;> simp
      left_inv := fun p => by
        refine Prod.ext ?_ (by simp)
        ext i; fin_cases i <;> simp
      right_inv := fun y => by ext i; fin_cases i <;> simp }

/-- The thickened plane is smoothly space. -/
theorem contMDiff_toSpace :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ toSpace := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact toSpace.contDiff.contMDiff

/-- Space is smoothly the thickened plane. -/
theorem contMDiff_toSpace_symm :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ toSpace.symm := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact toSpace.symm.contDiff.contMDiff

/-- Bands of the thickened plane are bands of space. -/
theorem isBandFamily_toSpace {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hb : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) b) :
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fun i p => toSpace (b i p) :=
  hb.comp_of_injOn contMDiff_toSpace toSpace.injective.injOn
    (fun x _ => injective_mfderiv_of_leftInverse (contMDiff_toSpace.mdifferentiableAt (by simp))
      (contMDiff_toSpace_symm.mdifferentiableAt (by simp)) toSpace.symm_apply_apply)
    fun _ _ => BoundarylessManifold.isInteriorPoint

/-- The ring with `k` full twists around the origin, one edge of which is the unit circle at height
zero. -/
def twistedRing (k : ℤ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  toSpace.symm (twistedBand k p)

/-- One edge of every twisted ring is the unit circle. -/
theorem twistedRing_one (k : ℤ) (s : ℝ) : twistedRing k (s, 1) =
    (!₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)], 0) := by
  rw [twistedRing, ContinuousLinearEquiv.symm_apply_eq]
  ext i
  fin_cases i <;> simp [toSpace, twistedBand, GaussLinking.planeCircle]

/-- The twisted rings are embedded annuli. -/
theorem isBandFamily_twistedRing (k : ℤ) :
    IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => twistedRing k :=
  (isBandFamily_twistedBand k).comp_of_injOn contMDiff_toSpace_symm toSpace.symm.injective.injOn
    (fun x _ => injective_mfderiv_of_leftInverse
      (contMDiff_toSpace_symm.mdifferentiableAt (by simp))
      (contMDiff_toSpace.mdifferentiableAt (by simp)) toSpace.apply_symm_apply)
    fun _ _ => BoundarylessManifold.isInteriorPoint

/-- The twisted rings go around the line over the origin. -/
theorem fst_twistedRing_ne (k : ℤ) {s t : ℝ} (ht : |t| ≤ 1) :
    (twistedRing k (s, t)).1 ≠ !₂[0, 0] := by
  intro h
  have h0 : twistedBand k (s, t) 0 = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : twistedBand k (s, t) 1 = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have hc := (coords3_twistedBand_fst k (s, t)).symm.trans h0
  have hs := (coords3_twistedBand_snd k (s, t)).symm.trans h1
  have hr := twistedBandRadius_pos k (s := s) ht
  have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  rw [(mul_eq_zero.1 hc).resolve_left hr.ne', (mul_eq_zero.1 hs).resolve_left hr.ne'] at h2
  norm_num at h2

/-- The framing integral of a twisted ring. -/
theorem framingIntegral_twistedRing (k : ℤ) :
    (framingIntegral fun (_ : Fin 1) p => toSpace (twistedRing k p)) = 4 * Real.pi * k := by
  simp [twistedRing, framingIntegral, gaussLinking_edgeCurve_twistedBand]

end Checks.TwistedRing
