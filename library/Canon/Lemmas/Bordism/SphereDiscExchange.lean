/-
The exchange of `D³ × S¹` without its core for `S² × D²` without its core.
-/
import Canon.Lemmas.Bordism.StableInvariance.SurgeryModel

/-!
# The exchange of a circle for a sphere in the models

Polar coordinates on the two factors identify `(ℝ³ \ 0) × S¹` with `S² × (ℝ² \ 0)`.

## Main definitions

* `BordismB.SphereDiscModel.exchange`: the map `(a, θ) ↦ (a / |a|, |a| θ)`.
* `BordismB.SphereDiscModel.exchangeInv`: its inverse.
-/

open Set Metric Module Manifold.CircleSurgery
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.SphereDiscModel

/-- `(a, θ) ↦ (a / |a|, |a| θ)`. -/
def exchange (p : EuclideanSpace ℝ (Fin 3) × Circle) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
  (Schoenflies.sphereRetraction 2 p.1, ‖p.1‖ • circleVector p.2)

/-- Its inverse off `w = 0`. -/
def exchangeInv (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) × Circle :=
  (‖q.2‖ • (q.1 : EuclideanSpace ℝ (Fin 3)),
    PlanarDomain.dir (Complex.orthonormalBasisOneI.repr.symm q.2))

theorem exchangeInv_fst_ne
    {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hq : q.2 ≠ 0) : (exchangeInv q).1 ≠ 0 :=
  smul_ne_zero (norm_ne_zero_iff.2 hq) (ne_zero_of_mem_unit_sphere q.1)

theorem norm_exchangeInv_fst
    (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    ‖(exchangeInv q).1‖ = ‖q.2‖ := by
  simp [exchangeInv, norm_smul, norm_eq_of_mem_sphere]

theorem exchange_exchangeInv
    {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hq : q.2 ≠ 0) : exchange (exchangeInv q) = q := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · show (Schoenflies.sphereRetraction 2 (exchangeInv q).1 : EuclideanSpace ℝ (Fin 3)) = q.1
    rw [Schoenflies.coe_sphereRetraction (exchangeInv_fst_ne hq), norm_exchangeInv_fst]
    simp [exchangeInv, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq)]
  · show ‖(exchangeInv q).1‖ • circleVector (exchangeInv q).2 = q.2
    have hw : Complex.orthonormalBasisOneI.repr.symm q.2 ≠ 0 := fun e =>
      hq (Complex.orthonormalBasisOneI.repr.symm.injective (e.trans (map_zero _).symm))
    rw [norm_exchangeInv_fst]
    simp only [exchangeInv, circleVector, PlanarDomain.coe_dir hw, LinearIsometryEquiv.norm_map]
    rw [div_eq_inv_mul, ← Complex.ofReal_inv, ← Complex.real_smul, map_smul,
      LinearIsometryEquiv.apply_symm_apply, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hq), one_smul]

theorem injOn_exchange : InjOn exchange {p | p.1 ≠ 0} := fun p hp q hq e => by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  dsimp only [exchange] at e1 e2
  have hn : ‖p.1‖ = ‖q.1‖ := by
    simpa [norm_smul, norm_circleVector] using congrArg norm e2
  rw [hn] at e2
  have e3 := smul_right_injective (EuclideanSpace ℝ (Fin 2)) (norm_ne_zero_iff.2 hq) e2
  refine Prod.ext ?_ (Circle.ext (Complex.orthonormalBasisOneI.repr.injective e3))
  have e4 := congrArg Subtype.val e1
  rw [Schoenflies.coe_sphereRetraction hp, Schoenflies.coe_sphereRetraction hq, hn] at e4
  exact smul_right_injective (EuclideanSpace ℝ (Fin 3))
    (inv_ne_zero (norm_ne_zero_iff.2 hq)) e4

theorem contMDiffAt_exchange {p : EuclideanSpace ℝ (Fin 3) × Circle} (hp : p.1 ≠ 0) :
    ContMDiffAt ((𝓡 3).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) ∞ exchange p :=
  ((Manifold.contMDiffAt_sphereRetraction hp).comp p contMDiffAt_fst).prodMk
    ((((contDiffAt_norm ℝ hp).contMDiffAt).comp p contMDiffAt_fst).smul
      (contMDiff_circleVector.contMDiffAt.comp p contMDiffAt_snd))

end BordismB.SphereDiscModel
