/-
The two open sides of the simple knot.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Berge.Model
import Canon.Lemmas.FloerApplications.LensSpace.BergeGroup.Side
import Canon.Lemmas.Manifold.LocalDiffeomorphFibres
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# The two open sides of the simple knot

The height `|z|² - |w|²` descends to the lens space.  Its positive part without the knot is the
upper open side and its negative part without the knot the lower one.  The exchange of the two
complex coordinates, turned by the rise of `B`, is a projection onto `L(p, q')` that carries the
knot of the exchanged datum to the knot and the upper side of the one to the lower side of the
other.

## Main definitions

* `FarFloer.LensBerge.Projection.height`: the height on the lens space.
* `FarFloer.LensBerge.Datum.upperSide`: the upper open side without the knot.
* `FarFloer.LensBerge.Projection.swap`: the projection seen from the other side.

## Main results

* `FarFloer.LensBerge.Projection.exists_eq_point`: every point off the two cores has coordinates.
* `FarFloer.LensBerge.Datum.knotSet_swap`, `FarFloer.LensBerge.Datum.upperSide_swap`: the
  exchange of the sides.
-/

open Set Metric Real
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensBerge

/-- `ℝ⁴` has dimension `3 + 1`. -/
private theorem fact_finrank_four : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_four

variable {p : ℕ} {q : ℤ} {L : Type} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]
  {oL : Manifold.Orientation (𝓡 3) L}

namespace Projection

variable (π' : Projection p q oL)

/-- The height on the lens space. -/
def height (x : L) : ℝ := hgt (Function.surjInv π'.surjective x)

/-- The height of a projected point. -/
@[simp] theorem height_apply (x : S3) : π'.height (π' x) = hgt x :=
  π'.hgt_eq_of_eq (Function.surjInv_eq π'.surjective (π' x))

/-- The height is smooth. -/
theorem contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ π'.height :=
  π'.isLocalDiffeomorph.contMDiff_of_comp π'.surjective
    (contMDiff_hgt.congr fun x => π'.height_apply x)

/-- Every point is the class of a point with coordinates, at its height. -/
theorem exists_eq_point (x : L) : ∃ A B, π' (point (π'.height x) A B) = x := by
  obtain ⟨y, rfl⟩ := π'.surjective x
  obtain ⟨A, B, h⟩ := exists_point y
  exact ⟨A, B, by rw [π'.height_apply, h]⟩

/-- The exchange of the two complex coordinates followed by a turn of the second. -/
def exchange (θ : Circle) : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Manifold.swapPairs.trans (Manifold.rotLastTwo θ)

/-- The first coordinate after the exchange. -/
theorem zc_exchange (θ : Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    zc (exchange θ x) = wc x := by
  simp [exchange, zc, wc, Manifold.swapPairs_apply]

/-- The second coordinate after the exchange. -/
theorem wc_exchange (θ : Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    wc (exchange θ x) = θ * zc x := by
  change (⟨Manifold.rotLastTwo θ (Manifold.swapPairs x) 2,
    Manifold.rotLastTwo θ (Manifold.swapPairs x) 3⟩ : ℂ) = _
  rw [Manifold.rotLastTwo_complex]
  simp [zc, Manifold.swapPairs_apply]

/-- The exchange keeps the orientation of the sphere. -/
theorem preserves_exchange (θ : Circle) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Manifold.sphereEquiv (exchange θ)) := by
  refine (Manifold.preserves_sphereEquiv_iff 3 _).2 ?_
  have hswap : 0 < LinearMap.det (Manifold.swapPairs.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
    have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (Manifold.swapPairs.toLinearEquiv :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
        !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      fin_cases i <;> fin_cases j <;> simp [Manifold.swapPairs_apply]
    rw [h]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  obtain ⟨r, hr⟩ := Circle.exp_surjective θ
  have hrot : 0 < LinearMap.det ((Manifold.rotLastTwo θ).toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
    have h : ((Manifold.rotLastTwo θ).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
        ((Manifold.rotLastTwo (Circle.exp (r / 2))).toLinearEquiv :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
        (Manifold.rotLastTwo (Circle.exp (r / 2))).toLinearEquiv := by
      refine LinearMap.ext fun v => ?_
      change Manifold.rotLastTwo θ v = _
      rw [← hr, show r = r / 2 + r / 2 by ring, Circle.exp_add, Manifold.rotLastTwo_mul_apply,
        add_halves]
      rfl
    rw [h, LinearMap.det_comp]
    exact mul_self_pos.2
      (LinearEquiv.isUnit_det' (Manifold.rotLastTwo (Circle.exp (r / 2))).toLinearEquiv).ne_zero
  have h : ((exchange θ).toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      ((Manifold.rotLastTwo θ).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
        (Manifold.swapPairs.toLinearEquiv :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := rfl
  rw [h, LinearMap.det_comp]
  exact mul_pos hrot hswap

/-- The projection seen from the other side, for an inverse `q'` of `q` modulo `p`, with the
second coordinate turned by `θ`. -/
def swap (θ : Circle) (q' c : ℤ) (h : q * q' = 1 + p * c) : Projection p q' oL where
  toFun x := π' (Manifold.sphereEquiv (exchange θ) x)
  isLocalDiffeomorph x :=
    ((Diffeomorph.isLocalDiffeomorph
      { toEquiv := Manifold.sphereEquiv (exchange θ)
        contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top
        contMDiff_invFun := by
          rw [Manifold.sphereEquiv_symm]
          exact (Manifold.contMDiff_sphereEquiv _).of_le le_top } x).comp (𝓡 3) L
      (π'.isLocalDiffeomorph _))
  surjective := π'.surjective.comp (Manifold.sphereEquiv (exchange θ)).surjective
  eq_iff x y := by
    rw [π'.eq_iff]
    have coe : ∀ u : S3, ((Manifold.sphereEquiv (exchange θ) u : S3) :
        EuclideanSpace ℝ (Fin 4)) = exchange θ u := fun u => rfl
    simp only [coe, zc_exchange, wc_exchange, mul_left_comm _ (θ : ℂ) (zc _),
      mul_right_inj' (show (θ : ℂ) ≠ 0 from Circle.coe_ne_zero θ)]
    rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp
      simp [and_comm]
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have key : ∀ a b : ℤ, (p : ℤ) ∣ a - b →
        Complex.exp (((2 * π * a / p : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * π * b / p : ℝ) : ℂ) * Complex.I) := fun a b ⟨t, ht⟩ => by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨t, ?_⟩
      have ht' : (a : ℂ) - b = p * t := by exact_mod_cast ht
      push_cast
      field_simp
      linear_combination ht'
    constructor
    · rintro ⟨m, hw, hz⟩
      refine ⟨q * m, ?_, ?_⟩
      · rw [hz]
        push_cast
        rfl
      · rw [hw, key m (q' * (q * m)) ⟨-(c * m), by linear_combination (-m) * h⟩]
        push_cast
        rfl
    · rintro ⟨m, hz, hw⟩
      refine ⟨q' * m, ?_, ?_⟩
      · rw [hw]
        push_cast
        rfl
      · rw [hz, key m (q * (q' * m)) ⟨-(c * m), by linear_combination (-m) * h⟩]
        push_cast
        rfl
  preserves x := (π'.preserves _).comp (preserves_exchange θ x)
    ((π'.isLocalDiffeomorph _).mdifferentiableAt (by simp))
    ((Manifold.contMDiff_sphereEquiv (exchange θ) x).mdifferentiableAt (by simp))

/-- The swapped projection at a point with coordinates. -/
theorem swap_point {r : ℝ} {q' c : ℤ} (h : q * q' = 1 + p * c) {v : ℝ} (hv : v ∈ Icc (-1) 1)
    (A B : ℝ) : π'.swap (Circle.exp r) q' c h (point v A B) = π' (point (-v) B (A + r)) := by
  have hv' : -v ∈ Icc (-1) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  refine congrArg π' (ext_zc_wc ?_ ?_)
  · change zc (exchange _ _) = _
    rw [zc_exchange, wc_point hv, zc_point hv']
    simp [radiusW, radiusZ, sub_eq_add_neg]
  · change wc (exchange _ _) = _
    rw [wc_exchange, zc_point hv, wc_point hv', Circle.coe_exp, mul_left_comm,
      ← Complex.exp_add]
    simp only [radiusW, radiusZ, sub_neg_eq_add]
    congr 2
    push_cast
    ring

/-- Seen from the other side the height changes its sign. -/
theorem height_swap (θ : Circle) {q' c : ℤ} (h : q * q' = 1 + p * c) (x : L) :
    (π'.swap θ q' c h).height x = -π'.height x := by
  obtain ⟨y, rfl⟩ := (π'.swap θ q' c h).surjective x
  rw [Projection.height_apply]
  change hgt y = -π'.height (π' (Manifold.sphereEquiv (exchange θ) y))
  rw [π'.height_apply]
  change hgt y = -(Complex.normSq (zc (exchange θ y)) - Complex.normSq (wc (exchange θ y)))
  simp [hgt, zc_exchange, wc_exchange, Complex.normSq_eq_norm_sq, Circle.norm_coe]

end Projection

namespace Datum

variable (d : Datum) (π' : Projection d.p d.q oL)

/-- The upper open side without the knot. -/
def upperSide : Set L := {x | 0 < π'.height x} \ d.knotSet π'.toFun

variable {q' c : ℤ} (h : d.q * q' = 1 + d.p * c)

/-- The knot of the exchanged datum is the knot. -/
theorem knotSet_swap :
    (d.swap q' c h).knotSet (π'.swap (Circle.exp d.riseB) q' c h).toFun = d.knotSet π'.toFun := by
  have key : ∀ θ, π'.swap (Circle.exp d.riseB) q' c h ((d.swap q' c h).chart (θ, 0)) =
      π' (d.chart (θ + π, 0)) := fun θ => by
    rw [Datum.chart, π'.swap_point h (Ioo_subset_Icc_self (height_mem θ (by simp)))]
    rw [d.swap_angleB h, d.swap_angleA h, sub_add_cancel, height_add_pi θ, neg_neg]
    rfl
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨θ, rfl⟩
    exact ⟨θ + π, (key θ).symm⟩
  · rintro _ ⟨θ, rfl⟩
    exact ⟨θ - π, (key _).trans (by rw [sub_add_cancel]; rfl)⟩

/-- The upper side of the exchanged datum is the lower side. -/
theorem upperSide_swap :
    (d.swap q' c h).upperSide (π'.swap (Circle.exp d.riseB) q' c h) =
      {x | π'.height x < 0} \ d.knotSet π'.toFun := by
  unfold upperSide
  rw [d.knotSet_swap π' h]
  refine congrArg (· \ d.knotSet π'.toFun) (Set.ext fun x => ?_)
  exact (Iff.of_eq (congrArg (0 < ·) (π'.height_swap _ h x))).trans neg_pos

end Datum

namespace TubedKnot

variable {d : Datum} (S : TubedKnot d oL)

/-- The knot as a set is the range of the knot. -/
theorem knotSet_eq : d.knotSet S.proj.toFun = range (S.knot 0) := S.range_knot.symm

end TubedKnot

end FarFloer.LensBerge

end
