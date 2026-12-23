import Canon.Lemmas.Bordism.Torus.HandlePiece
import Canon.Lemmas.Bordism.Torus.HandleRegion
import Canon.Lemmas.Bordism.Torus.ProductMiddle

/-!
# The product side of a handle

On the side where `-σ Q` lies in `[1/2, 1]` a handle with the solid torus as region is the product
of a sphere, a circle and a disc, cut at the squared radius of the disc, so it is invertible.

## Main definitions

* `HigherBord.TorusHandle.sideDims`: the dimensions of the sphere and the circle.
* `HigherBord.TorusHandle.torusRegion`: the function of the solid torus on `ℝ^j × (ℝ × ℝ^l)`.
* `HigherBord.TorusHandle.sideInv`, `HigherBord.TorusHandle.sideMap`: the identification.

## Main results

* `HigherBord.TorusHandle.invHor_cell_flatDisc`: the disc cut by the flattened height.
* `HigherBord.TorusHandle.invHor_cell_torusSide`: the side.
-/

open Bundle Set Function Filter CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff Topology

noncomputable section

namespace HigherBord.TorusHandle

variable {i m : ℕ}

/-- The dimensions of the sphere of dimension `i` and the circle. -/
abbrev sideDims (i : ℕ) : Bool → ℕ := fun b => Bool.rec i 1 b

/-- The first coordinate and the others of a vector. -/
def headTail (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin (m + 1)) ℝ).trans (consEquiv m).symm

theorem norm_sq_eq_headTail (w : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖w‖ ^ 2 = (headTail m w).1 ^ 2 + ‖(headTail m w).2‖ ^ 2 := by
  rw [← sum_sq_consEquiv, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  show _ = (consEquiv m ((consEquiv m).symm _)) k ^ 2
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- The solid torus round a circle through `0`, scaled by the length of the first coordinate. -/
def torusRegion (y : EuclideanSpace ℝ (Fin (i + 1)) × (ℝ × EuclideanSpace ℝ (Fin (m + 1)))) : ℝ :=
  handleG (y.1, (y.2.1, headTail m y.2.2))

theorem contDiff_torusRegion : ContDiff ℝ ∞ (torusRegion (i := i) (m := m)) :=
  contDiff_handleG.comp (contDiff_fst.prodMk
    (contDiff_snd.fst.prodMk ((headTail m).contDiff.comp contDiff_snd.snd)))

theorem poleQuadratic_eq_handleQ (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin (i + 1)) × (ℝ × EuclideanSpace ℝ (Fin (m + 1)))) :
    poleQuadratic σ y = handleQ σ (y.1, (y.2.1, headTail m y.2.2)) := by
  simp only [poleQuadratic, handleQ, norm_sq_eq_headTail]
  ring

/-- The point of `ℝ × ℝ × ℝ^m` with given circle and disc coordinates. -/
def tubeInv (z : (Fin 2 → ℝ) × (Fin (m + 1) → ℝ)) : ℝ × ℝ × EuclideanSpace ℝ (Fin m) :=
  (1 + sqrtExt (1 / 16) (1 + ((consEquiv m).symm z.2).1) * z.1 0,
    sqrtExt (1 / 16) (1 + ((consEquiv m).symm z.2).1) * z.1 1, ((consEquiv m).symm z.2).2)

/-- The circle and disc coordinates of a point of `ℝ × ℝ × ℝ^m`. -/
def tubeMap (x : ℝ × ℝ × EuclideanSpace ℝ (Fin m)) : (Fin 2 → ℝ) × (Fin (m + 1) → ℝ) :=
  (invSqrt (1 / 16) ((x.1 - 1) ^ 2 + x.2.1 ^ 2) • ![x.1 - 1, x.2.1],
    consEquiv m ((x.1 - 1) ^ 2 + x.2.1 ^ 2 - 1, x.2.2))

theorem contDiff_tubeInv : ContDiff ℝ ∞ (tubeInv (m := m)) := by
  have h : ContDiff ℝ ∞ fun z : (Fin 2 → ℝ) × (Fin (m + 1) → ℝ) => (consEquiv m).symm z.2 :=
    (consEquiv m).symm.contDiff.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun z : (Fin 2 → ℝ) × (Fin (m + 1) → ℝ) =>
      sqrtExt (1 / 16) (1 + ((consEquiv m).symm z.2).1) :=
    (contDiff_sqrtExt (by norm_num)).comp (contDiff_const.add h.fst)
  exact (contDiff_const.add (hs.mul ((contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_fst))).prodMk
    ((hs.mul ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_fst)).prodMk h.snd)

theorem contDiff_tubeMap : ContDiff ℝ ∞ (tubeMap (m := m)) := by
  have hA : ContDiff ℝ ∞ fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin m) =>
      (x.1 - 1) ^ 2 + x.2.1 ^ 2 :=
    ((contDiff_fst.sub contDiff_const).pow 2).add (contDiff_snd.fst.pow 2)
  exact (((contDiff_invSqrt (by norm_num)).comp hA).smul
    (contDiff_pi.2 (Fin.forall_fin_two.2
      ⟨contDiff_fst.sub contDiff_const, contDiff_snd.fst⟩))).prodMk
      ((consEquiv m).contDiff.comp ((hA.sub contDiff_const).prodMk contDiff_snd.snd))

theorem sumSq_consEquiv (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    Torus.sumSq (consEquiv m p) = p.1 ^ 2 + ‖p.2‖ ^ 2 :=
  sum_sq_consEquiv p

/-- A point of the tube from its coordinates. -/
theorem tubeInv_spec {z : (Fin 2 → ℝ) × (Fin (m + 1) → ℝ)} (hc : ∑ k, z.1 k ^ 2 = 1)
    (hz : Torus.sumSq z.2 ≤ 7 / 8) :
    ringHeight (tubeInv z) = Torus.sumSq z.2 ∧ tubeMap (tubeInv z) = z := by
  obtain ⟨c, z⟩ := z
  have hz' := hz
  rw [← (consEquiv m).apply_symm_apply z, sumSq_consEquiv] at hz'
  set p := (consEquiv m).symm z with hp
  have hA : 1 / 16 ≤ 1 + p.1 := by nlinarith [sq_nonneg ‖p.2‖, sq_nonneg (p.1 + 15 / 16)]
  have hA0 : 0 < 1 + p.1 := lt_of_lt_of_le (by norm_num) hA
  have hs := Real.sq_sqrt hA0.le
  rw [Fin.sum_univ_two] at hc
  have e : (√(1 + p.1) * c 0) ^ 2 + (√(1 + p.1) * c 1) ^ 2 = 1 + p.1 := by
    linear_combination (c 0 ^ 2 + c 1 ^ 2) * hs + (1 + p.1) * hc
  constructor
  · simp only [ringHeight, tubeInv, ← hp, sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 16) hA,
      add_sub_cancel_left, e]
    rw [← (consEquiv m).apply_symm_apply z, sumSq_consEquiv, ← hp]
  · simp only [tubeMap, tubeInv, ← hp, sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 16) hA, e,
      invSqrt_of_le (by norm_num : (0 : ℝ) < 1 / 16) hA, add_sub_cancel_left, Prod.mk.eta]
    refine Prod.ext ?_ ((consEquiv m).apply_symm_apply z)
    funext k
    fin_cases k <;>
      simp [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hA0).ne']

/-- A point of the tube has its coordinates on the circle and gives back the point. -/
theorem tubeMap_spec {x : ℝ × ℝ × EuclideanSpace ℝ (Fin m)} (hx : ringHeight x ≤ 7 / 8) :
    (∑ k, (tubeMap x).1 k ^ 2 = 1) ∧ Torus.sumSq (tubeMap x).2 = ringHeight x ∧
      tubeInv (tubeMap x) = x := by
  simp only [ringHeight] at hx
  set R := (x.1 - 1) ^ 2 + x.2.1 ^ 2 with hRdef
  have hA : 1 / 16 ≤ R := by nlinarith [sq_nonneg ‖x.2.2‖, sq_nonneg (R - 1 / 16)]
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) hA
  have hs := Real.sq_sqrt hR.le
  have hs0 := (Real.sqrt_pos.2 hR).ne'
  refine ⟨?_, ?_, ?_⟩
  · simp only [tubeMap, ← hRdef, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      invSqrt_of_le (by norm_num : (0 : ℝ) < 1 / 16) hA, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_pow, inv_pow, hs]
    rw [← mul_add, ← hRdef, inv_mul_cancel₀ hR.ne']
  · simp only [tubeMap, ← hRdef, sumSq_consEquiv, ringHeight]
  · simp only [tubeInv, tubeMap, ← hRdef, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel,
      invSqrt_of_le (by norm_num : (0 : ℝ) < 1 / 16) hA,
      sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 16) hA, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul,
      add_sub_cancel, Prod.mk.eta]

/-- The squared length of the first coordinate at given scaled tube point and value. -/
def sideSq (σ : ℝ) (x : ℝ × ℝ × EuclideanSpace ℝ (Fin m)) (τ : ℝ) : ℝ :=
  (-σ * τ + sqrtExt (1 / 8) ((σ * τ) ^ 2 + 4 * (x.1 ^ 2 + x.2.1 ^ 2 + ‖x.2.2‖ ^ 2))) / 2

/-- The point of the side with given sphere, tube and value coordinates. -/
def sideInv (σ : ℝ) (z : Torus.DiscSpace (sideDims i) (m + 1)) :
    EuclideanSpace ℝ (Fin (i + 1)) × (ℝ × EuclideanSpace ℝ (Fin (m + 1))) :=
  let x := tubeInv (z.1 true, z.2.1)
  let S := sideSq σ x z.2.2
  (sqrtExt (1 / 8) S • (EuclideanSpace.equiv (Fin (i + 1)) ℝ).symm (z.1 false),
    invSqrt (1 / 8) S • (x.1, (headTail m).symm (x.2.1, x.2.2)))

/-- The scaled tube point of a point of the side. -/
def sideTube (y : EuclideanSpace ℝ (Fin (i + 1)) × (ℝ × EuclideanSpace ℝ (Fin (m + 1)))) :
    ℝ × ℝ × EuclideanSpace ℝ (Fin m) :=
  sqrtExt (1 / 8) (‖y.1‖ ^ 2) • (y.2.1, (headTail m y.2.2).1, (headTail m y.2.2).2)

/-- The sphere, tube and value coordinates of a point of the side. -/
def sideMap (σ : ℝ) (y : EuclideanSpace ℝ (Fin (i + 1)) × (ℝ × EuclideanSpace ℝ (Fin (m + 1)))) :
    Torus.DiscSpace (sideDims i) (m + 1) :=
  (fun b => Bool.rec (motive := fun b => Fin (sideDims i b + 1) → ℝ)
      (EuclideanSpace.equiv (Fin (i + 1)) ℝ (invSqrt (1 / 8) (‖y.1‖ ^ 2) • y.1))
      (tubeMap (sideTube y)).1 b,
    (tubeMap (sideTube y)).2, poleQuadratic σ y)

theorem contDiff_sideTube : ContDiff ℝ ∞ (sideTube (i := i) (m := m)) :=
  ((contDiff_sqrtExt (by norm_num)).comp (contDiff_fst.norm_sq ℝ)).smul
    (contDiff_snd.fst.prodMk (((headTail m).contDiff.comp contDiff_snd.snd).fst.prodMk
      ((headTail m).contDiff.comp contDiff_snd.snd).snd))

theorem contDiff_sideInv (σ : ℝ) : ContDiff ℝ ∞ (sideInv (i := i) (m := m) σ) := by
  have hp : ∀ b : Bool, ContDiff ℝ ∞ fun z : Torus.DiscSpace (sideDims i) (m + 1) => z.1 b :=
    fun b => (((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun b : Bool => Fin (sideDims i b + 1) → ℝ) b).comp
        (ContinuousLinearMap.fst ℝ _ ((Fin (m + 1) → ℝ) × ℝ))).contDiff (𝕜 := ℝ) :)
  have hx : ContDiff ℝ ∞ fun z : Torus.DiscSpace (sideDims i) (m + 1) =>
      tubeInv (z.1 true, z.2.1) :=
    contDiff_tubeInv.comp ((hp true).prodMk contDiff_snd.fst)
  have hS : ContDiff ℝ ∞ fun z : Torus.DiscSpace (sideDims i) (m + 1) =>
      sideSq σ (tubeInv (z.1 true, z.2.1)) z.2.2 :=
    ((contDiff_const.mul contDiff_snd.snd).add ((contDiff_sqrtExt (by norm_num)).comp
      (((contDiff_const.mul contDiff_snd.snd).pow 2).add (contDiff_const.mul
        (((hx.fst.pow 2).add (hx.snd.fst.pow 2)).add (hx.snd.snd.norm_sq ℝ)))))).div_const 2
  exact (((contDiff_sqrtExt (by norm_num)).comp hS).smul
    ((EuclideanSpace.equiv (Fin (i + 1)) ℝ).symm.contDiff.comp (hp false))).prodMk
      (((contDiff_invSqrt (by norm_num)).comp hS).smul
        (hx.fst.prodMk ((headTail m).symm.contDiff.comp (hx.snd.fst.prodMk hx.snd.snd))))

theorem contDiff_sideMap (σ : ℝ) : ContDiff ℝ ∞ (sideMap (i := i) (m := m) σ) := by
  have ht := contDiff_tubeMap.comp (contDiff_sideTube (i := i) (m := m))
  refine (contDiff_pi.2 fun b => ?_).prodMk (ht.snd.prodMk (contDiff_poleQuadratic σ))
  cases b
  · exact (EuclideanSpace.equiv (Fin (i + 1)) ℝ).contDiff.comp
      (((contDiff_invSqrt (by norm_num)).comp (contDiff_fst.norm_sq ℝ)).smul contDiff_fst)
  · exact ht.fst

variable {σ : ℝ}

/-- A point of the side from its coordinates. -/
theorem sideInv_spec (hσ : σ = 1 ∨ σ = -1) {z : Torus.DiscSpace (sideDims i) (m + 1)}
    (hz : z.1 ∈ Torus.sphereProd (sideDims i)) (hh : Torus.sumSq z.2.1 ≤ 7 / 8)
    (hτ : 2 / 5 ≤ -σ * z.2.2) :
    poleQuadratic σ (sideInv σ z) = z.2.2 ∧
      torusRegion (sideInv σ z) = flatHeight (tubeInv (z.1 true, z.2.1)) ∧
      sideTube (sideInv σ z) = tubeInv (z.1 true, z.2.1) ∧ sideMap σ (sideInv σ z) = z := by
  obtain ⟨-, htube⟩ := tubeInv_spec (z := (z.1 true, z.2.1)) (hz true) hh
  set x := tubeInv (z.1 true, z.2.1) with hxdef
  set ξ := (EuclideanSpace.equiv (Fin (i + 1)) ℝ).symm (z.1 false) with hξdef
  have hξ : ‖ξ‖ = 1 := by
    have h : ‖ξ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact (hz false : _)
    nlinarith [norm_nonneg ξ]
  set N := x.1 ^ 2 + x.2.1 ^ 2 + ‖x.2.2‖ ^ 2 with hNdef
  have hN : 0 ≤ N := by positivity
  have h8 : 1 / 8 ≤ (σ * z.2.2) ^ 2 + 4 * N := by nlinarith
  have hsq := Real.sq_sqrt (show 0 ≤ (σ * z.2.2) ^ 2 + 4 * N by linarith)
  set S := sideSq σ x z.2.2 with hSdef
  have hS' : S = (-σ * z.2.2 + √((σ * z.2.2) ^ 2 + 4 * N)) / 2 := by
    rw [hSdef, sideSq, sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 8) h8]
  have hS8 : 1 / 8 ≤ S := by
    rw [hS']; linarith [Real.sqrt_nonneg ((σ * z.2.2) ^ 2 + 4 * N)]
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) hS8
  have hrel : S ^ 2 + σ * z.2.2 * S = N := by
    rw [hS']; linear_combination hsq / 4
  set r := √S with hrdef
  have hr : 0 < r := Real.sqrt_pos.2 hS0
  have hr2 : r ^ 2 = S := Real.sq_sqrt hS0.le
  have he : sideInv σ z = (r • ξ, r⁻¹ • (x.1, (headTail m).symm (x.2.1, x.2.2))) := by
    simp only [sideInv, ← hxdef, ← hSdef, ← hξdef, hrdef,
      sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 8) hS8,
      invSqrt_of_le (by norm_num : (0 : ℝ) < 1 / 8) hS8]
  have hnorm : ‖r • ξ‖ = r := by rw [norm_smul, hξ, mul_one, Real.norm_of_nonneg hr.le]
  have hQ : poleQuadratic σ (sideInv σ z) = z.2.2 := by
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [he]
    simp only [poleQuadratic, Prod.smul_mk, smul_eq_mul, norm_sq_eq_headTail,
      ContinuousLinearEquiv.apply_symm_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      hξ, mul_one, hr2, inv_pow]
    have : -S + (S⁻¹ * x.1 ^ 2 + S⁻¹ * (x.2.1 ^ 2 + ‖x.2.2‖ ^ 2)) = σ * z.2.2 := by
      rw [← mul_add, ← add_assoc, ← hNdef, ← hrel]
      field_simp
      ring
    rw [this, ← mul_assoc, hσσ, one_mul]
  have htb : sideTube (sideInv σ z) = x := by
    rw [he, sideTube]
    simp only [hnorm, hr2, sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 8) hS8, Prod.smul_mk,
      smul_eq_mul, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul, ← hrdef,
      mul_inv_cancel₀ hr.ne', one_smul, ← mul_assoc, one_mul, Prod.mk.eta]
  refine ⟨hQ, ?_, htb, ?_⟩
  · rw [he, torusRegion, handleG]
    simp only [hnorm, Prod.smul_mk, smul_eq_mul, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      smul_smul, mul_inv_cancel₀ hr.ne', one_smul, ← mul_assoc, one_mul, Prod.mk.eta]
  · refine Prod.ext (funext fun b => ?_) (Prod.ext ?_ hQ)
    · cases b
      · show EuclideanSpace.equiv (Fin (i + 1)) ℝ
          (invSqrt (1 / 8) (‖(sideInv σ z).1‖ ^ 2) • (sideInv σ z).1) = z.1 false
        simp only [he, hnorm, hr2, invSqrt_of_le (by norm_num : (0 : ℝ) < 1 / 8) hS8, smul_smul,
          ← hrdef, inv_mul_cancel₀ hr.ne', one_smul]
        exact ContinuousLinearEquiv.apply_symm_apply _ _
      · show (tubeMap (sideTube (sideInv σ z))).1 = z.1 true
        rw [htb, htube]
    · show (tubeMap (sideTube (sideInv σ z))).2 = z.2.1
      rw [htb, htube]

/-- A point of the side has its coordinates on the spheres and gives back the point. -/
theorem sideMap_spec (hσ : σ = 1 ∨ σ = -1)
    {y : EuclideanSpace ℝ (Fin (i + 1)) × (ℝ × EuclideanSpace ℝ (Fin (m + 1)))}
    (hτ : 2 / 5 ≤ -σ * poleQuadratic σ y) (hh : ringHeight (sideTube y) ≤ 7 / 8) :
    (sideMap σ y).1 ∈ Torus.sphereProd (sideDims i) ∧
      Torus.sumSq (sideMap σ y).2.1 = ringHeight (sideTube y) ∧
      sideInv σ (sideMap σ y) = y := by
  obtain ⟨hc, hs, ht⟩ := tubeMap_spec hh
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set R := ‖y.1‖ ^ 2 with hRdef
  set B := y.2.1 ^ 2 + ‖y.2.2‖ ^ 2 with hBdef
  have hτ' : -σ * poleQuadratic σ y = R - B := by
    rw [poleQuadratic, ← mul_assoc, neg_mul, hσσ, hRdef, hBdef]; ring
  have hB0 : 0 ≤ B := by positivity
  have hR8 : 1 / 8 ≤ R := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR8
  have hsR : √R ^ 2 = R := Real.sq_sqrt hR0.le
  have hn : ‖y.1‖ = √R := (Real.sqrt_sq (norm_nonneg _)).symm
  refine ⟨fun b => ?_, hs, ?_⟩
  · cases b
    · show ∑ k, EuclideanSpace.equiv (Fin (i + 1)) ℝ (invSqrt (1 / 8) R • y.1) k ^ 2 = 1
      refine ((EuclideanSpace.real_norm_sq_eq (invSqrt (1 / 8) R • y.1)).symm.trans ?_ :)
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        invSqrt_of_le (by norm_num : (0 : ℝ) < 1 / 8) hR8, inv_pow, hsR, ← hRdef,
        inv_mul_cancel₀ hR0.ne']
    · exact hc
  have hx : sideTube y = (√R * y.2.1, √R * (headTail m y.2.2).1, √R • (headTail m y.2.2).2) := by
    simp only [sideTube, ← hRdef, sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 8) hR8,
      Prod.smul_mk, smul_eq_mul]
  have hS : sideSq σ (sideTube y) (poleQuadratic σ y) = R := by
    have hN : (σ * poleQuadratic σ y) ^ 2 + 4 * ((sideTube y).1 ^ 2 + (sideTube y).2.1 ^ 2 +
        ‖(sideTube y).2.2‖ ^ 2) = (R + B) ^ 2 := by
      rw [hx]
      simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg R), mul_pow, hsR]
      rw [show σ ^ 2 * poleQuadratic σ y ^ 2 = (-σ * poleQuadratic σ y) ^ 2 by ring, hτ', hBdef,
        norm_sq_eq_headTail]
      ring
    rw [sideSq, hN, sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 8) (by nlinarith),
      Real.sqrt_sq (by linarith), hτ']
    ring
  have hinv := mul_inv_cancel₀ (Real.sqrt_pos.2 hR0).ne'
  show (sqrtExt (1 / 8) (sideSq σ (tubeInv (tubeMap (sideTube y))) (poleQuadratic σ y)) •
      (EuclideanSpace.equiv (Fin (i + 1)) ℝ).symm
        (EuclideanSpace.equiv (Fin (i + 1)) ℝ (invSqrt (1 / 8) R • y.1)),
    invSqrt (1 / 8) (sideSq σ (tubeInv (tubeMap (sideTube y))) (poleQuadratic σ y)) •
      ((tubeInv (tubeMap (sideTube y))).1, (headTail m).symm
        ((tubeInv (tubeMap (sideTube y))).2.1, (tubeInv (tubeMap (sideTube y))).2.2))) = y
  rw [ht, hS, ContinuousLinearEquiv.symm_apply_apply,
    sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 8) hR8,
    invSqrt_of_le (by norm_num : (0 : ℝ) < 1 / 8) hR8, hx]
  refine Prod.ext ?_ ?_
  · simp only [smul_smul, hinv, one_smul]
  · have hp : ((√R * (headTail m y.2.2).1, √R • (headTail m y.2.2).2) :
        ℝ × EuclideanSpace ℝ (Fin m)) = √R • headTail m y.2.2 := rfl
    simp only [hp, map_smul, ContinuousLinearEquiv.symm_apply_apply, Prod.smul_mk, smul_eq_mul,
      smul_smul, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hR0).ne', one_mul, one_smul,
      Prod.mk.eta]

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- The flattened height as a function of the squared radius of the disc. -/
def flatValue (h : ℝ) : ℝ := Real.smoothTransition (16 * h - 2) * h - 1 / 2

/-- The straight path from the flattened height to the squared radius less `1/2`, on a disc. -/
def flatDiscPath {a : Bool → ℕ} (z : Torus.DiscSpace a (m + 1) × ℝ) : Fin (1 + 1) → ℝ :=
  ![(1 - z.2) * flatValue (Torus.sumSq z.1.2.1) + z.2 * (Torus.sumSq z.1.2.1 - 1 / 2), z.1.2.2]

theorem contDiff_flatDiscPath {a : Bool → ℕ} :
    ContDiff ℝ ∞ (flatDiscPath (m := m) (a := a)) := by
  have hy : ContDiff ℝ ∞ fun z : Torus.DiscSpace a (m + 1) × ℝ => Torus.sumSq z.1.2.1 :=
    Torus.contDiff_sumSq.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
  exact contDiff_pair
    (((contDiff_const.sub contDiff_snd).mul (((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul hy).sub contDiff_const)).mul hy).sub contDiff_const)).add
        (contDiff_snd.mul (hy.sub contDiff_const)))
    (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The path fits the strips of a handle. -/
theorem fitsHomotopy_flatDiscPath {a : Bool → ℕ}
    (P : StructuredSubset F E n (Torus.DiscSpace a (m + 1)))
    (hP : P.carrier = Torus.sphereProd a ×ˢ univ) (J : IntSimplex 0 0) :
    P.FitsHomotopy (flatDiscPath (m := m)) (Cuts.mk handleStrips J) (Cuts.mk handleStrips J) := by
  have hdisc : P.Fits (Torus.discFun (-(1 / 2)) 1) (Cuts.mk handleStrips J) := by
    refine Torus.fits_discFun P hP one_ne_zero (r := 3 / 4) (fun y hy h _ he => ?_) ?_
    · obtain ⟨-, h₂⟩ := hy 0
      change y 0 < 1 / 4 at h₂
      linarith
    · refine Fin.forall_fin_two.2 ⟨fun h h0 _ h2 => ?_, fun h h0 h1 _ => ?_⟩
      · change -(1 / 2) + 1 * h ≤ -(17 / 4) at h2
        linarith
      · change -(1 / 4) ≤ -(1 / 2) + 1 * h at h1
        linarith
  have hbig : ∀ (p : Icc (0 : ℝ) 1) (h : ℝ), 0 ≤ h →
      (1 - p.1) * flatValue h + p.1 * (h - 1 / 2) ≤ h - 1 / 2 ∧
      -(1 / 2) ≤ (1 - p.1) * flatValue h + p.1 * (h - 1 / 2) ∧
      (3 / 16 ≤ h → (1 - p.1) * flatValue h + p.1 * (h - 1 / 2) = h - 1 / 2) := by
    intro p h h0
    have hs0 := Real.smoothTransition.nonneg (16 * h - 2)
    have hs1 := Real.smoothTransition.le_one (16 * h - 2)
    refine ⟨?_, ?_, fun h3 => ?_⟩
    · unfold flatValue
      nlinarith [mul_le_mul_of_nonneg_right hs1 h0, p.2.1, p.2.2]
    · unfold flatValue
      nlinarith [mul_nonneg hs0 h0, p.2.1, p.2.2]
    · rw [flatValue, Real.smoothTransition.one_of_one_le (by linarith)]
      ring
  obtain ⟨⟨K, hKM, hK, hKbox⟩, hT⟩ := hdisc
  refine ⟨⟨Torus.sphereProd a ×ˢ (Metric.closedBall (0 : Fin (m + 1) → ℝ) 1 ×ˢ
      Icc ((Cuts.mk handleStrips J).left 1 0) ((Cuts.mk handleStrips J).right 1 0)),
      fun v hv => hP ▸ ⟨hv.1, mem_univ _⟩, (Torus.isCompact_sphereProd _).prod
        ((isCompact_closedBall _ _).prod isCompact_Icc), fun p v hv hv' => ?_⟩, fun p => ?_⟩
  · rw [Cuts.lerp_self] at hv'
    refine ⟨(hP ▸ hv : v ∈ Torus.sphereProd a ×ˢ univ).1, ?_, (hv' 1).1.le, (hv' 1).2.le⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    obtain ⟨-, h₂⟩ := hv' 0
    change (1 - p.1) * flatValue (Torus.sumSq v.2.1) + p.1 * (Torus.sumSq v.2.1 - 1 / 2) < 1 / 4
      at h₂
    have hh : Torus.sumSq v.2.1 ≤ 3 / 4 := by
      by_contra hlt
      rw [(hbig p _ (Torus.sumSq_nonneg _)).2.2 (by linarith)] at h₂
      linarith
    rw [Real.norm_eq_abs]
    refine abs_le_one_iff_mul_self_le_one.2 ?_
    have := Finset.single_le_sum (f := fun k => v.2.1 k ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ k)
    change v.2.1 k ^ 2 ≤ Torus.sumSq v.2.1 at this
    nlinarith
  · rw [Cuts.lerp_self]
    intro i' j v hv hbox hlo hhi w
    have hh0 := Torus.sumSq_nonneg v.2.1
    obtain ⟨hup, hlow, heq⟩ := hbig p _ hh0
    by_cases h3 : 3 / 16 < Torus.sumSq v.2.1
    · have hev : (fun x : Torus.DiscSpace a (m + 1) => flatDiscPath (x, p.1)) =ᶠ[𝓝 v]
          Torus.discFun (-(1 / 2)) 1 := by
        filter_upwards [(Torus.contDiff_sumSq.continuous.comp
          (continuous_fst.comp continuous_snd)).continuousAt.eventually (eventually_gt_nhds h3)]
          with x hx
        show ![(1 - p.1) * flatValue (Torus.sumSq x.2.1) + p.1 * (Torus.sumSq x.2.1 - 1 / 2),
          x.2.2] = ![-(1 / 2) + 1 * Torus.sumSq x.2.1, x.2.2]
        rw [(hbig p _ (Torus.sumSq_nonneg _)).2.2
          (le_of_lt (show 3 / 16 < Torus.sumSq x.2.1 from hx))]
        congr 1
        ring
      have ev := hev.self_of_nhds
      rw [hev.fderiv_eq]
      exact hT i' j v hv (ev ▸ hbox) (ev ▸ hlo) (ev ▸ hhi) w
    · -- near the centre only the second function matters
      obtain rfl : i' = 1 := by
        rcases i' with ⟨_ | _ | i', hi⟩
        · exfalso
          revert j
          show ∀ j : Fin 2, _
          refine Fin.forall_fin_two.2 ⟨fun _ h₂ => ?_, fun h₁ _ => ?_⟩
          · change (1 - p.1) * flatValue (Torus.sumSq v.2.1) +
              p.1 * (Torus.sumSq v.2.1 - 1 / 2) ≤ -(17 / 4) at h₂
            linarith
          · change -(1 / 4) ≤ (1 - p.1) * flatValue (Torus.sumSq v.2.1) +
              p.1 * (Torus.sumSq v.2.1 - 1 / 2) at h₁
            linarith
        · rfl
        · exact absurd hi (by omega)
      refine ⟨((0, (0, w 1)) : Torus.DiscSpace a (m + 1)), ?_, fun i'' hi'' => ?_⟩
      · rw [hP] at hv ⊢
        exact (Torus.mem_tangentSpace_sphereProd hv.1).2 fun _ =>
          Finset.sum_eq_zero fun _ _ => mul_zero _
      obtain rfl : i'' = 1 := le_antisymm (Fin.le_last i'') hi''
      have hc : ContDiff ℝ ∞ fun x : Torus.DiscSpace a (m + 1) => flatDiscPath (x, p.1) :=
        contDiff_flatDiscPath.comp (contDiff_id.prodMk contDiff_const)
      have hd := (hasFDerivAt_pi'.1 (hc.differentiable (by simp) v).hasFDerivAt 1).fderiv
      have e : fderiv ℝ (fun x : Torus.DiscSpace a (m + 1) => flatDiscPath (x, p.1) 1) v =
          (ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) ℝ).comp
            (ContinuousLinearMap.snd ℝ _ _) :=
        ((ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ ((b : Bool) → Fin (a b + 1) → ℝ) _)).fderiv
      exact DFunLike.congr_fun (hd.symm.trans e) (0, (0, w 1))

/-- **A disc cut by the flattened height is invertible.** -/
theorem invHor_cell_flatDisc (hC : IsSymmetricMonoidalComplete C) {a : Bool → ℕ}
    (hn : n = ∑ b, a b + (m + 1) + 1)
    (hQ : Torus.ClosedInvertible Z (Torus.withCircles a (m + 1)))
    (hM : Torus.MiddleInvertible Z a (m + 1))
    (P : StructuredSubset F E n (Torus.DiscSpace a (m + 1)))
    (hP : P.carrier = Torus.sphereProd a ×ˢ univ) (J : IntSimplex 0 0)
    (h : P.Fits (fun z => flatDiscPath (z, 0)) (Cuts.mk handleStrips J)) :
    InvHor C Z (P.cell _ (contDiff_flatDiscPath.comp (contDiff_id.prodMk contDiff_const)) _ h) := by
  have hh := fitsHomotopy_flatDiscPath P hP J
  refine (invHor_congr hC (P.piZero_mk_cell_eq_of_homotopy contDiff_flatDiscPath hh)).2 ?_
  let strips : IntSimplex 1 0 := IntSimplex.twoIntervals (-(19 / 4)) (-(17 / 4)) (-(1 / 4)) (1 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e1 : (fun z : Torus.DiscSpace a (m + 1) => flatDiscPath (z, (1 : ℝ))) =
      Torus.discFun (-(1 / 2)) 1 := by
    funext z
    show ![(1 - (1 : ℝ)) * flatValue (Torus.sumSq z.2.1) + 1 * (Torus.sumSq z.2.1 - 1 / 2),
      z.2.2] = ![-(1 / 2) + 1 * Torus.sumSq z.2.1, z.2.2]
    congr 1
    ring
  have hI : P.Fits (Torus.discFun (-(1 / 2)) 1) (Cuts.mk handleStrips J) := e1 ▸ hh.right
  have hfits : ∀ (I : Cuts 1 0), (I.right 0 0 ≤ -(17 / 4)) → (-(1 / 4) ≤ I.left 0 (1 : Fin 2)) →
      (I.right 0 (1 : Fin 2) ≤ 1 / 4) → P.Fits (Torus.discFun (-(1 / 2)) 1) I := by
    intro I h₀ h₁ h₂
    refine Torus.fits_discFun P hP one_ne_zero (r := 3 / 4) (fun y hy h _ he => ?_) ?_
    · have hy' : y 0 < I.right 0 (1 : Fin 2) := (hy 0).2
      linarith
    · refine Fin.forall_fin_two.2 ⟨fun h h0 _ h2 => ?_, fun h h0 h1 _ => ?_⟩
      · have := h2.trans h₀
        linarith
      · have := h₁.trans h1
        linarith
  have hI' : P.Fits (Torus.discFun (-(1 / 2)) 1) (Cuts.mk strips J) :=
    hfits _ le_rfl le_rfl (show (1 / 5 : ℝ) ≤ 1 / 4 by norm_num)
  rw [P.cell_congr (hf' := Torus.contDiff_discFun) hh.right hI e1 rfl]
  refine (invHor_congr hC (P.piZero_mk_cell_eq_of_cuts Torus.contDiff_discFun hI hI'
    (fun p y hy => ?_) fun p => (hfits _ ?_ ?_ ?_).2)).2
      (Torus.invHor_cell_disc hC hQ hM P hP hn one_pos _
        (show (-(17 / 4) : ℝ) < -(1 / 2) by norm_num) (fun x h₁ h₂ => ?_) hI')
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · obtain ⟨h₁, h₂⟩ := hy 0
      change (1 - p.1) * (-(19 / 4)) + p.1 * (-(19 / 4)) < y 0 at h₁
      change y 0 < (1 - p.1) * (1 / 4) + p.1 * (1 / 5) at h₂
      exact ⟨show (-(19 / 4) : ℝ) < y 0 by linarith,
        show y 0 < 1 / 4 by linarith [p.2.1]⟩
    · obtain ⟨h₁, h₂⟩ := hy 1
      change (1 - p.1) * J.a 0 _ + p.1 * J.a 0 _ < y 1 at h₁
      change y 1 < (1 - p.1) * J.b 0 _ + p.1 * J.b 0 _ at h₂
      exact ⟨show J.a 0 _ < y 1 by linarith, show y 1 < J.b 0 _ by linarith⟩
  · show (1 - p.1) * (-(17 / 4)) + p.1 * (-(17 / 4)) ≤ (-(17 / 4) : ℝ)
    linarith
  · show (-(1 / 4) : ℝ) ≤ (1 - p.1) * (-(1 / 4)) + p.1 * (-(1 / 4))
    linarith
  · show (1 - p.1) * (1 / 4) + p.1 * (1 / 5) ≤ (1 / 4 : ℝ)
    linarith [p.2.1]
  · change -(1 / 4) ≤ -(1 / 2) + 1 * x at h₁
    change -(1 / 2) + 1 * x ≤ 1 / 5 at h₂
    exact ⟨by linarith, by linarith⟩

/-- A clamp of the disc coordinates and the value into the chart of the side. -/
def sideClamp (σ : ℝ) (z : Torus.DiscSpace (sideDims i) (m + 1)) :
    Torus.DiscSpace (sideDims i) (m + 1) :=
  (z.1, √(4 / 5 / max (4 / 5) (Torus.sumSq z.2.1)) • z.2.1, -σ * max (9 / 20) (-σ * z.2.2))

/-- **The product side of a handle is invertible.** -/
theorem invHor_cell_torusSide (hC : IsSymmetricMonoidalComplete C) (hσ : σ = 1 ∨ σ = -1)
    (hn : n = i + m + 3)
    (hQ : Torus.ClosedInvertible Z (Torus.withCircles (sideDims i) (m + 1)))
    (hM : Torus.MiddleInvertible Z (sideDims i) (m + 1))
    {M : StructuredSubset F E n
      (EuclideanSpace ℝ (Fin (i + 1)) × (ℝ × EuclideanSpace ℝ (Fin (m + 1))))}
    (hM' : M.carrier = univ) {J : IntSimplex 0 0}
    (hJ : ∀ t ∈ Icc (J.a 0 (ExtSimplex.vertex 0)) (J.b 0 (ExtSimplex.vertex 0)),
      1 / 2 ≤ -σ * t)
    (h : M.Fits (fun y => ![torusRegion y, poleQuadratic σ y]) (Cuts.mk handleStrips J)) :
    InvHor C Z (M.cell _ (contDiff_pair contDiff_torusRegion (contDiff_poleQuadratic σ)) _ h) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsum : ∑ b, sideDims i b = 1 + i := Fintype.sum_bool _
  have hS : IsSubmanifold n (Torus.sphereProd (sideDims i) ×ˢ
      (univ : Set ((Fin (m + 1) → ℝ) × ℝ))) := by
    have := Torus.isSubmanifold_sphereProd (W := (Fin (m + 1) → ℝ) × ℝ) (sideDims i)
    rwa [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self, hsum,
      show 1 + i + (m + 1 + 1) = n by omega] at this
  have hsq : Continuous fun z : Torus.DiscSpace (sideDims i) (m + 1) => Torus.sumSq z.2.1 :=
    Torus.contDiff_sumSq.continuous.comp (continuous_fst.comp continuous_snd)
  have hval : Continuous fun z : Torus.DiscSpace (sideDims i) (m + 1) => -σ * z.2.2 :=
    continuous_const.mul (continuous_snd.comp continuous_snd)
  set O : Set (Torus.DiscSpace (sideDims i) (m + 1)) :=
    {z | Torus.sumSq z.2.1 < 7 / 8 ∧ 2 / 5 < -σ * z.2.2} with hOdef
  have hO : IsOpen O := (isOpen_lt hsq continuous_const).inter (isOpen_lt continuous_const hval)
  have hkM : MapsTo (sideInv σ) ((Torus.sphereProd (sideDims i) ×ˢ univ) ∩ O) M.carrier :=
    fun _ _ => StructuredSubset.mem_carrier hM' _
  have hgk : LeftInvOn (sideMap σ) (sideInv σ)
      ((Torus.sphereProd (sideDims i) ×ˢ univ) ∩ O) :=
    fun z hz => (sideInv_spec hσ hz.1.1 hz.2.1.le hz.2.2.le).2.2.2
  have hψc : Continuous (sideClamp (i := i) (m := m) σ) :=
    continuous_fst.prodMk (((Real.continuous_sqrt.comp (continuous_const.div₀
      (continuous_const.max hsq) fun z =>
        (lt_of_lt_of_le (by norm_num) (le_max_left _ _)).ne')).smul
        (continuous_fst.comp continuous_snd)).prodMk
          (continuous_const.mul (continuous_const.max hval)))
  have hψm : ∀ z ∈ Torus.sphereProd (sideDims i) ×ˢ (univ : Set ((Fin (m + 1) → ℝ) × ℝ)),
      sideClamp σ z ∈ (Torus.sphereProd (sideDims i) ×ˢ univ) ∩ O := fun z hz => by
    refine ⟨⟨hz.1, mem_univ _⟩, ?_, ?_⟩
    · have hm : 0 < max (4 / 5) (Torus.sumSq z.2.1) :=
        lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      simp only [sideClamp, Torus.sumSq_smul]
      rw [Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hm]
      nlinarith [le_max_right (4 / 5) (Torus.sumSq z.2.1)]
    · simp only [sideClamp]
      rw [← mul_assoc, neg_mul_neg, hσσ, one_mul]
      linarith [le_max_left (9 / 20) (-σ * z.2.2)]
  have hψt : ∀ z ∈ Torus.sphereProd (sideDims i) ×ˢ (univ : Set ((Fin (m + 1) → ℝ) × ℝ)),
      tangentSpace (Torus.sphereProd (sideDims i) ×ˢ (univ : Set ((Fin (m + 1) → ℝ) × ℝ)))
        (sideClamp σ z) = tangentSpace (Torus.sphereProd (sideDims i) ×ˢ univ) z := fun z hz => by
    ext u
    exact (Torus.mem_tangentSpace_sphereProd (z := sideClamp σ z) hz.1).trans
      (Torus.mem_tangentSpace_sphereProd (z := z) hz.1).symm
  set P := M.pullChart hS (contDiff_sideInv σ) (contDiff_sideMap σ) hO hkM hgk hψc hψm hψt
  have hP' : P.Fits (fun z => flatDiscPath (z, 0)) (Cuts.mk handleStrips J) :=
    (fitsHomotopy_flatDiscPath P rfl J).left
  have hbound : ∀ x : ℝ × ℝ × EuclideanSpace ℝ (Fin m), flatHeight x < 1 / 4 →
      ringHeight x ≤ 3 / 4 := fun x hx => by
    by_contra hlt
    rw [flatHeight_eq (by linarith)] at hx
    linarith
  have htube : Continuous fun y : EuclideanSpace ℝ (Fin (i + 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (m + 1))) => ringHeight (sideTube y) :=
    contDiff_ringHeight.continuous.comp contDiff_sideTube.continuous
  have hQc : Continuous fun y : EuclideanSpace ℝ (Fin (i + 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (m + 1))) => -σ * poleQuadratic σ y :=
    continuous_const.mul (contDiff_poleQuadratic σ).continuous
  have hreg : ∀ y : EuclideanSpace ℝ (Fin (i + 1)) × (ℝ × EuclideanSpace ℝ (Fin (m + 1))),
      2 / 5 ≤ -σ * poleQuadratic σ y → torusRegion y = flatHeight (sideTube y) := fun y hy => by
    have hR : 1 / 8 ≤ ‖y.1‖ ^ 2 := by
      have e : -σ * poleQuadratic σ y = ‖y.1‖ ^ 2 - (y.2.1 ^ 2 + ‖y.2.2‖ ^ 2) := by
        rw [poleQuadratic, ← mul_assoc, neg_mul, hσσ]; ring
      nlinarith [sq_nonneg y.2.1, sq_nonneg ‖y.2.2‖]
    simp only [torusRegion, handleG, sideTube, sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 8) hR,
      Real.sqrt_sq (norm_nonneg y.1), Prod.smul_mk, smul_eq_mul]
    rfl
  refine (invHor_congr hC ((M.piZero_mk_cell_pullChart hS (contDiff_sideInv σ) (contDiff_sideMap σ)
    hO hkM hgk hψc hψm hψt (O₁ := {z | Torus.sumSq z.2.1 < 4 / 5 ∧ 9 / 20 < -σ * z.2.2})
    ((isOpen_lt hsq continuous_const).inter (isOpen_lt continuous_const hval)) ?_
    (O₂ := {y | ringHeight (sideTube y) < 4 / 5 ∧ 9 / 20 < -σ * poleQuadratic σ y})
    ((isOpen_lt htube continuous_const).inter (isOpen_lt continuous_const hQc)) ?_ ?_ ?_
    (contDiff_pair contDiff_torusRegion (contDiff_poleQuadratic σ))
    (contDiff_flatDiscPath.comp (contDiff_id.prodMk contDiff_const)) ?_
    (K₁ := {z | Torus.sumSq z.2.1 ≤ 3 / 4 ∧ 1 / 2 ≤ -σ * z.2.2})
    ((isClosed_le hsq continuous_const).inter (isClosed_le continuous_const hval))
    (fun z hz => ⟨hz.1.trans_lt (by norm_num), lt_of_lt_of_le (by norm_num) hz.2⟩) ?_
    (K₂ := {y | ringHeight (sideTube y) ≤ 3 / 4 ∧ 1 / 2 ≤ -σ * poleQuadratic σ y})
    ((isClosed_le htube continuous_const).inter (isClosed_le continuous_const hQc))
    (fun y hy => ⟨hy.1.trans_lt (by norm_num), lt_of_lt_of_le (by norm_num) hy.2⟩) ?_
    h hP').symm)).2 (invHor_cell_flatDisc hC (by omega) hQ hM P rfl J hP')
  · intro z hz
    obtain ⟨h₁, h₂⟩ := hz.2
    simp only [sideClamp, id, max_eq_left h₁.le, max_eq_right h₂.le,
      div_self (show (4 / 5 : ℝ) ≠ 0 by norm_num), Real.sqrt_one, one_smul]
    rw [← mul_assoc, neg_mul_neg, hσσ, one_mul]
  · intro z hz
    obtain ⟨h₁, h₂⟩ := hz.2
    obtain ⟨e₁, -, e₃, -⟩ := sideInv_spec hσ hz.1.1 (by linarith) (by linarith)
    refine ⟨StructuredSubset.mem_carrier hM' _, ?_, by rwa [e₁]⟩
    rw [e₃, (tubeInv_spec (z := (z.1 true, z.2.1)) (hz.1.1 true) (by linarith)).1]
    exact h₁
  · intro y hy
    obtain ⟨h₁, h₂⟩ := hy.2
    obtain ⟨e₁, e₂, -⟩ := sideMap_spec hσ (y := y) (by linarith) (by linarith)
    exact ⟨⟨e₁, mem_univ _⟩, by rwa [e₂], h₂⟩
  · intro y hy
    obtain ⟨h₁, h₂⟩ := hy.2
    exact (sideMap_spec hσ (y := y) (by linarith) (by linarith)).2.2
  · intro z hz
    obtain ⟨h₁, h₂⟩ := hz.2
    obtain ⟨e₁, e₂, -, -⟩ := sideInv_spec hσ hz.1.1 (by linarith) (by linarith)
    show ![torusRegion (sideInv σ z), poleQuadratic σ (sideInv σ z)] = flatDiscPath (z, 0)
    rw [e₁, e₂]
    have hr := (tubeInv_spec (z := (z.1 true, z.2.1)) (hz.1.1 true) (by linarith)).1
    simp [flatDiscPath, flatValue, flatHeight, hr]
  · intro z hz hb
    obtain ⟨-, h₂⟩ := hb 0
    obtain ⟨h₃, h₄⟩ := hb 1
    change (1 - (0 : ℝ)) * flatValue (Torus.sumSq z.2.1) + 0 * (Torus.sumSq z.2.1 - 1 / 2) < 1 / 4
      at h₂
    refine ⟨?_, hJ _ ⟨le_of_lt h₃, le_of_lt h₄⟩⟩
    by_contra hlt
    rw [flatValue, Real.smoothTransition.one_of_one_le (by linarith)] at h₂
    linarith
  · intro y _ hb
    obtain ⟨-, h₂⟩ := hb 0
    obtain ⟨h₃, h₄⟩ := hb 1
    change torusRegion y < 1 / 4 at h₂
    have hτ : 1 / 2 ≤ -σ * poleQuadratic σ y := hJ _ ⟨le_of_lt h₃, le_of_lt h₄⟩
    exact ⟨hbound _ (by rwa [← hreg y (by linarith)]), hτ⟩

end HigherBord.TorusHandle
