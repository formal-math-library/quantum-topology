/-
Adapted charts of the three-sphere for pieces cut out by maxima of linear forms.
-/
import Canon.Casson.Heegaard
import Canon.Lemmas.Manifold.Orientation.Sphere
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Adapted charts from linear forms

Near a point of the three-sphere let two pieces be the sets where the larger of two linear forms
`q` is at most, and at least, the larger of two linear forms `p`, and suppose that every
difference `q - p` increases in one direction `e`.  Then the common surface is a graph over a
plane transverse to `e`, of a function built from affine functions by maxima and minima.  This
function is smoothed by an amount that grows linearly with the distance below the graph; the
result is a chart adapted to the pieces, smooth on the open lower half space, although the
surface itself may have corners.

## Main results

* `Casson.exists_isDiscChart_of_forms`: the chart.
-/

noncomputable section

open Set Filter Topology Metric Module
open Casson.IsCassonOrientation (IsDiscChart)
open scoped Manifold ContDiff

namespace Casson

namespace ChartOfForms

/-- The smoothed maximum of two numbers, with parameter `s`; at `s = 0` it is the maximum. -/
def smoothMax (a b s : ℝ) : ℝ := (a + b + √((a - b) ^ 2 + s ^ 2)) / 2

/-- The smoothed minimum of two numbers, with parameter `s`; at `s = 0` it is the minimum. -/
def smoothMin (a b s : ℝ) : ℝ := (a + b - √((a - b) ^ 2 + s ^ 2)) / 2

/-- Without smoothing the smoothed maximum is the maximum. -/
theorem smoothMax_zero (a b : ℝ) : smoothMax a b 0 = max a b := by
  rw [smoothMax, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]
    ring

/-- Without smoothing the smoothed minimum is the minimum. -/
theorem smoothMin_zero (a b : ℝ) : smoothMin a b 0 = min a b := by
  rw [smoothMin, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
    ring

/-- The length of a vector of the plane is Lipschitz in each coordinate. -/
theorem abs_sqrt_sub_sqrt_le (d d' s s' : ℝ) :
    |√(d ^ 2 + s ^ 2) - √(d' ^ 2 + s' ^ 2)| ≤ |d - d'| + |s - s'| := by
  have key : ∀ d d' s s' : ℝ,
      √(d ^ 2 + s ^ 2) - √(d' ^ 2 + s' ^ 2) ≤ |d - d'| + |s - s'| := fun d d' s s' => by
    have hn : 0 ≤ √(d' ^ 2 + s' ^ 2) := Real.sqrt_nonneg _
    have hd : |d'| ≤ √(d' ^ 2 + s' ^ 2) := Real.abs_le_sqrt (by nlinarith)
    have hs : |s'| ≤ √(d' ^ 2 + s' ^ 2) := Real.abs_le_sqrt (by nlinarith)
    rw [sub_le_iff_le_add, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq : √(d' ^ 2 + s' ^ 2) ^ 2 = d' ^ 2 + s' ^ 2 := Real.sq_sqrt (by positivity)
    have h1 : |d| ≤ |d'| + |d - d'| := by
      calc |d| = |d' + (d - d')| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have h2 : |s| ≤ |s'| + |s - s'| := by
      calc |s| = |s' + (s - s')| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    nlinarith [abs_nonneg (d - d'), abs_nonneg (s - s'), abs_nonneg d, abs_nonneg s, sq_abs d,
      sq_abs s, sq_abs d', sq_abs s']
  exact abs_sub_le_iff.2 ⟨key d d' s s',
    (key d' d s' s).trans_eq (by rw [abs_sub_comm d', abs_sub_comm s'])⟩

/-- A value of a function built from four numbers by a smoothed minimum of two smoothed maxima. -/
def smoothing (a b c d s : ℝ) : ℝ := smoothMin (smoothMax a b s) (smoothMax c d s) s

/-- The smoothed value moves by at most three halves of the change of the parameter. -/
theorem abs_smoothing_sub_le (a b c d s s' : ℝ) :
    |smoothing a b c d s - smoothing a b c d s'| ≤ 3 / 2 * |s - s'| := by
  have hmax : ∀ a b, |smoothMax a b s - smoothMax a b s'| ≤ |s - s'| / 2 := fun a b => by
    have h := abs_le.1 (abs_sqrt_sub_sqrt_le (a - b) (a - b) s s')
    rw [sub_self, abs_zero, zero_add] at h
    rw [abs_le]
    constructor <;> unfold smoothMax <;> linarith [h.1, h.2]
  have hA := abs_le.1 (hmax a b)
  have hB := abs_le.1 (hmax c d)
  unfold smoothing
  generalize smoothMax a b s = A at hA
  generalize smoothMax a b s' = A' at hA
  generalize smoothMax c d s = B at hB
  generalize smoothMax c d s' = B' at hB
  have h := abs_le.1 (abs_sqrt_sub_sqrt_le (A - B) (A' - B') s s')
  have hd : |(A - B) - (A' - B')| ≤ |s - s'| := abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_le]
  constructor <;> unfold smoothMin <;> linarith [h.1, h.2]

/-- Without smoothing the value is the minimum of the two maxima. -/
theorem smoothing_zero (a b c d : ℝ) : smoothing a b c d 0 = min (max a b) (max c d) := by
  simp [smoothing, smoothMax_zero, smoothMin_zero]

/-- The parameter of smoothing: a quarter of the height below zero. -/
def bend (t : ℝ) : ℝ := min t 0 / 4

/-- The bounded coordinate `s / √(1 + s²)`. -/
def squash (s : ℝ) : ℝ := s / √(1 + s ^ 2)

/-- The derivative of the bounded coordinate. -/
theorem hasDerivAt_squash (s : ℝ) : HasDerivAt squash ((√(1 + s ^ 2) ^ 3)⁻¹) s := by
  have h0 : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have h := (hasDerivAt_id s).div (((hasDerivAt_pow 2 s).const_add 1).sqrt h0.ne')
    (Real.sqrt_ne_zero'.2 h0)
  refine (show HasDerivAt squash _ s from h).congr_deriv ?_
  have hr : √(1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt h0.le
  have hne : √(1 + s ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 h0
  simp only [id_eq, Nat.cast_ofNat]
  field_simp
  linear_combination hr

/-- The bounded coordinate is strictly increasing. -/
theorem strictMono_squash : StrictMono squash :=
  strictMono_of_hasDerivAt_pos hasDerivAt_squash fun s => by positivity

/-- The bounded coordinate is continuous. -/
theorem continuous_squash : Continuous squash :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_squash s).continuousAt

/-- The bounded coordinate has absolute value less than one. -/
theorem abs_squash_lt (s : ℝ) : |squash s| < 1 := by
  rw [squash, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_lt_one (by positivity),
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)

/-- A map of the line which is continuous and strictly increasing, scaled, is an open embedding. -/
theorem isOpenEmbedding_squash {r : ℝ} (hr : 0 < r) :
    IsOpenEmbedding fun s => r * squash s := by
  have hm : StrictMono fun s => r * squash s := fun s t h =>
    mul_lt_mul_of_pos_left (strictMono_squash h) hr
  have hc : Continuous fun s => r * squash s := continuous_const.mul continuous_squash
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc hm.injective ?_
  refine (isOpenMap_iff_nhds_le).2 fun s => ?_
  refine le_map fun U hU => ?_
  obtain ⟨a, b, ⟨hsa, hsb⟩, hU'⟩ := mem_nhds_iff_exists_Ioo_subset.1 hU
  have hab : a < b := hsa.trans hsb
  have : (fun s => r * squash s) '' Ioo a b = Ioo (r * squash a) (r * squash b) := by
    refine Subset.antisymm ?_ (intermediate_value_Ioo hab.le hc.continuousOn)
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨hm hs.1, hm hs.2⟩
  refine mem_of_superset ?_ (image_mono hU')
  rw [this]
  exact Ioo_mem_nhds (hm hsa) (hm hsb)

/-- A continuous function of the height which increases at a rate bounded below, over every point
of a space, gives a homeomorphism of the product of the space with the line. -/
theorem exists_homeomorph_fibrewise {Y : Type*} [TopologicalSpace Y] (h : Y × ℝ → ℝ)
    (hc : Continuous h) {κ : ℝ} (hκ : 0 < κ)
    (hrate : ∀ y t t', t ≤ t' → κ * (t' - t) ≤ h (y, t') - h (y, t)) :
    ∃ Φ : Y × ℝ ≃ₜ Y × ℝ, ∀ p, Φ p = (p.1, h p) := by
  have hmono : ∀ y, StrictMono fun t => h (y, t) := fun y t t' hlt => by
    have := hrate y t t' hlt.le
    nlinarith
  have hsurj : ∀ y τ, ∃ t, h (y, t) = τ := fun y τ => by
    set T := |τ - h (y, 0)| / κ with hT
    have hT0 : 0 ≤ T := by positivity
    have e : κ * T = |τ - h (y, 0)| := mul_div_cancel₀ _ hκ.ne'
    have h1 := hrate y 0 T hT0
    have h2 := hrate y (-T) 0 (by linarith)
    have h3 := abs_le.1 (le_refl |τ - h (y, 0)|)
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show -T ≤ T by linarith)
      ((hc.comp (continuous_const.prodMk continuous_id)).continuousOn)
      (show τ ∈ Icc (h (y, -T)) (h (y, T)) from ⟨by linarith, by linarith⟩)
    exact ⟨t, ht⟩
  choose k hk using hsurj
  have hkc : Continuous fun p : Y × ℝ => k p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun p => dist_nonneg) (g := fun p =>
      |p.2 - h (p.1, k p₀.1 p₀.2)| / κ) (fun p => ?_) ?_
    · rw [Real.dist_eq, le_div_iff₀ hκ]
      rcases le_total (k p.1 p.2) (k p₀.1 p₀.2) with hle | hle
      · have := hrate p.1 _ _ hle
        rw [hk] at this
        rw [abs_of_nonpos (sub_nonpos.2 hle), abs_of_nonpos (by nlinarith)]
        linarith
      · have := hrate p.1 _ _ hle
        rw [hk] at this
        rw [abs_of_nonneg (sub_nonneg.2 hle), abs_of_nonneg (by nlinarith)]
        linarith
    · have : Continuous fun p : Y × ℝ => |p.2 - h (p.1, k p₀.1 p₀.2)| / κ :=
        ((continuous_snd.sub (hc.comp (continuous_fst.prodMk continuous_const))).abs).div_const κ
      simpa [hk] using this.tendsto p₀
  exact ⟨{ toFun := fun p => (p.1, h p)
           invFun := fun p => (p.1, k p.1 p.2)
           left_inv := fun p => Prod.ext rfl ((hmono p.1).injective (hk p.1 (h p)))
           right_inv := fun p => Prod.ext rfl (hk p.1 p.2)
           continuous_toFun := continuous_fst.prodMk hc
           continuous_invFun := continuous_fst.prodMk hkc }, fun p => rfl⟩

/-- Under the hypotheses on the forms, the point and the vector are part of a basis of positive
determinant, as its first and last members. -/
theorem exists_basis_of_forms {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (q₁ q₂ p₁ p₂ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ) (e : EuclideanSpace ℝ (Fin 4))
    (h11 : p₁ e < q₁ e) (h21 : p₂ e < q₁ e) (h12 : p₁ e < q₂ e) (h22 : p₂ e < q₂ e)
    (hx : max (q₁ x) (q₂ x) = max (p₁ x) (p₂ x)) :
    ∃ B : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)),
      B 0 = x ∧ B 3 = e ∧ 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det B := by
  have hxe : LinearIndependent ℝ ![(x : EuclideanSpace ℝ (Fin 4)), e] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have key : ∀ (q p : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ),
        s * (q x - p x) + t * (q e - p e) = 0 := fun q p => by
      have h1 := congrArg q hst
      have h2 := congrArg p hst
      simp only [map_add, map_smul, smul_eq_mul, map_zero] at h1 h2
      linarith
    obtain ⟨q, p, hqp, hpos⟩ : ∃ q p : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ,
        q x = p x ∧ p e < q e := by
      rcases max_choice (q₁ x) (q₂ x) with hq | hq <;>
      rcases max_choice (p₁ x) (p₂ x) with hp | hp <;> rw [hq, hp] at hx
      exacts [⟨q₁, p₁, hx, h11⟩, ⟨q₁, p₂, hx, h21⟩, ⟨q₂, p₁, hx, h12⟩, ⟨q₂, p₂, hx, h22⟩]
    have ht : t = 0 := by
      have := key q p
      rw [hqp, sub_self, mul_zero, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_right (by linarith)
    refine ⟨?_, ht⟩
    rw [ht, zero_smul, add_zero] at hst
    exact (smul_eq_zero.1 hst).resolve_right (ne_of_mem_sphere x.2 one_ne_zero)
  obtain ⟨u, hu⟩ := exists_linearIndependent_snoc_of_lt_finrank hxe
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  obtain ⟨w, hw⟩ := exists_linearIndependent_snoc_of_lt_finrank hu
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  have h4 := hw.comp ![(0 : Fin 4), 2, 3, 1] (by decide)
  let B₀ : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    basisOfLinearIndependentOfCardEqFinrank h4 (by rw [finrank_euclideanSpace_fin]; rfl)
  have h0 : B₀ 0 = x := by
    simp only [B₀, coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  have h3 : B₀ 3 = e := by
    simp only [B₀, coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  have hne : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det B₀ ≠ 0 :=
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.isUnit_det B₀).ne_zero
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨B₀.unitsSMul (Function.update 1 1 (-1)), ?_, ?_, ?_⟩
    · rw [Basis.unitsSMul_apply, Function.update_of_ne (by decide), Pi.one_apply, one_smul, h0]
    · rw [Basis.unitsSMul_apply, Function.update_of_ne (by decide), Pi.one_apply, one_smul, h3]
    · have : (B₀.unitsSMul (Function.update 1 1 (-1)) : Fin 4 → EuclideanSpace ℝ (Fin 4)) =
          Function.update B₀ 1 ((-1 : ℝ) • B₀ 1) := by
        funext i
        rw [Basis.unitsSMul_apply]
        by_cases hi : i = 1
        · subst hi
          rw [Function.update_self, Function.update_self]
          rfl
        · rw [Function.update_of_ne hi, Function.update_of_ne hi, Pi.one_apply, one_smul]
      rw [this, AlternatingMap.map_update_smul, Function.update_eq_self]
      simp only [smul_eq_mul]
      linarith
  · exact ⟨B₀, h0, h3, hpos⟩

/-- The central projection to the sphere of the affine hyperplane of first coordinate one is an
open embedding. -/
theorem isOpenEmbedding_centralProjection (B : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (N : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4))
    (hN : ∀ u, N u = B 0 + u.1 • B 1 + u.2.1 • B 2 + u.2.2 • B 3)
    (nrm : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hn : ∀ u, (nrm u : EuclideanSpace ℝ (Fin 4)) = ‖N u‖⁻¹ • N u) : IsOpenEmbedding nrm := by
  have hrN : ∀ u, B.repr (N u) 0 = 1 ∧ B.repr (N u) 1 = u.1 ∧ B.repr (N u) 2 = u.2.1 ∧
      B.repr (N u) 3 = u.2.2 := fun u => by simp [hN]
  have hNne : ∀ u, N u ≠ 0 := fun u h => by simpa [h] using (hrN u).1
  have hNc : Continuous N := by
    rw [funext hN]
    fun_prop
  have hnrmc : Continuous nrm := by
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    exact ((hNc.norm.inv₀ fun u => norm_ne_zero_iff.2 (hNne u)).smul hNc).congr fun u => (hn u).symm
  have hrc : ∀ i, Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      B.repr (y : EuclideanSpace ℝ (Fin 4)) i := fun i =>
    ((Finsupp.lapply i).comp B.repr.toLinearMap).continuous_of_finiteDimensional.comp
      continuous_subtype_val
  let V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    {y | 0 < B.repr (y : EuclideanSpace ℝ (Fin 4)) 0}
  have hVmem : ∀ u, nrm u ∈ V := fun u => by
    show 0 < B.repr (nrm u : EuclideanSpace ℝ (Fin 4)) 0
    rw [hn, map_smul, Finsupp.smul_apply, smul_eq_mul, (hrN u).1, mul_one]
    exact inv_pos.2 (norm_pos_iff.2 (hNne u))
  let inv : V → ℝ × ℝ × ℝ := fun y =>
    (B.repr (y.1 : EuclideanSpace ℝ (Fin 4)) 1 / B.repr (y.1 : EuclideanSpace ℝ (Fin 4)) 0,
      B.repr (y.1 : EuclideanSpace ℝ (Fin 4)) 2 / B.repr (y.1 : EuclideanSpace ℝ (Fin 4)) 0,
      B.repr (y.1 : EuclideanSpace ℝ (Fin 4)) 3 / B.repr (y.1 : EuclideanSpace ℝ (Fin 4)) 0)
  have hpos : ∀ y : V, 0 < B.repr (y.1 : EuclideanSpace ℝ (Fin 4)) 0 := fun y => y.2
  have hNinv : ∀ y : V, N (inv y) =
      (B.repr (y.1 : EuclideanSpace ℝ (Fin 4)) 0)⁻¹ • (y.1 : EuclideanSpace ℝ (Fin 4)) := by
    intro y
    have h0 := (hpos y).ne'
    apply B.repr.injective
    ext i
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        (hrN _).1, (hrN _).2.1, (hrN _).2.2.1, (hrN _).2.2.2, inv] <;>
      field_simp
  let h : ℝ × ℝ × ℝ ≃ₜ V :=
    { toFun := fun u => ⟨nrm u, hVmem u⟩
      invFun := inv
      left_inv := fun u => by
        have hne := norm_ne_zero_iff.2 (hNne u)
        ext <;> simp [inv, hn, map_smul, hrN] <;> field_simp
      right_inv := fun y => by
        refine Subtype.ext (Subtype.ext ?_)
        show (nrm (inv y) : EuclideanSpace ℝ (Fin 4)) = _
        rw [hn, hNinv, norm_smul, norm_eq_of_mem_sphere y.1, mul_one,
          Real.norm_of_nonneg (inv_pos.2 (hpos y)).le, inv_inv, smul_smul,
          mul_inv_cancel₀ (hpos y).ne', one_smul]
      continuous_toFun := hnrmc.subtype_mk _
      continuous_invFun := by
        refine (Continuous.div ?_ ?_ fun y => (hpos y).ne').prodMk
          ((Continuous.div ?_ ?_ fun y => (hpos y).ne').prodMk
            (Continuous.div ?_ ?_ fun y => (hpos y).ne')) <;>
          exact (hrc _).comp continuous_subtype_val }
  exact (isOpen_lt continuous_const (hrc 0)).isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

/-- The determinant, in a basis, of the value and the partial derivatives of a central
projection of a graph. -/
theorem det_centralProjection {V : Type*} [AddCommGroup V] [Module ℝ V] (B : Basis (Fin 4) ℝ V)
    (N : V) (d : Fin 3 → V) (c A A' h P P' : ℝ) (δ a : Fin 3 → ℝ)
    (hN : N = B 0 + A • B 1 + A' • B 2 + h • B 3) (h0 : d 0 = P • B 1 + δ 0 • B 3)
    (h1 : d 1 = P' • B 2 + δ 1 • B 3) (h2 : d 2 = δ 2 • B 3) :
    B.det (Fin.cons (c • N) fun j => c • d j + a j • N) = c ^ 4 * (P * P' * δ 2) := by
  let cf : Matrix (Fin 4) (Fin 4) ℝ :=
    !![c, c * A, c * A', c * h;
      a 0, c * P + a 0 * A, a 0 * A', c * δ 0 + a 0 * h;
      a 1, a 1 * A, c * P' + a 1 * A', c * δ 1 + a 1 * h;
      a 2, a 2 * A, a 2 * A', c * δ 2 + a 2 * h]
  have : (B.toMatrix (Fin.cons (c • N) fun j => c • d j + a j • N)).transpose = cf := by
    have e : (Fin.cons (c • N) fun j => c • d j + a j • N : Fin 4 → V) =
        ![c • N, c • d 0 + a 0 • N, c • d 1 + a 1 • N, c • d 2 + a 2 • N] := by
      funext i
      refine Fin.cases rfl (fun k => ?_) i
      fin_cases k <;> rfl
    rw [e]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cf, Basis.toMatrix_apply, hN, h0, h1, h2]
  rw [Basis.det_apply, ← Matrix.det_transpose, this]
  simp [cf, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

end ChartOfForms

open ChartOfForms

/-- **Adapted charts from linear forms.**  If near a point `x` of the three-sphere the pieces
`H₁`, `H₂` are the sets where `max q₁ q₂` is at most, and at least, `max p₁ p₂`, the two maxima
agree at `x`, and every difference `qⱼ - pᵢ` is positive on a vector `e`, then an adapted chart
goes through `x`. -/
theorem exists_isDiscChart_of_forms
    {H₁ H₂ W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hW : W ∈ 𝓝 x)
    (q₁ q₂ p₁ p₂ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ) (e : EuclideanSpace ℝ (Fin 4))
    (h11 : p₁ e < q₁ e) (h21 : p₂ e < q₁ e) (h12 : p₁ e < q₂ e) (h22 : p₂ e < q₂ e)
    (hx : max (q₁ x) (q₂ x) = max (p₁ x) (p₂ x))
    (hH : ∀ y ∈ W, (y ∈ H₁ ↔ max (q₁ y) (q₂ y) ≤ max (p₁ y) (p₂ y)) ∧
      (y ∈ H₂ ↔ max (p₁ y) (p₂ y) ≤ max (q₁ y) (q₂ y))) :
    ∃ χ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsDiscChart (Manifold.sphereOrientation 3) H₁ H₂ χ ∧ x ∈ range χ := by
  obtain ⟨B, hBx, hBe, hBdet⟩ := exists_basis_of_forms q₁ q₂ p₁ p₂ e h11 h21 h12 h22 hx
  -- the graph
  let T : (EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ) → (EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ) →
      ℝ → ℝ → ℝ := fun q p a b =>
    -((q - p) ((x : EuclideanSpace ℝ (Fin 4)) + a • B 1 + b • B 2)) / (q - p) e
  let N : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun u =>
    (x : EuclideanSpace ℝ (Fin 4)) + u.1 • B 1 + u.2.1 • B 2 + u.2.2 • e
  have hT : ∀ (q p : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ), p e < q e → ∀ u,
      (q (N u) ≤ p (N u) ↔ u.2.2 ≤ T q p u.1 u.2.1) ∧
      (p (N u) ≤ q (N u) ↔ T q p u.1 u.2.1 ≤ u.2.2) := by
    intro q p hqp u
    have hd : 0 < (q - p) e := by simpa using hqp
    simp only [T, N, map_add, map_smul, LinearMap.sub_apply, smul_eq_mul] at hd ⊢
    rw [le_div_iff₀ hd, div_le_iff₀ hd]
    constructor <;> constructor <;> intro h <;> nlinarith
  let F : ℝ → ℝ → ℝ → ℝ := fun a b s =>
    smoothing (T q₁ p₁ a b) (T q₁ p₂ a b) (T q₂ p₁ a b) (T q₂ p₂ a b) s
  have hle : ∀ u, (max (q₁ (N u)) (q₂ (N u)) ≤ max (p₁ (N u)) (p₂ (N u)) ↔
      u.2.2 ≤ F u.1 u.2.1 0) ∧ (max (p₁ (N u)) (p₂ (N u)) ≤ max (q₁ (N u)) (q₂ (N u)) ↔
      F u.1 u.2.1 0 ≤ u.2.2) := by
    intro u
    constructor
    · rw [max_le_iff, le_max_iff, le_max_iff, (hT _ _ h11 u).1, (hT _ _ h21 u).1, (hT _ _ h12 u).1,
        (hT _ _ h22 u).1]
      simp only [F, smoothing_zero, le_min_iff, le_max_iff]
    · rw [le_max_iff, max_le_iff, max_le_iff, (hT _ _ h11 u).2, (hT _ _ h21 u).2, (hT _ _ h12 u).2,
        (hT _ _ h22 u).2]
      simp only [F, smoothing_zero, min_le_iff, max_le_iff]
  have hN0 : N (0, 0, 0) = x := by simp [N]
  have hF0 : F 0 0 0 = 0 := by
    have h := hle (0, 0, 0)
    rw [hN0] at h
    exact le_antisymm (h.2.1 hx.ge) (h.1.1 hx.le)
  have hTc : ∀ q p : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ, Continuous fun u : ℝ × ℝ => T q p u.1 u.2 :=
    fun q p => by
      simp only [T, map_add, map_smul, LinearMap.sub_apply, smul_eq_mul]
      fun_prop
  have hFc : Continuous fun u : (ℝ × ℝ) × ℝ => F u.1.1 u.1.2 u.2 := by
    have := fun q p => (hTc q p).comp (continuous_fst (X := ℝ × ℝ) (Y := ℝ))
    simp only [F, smoothing, smoothMax, smoothMin]
    have h11 := this q₁ p₁; have h21 := this q₁ p₂; have h12 := this q₂ p₁; have h22 := this q₂ p₂
    simp only [Function.comp_def] at h11 h21 h12 h22
    fun_prop
  let hgt : (ℝ × ℝ) × ℝ → ℝ := fun u => u.2 + F u.1.1 u.1.2 (bend u.2)
  have hgtc : Continuous hgt := continuous_snd.add (hFc.comp
    (continuous_fst.prodMk (((continuous_snd.min continuous_const)).div_const 4)))
  have hrate : ∀ y t t', t ≤ t' → (1 / 2 : ℝ) * (t' - t) ≤ hgt (y, t') - hgt (y, t) := by
    intro y t t' htt
    have hb : |bend t' - bend t| ≤ (t' - t) / 4 := by
      unfold bend
      rw [abs_of_nonneg (by linarith [min_le_min_right (0 : ℝ) htt])]
      rcases le_total t' 0 with h | h <;> rcases le_total t 0 with h' | h' <;>
        simp only [min_eq_left, min_eq_right, h, h'] <;> linarith
    have := abs_le.1 (abs_smoothing_sub_le (T q₁ p₁ y.1 y.2) (T q₁ p₂ y.1 y.2) (T q₂ p₁ y.1 y.2)
      (T q₂ p₂ y.1 y.2) (bend t') (bend t))
    simp only [hgt, F]
    linarith [this.1, this.2]
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_fibrewise hgt hgtc (by norm_num : (0 : ℝ) < 1 / 2) hrate
  -- the central projection to the sphere
  have hNne : ∀ u, N u ≠ 0 := fun u h => by
    have h' := congrArg (fun v => B.repr v 0) h
    simp [N, ← hBx, ← hBe, map_add, map_smul] at h'
  let nrm : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun u =>
    ⟨‖N u‖⁻¹ • N u, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hNne u))]⟩
  have hNc : Continuous N := by simp only [N]; fun_prop
  have hnrmc : Continuous nrm :=
    ((hNc.norm.inv₀ fun u => norm_ne_zero_iff.2 (hNne u)).smul hNc).subtype_mk _
  have hnrm : IsOpenEmbedding nrm :=
    isOpenEmbedding_centralProjection B (fun u => N u) (fun u => by simp [N, ← hBx, ← hBe]) nrm
      fun u => rfl
  -- the size of the chart
  let G : (ℝ × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun u =>
    nrm ((Φ u).1.1, (Φ u).1.2, (Φ u).2)
  have hG : IsOpenEmbedding G :=
    hnrm.comp ((Homeomorph.prodAssoc ℝ ℝ ℝ).isOpenEmbedding.comp Φ.isOpenEmbedding)
  have hGu : ∀ u, G u = nrm (u.1.1, u.1.2, hgt u) := fun u => by simp [G, hΦ]
  have hG0 : G 0 = x := by
    rw [hGu]
    apply Subtype.ext
    have : hgt 0 = 0 := by simp [hgt, bend, hF0]
    show ‖N _‖⁻¹ • N _ = _
    rw [this]
    simp [N, norm_eq_of_mem_sphere x]
  obtain ⟨r, hr, hrW⟩ : ∃ r > 0, ball (0 : (ℝ × ℝ) × ℝ) r ⊆ G ⁻¹' W :=
    Metric.mem_nhds_iff.1 (hG.continuous.continuousAt.preimage_mem_nhds (by rwa [hG0]))
  let σ : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ := fun v =>
    ((r * squash (v 0), r * squash (v 1)), r * squash (v 2))
  have hσ : IsOpenEmbedding σ := by
    let E : EuclideanSpace ℝ (Fin 3) ≃ₜ (ℝ × ℝ) × ℝ :=
      { toFun := fun v => ((v 0, v 1), v 2)
        invFun := fun u => !₂[u.1.1, u.1.2, u.2]
        left_inv := fun v => by ext i; fin_cases i <;> simp
        right_inv := fun u => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact (((isOpenEmbedding_squash hr).prodMap (isOpenEmbedding_squash hr)).prodMap
      (isOpenEmbedding_squash hr)).comp E.isOpenEmbedding
  have hσW : ∀ v, G (σ v) ∈ W := fun v => hrW (by
    have h : ∀ s, |r * squash s| < r := fun s => by
      rw [abs_mul, abs_of_pos hr]
      exact mul_lt_of_lt_one_right hr (abs_squash_lt s)
    rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def]
    simp only [σ, Real.norm_eq_abs]
    exact max_lt (max_lt (h _) (h _)) (h _))
  let χ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := G ∘ σ
  have hsign : ∀ v, (χ v ∈ H₁ ↔ v 2 ≤ 0) ∧ (χ v ∈ H₂ ↔ 0 ≤ v 2) := by
    intro v
    set u := σ v with hu
    set n := (u.1.1, u.1.2, hgt u) with hn
    have hy : (χ v : EuclideanSpace ℝ (Fin 4)) = ‖N n‖⁻¹ • N n := by
      simp only [χ, Function.comp_apply, ← hu, hGu]
      rfl
    have hc : 0 < ‖N n‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hNne n))
    have hmax : ∀ a b, max (‖N n‖⁻¹ * a) (‖N n‖⁻¹ * b) = ‖N n‖⁻¹ * max a b := fun a b =>
      (mul_max_of_nonneg a b hc.le).symm
    have h12 := hH (χ v) (hσW v)
    simp only [hy, map_smul, smul_eq_mul, hmax, mul_le_mul_iff_right₀ hc, (hle n).1,
      (hle n).2] at h12
    have hmono : StrictMono fun t => hgt (u.1, t) := fun t t' h => by
      have := hrate u.1 t t' h.le
      show hgt _ < hgt _
      linarith
    have hz : hgt (u.1, 0) = F u.1.1 u.1.2 0 := by simp [hgt, bend]
    have hsz : squash 0 = 0 := by simp [squash]
    have e : ∀ s, r * squash s ≤ 0 ↔ s ≤ 0 := fun s => by
      rw [← mul_zero r, mul_le_mul_iff_right₀ hr, ← hsz, strictMono_squash.le_iff_le]
      rw [hsz, mul_zero]
    have e' : ∀ s, 0 ≤ r * squash s ↔ 0 ≤ s := fun s => by
      rw [← mul_zero r, mul_le_mul_iff_right₀ hr, ← hsz, strictMono_squash.le_iff_le]
      rw [hsz, mul_zero]
    refine ⟨?_, ?_⟩
    · rw [h12.1, hn]
      show hgt u ≤ _ ↔ _
      rw [← hz, hmono.le_iff_le]
      exact e _
    · rw [h12.2, hn]
      show _ ≤ hgt u ↔ _
      rw [← hz, hmono.le_iff_le]
      exact e' _
  -- smoothness below
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨{v | v 2 < 0}, isOpen_lt (by fun_prop) continuous_const⟩
  let N' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) := fun v =>
    N (r * squash (v 0), r * squash (v 1),
      r * squash (v 2) + F (r * squash (v 0)) (r * squash (v 1)) (r * squash (v 2) / 4))
  have hχN : ∀ v ∈ U, (χ v : EuclideanSpace ℝ (Fin 4)) = ‖N' v‖⁻¹ • N' v := fun v hv => by
    have h0 : r * squash (v 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le
      (by simpa [squash] using (strictMono_squash.monotone (le_of_lt hv) : squash (v 2) ≤ squash 0))
    simp only [χ, Function.comp_apply, hGu]
    simp [nrm, N', σ, hgt, bend, min_eq_left h0]
  have hsq : ContDiff ℝ ∞ squash := by
    refine contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun s => ?_) fun s => ?_
    · positivity
    · positivity
  have hsqn : ∀ s : ℝ, s < 0 → squash s ≠ 0 := fun s hs h =>
    hs.ne (strictMono_squash.injective (h.trans (by simp [squash])))
  have hN's : ∀ v ∈ U, ContDiffAt ℝ ∞ N' v := by
    intro v hv
    have hi : ∀ i : Fin 3,
        ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => r * squash (v i)) v :=
      fun i => (contDiff_const.mul (hsq.comp (by fun_prop))).contDiffAt
    have hs : r * squash (v 2) / 4 ≠ 0 := div_ne_zero (mul_ne_zero hr.ne' (hsqn _ hv)) four_ne_zero
    have hTs : ∀ q p : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ, ContDiffAt ℝ ∞
        (fun v : EuclideanSpace ℝ (Fin 3) => T q p (r * squash (v 0)) (r * squash (v 1))) v :=
      fun q p => by
        simp only [T, map_add, map_smul, LinearMap.sub_apply, smul_eq_mul]
        have h0 := hi 0; have h1 := hi 1
        fun_prop
    have hsmax : ∀ {f g : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiffAt ℝ ∞ f v → ContDiffAt ℝ ∞ g v →
        ContDiffAt ℝ ∞ (fun w => √((f w - g w) ^ 2 + (r * squash (w 2) / 4) ^ 2)) v := by
      intro f g hf hg
      refine ContDiffAt.sqrt (((hf.sub hg).pow 2).add (((hi 2).div_const 4).pow 2)) ?_
      positivity
    have hA := (((hTs q₁ p₁).add (hTs q₁ p₂)).add (hsmax (hTs q₁ p₁) (hTs q₁ p₂))).div_const 2
    have hB := (((hTs q₂ p₁).add (hTs q₂ p₂)).add (hsmax (hTs q₂ p₁) (hTs q₂ p₂))).div_const 2
    have hF' : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) =>
        F (r * squash (w 0)) (r * squash (w 1)) (r * squash (w 2) / 4)) v :=
      ((hA.add hB).sub (hsmax hA hB)).div_const 2
    exact ((contDiffAt_const.add ((hi 0).smul contDiffAt_const)).add
      ((hi 1).smul contDiffAt_const)).add (((hi 2).add hF').smul contDiffAt_const)
  have hχs : ∀ v ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ χ v := by
    intro v hv
    have hf : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ fun w : U =>
        (χ w : EuclideanSpace ℝ (Fin 4)) := by
      intro w
      refine ((contMDiffAt_subtype_iff (f := fun w => (χ w : EuclideanSpace ℝ (Fin 4)))).2
        (contMDiffAt_iff_contDiffAt.2 ?_))
      refine ((hN's w w.2).norm ℝ (hNne _)).inv (norm_ne_zero_iff.2 (hNne _)) |>.smul
        (hN's w w.2) |>.congr_of_eventuallyEq ?_
      filter_upwards [U.2.mem_nhds w.2] with y hy using hχN y hy
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact (contMDiffAt_subtype_iff (U := U) (x := ⟨v, hv⟩)).1
      (hf.codRestrict_sphere (fun w => (χ w).2) ⟨v, hv⟩)
  -- orientation
  have hori : ∀ v ∈ U,
      (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3) χ v := by
    intro v hv
    have hmd : MDifferentiableAt (𝓡 3) (𝓡 3) χ v := (hχs v hv).mdifferentiableAt (by simp)
    rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3 hmd]
    have hdN : DifferentiableAt ℝ N' v := (hN's v hv).differentiableAt (by simp)
    have hdc : DifferentiableAt ℝ (fun w => ‖N' w‖⁻¹) v :=
      (hdN.norm ℝ (hNne _)).inv (norm_ne_zero_iff.2 (hNne _))
    set c := ‖N' v‖⁻¹ with hc
    have hcpos : 0 < c := inv_pos.2 (norm_pos_iff.2 (hNne _))
    have hev : (fun w => (χ w : EuclideanSpace ℝ (Fin 4))) =ᶠ[𝓝 v] fun w => ‖N' w‖⁻¹ • N' w := by
      filter_upwards [U.2.mem_nhds hv] with y hy using hχN y hy
    rw [hev.fderiv_eq, fderiv_fun_smul hdc hdN, hχN v hv]
    -- the coordinates of the partial derivatives
    let Ft : EuclideanSpace ℝ (Fin 3) → ℝ := fun w =>
      r * squash (w 2) + F (r * squash (w 0)) (r * squash (w 1)) (r * squash (w 2) / 4)
    have hFt : DifferentiableAt ℝ Ft v := by
      have h := B.coord 3 |>.continuous_of_finiteDimensional
      have hL : DifferentiableAt ℝ
          (fun w => (LinearMap.toContinuousLinearMap (B.coord 3)) (N' w)) v :=
        (ContinuousLinearMap.differentiableAt _).comp v hdN
      refine hL.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      simp [N', N, Ft, ← hBx, ← hBe, Basis.coord_apply, map_add, map_smul]
    set P := fun i : Fin 3 => r * (√(1 + v i ^ 2) ^ 3)⁻¹ with hP
    have hd : ∀ i : Fin 3, HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) => r * squash (w i))
        (P i • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) v := fun i => by
      have h := ((hasDerivAt_squash (v i)).const_mul r).comp_hasFDerivAt v
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      exact h
    have hN'd : HasFDerivAt N'
        ((P 0 • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).smulRight (B 1) +
          (P 1 • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).smulRight (B 2) +
          (fderiv ℝ Ft v).smulRight e) v := by
      have h := (((hd 0).smul_const (B 1)).const_add
        (x : EuclideanSpace ℝ (Fin 4))).add ((hd 1).smul_const (B 2))
      exact h.add (hFt.hasFDerivAt.smul_const e)
    rw [hN'd.fderiv]
    set a := fderiv ℝ (fun w => ‖N' w‖⁻¹) v with ha
    set D := fderiv ℝ Ft v with hD
    have hpos : 0 < D (EuclideanSpace.single 2 1) := by
      -- along the last axis the height increases at a positive rate
      let t₀ := r * squash (v 2)
      let k : ℝ → ℝ := fun t => t + F (r * squash (v 0)) (r * squash (v 1)) (bend t)
      have hk : Monotone fun t => k t - t / 2 := fun t t' h => by
        have := hrate (r * squash (v 0), r * squash (v 1)) t t' h
        simp only [hgt] at this
        simp only [k]
        linarith
      have hline : HasDerivAt (fun s : ℝ => v + s • EuclideanSpace.single 2 (1 : ℝ))
          (EuclideanSpace.single 2 (1 : ℝ)) 0 := by
        simpa using
          ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 2 (1 : ℝ))).const_add v
      have h1 : HasDerivAt (fun s : ℝ => Ft (v + s • EuclideanSpace.single 2 (1 : ℝ)))
          (D (EuclideanSpace.single 2 1)) 0 :=
        hFt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
      have h2 : HasDerivAt (fun s : ℝ => r * squash (v 2 + s) / 2) (P 2 / 2) 0 := by
        have := ((hasDerivAt_squash (v 2 + 0)).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_add (v 2))).const_mul r
        simpa [hP] using this.div_const 2
      have heq : (fun s : ℝ => Ft (v + s • EuclideanSpace.single 2 (1 : ℝ)) -
          r * squash (v 2 + s) / 2) =ᶠ[𝓝 0] fun s => k (r * squash (v 2 + s)) -
          r * squash (v 2 + s) / 2 := by
        have : ∀ᶠ s : ℝ in 𝓝 0, v 2 + s < 0 :=
          (continuous_const.add continuous_id).continuousAt.eventually_lt continuousAt_const
            (show v 2 + 0 < 0 by rw [add_zero]; exact hv)
        filter_upwards [this] with s hs
        have h0 : r * squash (v 2 + s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le
          (by simpa [squash] using (strictMono_squash.monotone hs.le : squash _ ≤ squash 0))
        simp [Ft, k, bend, min_eq_left h0]
      have h3 := ((h1.sub h2).congr_of_eventuallyEq heq.symm).nonneg_of_monotone
        (fun s s' hss => hk (mul_le_mul_of_nonneg_left
          (strictMono_squash.monotone (by linarith)) hr.le))
      have : 0 < P 2 := by simp only [hP]; positivity
      linarith
    -- the determinant
    rw [(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det.eq_smul_basis_det B]
    simp only [AlternatingMap.smul_apply, smul_eq_mul, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply]
    refine mul_pos hBdet ?_
    rw [det_centralProjection B (N' v) _ c (r * squash (v 0)) (r * squash (v 1)) (Ft v) (P 0) (P 1)
      (fun j => D (EuclideanSpace.single j 1)) (fun j => a (EuclideanSpace.single j 1))
      (by simp [N', N, Ft, hBx, hBe]) (by simp [hBe]) (by simp [hBe]) (by simp [hBe])]
    have hP0 : 0 < P 0 := by simp only [hP]; positivity
    have hP1 : 0 < P 1 := by simp only [hP]; positivity
    exact mul_pos (pow_pos hcpos 4) (mul_pos (mul_pos hP0 hP1) hpos)
  refine ⟨χ, ⟨hG.comp hσ, fun v => (hsign v).1, fun v => (hsign v).2,
    fun v hv => ⟨hχs v hv, hori v hv⟩⟩, 0, ?_⟩
  show G (σ 0) = x
  rw [show σ 0 = 0 by simp [σ, squash], hG0]

end Casson
