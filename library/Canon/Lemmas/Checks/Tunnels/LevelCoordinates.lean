/-
The functions that cut out a tube with tunnels, in coordinates.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Manifold3.TunnelFilling.NormalForm

/-!
# Level functions of tubes and tunnels in coordinates

A tube with tunnels is the set where a function is at most one.  The function vanishes exactly on
the core of the tube, the axes of the tunnels and the radii of meridian discs which join them.  Here
it is written down in the coordinates of the tube and in those of a tunnel.

## Main definitions and results

* `Checks.Tunnels.collarLevel`, `Checks.Tunnels.tubeLevel`, `Checks.Tunnels.tunnelLevel`: the
  function in collar coordinates, in the solid torus, and in the coordinates of a tunnel.
* `Checks.Tunnels.collarLevel_add_eq`: near the ends of the tunnels they agree.
* `Checks.Tunnels.exists_hasDerivAt_collarLevel`, `Checks.Tunnels.exists_hasDerivAt_tunnelLevel`:
  they have no critical points near their zero sets.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Checks.Tunnels

open Manifold3 Manifold3.TunnelFilling

/-- The projection of collar coordinates to the plane of the torus. -/
def flat (q : E3) : E3 := WithLp.toLp 2 ![q 0, q 1, 0]

/-- The factor of one foot: it vanishes at the points of the collar over the origin, up to the
translations, and is one away from the discs of radius `δ`. -/
def footFactor (δ : ℝ) (q : E3) : ℝ := Real.smoothTransition (‖wrap (flat q)‖ ^ 2 / δ ^ 2)

variable {δ : ℝ} {κ : Type*} [Fintype κ] {a : κ → E3}

/-- The squared length of the projection. -/
theorem norm_flat_sq (q : E3) : ‖flat q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  simp [flat, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-- The projection shortens vectors. -/
theorem norm_flat_le (q : E3) : ‖flat q‖ ≤ ‖q‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_flat_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (q 2)]

/-- The projection is additive. -/
theorem flat_add (q q' : E3) : flat (q + q') = flat q + flat q' := by
  ext i
  fin_cases i <;> simp [flat]

/-- Vectors of the plane are their own projections. -/
theorem flat_eq_self {q : E3} (h : q 2 = 0) : flat q = q := by
  ext i
  fin_cases i <;> simp [flat, h]

/-- The projection is smooth. -/
theorem contDiff_flat : ContDiff ℝ ∞ flat := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  rw [contDiff_piLp]
  intro i
  fin_cases i
  exacts [hc 0, hc 1, contDiff_const]

/-- Short vectors are not moved by wrapping. -/
theorem wrap_eq_self {q : E3} (h : ‖q‖ < Real.pi) : wrap q = q := by
  have h0 : ∀ i : Fin 3, round (q i / (2 * Real.pi)) = 0 := fun i => by
    have h1 := abs_lt.1 ((PiLp.norm_apply_le q i).trans_lt h)
    rw [round_eq_zero_iff, mem_Ico, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> linarith [h1.1, h1.2]
  rw [wrap, h0, h0, latticeVec_zero_zero, sub_zero]

/-- The factor is nonnegative. -/
theorem footFactor_nonneg (q : E3) : 0 ≤ footFactor δ q := Real.smoothTransition.nonneg _

/-- The factor is at most one. -/
theorem footFactor_le_one (q : E3) : footFactor δ q ≤ 1 := Real.smoothTransition.le_one _

/-- The factor is one off the discs. -/
theorem footFactor_eq_one (hδ : 0 < δ) {q : E3} (h : δ ≤ ‖wrap (flat q)‖) : footFactor δ q = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2
    (pow_le_pow_left₀ hδ.le h 2))

/-- The zeros of the factor. -/
theorem footFactor_eq_zero_iff (hδ : 0 < δ) {q : E3} :
    footFactor δ q = 0 ↔ wrap (flat q) = 0 := by
  rw [footFactor]
  constructor
  · intro h
    by_contra hne
    exact (Real.smoothTransition.pos_of_pos (by positivity)).ne' h
  · intro h
    simp [h, Real.smoothTransition.zero_of_nonpos]

/-- The factor is invariant under the translations. -/
theorem footFactor_add_latticeVec (q : E3) (m n : ℤ) :
    footFactor δ (q + latticeVec m n) = footFactor δ q := by
  rw [footFactor, flat_add, flat_eq_self (latticeVec_two m n), wrap_add_latticeVec, footFactor]

/-- The factor of a small disc is smooth. -/
theorem contDiff_footFactor (hδ : 0 < δ) (hδπ : δ < Real.pi) : ContDiff ℝ ∞ (footFactor δ) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  have hfc : ContinuousAt flat q := contDiff_flat.continuous.continuousAt
  rcases lt_or_ge ‖wrap (flat q)‖ Real.pi with h | h
  · have h1 : ContDiffAt ℝ ∞ (fun x => Real.smoothTransition
        (‖flat x - (flat q - wrap (flat q))‖ ^ 2 / δ ^ 2)) q :=
      (Real.smoothTransition.contDiff.comp (((contDiff_flat.sub contDiff_const).norm_sq ℝ).div_const
        _)).contDiffAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hfc.eventually (eventually_wrap_eq h)] with x hx
    rw [footFactor, hx]
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hfc.eventually (Metric.ball_mem_nhds (flat q) (sub_pos.2 (hδπ.trans_le h)))]
      with x hx
    refine footFactor_eq_one hδ ?_
    have h1 := norm_wrap_le_add (flat q) (flat x)
    have hx' : dist (flat x) (flat q) < ‖wrap (flat q)‖ - δ := hx
    rw [dist_comm, dist_eq_norm] at hx'
    linarith

/-- The level function of a tube with feet `a k` in collar coordinates. -/
def collarLevel (a : κ → E3) (δ : ℝ) (q : E3) : ℝ :=
  2 * (∏ k, footFactor δ (q - a k)) / (1 + (1 + q 2) ^ 2)

/-- The level function of a tube with feet `a k`. -/
def tubeLevel (a : κ → E3) (δ : ℝ) (p : ℝ × ℂ) : ℝ :=
  open Classical in if p.2 = 0 then 0 else collarLevel a δ (collarLift p)

/-- The level function of a tunnel. -/
def tunnelLevel (δ : ℝ) (q : E3) : ℝ :=
  2 * Real.smoothTransition ((q 0 ^ 2 + q 1 ^ 2) / δ ^ 2) / (1 + q 2 ^ 2)

/-- The product of the factors lies between zero and one. -/
theorem prod_footFactor_mem (q : E3) : ∏ k, footFactor δ (q - a k) ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ => footFactor_nonneg _,
    Finset.prod_le_one (fun _ _ => footFactor_nonneg _) fun _ _ => footFactor_le_one _⟩

/-- The level function of a collar is nonnegative. -/
theorem collarLevel_nonneg (q : E3) : 0 ≤ collarLevel a δ q := by
  have := (prod_footFactor_mem (δ := δ) (a := a) q).1
  rw [collarLevel]
  positivity

/-- The level function of a collar is small far inside the tube. -/
theorem collarLevel_le (q : E3) : collarLevel a δ q ≤ 2 / (1 + (1 + q 2) ^ 2) := by
  rw [collarLevel]
  gcongr
  linarith [(prod_footFactor_mem (δ := δ) (a := a) q).2]

/-- The level function of a collar is invariant under the translations. -/
theorem collarLevel_add_latticeVec (q : E3) (m n : ℤ) :
    collarLevel a δ (q + latticeVec m n) = collarLevel a δ q := by
  simp only [collarLevel, add_sub_right_comm, footFactor_add_latticeVec, PiLp.add_apply,
    latticeVec_two, add_zero]

/-- The level function of a collar is smooth. -/
theorem contDiff_collarLevel (hδ : 0 < δ) (hδπ : δ < Real.pi) : ContDiff ℝ ∞ (collarLevel a δ) := by
  have h2 : ContDiff ℝ ∞ fun q : E3 => q 2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  refine (contDiff_const.mul (contDiff_prod fun k _ => (contDiff_footFactor hδ hδπ).comp
    (contDiff_id.sub contDiff_const))).div
    (contDiff_const.add ((contDiff_const.add h2).pow 2)) fun q => by positivity

/-- The zeros of the level function of a collar lie over its feet. -/
theorem collarLevel_eq_zero_iff (hδ : 0 < δ) {q : E3} :
    collarLevel a δ q = 0 ↔ ∃ k, wrap (flat (q - a k)) = 0 := by
  have h : (1 + (1 + q 2) ^ 2) ≠ 0 := by positivity
  simp [collarLevel, h, Finset.prod_eq_zero_iff, footFactor_eq_zero_iff hδ]

/-- The level function of a tube in collar coordinates. -/
theorem tubeLevel_collarPoint (q : E3) : tubeLevel a δ (collarPoint q) = collarLevel a δ q := by
  rw [tubeLevel, if_neg (collarPoint_snd_ne_zero q)]
  obtain ⟨n, hn⟩ := eq_add_latticeVec_of_collarPoint_eq
    (collarPoint_collarLift (collarPoint_snd_ne_zero q))
  rw [hn, collarLevel_add_latticeVec]

/-- The level function of a tube vanishes on the core. -/
theorem tubeLevel_zero (s : ℝ) : tubeLevel a δ (s, 0) = 0 := by simp [tubeLevel]

/-- The level function of a tube is nonnegative. -/
theorem tubeLevel_nonneg (p : ℝ × ℂ) : 0 ≤ tubeLevel a δ p := by
  rw [tubeLevel]
  split_ifs
  exacts [le_rfl, collarLevel_nonneg _]

/-- The level function of a tube is periodic along the core. -/
theorem tubeLevel_add (s : ℝ) (w : ℂ) (k : ℤ) :
    tubeLevel a δ (s + k * (2 * Real.pi), w) = tubeLevel a δ (s, w) := by
  by_cases h : w = 0
  · rw [h, tubeLevel_zero, tubeLevel_zero]
  · have h1 := collarPoint_collarLift (p := (s, w)) h
    have h2 : (s + k * (2 * Real.pi), w) = collarPoint (collarLift (s, w) + latticeVec k 0) := by
      rw [collarPoint_add_latticeVec, h1]
      simp [mul_comm]
    rw [h2, tubeLevel_collarPoint, collarLevel_add_latticeVec, ← tubeLevel_collarPoint, h1]

/-- The level function of a tube is smooth off the core. -/
theorem contDiffAt_tubeLevel (hδ : 0 < δ) (hδπ : δ < Real.pi) {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (tubeLevel a δ) p := by
  obtain ⟨L, hL, -, hLe⟩ := exists_contDiffAt_collarPoint_eq hp
  refine ((contDiff_collarLevel hδ hδπ (a := a)).contDiffAt.comp p hL).congr_of_eventuallyEq ?_
  filter_upwards [hLe] with x hx
  conv_lhs => rw [← hx, tubeLevel_collarPoint]
  rfl

/-- The level function of a tube is continuous. -/
theorem continuous_tubeLevel (hδ : 0 < δ) (hδπ : δ < Real.pi) : Continuous (tubeLevel a δ) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.2 = 0
  · have h0 : tubeLevel a δ p = 0 := by rw [tubeLevel, if_pos hp]
    rw [ContinuousAt, h0]
    refine Tendsto.if tendsto_const_nhds ?_
    have h1 : Tendsto (fun x : ℝ × ℂ => -Real.log ‖x.2‖) (𝓝 p ⊓ 𝓟 {x | ¬x.2 = 0}) atTop := by
      refine tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp ?_)
      refine tendsto_inf.2 ⟨?_, ?_⟩
      · exact (continuous_snd.norm.tendsto' p 0 (by simp [hp])).mono_left inf_le_left
      · exact (tendsto_principal_principal.2 fun x hx => by simpa using hx).mono_left inf_le_right
    have h2 : Tendsto (fun y : ℝ => 2 / (1 + (1 + y) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _
        ((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_left _ _ tendsto_id)))
    exact squeeze_zero (fun x => collarLevel_nonneg _) (fun x => collarLevel_le _) (h2.comp h1)
  · exact (contDiffAt_tubeLevel hδ hδπ hp).continuousAt

/-- The level function of a collar grows towards the plane `x₂ = -1`. -/
theorem exists_hasDerivAt_collarLevel {q : E3} (hq : -1 < q 2) (h : collarLevel a δ q ≠ 0) :
    ∃ c ≠ 0, HasDerivAt (fun s : ℝ => collarLevel a δ (q + s • EuclideanSpace.single 2 1)) c 0 := by
  set A : ℝ := ∏ k, footFactor δ (q - a k) with hA
  have hA0 : A ≠ 0 := fun h0 => h (by rw [collarLevel, ← hA, h0, mul_zero, zero_div])
  have hfun : (fun s : ℝ => collarLevel a δ (q + s • EuclideanSpace.single 2 1)) =
      fun s => 2 * A / (1 + (1 + (q 2 + s)) ^ 2) := by
    funext s
    have h1 : flat (s • EuclideanSpace.single 2 1) = 0 := by
      ext i
      fin_cases i <;> simp [flat]
    simp only [collarLevel, footFactor, add_sub_right_comm, flat_add, h1, add_zero, hA]
    simp
  have hd : HasDerivAt (fun s : ℝ => 1 + (1 + (q 2 + s)) ^ 2) (2 * (1 + q 2)) 0 := by
    refine (((((hasDerivAt_id (0 : ℝ)).const_add (q 2)).const_add 1).pow 2).const_add
      1).congr_deriv ?_
    simp
  refine ⟨_, ?_, by rw [hfun]; exact (hasDerivAt_const (0 : ℝ) (2 * A)).div hd (by positivity)⟩
  have h2 : 1 + q 2 ≠ 0 := by linarith
  have h3 : (1 + (1 + (q 2 + 0)) ^ 2) ≠ 0 := by positivity
  rw [zero_mul, zero_sub]
  exact div_ne_zero (neg_ne_zero.2 (by positivity)) (by positivity)

/-- The level function of a tunnel grows away from the axis. -/
theorem exists_hasDerivAt_tunnelLevel {q : E3} (hq : 0 < q 0 ^ 2 + q 1 ^ 2)
    (hqδ : q 0 ^ 2 + q 1 ^ 2 < δ ^ 2) :
    ∃ c ≠ 0, HasDerivAt (fun s : ℝ => tunnelLevel δ (thin s q)) c 1 := by
  set v : ℝ := (q 0 ^ 2 + q 1 ^ 2) / δ ^ 2
  have hδ : 0 < δ ^ 2 := hq.trans hqδ
  have hv : 0 < v := div_pos hq hδ
  have hv1 : v < 1 := (div_lt_one hδ).2 hqδ
  have hfun : (fun s : ℝ => tunnelLevel δ (thin s q)) =
      fun s => 2 * Real.smoothTransition (s ^ 2 * v) / (1 + q 2 ^ 2) := by
    funext s
    simp only [tunnelLevel, thin, v, mul_div_assoc']
    simp
    ring_nf
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 * v) (2 * v) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const v
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition v) (1 ^ 2 * v) := by
    rw [one_pow, one_mul]
    exact ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero v).hasDerivAt
  refine ⟨_, ?_, hfun ▸ ((h2.comp (1 : ℝ) h1).const_mul 2).div_const (1 + q 2 ^ 2)⟩
  have h3 := Real.deriv_smoothTransition_pos hv hv1
  positivity

/-- A thinned point lies in the sublevel set exactly when the point lies in the tunnel model. -/
theorem tunnelLevel_thin_le_one_iff (hδ : 0 < δ) {q : E3} :
    tunnelLevel δ (thin δ q) ≤ 1 ↔ q ∈ tunnelModel := by
  have h1 : (thin δ q 0 ^ 2 + thin δ q 1 ^ 2) / δ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    simp only [thin]
    simp
    field_simp
  rw [tunnelLevel, h1, div_le_one (by positivity), tunnelModel, mem_ofPred_eq]
  show _ ≤ 1 + q 2 ^ 2 ↔ _
  constructor <;> intro <;> linarith

/-- The level function of a tunnel is smooth. -/
theorem contDiff_tunnelLevel : ContDiff ℝ ∞ (tunnelLevel δ) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((((hc 0).pow 2).add ((hc 1).pow 2)).div_const _))).div
    (contDiff_const.add ((hc 2).pow 2)) fun q => by positivity

/-- The level function of a tunnel is nonnegative. -/
theorem tunnelLevel_nonneg (q : E3) : 0 ≤ tunnelLevel δ q :=
  div_nonneg (mul_nonneg zero_le_two (Real.smoothTransition.nonneg _)) (by positivity)

/-- Near a foot the two level functions agree. -/
theorem collarLevel_add_eq (hδ : 0 < δ) {η : ℝ} (hη : η ≤ Real.pi) {k : κ} (ha : ∀ k, a k 2 = 0)
    (hk : ∀ j ≠ k, δ + η ≤ ‖wrap (a k - a j)‖) (b : Bool) {u : E3} (hu : ‖u‖ < η) :
    collarLevel a δ (a k + u) = tunnelLevel δ (endMap b u) := by
  have h1 : ∏ j, footFactor δ (a k + u - a j) = footFactor δ u := by
    rw [Fintype.prod_eq_single k fun j hj => footFactor_eq_one hδ ?_, add_sub_cancel_left]
    have h1 := norm_wrap_le_add (a k - a j) (flat (a k + u - a j))
    have h2 : flat (a k + u - a j) = a k - a j + flat u := by
      rw [add_sub_right_comm, flat_add, flat_eq_self (by simp [ha])]
    rw [h2, sub_add_cancel_left, norm_neg] at h1
    rw [h2]
    linarith [hk j hj, norm_flat_le u]
  have h2 : wrap (flat u) = flat u := wrap_eq_self ((norm_flat_le u).trans_lt (hu.trans_le hη))
  rw [collarLevel, h1, footFactor, h2, norm_flat_sq, PiLp.add_apply, ha, zero_add, tunnelLevel]
  cases b <;> simp [endMap] <;> ring_nf

end Checks.Tunnels

end
