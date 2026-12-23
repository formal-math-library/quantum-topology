/-
The turn at a rim, where a triangle meets its mirror image.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.KinkBend
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The turn at a rim

At a rim a triangle meets its copy on the other sheet: in a smooth chart whose first coordinate
`t` vanishes on the rim, the straight signed coordinate of the two is `t * |t|`.  A homeomorphism
supported near the origin, regular off the plane `t = 0`, first makes `t * |t|` the coordinate
itself and then removes the kink that is left.

## Main results

* `FieldTheoryResults.Orbifold.exists_squareTurn`: the turn.
* `FieldTheoryResults.Orbifold.exists_rimSmoothing`: two linear maps read through the square are smoothed.
-/

open Set Filter Function Topology
open Port (IsRegularAt)
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- The factor of the turn: `|t| / r` where `c` is one, one where it is zero. -/
def turnFactor (r c t : ℝ) : ℝ :=
  1 - c * (Real.smoothTransition (2 - 4 * t ^ 2 / r ^ 2) * (1 - |t| / r))

section Factor

variable {r c : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
include hr

/-- Beyond the radius the factor is one. -/
theorem turnFactor_of_le {t : ℝ} (ht : r ≤ |t|) : turnFactor r c t = 1 := by
  have h : 4 ≤ 4 * t ^ 2 / r ^ 2 := by
    rw [le_div_iff₀ (by positivity), ← sq_abs t]
    nlinarith [mul_le_mul ht ht hr.le (abs_nonneg t)]
  rw [turnFactor, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

include hc1

/-- The factor is positive off zero. -/
theorem turnFactor_pos {t : ℝ} (ht : t ≠ 0) : 0 < turnFactor r c t := by
  rcases le_or_gt r |t| with h | h
  · rw [turnFactor_of_le hr h]; exact one_pos
  have h0 : 0 < |t| / r := div_pos (abs_pos.2 ht) hr
  have h1 : |t| / r < 1 := (div_lt_one hr).2 h
  set s := Real.smoothTransition (2 - 4 * t ^ 2 / r ^ 2)
  have hle : s * (1 - |t| / r) ≤ 1 - |t| / r :=
    mul_le_of_le_one_left (sub_nonneg.2 h1.le) (Real.smoothTransition.le_one _)
  have := mul_le_of_le_one_left
    (mul_nonneg (Real.smoothTransition.nonneg (2 - 4 * t ^ 2 / r ^ 2)) (sub_nonneg.2 h1.le)) hc1
  rw [turnFactor]
  linarith

include hc0

/-- Along a line the turn increases off zero, at least as fast as its factor. -/
theorem exists_hasDerivAt_turn {t : ℝ} (ht : t ≠ 0) :
    ∃ d, 0 < d ∧ turnFactor r c t ≤ d ∧ HasDerivAt (fun t => t * turnFactor r c t) d t := by
  have hS : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have hu : HasDerivAt (fun t : ℝ => 2 - 4 * t ^ 2 / r ^ 2) (-(8 * t / r ^ 2)) t := by
    refine ((((hasDerivAt_pow 2 t).const_mul (4 : ℝ)).div_const (r ^ 2)).const_sub 2).congr_deriv ?_
    push_cast
    ring
  set u := 2 - 4 * t ^ 2 / r ^ 2 with hudef
  have hSu := (hS u).hasDerivAt.comp t hu
  have habs : HasDerivAt (fun t : ℝ => 1 - |t| / r) (-((SignType.sign t : ℝ) / r)) t :=
    ((hasDerivAt_abs ht).div_const r).const_sub 1
  have hf := ((hSu.mul habs).const_mul c).const_sub 1
  have hder := (hasDerivAt_id t).mul hf
  refine (fun h => ⟨_, (turnFactor_pos (c := c) hr hc1 ht).trans_le h, h, hder⟩) ?_
  have hS' : 0 ≤ deriv Real.smoothTransition u := Real.smoothTransition.monotone.deriv_nonneg
  have hk : deriv Real.smoothTransition u ≠ 0 → |t| / r ≤ 1 := fun h => by
    by_contra hlt
    have hlt' : r < |t| := (one_lt_div hr).1 (not_le.1 hlt)
    have : u < 0 := by
      have h4 : 4 < 4 * t ^ 2 / r ^ 2 := by
        rw [lt_div_iff₀ (by positivity), ← sq_abs t]
        nlinarith [mul_lt_mul'' hlt' hlt' hr.le hr.le]
      linarith [hudef]
    refine h ?_
    rw [(show Real.smoothTransition =ᶠ[𝓝 u] fun _ => 0 from
      (eventually_lt_nhds this).mono fun v hv =>
        Real.smoothTransition.zero_of_nonpos hv.le).deriv_eq]
    simp
  have h8 : 0 ≤ deriv Real.smoothTransition u * (t * (8 * t / r ^ 2)) * (1 - |t| / r) := by
    rcases eq_or_ne (deriv Real.smoothTransition u) 0 with h | h
    · rw [h]; simp
    · exact mul_nonneg (mul_nonneg hS' (by
          rw [← mul_div_assoc]
          exact div_nonneg (by nlinarith [sq_nonneg t]) (sq_nonneg r)))
        (sub_nonneg.2 (hk h))
  have hs : t * ((SignType.sign t : ℝ) / r) = |t| / r := by
    rw [← mul_div_assoc, mul_comm, sign_mul_self]
  have h9 : 0 ≤ Real.smoothTransition u * (|t| / r) :=
    mul_nonneg (Real.smoothTransition.nonneg u) (by positivity)
  have key := mul_nonneg hc0 (add_nonneg h8 h9)
  simp only [id, comp_apply, Pi.mul_apply, one_mul, turnFactor, ← hudef]
  linear_combination key - (c * Real.smoothTransition u) * hs

/-- The turn along a line is strictly increasing. -/
theorem strictMono_turn : StrictMono fun t => t * turnFactor r c t := by
  have hcont : Continuous fun t => t * turnFactor r c t := by
    unfold turnFactor; fun_prop
  have hpos : ∀ t ≠ 0, 0 < deriv (fun t => t * turnFactor r c t) t := fun t ht => by
    obtain ⟨d, hd, -, hder⟩ := exists_hasDerivAt_turn hr hc0 hc1 ht
    rwa [hder.deriv]
  refine StrictMonoOn.Iic_union_Ici (a := (0 : ℝ)) ?_ ?_
  · refine strictMonoOn_of_deriv_pos (convex_Iic 0) hcont.continuousOn fun t ht => hpos t ?_
    rw [interior_Iic] at ht
    exact (mem_Iio.1 ht).ne
  · refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun t ht => hpos t ?_
    rw [interior_Ici] at ht
    exact (mem_Ioi.1 ht).ne'

omit hc0 hc1 in
/-- Within half the radius the turn is `t ↦ t * |t| / r`. -/
theorem turn_of_le {t : ℝ} (ht : |t| ≤ r / 2) : t * turnFactor r 1 t = t * |t| / r := by
  have h : 1 ≤ 2 - 4 * t ^ 2 / r ^ 2 := by
    have : 4 * t ^ 2 / r ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity), ← sq_abs t]
      nlinarith [mul_le_mul ht ht (abs_nonneg t) (by positivity)]
    linarith
  rw [turnFactor, Real.smoothTransition.one_of_one_le h]
  ring

end Factor

/-- Where the turn is less than a quarter of the radius the point is within half of it. -/
theorem abs_lt_of_abs_turn_lt {r t : ℝ} (hr : 0 < r) (ht : |t * turnFactor r 1 t| < r / 4) :
    |t| < r / 2 := by
  have h := strictMono_turn hr zero_le_one le_rfl
  have h₂ : |r / 2| = r / 2 := abs_of_pos (half_pos hr)
  have e : r / 2 * turnFactor r 1 (r / 2) = r / 4 := by
    rw [turn_of_le hr h₂.le, h₂]; field_simp; ring
  have e' : -(r / 2) * turnFactor r 1 (-(r / 2)) = -(r / 4) := by
    rw [turn_of_le hr (abs_neg (r / 2) ▸ h₂.le), abs_neg, h₂]; field_simp; ring
  rw [abs_lt] at ht ⊢
  exact ⟨h.lt_iff_lt.1 (show -(r / 2) * turnFactor r 1 (-(r / 2)) < t * turnFactor r 1 t from
      e'.trans_lt ht.1),
    h.lt_iff_lt.1 (show t * turnFactor r 1 t < r / 2 * turnFactor r 1 (r / 2) from
      ht.2.trans_eq e.symm)⟩

/-- **The turn.**  A homeomorphism supported in a given neighbourhood, fixed on the plane `t = 0`,
regular off it and keeping its sides, that is `t ↦ t * |t| / r` near the origin and, along the
curves in the region `‖z‖ ≤ C * t ^ 2`, moves the first coordinate only by the turn. -/
theorem exists_squareTurn (C : ℝ) {U : Set (ℝ × G)} (hU : U ∈ 𝓝 0) :
    ∃ (r : ℝ) (e : (ℝ × G) ≃ₜ (ℝ × G)) (K : Set (ℝ × G)), 0 < r ∧ r ≤ 1 ∧ IsCompact K ∧ K ⊆ U ∧
      (∀ z, z ∉ K → e z = z) ∧ (∀ z, z.1 = 0 → e z = z) ∧
      (∀ z, z.1 ≠ 0 → (e z).1 ≠ 0 ∧ IsRegularAt e z) ∧
      (∀ t z, ‖z‖ ≤ C * t ^ 2 → e (t, z) = (t * turnFactor r 1 t, z)) ∧
      ∀ᶠ z in 𝓝 0, e z = (z.1 * |z.1| / r, z.2) := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  set r := min r₀ (2 * (|C| + 1))⁻¹
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hball : Metric.closedBall (0 : ℝ × G) r ⊆ U :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hball₀
  have hCr : C * r ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left (min_le_right r₀ (2 * (|C| + 1))⁻¹)
      (show 0 ≤ |C| + 1 by positivity)
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, ← mul_inv_rev] at this
    change (|C| + 1) * r ≤ _ at this
    nlinarith [le_abs_self C, hr]
  let b : ContDiffBump (0 : G) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f : ℝ × G → ℝ × G := fun z => (z.1 * turnFactor r (b z.2) z.1, z.2)
  have hcont : Continuous f := by
    have := b.continuous
    simp only [f, turnFactor]
    fun_prop
  have hoff : ∀ z, z ∉ Metric.closedBall (0 : ℝ × G) r → f z = z := fun z hz => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, not_and_or, not_le, not_le,
      Real.norm_eq_abs] at hz
    rcases hz with hz | hz
    · simp [f, turnFactor_of_le hr hz.le]
    · simp [f, turnFactor, b.zero_of_le_dist (x := z.2) (by simpa using hz.le)]
  have hinj : Injective f := fun z z' h => by
    simp only [f, Prod.mk.injEq] at h
    refine Prod.ext ((strictMono_turn hr b.nonneg b.le_one (c := b z.2)).injective ?_) h.2
    simpa [h.2] using h.1
  have hsurj : Surjective f := fun w => by
    have hg : Continuous fun t => t * turnFactor r (b w.2) t := by unfold turnFactor; fun_prop
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc
      (a := -(|w.1| + r)) (b := |w.1| + r) (by linarith [abs_nonneg w.1]) hg.continuousOn
      (show w.1 ∈ Icc _ _ by
        have h : r ≤ |(|w.1| + r)| := by rw [abs_of_pos (by positivity)]; linarith [abs_nonneg w.1]
        rw [turnFactor_of_le hr h, turnFactor_of_le hr (by rwa [abs_neg]), mul_one, mul_one]
        constructor <;> linarith [neg_abs_le w.1, le_abs_self w.1])
    exact ⟨(t, w.2), Prod.ext ht rfl⟩
  have hclosed : IsClosedMap f :=
    (isProperMap_iff_tendsto_cocompact.2 ⟨hcont, tendsto_id.congr' <| by
      filter_upwards [(isCompact_closedBall (0 : ℝ × G) r).compl_mem_cocompact] with z hz
      exact (hoff z hz).symm⟩).isClosedMap
  let e := (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hcont hclosed
  have he : ⇑e = f := rfl
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (inv_le_one_of_one_le₀ (by linarith [abs_nonneg C]))
  refine ⟨r, e, _, hr, hr1, isCompact_closedBall 0 r, hball, he ▸ hoff,
    fun z hz => ?_, fun z hz => ?_,
    fun t z hz => ?_, ?_⟩
  · rw [he]
    exact Prod.ext (by simp [f, hz]) rfl
  · have hpos := turnFactor_pos hr b.le_one (c := b z.2) hz
    refine ⟨by rw [he]; exact mul_ne_zero hz hpos.ne', ?_⟩
    rw [he]
    have hsm : ContDiffAt ℝ ∞ f z := by
      have habs : ContDiffAt ℝ ∞ (fun z : ℝ × G => |z.1|) z := contDiffAt_fst.abs hz
      have hb : ContDiffAt ℝ ∞ (fun z : ℝ × G => b z.2) z :=
        b.contDiff.contDiffAt.comp z contDiffAt_snd
      refine (contDiffAt_fst.mul ?_).prodMk contDiffAt_snd
      simp only [turnFactor]
      refine contDiffAt_const.sub (hb.mul (((Real.smoothTransition.contDiff.contDiffAt).comp z
        ?_).mul (contDiffAt_const.sub (habs.div_const r))))
      fun_prop
    refine .of_injective rfl hsm ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    have hd := hsm.differentiableAt (by simp)
    have hfd := hd.hasFDerivAt
    have h2 := ((ContinuousLinearMap.snd ℝ ℝ G).hasFDerivAt (x := f z)).comp z hfd
    have e2 := congrArg (fun L : ℝ × G →L[ℝ] G => L v) (h2.unique (hasFDerivAt_snd (p := z)))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', hv,
      Prod.snd_zero] at e2
    obtain ⟨d, hd0, -, hder⟩ := exists_hasDerivAt_turn hr b.nonneg b.le_one (c := b z.2) hz
    have hline : HasDerivAt (fun t : ℝ => ((t, z.2) : ℝ × G)) (1, 0) z.1 :=
      (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    have h1 : HasDerivAt (fun t : ℝ => (f (t, z.2)).1) (fderiv ℝ f z (1, 0)).1 z.1 :=
      ((ContinuousLinearMap.fst ℝ ℝ G).hasFDerivAt.comp z hfd).comp_hasDerivAt_of_eq z.1 hline rfl
    have hv' : v = v.1 • ((1 : ℝ), (0 : G)) := Prod.ext (by simp) (by simp [← e2])
    rw [hv', map_smul] at hv
    have := congrArg Prod.fst hv
    simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_zero, h1.unique hder, mul_eq_zero,
      hd0.ne', or_false] at this
    rw [hv', this, zero_smul]
  · rw [he]
    refine Prod.ext ?_ rfl
    simp only [f]
    rcases le_or_gt r |t| with h | h
    · rw [turnFactor_of_le hr h, turnFactor_of_le hr h]
    · rw [b.one_of_mem_closedBall (x := z)]
      rw [mem_closedBall_zero_iff]
      show ‖z‖ ≤ r / 2
      have : t ^ 2 ≤ r ^ 2 := by
        rw [← sq_abs t]; nlinarith [abs_nonneg t]
      rcases le_total C 0 with hC | hC <;>
        nlinarith [mul_le_mul_of_nonneg_left hCr hr.le, sq_nonneg t]
  · have hb : ∀ᶠ z : ℝ × G in 𝓝 0, b z.2 = 1 :=
      (continuous_snd.tendsto' _ 0 rfl).eventually b.eventuallyEq_one
    have ht : ∀ᶠ z : ℝ × G in 𝓝 0, 1 ≤ 2 - 4 * z.1 ^ 2 / r ^ 2 := by
      have : Tendsto (fun z : ℝ × G => 2 - 4 * z.1 ^ 2 / r ^ 2) (𝓝 0) (𝓝 2) :=
        (by fun_prop : Continuous _).tendsto' _ _ (by simp)
      exact this.eventually (Ici_mem_nhds (by norm_num))
    filter_upwards [hb, ht] with z hz ht
    rw [he]
    refine Prod.ext ?_ rfl
    simp only [f, turnFactor, hz, Real.smoothTransition.one_of_one_le ht]
    ring

/-- **The rim turn.**  Two linear maps `A` on `0 ≤ m` and `B` on `m ≤ 0` that agree on the
hyperplane and go to the sides of the plane `t = 0`, read through `t ↦ t * |t|`, become linear
near the origin by one homeomorphism supported in a given neighbourhood and regular off that
plane.  Along the line through `w`, read in the same way, the first coordinate still increases with
positive speed, and the others change at most `C * max 1 |t|` times as fast, `C` fixed before the
neighbourhood. -/
theorem exists_rimSmoothing {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : F ≃L[ℝ] ℝ × G) (m : F →L[ℝ] ℝ) {w : F} (hw : m w = 1)
    (hA : ∀ x, 0 < m x → 0 < (A x).1) (hB : ∀ x, m x < 0 → (B x).1 < 0)
    (hAB : ∀ x, m x = 0 → A x = B x) :
    ∃ C ≥ (0 : ℝ), ∀ U ∈ 𝓝 (0 : ℝ × G),
    ∃ (e : (ℝ × G) ≃ₜ (ℝ × G)) (K : Set (ℝ × G)), IsCompact K ∧ K ⊆ U ∧
      (∀ z, z ∉ K → e z = z) ∧ (∀ z, z.1 = 0 → e z = z) ∧
      (∀ z, z.1 ≠ 0 → IsRegularAt e z) ∧
      (∀ γ : ℝ → G, (∀ t, 0 ≤ t → γ t = (t * |t| / (A w).1) • (A w).2) →
        (∀ t, t ≤ 0 → γ t = (t * |t| / (B w).1) • (B w).2) →
          ∀ t, t ≠ 0 → ∃ d v, 0 < d ∧ HasDerivAt (fun t => e (t, γ t)) (d, v) t ∧
            ‖v‖ ≤ C * max 1 |t| * d) ∧
      ∀ φ : F → ℝ × G, Tendsto φ (𝓝 0) (𝓝 0) →
        (∀ᶠ x in 𝓝 0, 0 ≤ m x → ((φ x).1 * |(φ x).1|, (φ x).2) = A x) →
        (∀ᶠ x in 𝓝 0, m x ≤ 0 → ((φ x).1 * |(φ x).1|, (φ x).2) = B x) →
          ∃ L : F ≃L[ℝ] ℝ × G, e ∘ φ =ᶠ[𝓝 0] L := by
  have ha : 0 < (A w).1 := hA w (hw ▸ one_pos)
  have hb : 0 < (B w).1 := by simpa using hB (-w) (by simp [hw])
  set C := max (‖(A w).2‖ / (A w).1) (‖(B w).2‖ / (B w).1)
  set C' := max (2 * C)
    ((‖(B w).2‖ + ‖(A w - B w).2‖) / (B w).1 / min (1 / 2) ((A w).1 / (B w).1))
  have hC : 0 ≤ C := le_max_of_le_left (div_nonneg (norm_nonneg _) ha.le)
  refine ⟨C', le_max_of_le_left (by linarith), fun U hU => ?_⟩
  obtain ⟨r, e₁, K₁, hr, hr1, hK₁, hK₁U, hoff₁, hfix₁, hreg₁, hcone, hev₁⟩ := exists_squareTurn C hU
  let D : (ℝ × G) ≃L[ℝ] ℝ × G :=
    (LinearEquiv.smulOfNeZero ℝ ℝ r⁻¹ (inv_ne_zero hr.ne')).toContinuousLinearEquiv.prodCongr
      (.refl ℝ G)
  have hD : ∀ z, D z = (z.1 / r, z.2) := fun z => by simp [D, div_eq_inv_mul]
  -- on the hyperplane both maps go to the plane, so each is that plane and one direction
  have hplane : ∀ y, m y = 0 → (B y).1 = 0 := fun y hy => by
    by_contra hne
    have := hB ((((B w).1 + 1) / (B y).1) • y - w) (by simp [hy, hw])
    simp only [map_sub, map_smul, Prod.fst_sub, Prod.smul_fst, smul_eq_mul,
      div_mul_cancel₀ _ hne] at this
    linarith
  have hsplit : ∀ x, m (x - m x • w) = 0 := fun x => by simp [hw]
  have hlB : ∀ x, (B x).1 = m x * (B w).1 := fun x => by
    simpa [sub_eq_zero] using hplane _ (hsplit x)
  have hlA : ∀ x, (A x).1 = m x * (A w).1 := fun x => by
    simpa [← hAB _ (hsplit x), sub_eq_zero] using hplane _ (hsplit x)
  have hdiff : ∀ x, A x - B x = m x • (A w - B w) := fun x => by
    have := hAB _ (hsplit x)
    rw [map_sub, map_smul, map_sub, map_smul, sub_eq_sub_iff_sub_eq_sub] at this
    rw [this, smul_sub]
  -- the bend of the side of `B` onto that of `A`
  set n : ℝ × G := (1, (r / (B w).1) • (B w).2) with hn₀
  set V : ℝ × G := (r / (B w).1) • D (A w - B w) with hV
  have hV1 : V.1 = (A w).1 / (B w).1 - 1 := by
    rw [hV, hD]; simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul]; field_simp
  have hV0 : 0 < 1 + ContinuousLinearMap.fst ℝ ℝ G V := by simpa [hV1] using div_pos ha hb
  have hU₂ : U ∩ {z | |z.1| < r / 4} ∈ 𝓝 (0 : ℝ × G) :=
    inter_mem hU ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (by simpa using div_pos hr four_pos))
  obtain ⟨e₂, K₂, hK₂, hK₂U, he₂, hgerm, hvel⟩ := exists_kinkBend (ContinuousLinearMap.fst ℝ ℝ G)
    (n := n) (V := V) rfl hV0 hU₂ (show 0 < (2 * (|V.1| + 1))⁻¹ by positivity)
  refine ⟨e₁.trans e₂, K₁ ∪ K₂, hK₁.union hK₂,
    union_subset hK₁U (hK₂U.trans inter_subset_left), fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_, fun γ hγA hγB t ht => ?_, fun φ hφ hp hn' => ?_⟩
  · rw [Homeomorph.trans_apply, hoff₁ z (fun h => hz (.inl h)), he₂.eq_self z fun h => hz (.inr h)]
  · rw [Homeomorph.trans_apply, hfix₁ z hz, he₂.eq_self_of_nonneg z (by simp [hz])]
  · obtain ⟨hne, hreg⟩ := hreg₁ z hz
    refine IsRegularAt.comp (g := e₂) ?_ hreg
    rcases hne.lt_or_gt with h | h
    · exact he₂.regular _ (by simpa using h)
    · refine IsRegularAt.id.congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (eventually_gt_nhds h)] with y hy
      exact he₂.eq_self_of_nonneg y (by simpa using hy.le)
  · -- the line
    set T : ℝ → ℝ := fun t => t * turnFactor r 1 t with hT
    have hT0 : T 0 = 0 := by simp [hT]
    have he₁ : ∀ t, e₁ (t, γ t) = (T t, γ t) := fun t => by
      refine hcone t _ ?_
      rcases le_total 0 t with h | h
      · rw [hγA t h, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_abs, abs_mul_abs_self,
          abs_of_pos ha, div_mul_eq_mul_div, ← sq, mul_div_assoc, mul_comm C]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg t)
      · rw [hγB t h, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_abs, abs_mul_abs_self,
          abs_of_pos hb, div_mul_eq_mul_div, ← sq, mul_div_assoc, mul_comm C]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg t)
    have hTm : StrictMono T := strictMono_turn hr zero_le_one le_rfl
    obtain ⟨d, hd, hTf, hTd⟩ := exists_hasDerivAt_turn hr zero_le_one le_rfl ht
    simp only [Homeomorph.trans_apply, he₁]
    by_cases hin : t < 0 ∧ |t| < r / 2
    · obtain ⟨ht0, htr⟩ := hin
      have hline : ∀ᶠ s in 𝓝 t, T s = -(s ^ 2 / r) ∧ (T s, γ s) = T s • n := by
        filter_upwards [eventually_lt_nhds ht0,
          (continuous_abs.tendsto t).eventually (eventually_lt_nhds htr)] with s hs hsr
        have e : T s = -(s ^ 2 / r) := by
          rw [hT]; simp only
          rw [turn_of_le hr hsr.le, abs_of_neg hs]
          ring
        refine ⟨e, Prod.ext (by simp [hn₀]) ?_⟩
        simp only [hn₀, Prod.smul_snd, smul_smul]
        rw [e, hγB s hs.le, abs_of_neg hs]
        congr 1
        field_simp
      have hu : T t < 0 := hT0 ▸ hTm ht0
      obtain ⟨c, ⟨hc₁, hc₂⟩, hc⟩ := hvel (T t) hu
      have hab := div_pos ha hb
      have hlow : min (1 / 2) ((A w).1 / (B w).1) ≤ 1 + c * V.1 := by
        have h2 : (2 * (|V.1| + 1))⁻¹ * |V.1| ≤ 1 / 2 := by
          rw [inv_mul_le_iff₀ (by positivity)]; linarith [abs_nonneg V.1]
        rcases le_total 0 c with h | h
        · rcases le_total 0 V.1 with h' | h'
          · exact (min_le_left _ _).trans (by nlinarith [mul_nonneg h h'])
          · exact (min_le_right _ _).trans
              (by nlinarith [mul_nonneg (sub_nonneg.2 hc₂) (neg_nonneg.2 h')])
        · refine (min_le_left _ _).trans ?_
          nlinarith [mul_nonneg (show 0 ≤ c + (2 * (|V.1| + 1))⁻¹ by linarith) (abs_nonneg V.1),
            neg_abs_le V.1, le_abs_self V.1]
      have hmin : 0 < min (1 / 2) ((A w).1 / (B w).1) := lt_min one_half_pos hab
      have hpos := hmin.trans_le hlow
      have hn2 : ‖n.2 + c • V.2‖ ≤ (‖(B w).2‖ + ‖(A w - B w).2‖) / (B w).1 := by
        have hc' : |c| ≤ 1 := abs_le.2 ⟨le_trans (neg_le_neg (inv_le_one_of_one_le₀
          (by linarith [abs_nonneg V.1]))) hc₁, hc₂⟩
        have hrb : ‖r / (B w).1‖ ≤ 1 / (B w).1 := by
          rw [Real.norm_eq_abs, abs_of_pos (div_pos hr hb)]; gcongr
        have e : V.2 = (r / (B w).1) • (A w - B w).2 := by rw [hV, hD]; rfl
        refine (norm_add_le _ _).trans ?_
        simp only [hn₀, e, norm_smul]
        rw [Real.norm_eq_abs c, add_div]
        refine add_le_add ?_ ((mul_le_of_le_one_left (by positivity) hc').trans ?_) <;>
          exact (mul_le_mul_of_nonneg_right hrb (norm_nonneg _)).trans_eq (one_div_mul_eq_div _ _)
      refine ⟨(1 + c * V.1) * d, d • (n.2 + c • V.2), mul_pos hpos hd, ?_, ?_⟩
      · refine ((hc.scomp t hTd).congr_deriv ?_).congr_of_eventuallyEq ?_
        · refine Prod.ext ?_ rfl
          simp [hn₀]; ring
        · filter_upwards [hline] with s hs
          simp [hs.2]
      · have hratio : ‖n.2 + c • V.2‖ ≤ C' * (1 + c * V.1) := by
          refine hn2.trans ?_
          refine le_trans (le_of_eq (div_mul_cancel₀ _ hmin.ne').symm) ?_
          exact mul_le_mul (le_max_right _ _) hlow hmin.le (le_max_of_le_left (by linarith))
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd]
        calc d * ‖n.2 + c • V.2‖ ≤ d * (C' * (1 + c * V.1) * max 1 |t|) :=
              mul_le_mul_of_nonneg_left (hratio.trans (le_mul_of_one_le_right
                (mul_nonneg (le_max_of_le_left (by linarith)) hpos.le) (le_max_left _ _))) hd.le
          _ = _ := by ring
    · obtain ⟨v, hγd, hv⟩ : ∃ v, HasDerivAt γ v t ∧ ‖v‖ ≤ 2 * C * |t| := by
        have hq : HasDerivAt (fun s : ℝ => s * |s|) (2 * |t|) t :=
          ((hasDerivAt_id t).mul (hasDerivAt_abs ht)).congr_deriv (by
            simp only [id, one_mul]; rw [mul_comm t, sign_mul_self]; ring)
        have key : ∀ p : ℝ × G, 0 < p.1 → ‖p.2‖ / p.1 ≤ C →
            HasDerivAt (fun s : ℝ => (s * |s| / p.1) • p.2) ((2 * |t| / p.1) • p.2) t ∧
              ‖(2 * |t| / p.1) • p.2‖ ≤ 2 * C * |t| := fun p hp hpC => by
          refine ⟨(hq.div_const p.1).smul_const p.2, ?_⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
            show 2 * |t| / p.1 * ‖p.2‖ = 2 * (‖p.2‖ / p.1) * |t| by ring]
          gcongr
        rcases lt_or_gt_of_ne ht with h | h
        · obtain ⟨h₁, h₂⟩ := key (B w) hb (le_max_right _ _)
          exact ⟨_, h₁.congr_of_eventuallyEq
            ((eventually_lt_nhds h).mono fun s hs => hγB s hs.le), h₂⟩
        · obtain ⟨h₁, h₂⟩ := key (A w) ha (le_max_left _ _)
          exact ⟨_, h₁.congr_of_eventuallyEq
            ((eventually_gt_nhds h).mono fun s hs => hγA s hs.le), h₂⟩
      refine ⟨d, v, hd, HasDerivAt.congr_of_eventuallyEq (hTd.prodMk hγd) ?_, hv.trans ?_⟩
      swap
      · have : |t| ≤ max 1 |t| * d := by
          rcases le_or_gt r |t| with h | h
          · rw [turnFactor_of_le hr h] at hTf
            exact (le_max_right 1 _).trans (le_mul_of_one_le_right (by positivity) hTf)
          · have h' : |t| / r ≤ turnFactor r 1 t := by
              rw [turnFactor]
              nlinarith [Real.smoothTransition.le_one (2 - 4 * t ^ 2 / r ^ 2),
                (div_lt_one hr).2 h]
            have hle := (le_div_iff₀ hr).2 (mul_le_of_le_one_right (abs_nonneg t) hr1)
            exact (hle.trans (h'.trans hTf)).trans
              (le_mul_of_one_le_left hd.le (le_max_left _ _))
        calc 2 * C * |t| ≤ 2 * C * (max 1 |t| * d) :=
              mul_le_mul_of_nonneg_left this (by linarith)
          _ ≤ C' * (max 1 |t| * d) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ = _ := by ring
      have hnot : (T t, γ t) ∉ K₂ ∨ 0 < T t := by
        rcases lt_or_gt_of_ne ht with h | h
        · exact .inl fun hk => hin ⟨h, abs_lt_of_abs_turn_lt hr (hK₂U hk).2⟩
        · exact .inr (hT0 ▸ hTm h)
      rcases hnot with h | h
      · filter_upwards [(hTd.continuousAt.prodMk hγd.continuousAt).eventually
          (hK₂.isClosed.isOpen_compl.mem_nhds h)] with s hs
        exact he₂.eq_self _ hs
      · filter_upwards [hTd.continuousAt.eventually (eventually_gt_nhds h)] with s hs
        exact he₂.eq_self_of_nonneg _ (by simpa using hs.le)
  · refine ⟨A.trans D, ?_⟩
    have ht : Tendsto (fun x => D (B x)) (𝓝 0) (𝓝 0) :=
      (B.trans D).continuous.tendsto' 0 0 (by simp)
    filter_upwards [hφ.eventually hev₁, hp, hn', ht.eventually hgerm] with x hx hp hn' hg
    have hx' : e₁ (φ x) = D ((φ x).1 * |(φ x).1|, (φ x).2) := by rw [hx, hD]
    rw [comp_apply, Homeomorph.trans_apply, hx']
    rcases le_total 0 (m x) with h | h
    · rw [hp h, he₂.eq_self_of_nonneg]
      · rfl
      · show 0 ≤ (D (A x)).1
        rw [hD]
        exact div_nonneg ((hlA x).symm ▸ mul_nonneg h ha.le) hr.le
    · have e : ContinuousLinearMap.fst ℝ ℝ G (D (B x)) = m x * ((B w).1 / r) := by
        rw [ContinuousLinearMap.coe_fst', hD, hlB x, mul_div_assoc]
      rw [hn' h, hg (e ▸ mul_nonpos_of_nonpos_of_nonneg h (by positivity)), e, hV, smul_smul,
        show m x * ((B w).1 / r) * (r / (B w).1) = m x by field_simp, ← map_smul, ← hdiff,
        ← map_add, add_sub_cancel]
      rfl

end FieldTheoryResults.Orbifold
