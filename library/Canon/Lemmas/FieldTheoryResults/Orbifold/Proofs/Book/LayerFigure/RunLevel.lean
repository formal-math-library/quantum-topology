/-
The level of a run with its linear terms, and the changes of heights in two bands.
-/
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.Analysis.RescalingAdjust
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.BandSquash
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.FrontMotion

/-!
# The level of a run

A run rests on a staircase `φ`; about each place `c i` of a coupon it is tilted by a linear term
of the order of the factor `ε` of the squash.  On the plateau about a coupon the squashed height
is then a constant and `ε` times an affine function, and on a slope the staircase decides the
sign once `ε` is small.  The squashes of two bands of heights together, or two changes that make
given functions of the height linear, are motions of the cube that keep the side of the viewer.

## Main definitions

* `FieldTheoryResults.Orbifold.runLevel`: the tilted staircase.

## Main results

* `FieldTheoryResults.Orbifold.eventually_runLevel_mem`, `FieldTheoryResults.Orbifold.eventually_slope_runLevel`: the
  level stays in the band, and its slope decides the sign, for small `ε`.
* `FieldTheoryResults.Orbifold.fderiv_bandSquash`: the derivative of a squash onto such a level.
* `FieldTheoryResults.Orbifold.exists_runSquash`: the squash of two bands as a motion.
* `FieldTheoryResults.Orbifold.exists_linearisedHeights`: the linearising change of two bands as a motion.
-/

open Set Filter Topology RibbonGraphB
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {ι : Type*} [Fintype ι] {base A r r' ε : ℝ} {φ : ℝ → ℝ} {c k : ι → ℝ}

/-- The linear term of one coupon, cut off about its place. -/
def tiltTerm (c k r' u : ℝ) : ℝ :=
  k * (u - c) * bandWeight (c - 2 * r') (c - r') (c + r') (c + 2 * r') u

/-- **The level of a run**: a staircase and small linear terms about the coupons. -/
def runLevel (base A : ℝ) (φ : ℝ → ℝ) (c k : ι → ℝ) (r' ε u : ℝ) : ℝ :=
  base + A * φ u + ε * ∑ i, tiltTerm (c i) (k i) r' u

/-- The linear term is smooth. -/
theorem contDiff_tiltTerm (c k r' : ℝ) : ContDiff ℝ ∞ (tiltTerm c k r') :=
  (contDiff_const.mul (contDiff_id.sub contDiff_const)).mul (contDiff_bandWeight ..)

/-- The linear term is linear about the place. -/
theorem tiltTerm_of_near (hr' : 0 < r') {c k u : ℝ} (hu : |u - c| ≤ r') :
    tiltTerm c k r' u = k * (u - c) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hu
  rw [tiltTerm, bandWeight_eq_one (by linarith) (by linarith) ⟨by linarith, by linarith⟩, mul_one]

/-- The linear term vanishes away from the place. -/
theorem tiltTerm_of_far (hr' : 0 < r') {c k u : ℝ} (hu : 2 * r' ≤ |u - c|) :
    tiltTerm c k r' u = 0 := by
  rw [tiltTerm, bandWeight_eq_zero (by linarith) (by linarith) fun h => hu.not_gt
    (abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩), mul_zero]

/-- The linear term is small. -/
theorem abs_tiltTerm_le (hr' : 0 < r') (c k u : ℝ) : |tiltTerm c k r' u| ≤ |k| * (2 * r') := by
  rcases le_or_gt (2 * r') |u - c| with h | h
  · rw [tiltTerm_of_far hr' h, abs_zero]
    positivity
  · obtain ⟨h₀, h₁⟩ := bandWeight_mem (p := c - 2 * r') (a := c - r') (b := c + r')
      (q := c + 2 * r') u
    rw [tiltTerm, abs_mul, abs_mul, abs_of_nonneg h₀]
    exact (mul_le_of_le_one_right (by positivity) h₁).trans
      (mul_le_mul_of_nonneg_left h.le (abs_nonneg k))

/-- The level is smooth. -/
theorem contDiff_runLevel (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (runLevel base A φ c k r' ε) :=
  (contDiff_const.add (contDiff_const.mul hφ)).add
    (contDiff_const.mul (ContDiff.sum fun _ _ => contDiff_tiltTerm ..))

/-- About a place the level is the staircase and one linear term. -/
theorem runLevel_of_near (hr' : 0 < r') (hsep : ∀ i j, i ≠ j → 3 * r' ≤ |c i - c j|) {i : ι}
    {u : ℝ} (hu : |u - c i| ≤ r') :
    runLevel base A φ c k r' ε u = base + A * φ u + ε * (k i * (u - c i)) := by
  rw [runLevel, Finset.sum_eq_single i (fun j _ hj => tiltTerm_of_far hr' ?_) (by simp),
    tiltTerm_of_near hr' hu]
  have h₁ := hsep i j (Ne.symm hj)
  have h₂ := abs_sub_le (c i) u (c j)
  rw [abs_sub_comm (c i) u] at h₂
  linarith

/-- The slope is made by the staircase and one linear term about a place. -/
theorem deriv_runLevel_of_near (hφ : ContDiff ℝ ∞ φ) (hr' : 0 < r')
    (hsep : ∀ i j, i ≠ j → 3 * r' ≤ |c i - c j|) {i : ι} {u : ℝ} (hu : |u - c i| < r') :
    deriv (runLevel base A φ c k r' ε) u = A * deriv φ u + ε * k i := by
  have h : HasDerivAt (fun v => base + A * φ v + ε * (k i * (v - c i)))
      (A * deriv φ u + ε * (k i * 1)) u :=
    ((((hφ.differentiable (by simp) u).hasDerivAt).const_mul A).const_add base).add
      ((((hasDerivAt_id u).sub_const _).const_mul (k i)).const_mul ε)
  rw [mul_one] at h
  refine (h.congr_of_eventuallyEq ?_).deriv
  filter_upwards [(isOpen_lt (by fun_prop : Continuous fun v => |v - c i|)
    continuous_const).mem_nhds hu] with v hv
  exact runLevel_of_near hr' hsep hv.le

/-- **The plateau**: the level is linear about a place where the staircase rests. -/
theorem runLevel_of_plateau (hr : 0 < r) (hr' : r < r') (hφ : ContDiff ℝ ∞ φ)
    (hsep : ∀ i j, i ≠ j → 3 * r' ≤ |c i - c j|)
    (hrest : ∀ i, ∀ v, |v - c i| ≤ r → deriv φ v = 0) {i : ι} {u : ℝ} (hu : |u - c i| ≤ r) :
    runLevel base A φ c k r' ε u = base + A * φ (c i) + ε * (k i * (u - c i)) ∧
      deriv (runLevel base A φ c k r' ε) u = ε * k i := by
  refine ⟨?_, by rw [deriv_runLevel_of_near hφ (hr.trans hr') hsep (hu.trans_lt hr'), hrest i u hu,
    mul_zero, zero_add]⟩
  rw [runLevel_of_near (hr.trans hr') hsep (hu.trans hr'.le)]
  have hd : ∀ v ∈ Metric.closedBall (c i) r, DifferentiableAt ℝ φ v := fun v _ =>
    hφ.differentiable (by simp) v
  have := (convex_closedBall (c i) r).norm_image_sub_le_of_norm_deriv_le hd (C := 0)
    (fun v hv => by rw [hrest i v (by simpa [Real.dist_eq] using hv), norm_zero])
    (Metric.mem_closedBall_self hr.le) (show u ∈ Metric.closedBall (c i) r by
      simpa [Real.dist_eq] using hu)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  rw [this]

/-- Away from the places the slope is that of the staircase. -/
theorem deriv_runLevel_of_far (hφ : ContDiff ℝ ∞ φ) (hr' : 0 < r') {u : ℝ}
    (hu : ∀ i, 2 * r' < |u - c i|) :
    deriv (runLevel base A φ c k r' ε) u = A * deriv φ u := by
  have h : HasDerivAt (fun v => base + A * φ v) (A * deriv φ u) u :=
    (((hφ.differentiable (by simp) u).hasDerivAt).const_mul A).const_add base
  refine (h.congr_of_eventuallyEq ?_).deriv
  have hev : ∀ i, ∀ᶠ v in 𝓝 u, 2 * r' < |v - c i| := fun i =>
    (continuous_id.sub continuous_const).abs.continuousAt.eventually (eventually_gt_nhds (hu i))
  filter_upwards [eventually_all.2 hev] with v hv
  simp [runLevel, tiltTerm_of_far hr' (hv _).le]

/-- **The level stays in the band** for small `ε`. -/
theorem eventually_runLevel_mem (hr' : 0 < r') (hφ : ∀ u, φ u ∈ Icc (-1 : ℝ) 1) {a b w : ℝ}
    (hlow : a < base - |A|) (hhigh : base + |A| < b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u,
      runLevel base A φ c k r' ε u ∈ Icc (a + ε * w) (b - ε * w) := by
  set M := ∑ i, |k i| * (2 * r')
  have h : ∀ᶠ ε in 𝓝 (0 : ℝ), ε * (M + |w|) < base - |A| - a ∧ ε * (M + |w|) < b - (base + |A|) :=
    ((continuous_id.mul continuous_const).continuousAt.eventually
      (eventually_lt_nhds (by simpa using sub_pos.2 hlow))).and
      ((continuous_id.mul continuous_const).continuousAt.eventually
        (eventually_lt_nhds (by simpa using sub_pos.2 hhigh)))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with ε hε (hε0 : 0 < ε) u
  have hA : |A * φ u| ≤ |A| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg A) (abs_le.2 (hφ u))
  have hs : |∑ i, tiltTerm (c i) (k i) r' u| ≤ M :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_tiltTerm_le hr' _ _ u)
  constructor <;> rw [runLevel] <;>
    nlinarith [abs_le.1 hA, abs_le.1 hs, le_abs_self w, mul_le_mul_of_nonneg_left
      (abs_le.1 hs).1 hε0.le, mul_le_mul_of_nonneg_left (abs_le.1 hs).2 hε0.le]

/-- **On a slope the staircase decides**: where it has the sign of `σ` on a compact set, a curve
that does not turn faster than `C` times its movement across rises with that sign, for small
`ε`. -/
theorem eventually_slope_runLevel (hφ : ContDiff ℝ ∞ φ) {σ : ℝ} {Z : Set ℝ} (hZ : IsCompact Z)
    (hpos : ∀ u ∈ Z, 0 < σ * (A * deriv φ u)) (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ∈ Z, ∀ v w : ℝ, v ≠ 0 → |w| ≤ C * |v| →
      0 < σ * (v * (deriv (runLevel base A φ c k r' ε) u * v + ε * w)) := by
  set g : ℝ → ℝ := fun u => ∑ i, tiltTerm (c i) (k i) r' u
  have hg : ContDiff ℝ ∞ g := ContDiff.sum fun _ _ => contDiff_tiltTerm ..
  obtain ⟨B, hB⟩ := hZ.exists_bound_of_continuousOn (hg.continuous_deriv (by simp)).continuousOn
  obtain ⟨δ, hδ, hδZ⟩ : ∃ δ, 0 < δ ∧ ∀ u ∈ Z, δ ≤ σ * (A * deriv φ u) := by
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨u₀, hu₀, hmin⟩ := hZ.exists_isMinOn hne (f := fun u => σ * (A * deriv φ u))
      (continuous_const.mul (continuous_const.mul (hφ.continuous_deriv (by simp)))).continuousOn
    exact ⟨_, hpos u₀ hu₀, hmin⟩
  have h : ∀ᶠ ε in 𝓝 (0 : ℝ), ε * (|σ| * (|B| + |C|)) < δ :=
    (continuous_id.mul continuous_const).continuousAt.eventually
      (eventually_lt_nhds (by simpa using hδ))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with ε hε (hε0 : 0 < ε) u hu v w hv hw
  have hd : deriv (runLevel base A φ c k r' ε) u = A * deriv φ u + ε * deriv g u := by
    exact ((((hφ.differentiable (by simp) u).hasDerivAt.const_mul A).const_add base).add
      (((hg.differentiable (by simp) u).hasDerivAt).const_mul ε)).deriv
  rw [hd]
  have hv2 : 0 < v ^ 2 := by positivity
  have h₁ : |σ * (v * (deriv g u * v + w))| ≤ |σ| * (|B| + |C|) * v ^ 2 := by
    rw [abs_mul, abs_mul, mul_assoc, ← sq_abs v]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg σ)
    calc |v| * |deriv g u * v + w| ≤ |v| * (|B| * |v| + |C| * |v|) := by
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_))
            (abs_nonneg v)
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_right ((hB u hu).trans (le_abs_self B)) (abs_nonneg v)
          · exact hw.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg v))
      _ = (|B| + |C|) * |v| ^ 2 := by ring
  have e : σ * (v * ((A * deriv φ u + ε * deriv g u) * v + ε * w)) =
      σ * (A * deriv φ u) * v ^ 2 + ε * (σ * (v * (deriv g u * v + w))) := by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left (abs_le.1 h₁).1 hε0.le,
    mul_le_mul_of_nonneg_right (hδZ u hu) hv2.le, mul_lt_mul_of_pos_right hε hv2]

/-- The derivative upwards of a height is that of its restriction to a vertical line. -/
theorem fderiv_up_eq {S : ℝ × ℝ × ℝ → ℝ} {x : ℝ × ℝ × ℝ} {D : ℝ} (hS : DifferentiableAt ℝ S x)
    (h : HasDerivAt (fun s => S (x.1, x.2.1, s)) D x.2.2) : fderiv ℝ S x (0, 0, 1) = D :=
  HasDerivAt.unique (f := fun s => S (x.1, x.2.1, s))
    (hS.hasFDerivAt.comp_hasDerivAt x.2.2 ((hasDerivAt_const x.2.2 x.1).prodMk
      ((hasDerivAt_const x.2.2 x.2.1).prodMk (hasDerivAt_id x.2.2)))) h

section Squash

variable {p a b q : ℝ} {κ : ℝ × ℝ → ℝ} {τ : ℝ → ℝ}

/-- A squash onto a level that varies only across does not change along the depth, where its
proportion is locally constant or off the band. -/
theorem fderiv_bandSquash_depth (hpa : p < a) (hbq : b < q) (hκ : ContDiff ℝ ∞ κ)
    (hτ : ContDiff ℝ ∞ τ) {x : ℝ × ℝ × ℝ}
    (h : κ =ᶠ[𝓝 (x.1, x.2.1)] (fun _ => κ (x.1, x.2.1)) ∨ x.2.2 ∉ Ioo p q) :
    fderiv ℝ (bandSquash p a b q ε κ fun y => τ y.2) x (1, 0, 0) = 0 := by
  have hS := (contDiff_bandSquash (p := p) (a := a) (b := b) (q := q) (ε := ε) hκ
    (hτ.comp (contDiff_snd (E := ℝ) (F := ℝ)))).differentiable (by simp) x
  have hline : HasDerivAt (fun s => (s, x.2.1, x.2.2)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) x.1 :=
    (hasDerivAt_id x.1).prodMk ((hasDerivAt_const x.1 x.2.1).prodMk (hasDerivAt_const x.1 x.2.2))
  refine HasDerivAt.unique (hS.hasFDerivAt.comp_hasDerivAt x.1 hline) ?_
  refine (hasDerivAt_const x.1 (bandSquash p a b q ε κ (fun y => τ y.2) x)).congr_of_eventuallyEq ?_
  rcases h with h | h
  · filter_upwards [((continuous_id.prodMk continuous_const).tendsto x.1).eventually h] with s hs
    simp only [Function.comp, bandSquash, id_eq] at hs ⊢
    rw [hs]
  · filter_upwards with s
    rw [Function.comp, bandSquash_eq_self hpa hbq (.inl h),
      bandSquash_eq_self hpa hbq (x := (s, x.2.1, x.2.2)) (.inl h)]

/-- **The derivative of the squash at full proportion**: a positive part of the change of height
and, weighted, the slope of the level times the movement across. -/
theorem fderiv_bandSquash (hpa : p < a) (hbq : b < q) (hκ : ContDiff ℝ ∞ κ)
    (hτ : ContDiff ℝ ∞ τ) {x : ℝ × ℝ × ℝ} (h1 : κ =ᶠ[𝓝 (x.1, x.2.1)] fun _ => 1)
    (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (bandSquash p a b q ε κ fun y => τ y.2) x v =
        fderiv ℝ (bandSquash p a b q ε κ fun y => τ y.2) x (0, 0, 1) * v.2.2 +
          bandWeight p a b q x.2.2 * deriv τ x.2.1 * v.2.1 ∧
      (x.2.2 ∈ Ioo a b →
        fderiv ℝ (bandSquash p a b q ε κ fun y => τ y.2) x v =
          ε * v.2.2 + deriv τ x.2.1 * v.2.1) := by
  set S := bandSquash p a b q ε κ fun y => τ y.2
  have hS : DifferentiableAt ℝ S x := (contDiff_bandSquash hκ
    (hτ.comp (contDiff_snd (E := ℝ) (F := ℝ)))).differentiable (by simp) x
  have hdepth : fderiv ℝ S x (1, 0, 0) = 0 :=
    fderiv_bandSquash_depth hpa hbq hκ hτ (.inl (by rw [h1.self_of_nhds]; exact h1))
  have hacross : fderiv ℝ S x (0, 1, 0) = bandWeight p a b q x.2.2 * deriv τ x.2.1 := by
    have hline : HasDerivAt (fun s => (x.1, s, x.2.2)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) x.2.1 :=
      (hasDerivAt_const x.2.1 x.1).prodMk ((hasDerivAt_id x.2.1).prodMk
        (hasDerivAt_const x.2.1 x.2.2))
    refine HasDerivAt.unique (hS.hasFDerivAt.comp_hasDerivAt x.2.1 hline) ?_
    refine (((((hτ.differentiable (by simp) x.2.1).hasDerivAt).add_const
      (ε * (x.2.2 - (p + q) / 2))).sub_const x.2.2).const_mul
      (bandWeight p a b q x.2.2) |>.const_add x.2.2).congr_of_eventuallyEq ?_
    filter_upwards [((continuous_const.prodMk continuous_id).tendsto x.2.1).eventually h1]
      with s hs
    simp only [Function.comp, S, bandSquash, id_eq] at hs ⊢
    rw [hs, one_mul]
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + v.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      v.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by simp
  have hsum : fderiv ℝ S x v = fderiv ℝ S x (0, 0, 1) * v.2.2 +
      bandWeight p a b q x.2.2 * deriv τ x.2.1 * v.2.1 := by
    conv_lhs => rw [hv]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hdepth, hacross]
    simp only [smul_eq_mul]
    ring
  refine ⟨hsum, fun hT => ?_⟩
  have hup : fderiv ℝ S x (0, 0, 1) = ε := fderiv_up_eq hS <| by
    refine (((hasDerivAt_id x.2.2).sub_const ((p + q) / 2)).const_mul ε |>.const_add
      (τ x.2.1)).congr_of_eventuallyEq ?_ |>.congr_deriv (mul_one ε)
    filter_upwards [Ioo_mem_nhds hT.1 hT.2] with s hs
    exact bandSquash_eq_level hpa hbq (x := (x.1, x.2.1, s)) (Ioo_subset_Icc_self hs)
      h1.self_of_nhds
  rw [hsum, hup, bandWeight_eq_one hpa hbq (Ioo_subset_Icc_self hT), one_mul]

end Squash

/-- **The changes of two bands of heights together are a motion** of the cube. -/
theorem exists_bandsMotion {P : Set (ℝ × ℝ)} (hPc : IsCompact P) (hP : P ⊆ openSquare)
    {p q : Bool → ℝ} (hpq : ∀ j, p j < q j) (h0 : 0 < p false) (hsep : q false < p true)
    (h1 : q true < 1) {S : Bool → ℝ × ℝ × ℝ → ℝ} (hS : ∀ j, ContDiff ℝ ∞ (S j))
    (hpos : ∀ j d u T, ∃ D, 0 < D ∧ HasDerivAt (fun s => S j (d, u, s)) D T)
    (hid : ∀ j x, x.2.2 ∉ Ioo (p j) (q j) ∨ (x.1, x.2.1) ∉ P → S j x = x.2.2) :
    ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
      (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ K, G t x = x) ∧ (∀ t, Function.Injective (G t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
        (fderiv ℝ (G t) x (0, 0, 1))) ∧
      (∀ j x, x.2.2 ∈ Icc (p j) (q j) → G 1 =ᶠ[𝓝 x] (fun y => (y.1, y.2.1, S j y)) ∧
        ∀ v, fderiv ℝ (G 1) x v = (v.1, v.2.1, fderiv ℝ (S j) x v)) ∧
      (∀ x, (∀ j, x.2.2 ∉ Icc (p j) (q j)) → G 1 =ᶠ[𝓝 x] id) ∧
      ∀ x, (∀ j, x.2.2 ∈ Icc (p j) (q j) → fderiv ℝ (S j) x (1, 0, 0) = 0) →
        KeepsViewer (fderiv ℝ (G 1) x) := by
  set U : ℝ × ℝ × ℝ → ℝ := fun x => S false x + S true x - x.2.2 with hU
  have hUs : ContDiff ℝ ∞ U := ((hS false).add (hS true)).sub (contDiff_snd.comp contDiff_snd)
  have hoff : ∀ j x, x.2.2 ∉ Icc (p j) (q j) → (fun y => S j y) =ᶠ[𝓝 x] fun y => y.2.2 :=
    fun j x hx => by
      filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds
        (isClosed_Icc.isOpen_compl.mem_nhds hx)] with y hy
      exact hid j y (.inl fun h => hy (Ioo_subset_Icc_self h))
  have hnear : ∀ j x, x.2.2 ∈ Icc (p j) (q j) → U =ᶠ[𝓝 x] S j := fun j x hx => by
    filter_upwards [hoff (!j) x fun h => by
      cases j <;> simp only [Bool.not_false, Bool.not_true] at h <;>
        linarith [hx.1, hx.2, h.1, h.2]] with y hy
    cases j <;> simp only [Bool.not_false, Bool.not_true] at hy <;> simp [hU, hy]
  have hout : ∀ x, (∀ j, x.2.2 ∉ Icc (p j) (q j)) → U =ᶠ[𝓝 x] fun y => y.2.2 := fun x hx => by
    filter_upwards [hoff false x (hx false), hoff true x (hx true)] with y hy hy'
    simp [hU, hy, hy']
  have hUd : ∀ d u T, ∃ D, 0 < D ∧ HasDerivAt (fun s => U (d, u, s)) D T := fun d u T => by
    have hline : ContinuousAt (fun s : ℝ => (d, u, s)) T := by fun_prop
    by_cases hj : ∃ j, T ∈ Icc (p j) (q j)
    · obtain ⟨j, hj⟩ := hj
      obtain ⟨D, hD, h⟩ := hpos j d u T
      exact ⟨D, hD, h.congr_of_eventuallyEq (hline.eventually (hnear j (d, u, T) hj))⟩
    · exact ⟨1, one_pos, (hasDerivAt_id T).congr_of_eventuallyEq
        (hline.eventually (hout (d, u, T) fun j hT => hj ⟨j, hT⟩))⟩
  set K : Set (ℝ × ℝ × ℝ) :=
    (fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.1.2, z.2)) '' (P ×ˢ Icc (p false) (q true)) with hK
  obtain ⟨G, hG, hG0, hGid, hGi, hGd, hG1, -⟩ := exists_heightMotion hUs hUd (K := K)
    fun x hx => by
      have hx' : ∀ j, x.2.2 ∉ Ioo (p j) (q j) ∨ (x.1, x.2.1) ∉ P := fun j => by
        by_contra h
        rw [not_or, not_not, not_not] at h
        refine hx ⟨((x.1, x.2.1), x.2.2), ⟨h.2, ?_⟩, rfl⟩
        cases j <;> constructor <;> linarith [h.1.1, h.1.2, hpq false, hpq true]
      simp [hU, hid _ x (hx' false), hid _ x (hx' true)]
  have e1 : G 1 = fun y => (y.1, y.2.1, U y) := funext hG1
  have hfd : ∀ x v, fderiv ℝ (G 1) x v = (v.1, v.2.1, fderiv ℝ U x v) := fun x v => by
    rw [e1, (hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp x hasFDerivAt_snd).prodMk
      (hUs.differentiable (by simp) x).hasFDerivAt)).fderiv
      (f := fun y : ℝ × ℝ × ℝ => (y.1, y.2.1, U y))]
    rfl
  refine ⟨G, K, hG, (hPc.prod isCompact_Icc).image (by fun_prop), ?_, hG0, hGid, hGi, hGd,
    fun j x hx => ⟨?_, fun v => by rw [hfd, (hnear j x hx).fderiv_eq]⟩, fun x hx => ?_,
    fun x hx => ?_⟩
  · rintro _ ⟨⟨y, T⟩, ⟨hy, hT⟩, rfl⟩
    exact ⟨hP hy, h0.trans_le hT.1, hT.2.trans_lt h1⟩
  · rw [e1]
    filter_upwards [hnear j x hx] with y hy
    rw [hy]
  · rw [e1]
    filter_upwards [hout x hx] with y hy
    simp [hy]
  · rw [e1]
    refine keepsViewer_heightMap (hUs.differentiable (by simp) x) ?_ ?_
    · by_cases hj : ∃ j, x.2.2 ∈ Icc (p j) (q j)
      · obtain ⟨j, hj⟩ := hj
        rw [(hnear j x hj).fderiv_eq]
        exact hx j hj
      · rw [(hout x fun j hT => hj ⟨j, hT⟩).fderiv_eq, show (fun y : ℝ × ℝ × ℝ => y.2.2) =
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) from rfl,
          ContinuousLinearMap.fderiv]
        rfl
    · obtain ⟨D, hD, h⟩ := hUd x.1 x.2.1 x.2.2
      rw [fderiv_up_eq (hUs.differentiable (by simp) x) h]
      exact hD.ne'

/-- **The squash of two bands**: at full proportion on the compact set `Q` of places each band is
linear about its level, and the side of the viewer is kept over `Q` and off the bands. -/
theorem exists_runSquash {Q : Set (ℝ × ℝ)} (hQc : IsCompact Q) (hQ : Q ⊆ openSquare)
    {p a b q : Bool → ℝ} (hpa : ∀ j, p j < a j) (hab : ∀ j, a j ≤ b j) (hbq : ∀ j, b j < q j)
    (h0 : 0 < p false) (hsep : q false < p true) (h1 : q true < 1) (hε : 0 < ε) (hε' : ε ≤ 1)
    {τ : Bool → ℝ → ℝ} (hτ : ∀ j, ContDiff ℝ ∞ (τ j))
    (hmem : ∀ j u, τ j u ∈ Icc (a j + ε * (q j - p j)) (b j - ε * (q j - p j))) :
    ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
      (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ K, G t x = x) ∧ (∀ t, Function.Injective (G t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
        (fderiv ℝ (G t) x (0, 0, 1))) ∧
      (∀ x, (∀ j, x.2.2 ∉ Icc (p j) (q j)) → G 1 =ᶠ[𝓝 x] id) ∧
      (∀ x : ℝ × ℝ × ℝ, (x.1, x.2.1) ∈ Q ∨ (∀ j, x.2.2 ∉ Ioo (p j) (q j)) →
        KeepsViewer (fderiv ℝ (G 1) x)) ∧
      ∀ j (x : ℝ × ℝ × ℝ), (x.1, x.2.1) ∈ Q → x.2.2 ∈ Icc (p j) (q j) →
        (G 1 x).1 = x.1 ∧ (G 1 x).2.1 = x.2.1 ∧ (G 1 x).2.2 ∈ Icc (p j) (q j) ∧
        (x.2.2 ∈ Icc (a j) (b j) →
          (G 1 x).2.2 = τ j x.2.1 + ε * (x.2.2 - (p j + q j) / 2)) ∧
        (∃ D, 0 < D ∧ ∀ v, fderiv ℝ (G 1) x v =
          (v.1, v.2.1, D * v.2.2 +
            bandWeight (p j) (a j) (b j) (q j) x.2.2 * deriv (τ j) x.2.1 * v.2.1)) ∧
        (x.2.2 ∈ Ioo (a j) (b j) → ∀ v, fderiv ℝ (G 1) x v =
          (v.1, v.2.1, ε * v.2.2 + deriv (τ j) x.2.1 * v.2.1)) := by
  obtain ⟨κ, hκ, hκ01, hκ1, P, hPc, hP, hκ0⟩ := Manifold.exists_contDiff_eq_one_near hQc
    (isOpen_Ioo.prod isOpen_Ioo : IsOpen openSquare) hQ
  set S : Bool → ℝ × ℝ × ℝ → ℝ := fun j => bandSquash (p j) (a j) (b j) (q j) ε κ fun y => τ j y.2
  have hτ2 : ∀ j, ContDiff ℝ ∞ fun y : ℝ × ℝ => τ j y.2 := fun j => (hτ j).comp contDiff_snd
  have hS : ∀ j, ContDiff ℝ ∞ (S j) := fun j => contDiff_bandSquash hκ (hτ2 j)
  have hpq : ∀ j, p j < q j := fun j => by linarith [hpa j, hab j, hbq j]
  have hlev : ∀ j (y : ℝ × ℝ), κ y ≠ 0 →
      τ j y.2 ∈ Icc (a j + ε * (q j - p j)) (b j - ε * (q j - p j)) := fun j y _ => hmem j y.2
  have hpos : ∀ j d u T, ∃ D, 0 < D ∧ HasDerivAt (fun s => S j (d, u, s)) D T := fun j =>
    hasDerivAt_bandSquash_pos (hpa j) (hab j) (hbq j) hε hε' hκ01 (hlev j)
  obtain ⟨G, K, hG, hKc, hK, hG0, hGid, hGi, hGd, hband, hout, hview⟩ := exists_bandsMotion hPc hP
    hpq h0 hsep h1 hS hpos fun j x hx =>
      bandSquash_eq_self (hpa j) (hbq j) (hx.imp id fun h => hκ0 _ h)
  have hone : ∀ x : ℝ × ℝ × ℝ, (x.1, x.2.1) ∈ Q → κ =ᶠ[𝓝 (x.1, x.2.1)] fun _ => 1 := fun x hx =>
    eventually_nhdsSet_iff_forall.1 hκ1 _ hx
  refine ⟨G, K, hG, hKc, hK, hG0, hGid, hGi, hGd, hout, fun x hx => hview x fun j _ => ?_,
    fun j x hxQ hx => ?_⟩
  · refine fderiv_bandSquash_depth (hpa j) (hbq j) hκ (hτ j) (hx.imp (fun h => ?_) fun h => h j)
    rw [(hone x h).self_of_nhds]
    exact hone x h
  obtain ⟨he, hfd⟩ := hband j x hx
  have hGx : G 1 x = (x.1, x.2.1, S j x) := he.self_of_nhds
  refine ⟨by rw [hGx], by rw [hGx], ?_, fun hT => ?_, ?_, fun hT v => ?_⟩
  · rw [hGx]
    by_cases hT : x.2.2 ∈ Ioo (p j) (q j)
    · exact Ioo_subset_Icc_self
        (bandSquash_mem (hpa j) (hab j) (hbq j) hε hε' hκ01 (hlev j) hT)
    · simp only [S, bandSquash_eq_self (hpa j) (hbq j) (Or.inl hT)]
      exact hx
  · rw [hGx]
    exact bandSquash_eq_level (ε := ε) (τ := fun y => τ j y.2) (hpa j) (hbq j) hT
      (hone x hxQ).self_of_nhds
  · obtain ⟨D, hD, h⟩ := hpos j x.1 x.2.1 x.2.2
    refine ⟨D, hD, fun v => ?_⟩
    rw [hfd, (fderiv_bandSquash (hpa j) (hbq j) hκ (hτ j) (hone x hxQ) v).1,
      fderiv_up_eq ((hS j).differentiable (by simp) x) h]
  · rw [hfd, (fderiv_bandSquash (hpa j) (hbq j) hκ (hτ j) (hone x hxQ) v).2 hT]

/-- A change of the line that makes `F` linear on a segment, resting outside an interval. -/
theorem exists_linearHeight {F : ℝ → ℝ} {a₀ a b b₀ p q α β : ℝ} (ha : a₀ < a) (hab : a ≤ b)
    (hb : b < b₀) (hF : ContDiffOn ℝ ∞ F (Ioo a₀ b₀)) (hF' : ∀ t ∈ Ioo a₀ b₀, 0 < deriv F t)
    (hβ : 0 < β) (hpF : p < F a) (hFq : F b < q) (hpL : p < α + β * a) (hLq : α + β * b < q) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 < deriv g y) ∧ (∀ y ∉ Ioo p q, g y = y) ∧
      ∀ t ∈ Icc a b, g (F t) = α + β * t := by
  obtain ⟨h, hh, hh', hhF⟩ := Real.exists_increasing_extend hF hF' ha hab hb
  set L : ℝ → ℝ := fun y => h ((y - α) / β)
  have hLs : ContDiff ℝ ∞ L := hh.comp ((contDiff_id.sub contDiff_const).div_const β)
  have hLd : ∀ y, 0 < deriv L y := fun y => by
    have := ((hh.differentiable (by simp) _).hasDerivAt).comp y
      (((hasDerivAt_id y).sub_const α).div_const β)
    rw [show deriv L y = _ from this.deriv]
    exact mul_pos (hh' _) (by positivity)
  have hLe : ∀ t ∈ Icc a b, L (α + β * t) = F t := fun t ht => by
    simp [L, hhF t ht, hβ.ne']
  have hid : ∀ y, 0 < deriv (fun y : ℝ => y) y := fun y => by simp
  obtain ⟨T₁, hT₁, hT₁', hT₁l, hT₁r⟩ := exists_smooth_increasing_glue contDiff_id hLs
    (by simp) hLd hpL (by simpa [hLe a (left_mem_Icc.2 hab)] using hpF)
  obtain ⟨T, hT, hT', hTl, hTr⟩ := exists_smooth_increasing_glue hT₁ contDiff_id hT₁'
    (by simp) hLq (by
      rw [hT₁r _ (by nlinarith), hLe b (right_mem_Icc.2 hab)]
      simpa using hFq)
  have hle : p < q := by nlinarith
  have hlow : ∀ y ≤ p, T y = y := fun y hy => by
    rw [hTl y (by nlinarith), hT₁l y hy, id]
  have hhigh : ∀ y, q ≤ y → T y = y := fun y hy => by rw [hTr y hy, id]
  obtain ⟨g, hg, hg', hgT, -⟩ := RescalingAdjust.exists_inverse hT hT'
    (tendsto_id.congr' ((eventually_le_atBot p).mono fun y hy => (hlow y hy).symm))
    (tendsto_id.congr' ((eventually_ge_atTop q).mono fun y hy => (hhigh y hy).symm))
  refine ⟨g, hg, hg', fun y hy => ?_, fun t ht => ?_⟩
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hy
    rcases hy with hy | hy
    · conv_lhs => rw [← hlow y hy, hgT]
    · conv_lhs => rw [← hhigh y hy, hgT]
  · rw [← hLe t ht, ← hT₁r _ (by nlinarith [ht.1]), ← hTl _ (by nlinarith [ht.2]), hgT]

/-- **The linearising change of two bands**: over the compact set `Q` of places it makes `F j`
linear on `[a j, b j]`, and it keeps the side of the viewer over `Q` and off the bands. -/
theorem exists_linearisedHeights {Q : Set (ℝ × ℝ)} (hQc : IsCompact Q) (hQ : Q ⊆ openSquare)
    {F : Bool → ℝ → ℝ} {a₀ a b b₀ p q α β : Bool → ℝ} (ha : ∀ j, a₀ j < a j)
    (hab : ∀ j, a j ≤ b j) (hb : ∀ j, b j < b₀ j)
    (hF : ∀ j, ContDiffOn ℝ ∞ (F j) (Ioo (a₀ j) (b₀ j)))
    (hF' : ∀ j, ∀ t ∈ Ioo (a₀ j) (b₀ j), 0 < deriv (F j) t) (hβ : ∀ j, 0 < β j)
    (hpF : ∀ j, p j < F j (a j)) (hFq : ∀ j, F j (b j) < q j)
    (hpL : ∀ j, p j < α j + β j * a j) (hLq : ∀ j, α j + β j * b j < q j)
    (h0 : 0 < p false) (hsep : q false < p true) (h1 : q true < 1) :
    ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
      (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ K, G t x = x) ∧ (∀ t, Function.Injective (G t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
        (fderiv ℝ (G t) x (0, 0, 1))) ∧
      (∀ x, (∀ j, x.2.2 ∉ Icc (p j) (q j)) → G 1 =ᶠ[𝓝 x] id) ∧
      (∀ x : ℝ × ℝ × ℝ, (x.1, x.2.1) ∈ Q ∨ (∀ j, x.2.2 ∉ Icc (p j) (q j)) →
        KeepsViewer (fderiv ℝ (G 1) x)) ∧
      ∃ g : Bool → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (g j)) ∧ (∀ j y, 0 < deriv (g j) y) ∧
        (∀ j, ∀ t ∈ Icc (a j) (b j), g j (F j t) = α j + β j * t) ∧
        ∀ j (x : ℝ × ℝ × ℝ), (x.1, x.2.1) ∈ Q → x.2.2 ∈ Icc (p j) (q j) →
          G 1 =ᶠ[𝓝 x] fun y => (y.1, y.2.1, g j y.2.2) := by
  choose g hg hg' hgid hgF using fun j => exists_linearHeight (ha j) (hab j) (hb j) (hF j) (hF' j)
    (hβ j) (hpF j) (hFq j) (hpL j) (hLq j)
  obtain ⟨κ, hκ, hκ01, hκ1, P, hPc, hP, hκ0⟩ := Manifold.exists_contDiff_eq_one_near hQc
    (isOpen_Ioo.prod isOpen_Ioo : IsOpen openSquare) hQ
  set S : Bool → ℝ × ℝ × ℝ → ℝ := fun j x =>
    x.2.2 + κ (x.1, x.2.1) * (g j x.2.2 - x.2.2) with hSdef
  have hT : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.2 := contDiff_snd.comp contDiff_snd
  have hS : ∀ j, ContDiff ℝ ∞ (S j) := fun j => hT.add ((hκ.comp (contDiff_fst.prodMk
    (contDiff_fst.comp contDiff_snd))).mul (((hg j).comp hT).sub hT))
  have hpq : ∀ j, p j < q j := fun j => by nlinarith [hpL j, hLq j, hab j, hβ j]
  have hpos : ∀ j d u T, ∃ D, 0 < D ∧ HasDerivAt (fun s => S j (d, u, s)) D T := fun j d u T => by
    refine ⟨1 + κ (d, u) * (deriv (g j) T - 1), ?_, (hasDerivAt_id T).fun_add
      (((((hg j).differentiable (by simp) T).hasDerivAt).fun_sub (hasDerivAt_id T)).const_mul
        (κ (d, u)))⟩
    rcases (hκ01 (d, u)).2.lt_or_eq with h | h
    · nlinarith [hg' j T, (hκ01 (d, u)).1]
    · simp [h, hg' j T]
  obtain ⟨G, K, hG, hKc, hK, hG0, hGid, hGi, hGd, hband, hout, hview⟩ := exists_bandsMotion hPc hP
    hpq h0 hsep h1 hS hpos fun j x hx => by
      rcases hx with h | h <;> simp [hSdef, hgid j x.2.2, h, hκ0]
  have hone : ∀ j (x : ℝ × ℝ × ℝ), (x.1, x.2.1) ∈ Q → S j =ᶠ[𝓝 x] fun y => g j y.2.2 :=
    fun j x hx => by
    filter_upwards [((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto
      x).eventually (eventually_nhdsSet_iff_forall.1 hκ1 _ hx)] with y hy
    simp only [Function.comp] at hy
    simp only [hSdef, hy]
    ring
  refine ⟨G, K, hG, hKc, hK, hG0, hGid, hGi, hGd, hout, fun x hx => hview x fun j hj => ?_,
    g, hg, hg', hgF, fun j x hx hj => ?_⟩
  · rw [(hone j x (hx.resolve_right fun h => h j hj)).fderiv_eq,
      show (fun y : ℝ × ℝ × ℝ => g j y.2.2) = g j ∘
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) from rfl,
      fderiv_comp _ ((hg j).differentiable (by simp) _) (ContinuousLinearMap.differentiableAt _),
      ContinuousLinearMap.fderiv]
    simp
  · filter_upwards [(hband j x hj).1, hone j x hx] with y hy hy'
    rw [hy, hy']

end FieldTheoryResults.Orbifold

end
