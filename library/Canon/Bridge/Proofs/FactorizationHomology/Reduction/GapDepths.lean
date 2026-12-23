/-
Increasing maps onto the depths of a sequence of gaps.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RadialLayers
import Canon.Lemmas.FactorizationHomology.PlaneShrink
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Depths on either side of a gap

The gaps are the intervals from `2 n + 2` to `2 n + 3`.  The maps onto the depths above and below
each gap and onto those between two gaps factor through those of the smaller or the greater gap, and
those below are the identity at nonpositive depths, those above extend to the origin.

* `FactorizationHomology.IncreasingMap.exists_comp_eq`: factoring through a map with greater range.
* `FactorizationHomology.Bridge.outerAt`, `innerAt`, `ringAt`: the maps; `range_outerAt`,
  `range_innerAt`, `range_ringAt`.
* `outerStep`, `innerStep`, `ringOutStep`, `ringInStep`: their factors.
-/

universe u

open CategoryTheory Set Topology
open scoped ContDiff Real

noncomputable section

namespace FactorizationHomology

namespace IncreasingMap

/-- A map whose values are values of another factors through it. -/
theorem exists_comp_eq {a b : IncreasingMap} (h : range (b : ℝ → ℝ) ⊆ range (a : ℝ → ℝ)) :
    ∃ c : IncreasingMap, c.comp a = b := by
  have ho : IsOpenEmbedding (a : ℝ → ℝ) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap a.differentiable.continuous
      a.injective ?_
    exact isOpenMap_iff_nhds_le.2 fun x => ((a.contDiff.contDiffAt.hasStrictDerivAt'
      (a.hasDerivAt x) (by simp)).map_nhds_eq (a.deriv_pos x).ne').ge
  let f := ho.toOpenPartialHomeomorph
  have hf : ∀ x, a (f.symm (b x)) = b x := fun x => by
    have := f.right_inv (x := b x) (by simpa [f] using h ⟨x, rfl⟩)
    simpa [f] using this
  have hs : ContDiff ℝ ∞ fun x => f.symm (b x) := contDiff_iff_contDiffAt.2 fun x => by
    refine ContDiffAt.comp x ?_ b.contDiff.contDiffAt
    exact f.contDiffAt_symm_deriv (a.deriv_pos _).ne' (by simpa [f] using h ⟨x, rfl⟩)
      (a.hasDerivAt _) a.contDiff.contDiffAt
  refine ⟨⟨_, hs, fun x => ?_⟩, ext hf⟩
  have hd := (a.hasDerivAt (f.symm (b x))).comp x
    ((hs.differentiable (by simp) x).hasDerivAt)
  rw [show ((a : ℝ → ℝ) ∘ fun y => f.symm (b y)) = (b : ℝ → ℝ) from funext hf] at hd
  exact (mul_pos_iff_of_pos_left (a.deriv_pos _)).1 (hd.deriv ▸ b.deriv_pos x)

theorem FixesNonpos.of_comp_eq {a b c : IncreasingMap} (ha : a.FixesNonpos) (hb : b.FixesNonpos)
    (h : c.comp a = b) : c.FixesNonpos := fun x hx =>
  a.injective (((comp_apply c a x).symm.trans ((congrArg (fun m : IncreasingMap => m x) h).trans
    (hb x hx))).trans (ha x hx).symm)

end IncreasingMap

namespace Bridge

open IncreasingMap

/-! ### Below a gap -/

theorem squeeze_scale_mem {c : ℝ} (hc : 0 < c) :
    ContDiff ℝ ∞ (fun x => c * IncreasingMap.squeeze (x / c)) ∧
      ∀ x, 0 < deriv (fun x => c * IncreasingMap.squeeze (x / c)) x := by
  refine ⟨contDiff_const.mul (IncreasingMap.squeeze.contDiff.comp (contDiff_id.div_const c)),
    fun x => ?_⟩
  have h := ((IncreasingMap.squeeze.hasDerivAt (x / c)).comp x
    ((hasDerivAt_id x).div_const c)).const_mul c
  rw [show (fun x => c * IncreasingMap.squeeze (x / c)) =
    fun x => c * ((IncreasingMap.squeeze : ℝ → ℝ) ∘ fun x => id x / c) x from rfl, h.deriv]
  exact mul_pos hc (mul_pos (IncreasingMap.squeeze.deriv_pos _) (by positivity))

/-- The map onto the depths below the gap `n`. -/
def outerAt (n : ℕ) : IncreasingMap :=
  ⟨_, squeeze_scale_mem (Nat.cast_add_one_pos (α := ℝ) n)⟩

theorem outerAt_apply (n : ℕ) (x : ℝ) :
    outerAt n x = ((n : ℝ) + 1) * IncreasingMap.squeeze (x / ((n : ℝ) + 1)) :=
  rfl

theorem fixesNonpos_outerAt (n : ℕ) : (outerAt n).FixesNonpos := fun x hx => by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  rw [outerAt_apply, squeeze_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hn.le)]
  field_simp

theorem range_squeeze : range (IncreasingMap.squeeze : ℝ → ℝ) = Iio 2 := by
  refine Subset.antisymm (range_subset_iff.2 squeeze_lt) fun y hy => ?_
  rcases le_or_gt y 0 with h | h
  · exact ⟨y, squeeze_of_nonpos h⟩
  · set x := max 1 (1 - Real.log (2 - y))
    have hy' : (0 : ℝ) < 2 - y := sub_pos.2 hy
    have hx : y < IncreasingMap.squeeze x := by
      change y < (1 - Real.smoothTransition x) * x + Real.smoothTransition x * (2 - Real.exp (-x))
      rw [Real.smoothTransition.one_of_one_le (le_max_left _ _)]
      have : Real.exp (-x) < 2 - y := by
        refine (Real.exp_lt_exp.2 ?_).trans_eq (Real.exp_log hy')
        have := le_max_right 1 (1 - Real.log (2 - y))
        linarith
      linarith
    exact (isPreconnected_range IncreasingMap.squeeze.differentiable.continuous).ordConnected.out
      ⟨0, squeeze_of_nonpos le_rfl⟩ ⟨x, rfl⟩ ⟨h.le, hx.le⟩

theorem range_outerAt (n : ℕ) : range (outerAt n : ℝ → ℝ) = Iio (2 * n + 2 : ℝ) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  refine Subset.antisymm (range_subset_iff.2 fun x => ?_) fun y hy => ?_
  · have := mul_lt_mul_of_pos_left (squeeze_lt (x / ((n : ℝ) + 1))) hn
    rw [mem_Iio, outerAt_apply]
    linarith
  · obtain ⟨x, hx⟩ : y / ((n : ℝ) + 1) ∈ range (IncreasingMap.squeeze : ℝ → ℝ) := by
      rw [range_squeeze, mem_Iio, div_lt_iff₀ hn]
      linarith [mem_Iio.1 hy]
    exact ⟨((n : ℝ) + 1) * x, by rw [outerAt_apply, mul_div_cancel_left₀ _ hn.ne', hx,
      mul_div_cancel₀ _ hn.ne']⟩

theorem outerAt_lt (n : ℕ) (x : ℝ) : outerAt n x < 2 * n + 2 :=
  (range_outerAt n).subset ⟨x, rfl⟩

/-! ### Above a gap -/

theorem affineDepth_mem {q : ℝ} (hq : 0 < q) :
    ContDiff ℝ ∞ (fun x => Real.log (Real.exp (2 * x) + q) / 2) ∧
      ∀ x, 0 < deriv (fun x => Real.log (Real.exp (2 * x) + q) / 2) x := by
  refine ⟨(((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add contDiff_const).log
    fun x => (add_pos (Real.exp_pos _) hq).ne').div_const 2, fun x => ?_⟩
  have h : HasDerivAt (fun x => Real.log (Real.exp (2 * x) + q) / 2)
      (Real.exp (2 * x) * (2 * 1) / (Real.exp (2 * x) + q) / 2) x :=
    (((((hasDerivAt_id x).const_mul 2).exp).add_const q).log
      (add_pos (Real.exp_pos _) hq).ne').div_const 2
  rw [h.deriv]
  exact div_pos (div_pos (mul_pos (Real.exp_pos _) (by norm_num)) (add_pos (Real.exp_pos _) hq))
    two_pos

/-- The map `x ↦ log (exp (2 x) + q) / 2`. -/
def affineDepth (q : ℝ) (hq : 0 < q) : IncreasingMap :=
  ⟨_, affineDepth_mem hq⟩

theorem affineDepth_apply (q : ℝ) (hq : 0 < q) (x : ℝ) :
    affineDepth q hq x = Real.log (Real.exp (2 * x) + q) / 2 :=
  rfl

theorem affineDepth_comp {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (affineDepth p hp).comp (affineDepth q hq) = affineDepth (p + q) (add_pos hp hq) :=
  IncreasingMap.ext fun x => by
    rw [comp_apply, affineDepth_apply, affineDepth_apply, affineDepth_apply,
      show 2 * (Real.log (Real.exp (2 * x) + p) / 2) = Real.log (Real.exp (2 * x) + p) by ring,
      Real.exp_log (add_pos (Real.exp_pos _) hp), add_assoc]

theorem range_affineDepth {q : ℝ} (hq : 0 < q) :
    range (affineDepth q hq : ℝ → ℝ) = Ioi (Real.log q / 2) := by
  refine Subset.antisymm (range_subset_iff.2 fun x => ?_) fun y hy => ?_
  · rw [mem_Ioi, affineDepth_apply]
    linarith [Real.log_lt_log hq (lt_add_of_pos_left q (Real.exp_pos (2 * x)))]
  · have h : q < Real.exp (2 * y) := by
      refine (Real.exp_log hq).symm.trans_lt (Real.exp_lt_exp.2 ?_)
      linarith [mem_Ioi.1 hy]
    refine ⟨Real.log (Real.exp (2 * y) - q) / 2, ?_⟩
    rw [affineDepth_apply, show 2 * (Real.log (Real.exp (2 * y) - q) / 2) =
      Real.log (Real.exp (2 * y) - q) by ring, Real.exp_log (sub_pos.2 h), sub_add_cancel,
      Real.log_exp]
    ring

theorem extendsToOrigin_affineDepth {q : ℝ} (hq : 0 < q) :
    ExtendsToOrigin (affineDepth q hq) := by
  refine ⟨fun z => Real.log (1 + q * Complex.normSq z) / 2, ?_, fun z hz => ?_⟩
  · have h : ContDiff ℝ ∞ Complex.normSq := by
      rw [show ⇑Complex.normSq = fun z : ℂ => ‖z‖ ^ 2 from funext Complex.normSq_eq_norm_sq]
      exact contDiff_norm_sq ℝ
    exact ((contDiff_const.add (contDiff_const.mul h)).log fun z =>
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hq.le (Complex.normSq_nonneg z))).ne').div_const 2
  · have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
    change Real.log (1 + q * Complex.normSq z) / 2 = _
    rw [affineDepth_apply, Complex.normSq_eq_norm_sq]
    have e : Real.exp (2 * -Real.log ‖z‖) + q = (1 + q * ‖z‖ ^ 2) / ‖z‖ ^ 2 := by
      rw [mul_neg, Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log hr, Real.rpow_two]
      field_simp
    rw [e, Real.log_div (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring

theorem extendsToOrigin_translate (c : ℝ) : ExtendsToOrigin (translate c) :=
  ⟨fun _ => c, contDiff_const, fun z _ => by rw [translate_apply]; ring⟩

/-- The map onto the depths above the gap `n`. -/
def innerAt (n : ℕ) : IncreasingMap :=
  (affineDepth (Real.exp (4 * n)) (Real.exp_pos _)).comp (translate 3)

theorem extendsToOrigin_innerAt (n : ℕ) : ExtendsToOrigin (innerAt n) :=
  (extendsToOrigin_affineDepth _).comp (extendsToOrigin_translate 3)

theorem range_innerAt (n : ℕ) : range (innerAt n : ℝ → ℝ) = Ioi (2 * n + 3 : ℝ) := by
  have h : (innerAt n : ℝ → ℝ) =
      (fun y => y + 3) ∘ (affineDepth (Real.exp (4 * n)) (Real.exp_pos _) : ℝ → ℝ) := rfl
  rw [h, range_comp, range_affineDepth, image_add_const_Ioi, Real.log_exp,
    show (4 : ℝ) * n / 2 + 3 = 2 * n + 3 by ring]

theorem lt_innerAt (n : ℕ) (x : ℝ) : 2 * (n : ℝ) + 3 < innerAt n x :=
  (range_innerAt n).subset ⟨x, rfl⟩

/-! ### Between two gaps -/

theorem gap_lt {m n : ℕ} (h : m < n) : (2 * m + 3 : ℝ) < 2 * n + 2 := by
  have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
  linarith

/-- The map onto the depths between the gaps `m < n`. -/
def ringAt (m n : ℕ) (h : m < n) : IncreasingMap :=
  arctanBox ((2 * m + 3 + (2 * n + 2)) / 2 : ℝ)
    (r := ((2 * n + 2) - (2 * m + 3)) / π) (div_pos (sub_pos.2 (gap_lt h)) Real.pi_pos)

theorem range_ringAt {m n : ℕ} (h : m < n) :
    range (ringAt m n h : ℝ → ℝ) = Ioo (2 * m + 3 : ℝ) (2 * n + 2) := by
  have hr : (0 : ℝ) < ((2 * n + 2) - (2 * m + 3)) / π := div_pos (sub_pos.2 (gap_lt h)) Real.pi_pos
  rw [show (ringAt m n h : ℝ → ℝ) = (fun y : ℝ => (2 * m + 3 + (2 * n + 2)) / 2 + y) ∘
      (fun y : ℝ => ((2 * n + 2) - (2 * m + 3)) / π * y) ∘ Real.arctan from rfl, range_comp,
    range_comp, Real.range_arctan, image_mul_left_Ioo hr, image_const_add_Ioo]
  congr 1 <;> field_simp <;> ring

theorem ringAt_mem {m n : ℕ} (h : m < n) (x : ℝ) :
    2 * (m : ℝ) + 3 < ringAt m n h x ∧ ringAt m n h x < 2 * n + 2 :=
  (range_ringAt h).subset ⟨x, rfl⟩

/-- The step from the depths below a gap to those below a greater one. -/
def outerStep {m n : ℕ} (h : m < n) : IncreasingMap :=
  (IncreasingMap.exists_comp_eq (a := outerAt n) (b := outerAt m) (by
    rw [range_outerAt, range_outerAt]
    exact Iio_subset_Iio (by linarith [gap_lt h]))).choose

theorem outerStep_comp {m n : ℕ} (h : m < n) : (outerStep h).comp (outerAt n) = outerAt m :=
  Exists.choose_spec (p := fun c : IncreasingMap => c.comp (outerAt n) = outerAt m) _

theorem fixesNonpos_outerStep {m n : ℕ} (h : m < n) : (outerStep h).FixesNonpos :=
  (fixesNonpos_outerAt n).of_comp_eq (fixesNonpos_outerAt m) (outerStep_comp h)

/-- The step from the depths above a gap to those above a smaller one. -/
def innerStep {m n : ℕ} (h : m < n) : IncreasingMap :=
  affineDepth (Real.exp (4 * n) - Real.exp (4 * m)) (sub_pos.2 (Real.exp_lt_exp.2 (by
    linarith [gap_lt h])))

theorem extendsToOrigin_innerStep {m n : ℕ} (h : m < n) : ExtendsToOrigin (innerStep h) :=
  extendsToOrigin_affineDepth _

theorem innerStep_comp {m n : ℕ} (h : m < n) : (innerStep h).comp (innerAt m) = innerAt n := by
  have e := affineDepth_comp (sub_pos.2 (Real.exp_lt_exp.2 (by linarith [gap_lt h] :
    (4 : ℝ) * m < 4 * n))) (Real.exp_pos (4 * m))
  simp only [sub_add_cancel] at e
  refine IncreasingMap.ext fun x => ?_
  exact congrArg (fun y => y + (3 : ℝ)) (congrArg (fun a : IncreasingMap => a x) e)

/-- The depths between two gaps, seen below the greater. -/
def ringOutStep {m n : ℕ} (h : m < n) : IncreasingMap :=
  (IncreasingMap.exists_comp_eq (a := outerAt n) (b := ringAt m n h) (by
    rw [range_outerAt, range_ringAt]
    exact Ioo_subset_Iio_self)).choose

theorem ringOutStep_comp {m n : ℕ} (h : m < n) :
    (ringOutStep h).comp (outerAt n) = ringAt m n h :=
  Exists.choose_spec (p := fun c : IncreasingMap => c.comp (outerAt n) = ringAt m n h) _

/-- The depths between two gaps, seen above the smaller. -/
def ringInStep {m n : ℕ} (h : m < n) : IncreasingMap :=
  (IncreasingMap.exists_comp_eq (a := innerAt m) (b := ringAt m n h) (by
    rw [range_innerAt, range_ringAt]
    exact Ioo_subset_Ioi_self)).choose

theorem ringInStep_comp {m n : ℕ} (h : m < n) :
    (ringInStep h).comp (innerAt m) = ringAt m n h :=
  Exists.choose_spec (p := fun c : IncreasingMap => c.comp (innerAt m) = ringAt m n h) _

theorem outerStep_lt_ringOutStep {m n : ℕ} (h : m < n) (x y : ℝ) :
    outerStep h y < ringOutStep h x := by
  refine (outerAt n).strictMono.lt_iff_lt.1 ?_
  rw [← IncreasingMap.comp_apply, ← IncreasingMap.comp_apply, outerStep_comp, ringOutStep_comp]
  linarith [outerAt_lt m y, (ringAt_mem h x).1]

theorem ringInStep_lt_innerStep {m n : ℕ} (h : m < n) (x y : ℝ) :
    ringInStep h y < innerStep h x := by
  refine (innerAt m).strictMono.lt_iff_lt.1 ?_
  rw [← IncreasingMap.comp_apply, ← IncreasingMap.comp_apply, innerStep_comp, ringInStep_comp]
  linarith [lt_innerAt n x, (ringAt_mem h y).2]

theorem outerAt_lt_ringAt {m n : ℕ} (h : m < n) (x y : ℝ) : outerAt m y < ringAt m n h x := by
  linarith [outerAt_lt m y, (ringAt_mem h x).1]

theorem ringAt_lt_innerAt {m n : ℕ} (h : m < n) (x y : ℝ) : ringAt m n h y < innerAt n x := by
  linarith [lt_innerAt n x, (ringAt_mem h y).2]

theorem outerAt_lt_innerAt (n : ℕ) (x y : ℝ) : outerAt n y < innerAt n x := by
  linarith [lt_innerAt n x, outerAt_lt n y]

/-- Rings of successive gaps in their order. -/
theorem ringAt_lt_ringAt {i j k : ℕ} (h : i < j) (h' : j < k) (x y : ℝ) :
    ringAt i j h y < ringAt j k h' x := by
  linarith [(ringAt_mem h y).2, (ringAt_mem h' x).1]

/-- A ring inside a wider one. -/
def ringStep {i j k l : ℕ} (h : i < j) (h' : k < l) (h₁ : k ≤ i) (h₂ : j ≤ l) : IncreasingMap :=
  (IncreasingMap.exists_comp_eq (a := ringAt k l h') (b := ringAt i j h) (by
    rw [range_ringAt, range_ringAt]
    exact Ioo_subset_Ioo (by linarith [(Nat.cast_le (α := ℝ)).2 h₁])
      (by linarith [(Nat.cast_le (α := ℝ)).2 h₂]))).choose

theorem ringStep_comp {i j k l : ℕ} (h : i < j) (h' : k < l) (h₁ : k ≤ i) (h₂ : j ≤ l) :
    (ringStep h h' h₁ h₂).comp (ringAt k l h') = ringAt i j h :=
  Exists.choose_spec (p := fun c : IncreasingMap => c.comp (ringAt k l h') = ringAt i j h) _

end Bridge

end FactorizationHomology

end
