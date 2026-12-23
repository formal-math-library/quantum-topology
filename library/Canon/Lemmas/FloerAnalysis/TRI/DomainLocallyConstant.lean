/-
The winding of the boundary of a disc in a symmetric product about the divisor of a point is
locally constant in the point.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiscWinding
import Canon.Lemmas.SymmetricProduct.Holomorphic

/-!
# The domain of a disc or a polygon

Let `f` be a continuous disc in the symmetric product of a Riemann surface `S`.  For two points
`a`, `b` of a disc in a chart `φ` of `S`, the quotient of the functions that cut out the divisors
of `a` and `b` along `f` is, up to a function without zeros on the disc, the product over the
entries of the function `(φ - φ a) / (φ - φ b)` cut off to one outside the chart disc.  So the
windings about the two divisors differ by the winding of that product along the boundary.  They
are equal when the boundary stays out of the chart disc: the winding is constant on every
connected set of points that no entry of the boundary meets, for polygons as for bigons.

## Main results

* `FloerAnalysis.HasDiscWinding.add_shift`: the difference of the windings about two nearby
  points.
* `FloerAnalysis.HasDiscWinding.eventually`: the winding is locally constant in the point.
* `FloerAnalysis.HasDiscWinding.of_isPreconnected`: it is constant on preconnected sets of
  points off the boundary.
-/

noncomputable section

namespace FloerAnalysis

open Complex Metric Set Filter HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.DivisorLift
open scoped Manifold ContDiff Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-! ### A function with a simple zero and a simple pole in a chart disc -/

/-- The cutoff that is one on the disc of half the radius and zero outside the disc. -/
def halfCutoff (R : ℝ) (v : ℂ) : ℝ :=
  min 1 (max 0 (2 - 2 * ‖v‖ / R))

/-- In the chart `φ` at `a`, with `δ = φ b - φ a`, the function `v / (v - δ)` of `v = φ - φ a` on
the disc of half the radius `R`, deformed to one outside the disc of radius `R`. -/
def divisorShift (a b : S) (R : ℝ) (y : S) : ℂ :=
  open Classical in
  if y ∈ (chartAt ℂ a).source then
    (chartAt ℂ a y - chartAt ℂ a a) / ((chartAt ℂ a y - chartAt ℂ a a) -
      (halfCutoff R (chartAt ℂ a y - chartAt ℂ a a) : ℂ) * (chartAt ℂ a b - chartAt ℂ a a))
  else 1

/-- The two coordinates that cut out `a` and `b`, compared through `divisorShift`, have a
quotient without zeros or poles. -/
def divisorQuotient (a b : S) (R : ℝ) (y : S) : ℂ :=
  open Classical in
  if y = b then deriv (chartAt ℂ a ∘ (chartAt ℂ b).symm) (chartAt ℂ b b)
  else if y = a then (chartAt ℂ a a - chartAt ℂ a b) / (pointPair b a).1
  else (pointPair a y).1 / (divisorShift a b R y * (pointPair b y).1)

/-- The cutoff is one on the disc of half the radius. -/
theorem halfCutoff_eq_one {R : ℝ} (hR : 0 < R) {v : ℂ} (hv : ‖v‖ ≤ R / 2) :
    halfCutoff R v = 1 := by
  have h : 2 * ‖v‖ / R ≤ 1 := (div_le_one hR).2 (by linarith)
  exact min_eq_left (le_max_of_le_right (by linarith))

/-- The cutoff vanishes outside the disc. -/
theorem halfCutoff_eq_zero {R : ℝ} (hR : 0 < R) {v : ℂ} (hv : R ≤ ‖v‖) : halfCutoff R v = 0 := by
  have h : 2 ≤ 2 * ‖v‖ / R := (le_div_iff₀ hR).2 (by linarith)
  rw [halfCutoff, max_eq_left (by linarith), min_eq_right zero_le_one]

/-- The cutoff takes its values in the unit interval. -/
theorem halfCutoff_mem (R : ℝ) (v : ℂ) : halfCutoff R v ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

variable {a b : S} {R : ℝ}

/-- Off `a` and `b` the shifted coordinate has no zero. -/
theorem sub_halfCutoff_mul_ne_zero (hR : 0 < R) (hb : b ∈ (chartAt ℂ a).source)
    (hδ : ‖chartAt ℂ a b - chartAt ℂ a a‖ < R / 2) {y : S} (hy : y ∈ (chartAt ℂ a).source)
    (hyb : y ≠ b) :
    (chartAt ℂ a y - chartAt ℂ a a) -
      (halfCutoff R (chartAt ℂ a y - chartAt ℂ a a) : ℂ) * (chartAt ℂ a b - chartAt ℂ a a) ≠
        0 := by
  intro h
  have h' := sub_eq_zero.1 h
  have ht := halfCutoff_mem R (chartAt ℂ a y - chartAt ℂ a a)
  have hle : ‖chartAt ℂ a y - chartAt ℂ a a‖ ≤ R / 2 := by
    rw [h', norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact le_trans (mul_le_of_le_one_left (norm_nonneg _) ht.2) hδ.le
  rw [halfCutoff_eq_one hR hle, ofReal_one, one_mul, sub_left_inj] at h'
  exact hyb ((chartAt ℂ a).injOn hy hb h')

/-- Outside the chart disc the shift is one. -/
theorem divisorShift_eq_one (hR : 0 < R) {y : S}
    (hy : y ∈ (chartAt ℂ a).source → R ≤ ‖chartAt ℂ a y - chartAt ℂ a a‖) :
    divisorShift a b R y = 1 := by
  unfold divisorShift
  split_ifs with h
  · rw [halfCutoff_eq_zero hR (hy h), ofReal_zero, zero_mul, sub_zero,
      div_self (norm_pos_iff.1 (hR.trans_le (hy h)))]
  · rfl

/-- Off `a` and `b` the shift does not vanish. -/
theorem divisorShift_ne_zero (hR : 0 < R) (hb : b ∈ (chartAt ℂ a).source)
    (hδ : ‖chartAt ℂ a b - chartAt ℂ a a‖ < R / 2) {y : S} (hya : y ≠ a) (hyb : y ≠ b) :
    divisorShift a b R y ≠ 0 := by
  unfold divisorShift
  split_ifs with h
  · exact div_ne_zero
      (fun e => hya ((chartAt ℂ a).injOn h (mem_chart_source ℂ a) (sub_eq_zero.1 e)))
      (sub_halfCutoff_mul_ne_zero hR hb hδ h hyb)
  · exact one_ne_zero

/-- Off `b` the shift is continuous. -/
theorem continuousAt_divisorShift [T2Space S] (hR : 0 < R)
    (hball : closedBall (chartAt ℂ a a) R ⊆ (chartAt ℂ a).target)
    (hb : b ∈ (chartAt ℂ a).source) (hδ : ‖chartAt ℂ a b - chartAt ℂ a a‖ < R / 2) {y₀ : S}
    (hy₀ : y₀ ≠ b) : ContinuousAt (divisorShift a b R) y₀ := by
  set φ := chartAt ℂ a with hφ
  by_cases h : y₀ ∈ φ.source
  · have hv : ContinuousAt (fun y => φ y - φ a) y₀ := (φ.continuousAt h).sub continuousAt_const
    have ht : Continuous (halfCutoff R) := by
      unfold halfCutoff
      fun_prop
    have hq : ContinuousAt (fun y => (φ y - φ a) /
        ((φ y - φ a) - (halfCutoff R (φ y - φ a) : ℂ) * (φ b - φ a))) y₀ :=
      hv.div (hv.sub ((continuous_ofReal.continuousAt.comp (ht.continuousAt.comp hv)).mul
        continuousAt_const)) (sub_halfCutoff_mul_ne_zero hR hb hδ h hy₀)
    refine hq.congr ?_
    filter_upwards [φ.open_source.mem_nhds h] with y hy
    exact (if_pos hy).symm
  · have hD : IsClosed (φ.symm '' closedBall (φ a) R) :=
      ((isCompact_closedBall _ _).image_of_continuousOn
        (φ.continuousOn_symm.mono hball)).isClosed
    have hy₀D : y₀ ∉ φ.symm '' closedBall (φ a) R := by
      rintro ⟨v, hv, rfl⟩
      exact h (φ.map_target (hball hv))
    refine (continuousAt_const (y := (1 : ℂ))).congr ?_
    filter_upwards [hD.isOpen_compl.mem_nhds hy₀D] with y hy
    refine (divisorShift_eq_one hR fun hys => ?_).symm
    by_contra hlt
    exact hy ⟨φ y, by rw [mem_closedBall, dist_eq_norm]; exact (not_le.1 hlt).le, φ.left_inv hys⟩

/-- Near a point the lines of a divisor have a continuous vector with a scalar relating it to
`pointPair`, which is one on the chart. -/
theorem exists_pointPair_scalar [T2Space S] (w y₀ : S) :
    ∃ (L : S → ℂ × ℂ) (c : S → ℂ), ContinuousAt L y₀ ∧
      (∀ᶠ y in 𝓝 y₀, L y ≠ 0 ∧ c y ≠ 0 ∧ pointPair w y = c y • L y) ∧
      (y₀ ∈ (chartAt ℂ w).source → L = pointPair w ∧ c = fun _ => 1) := by
  by_cases h : y₀ ∈ (chartAt ℂ w).source
  · exact ⟨pointPair w, fun _ => 1,
      (continuousOn_pointPair w).continuousAt ((chartAt ℂ w).open_source.mem_nhds h),
      Eventually.of_forall fun y => ⟨pointPair_ne_zero w y, one_ne_zero, (one_smul _ _).symm⟩,
      fun _ => ⟨rfl, rfl⟩⟩
  · refine ⟨fun _ => (1, 0), fun y => (pointPair w y).1, continuousAt_const, ?_,
      fun h' => absurd h' h⟩
    filter_upwards [(isClosed_core w).isOpen_compl.mem_nhds fun hc => h (core_subset w hc)]
      with y hy
    refine ⟨by simp, fun he => ?_, ?_⟩
    · rw [(pointPair_fst_eq_zero_iff w).1 he] at hy
      exact hy ⟨chartAt ℂ w w, mem_closedBall_self (radius_pos w).le,
        (chartAt ℂ w).left_inv (mem_chart_source ℂ w)⟩
    · by_cases hys : y ∈ (chartAt ℂ w).source
      · have hr := radius_lt_of_notMem_core w hys hy
        have : max (radius w - ‖chartAt ℂ w y - chartAt ℂ w w‖) 0 = 0 :=
          max_eq_right (by linarith)
        simp [pointPair, hys, this]
      · simp [pointPair, hys]

variable [IsManifold 𝓘(ℂ) ω S]

/-- The quotient has no zero. -/
theorem divisorQuotient_ne_zero (hR : 0 < R) (hb : b ∈ (chartAt ℂ a).source)
    (hδ : ‖chartAt ℂ a b - chartAt ℂ a a‖ < R / 2) (hab : a ≠ b) (y : S) :
    divisorQuotient a b R y ≠ 0 := by
  unfold divisorQuotient
  split_ifs with h1 h2
  · exact (SymmetricProductSpace.differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) b)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) a) (mem_chart_source ℂ b) hb).2
  · exact div_ne_zero
      (fun e => hab ((chartAt ℂ a).injOn (mem_chart_source ℂ a) hb (sub_eq_zero.1 e)))
      fun e => hab ((pointPair_fst_eq_zero_iff b).1 e)
  · exact div_ne_zero (fun e => h2 ((pointPair_fst_eq_zero_iff a).1 e))
      (mul_ne_zero (divisorShift_ne_zero hR hb hδ h2 h1)
        fun e => h1 ((pointPair_fst_eq_zero_iff b).1 e))

/-- In continuous local vectors of the lines the quotient is continuous. -/
theorem exists_divisorQuotient_local [T2Space S] (hR : 0 < R)
    (hball : closedBall (chartAt ℂ a a) R ⊆ (chartAt ℂ a).target)
    (hb : b ∈ (chartAt ℂ a).source) (hδ : ‖chartAt ℂ a b - chartAt ℂ a a‖ < R / 2)
    (hab : a ≠ b) (y₀ : S) :
    ∃ (La Lb : S → ℂ × ℂ) (ca cb : S → ℂ), ContinuousAt La y₀ ∧ ContinuousAt Lb y₀ ∧
      (∀ᶠ y in 𝓝 y₀, (La y ≠ 0 ∧ ca y ≠ 0 ∧ pointPair a y = ca y • La y) ∧
        Lb y ≠ 0 ∧ cb y ≠ 0 ∧ pointPair b y = cb y • Lb y) ∧
      ContinuousAt (fun y => divisorQuotient a b R y * cb y / ca y) y₀ := by
  obtain ⟨La, ca, hLa, hea, hsa⟩ := exists_pointPair_scalar a y₀
  obtain ⟨Lb, cb, hLb, heb, hsb⟩ := exists_pointPair_scalar b y₀
  refine ⟨La, Lb, ca, cb, hLa, hLb, hea.and heb, ?_⟩
  set φ := chartAt ℂ a with hφ
  set ψ := chartAt ℂ b with hψ
  have hfst : ∀ y, y ≠ b → pointPair b y = cb y • Lb y → (Lb y).1 ≠ 0 := fun y hy he h0 =>
    hy ((pointPair_fst_eq_zero_iff b).1 (by rw [he, Prod.smul_fst, h0, smul_zero]))
  have hinner : ∀ y ∈ φ.source, ‖φ y - φ a‖ ≤ R / 2 → divisorShift a b R y =
      (φ y - φ a) / ((φ y - φ a) - (φ b - φ a)) := fun y hy hle => by
    simp only [divisorShift, ← hφ, if_pos hy, halfCutoff_eq_one hR hle, ofReal_one, one_mul]
  have hhalf : ∀ {x : S}, x ∈ φ.source → ‖φ x - φ a‖ < R / 2 →
      ∀ᶠ y in 𝓝 x, y ∈ φ.source ∧ ‖φ y - φ a‖ ≤ R / 2 := fun {x} hx hlt =>
    (show ∀ᶠ y in 𝓝 x, y ∈ φ.source from φ.open_source.mem_nhds hx).and
      ((((φ.continuousAt hx).sub continuousAt_const).norm.eventually (eventually_lt_nhds hlt)).mono
        fun y hy => le_of_lt hy)
  by_cases hyb : y₀ = b
  · subst hyb
    obtain ⟨-, rfl⟩ := hsa hb
    obtain ⟨-, rfl⟩ := hsb (mem_chart_source ℂ _)
    simp only [mul_one, div_one]
    obtain ⟨hTd, -⟩ := SymmetricProductSpace.differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) y₀)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) a) (mem_chart_source ℂ y₀) hb
    have hc : ContinuousAt (fun y => dslope (φ ∘ ψ.symm) (ψ y₀) (ψ y)) y₀ :=
      ContinuousAt.comp (g := dslope (φ ∘ ψ.symm) (ψ y₀)) (continuousAt_dslope_same.2 hTd)
        (ψ.continuousAt (mem_chart_source ℂ y₀))
    refine hc.congr ?_
    filter_upwards [hhalf hb hδ, ψ.open_source.mem_nhds (mem_chart_source ℂ y₀),
      isOpen_ne.mem_nhds hab.symm] with y hy hyψ hya
    by_cases hy' : y = y₀
    · subst hy'
      simp [divisorQuotient, dslope_same, ← hφ, ← hψ]
    · have hv : φ y - φ a ≠ 0 := fun e =>
        hya (φ.injOn hy.1 (mem_chart_source ℂ a) (sub_eq_zero.1 e))
      have hψne : ψ y - ψ y₀ ≠ 0 := fun e =>
        hy' (ψ.injOn hyψ (mem_chart_source ℂ y₀) (sub_eq_zero.1 e))
      have hne : ψ y ≠ ψ y₀ := fun e => hψne (sub_eq_zero.2 e)
      rw [dslope_of_ne _ hne, slope_def_field, Function.comp_apply, Function.comp_apply,
        ψ.left_inv hyψ, ψ.left_inv (mem_chart_source ℂ y₀)]
      simp only [divisorQuotient, if_neg hy', if_neg hya, hinner y hy.1 hy.2, pointPair,
        ← hφ, ← hψ, if_pos hy.1, if_pos hyψ]
      have hv' : (φ y - φ a) - (φ y₀ - φ a) ≠ 0 := fun e =>
        hy' (φ.injOn hy.1 hb (sub_left_inj.1 (sub_eq_zero.1 e)))
      field_simp
      ring
  · by_cases hya : y₀ = a
    · subst hya
      obtain ⟨-, rfl⟩ := hsa (mem_chart_source ℂ _)
      simp only [div_one]
      have hLb0 : (Lb y₀).1 ≠ 0 := hfst y₀ hab (heb.self_of_nhds).2.2
      have hc : ContinuousAt (fun y => (φ y - φ b) / (Lb y).1) y₀ :=
        ((φ.continuousAt (mem_chart_source ℂ y₀)).sub continuousAt_const).div
          (continuous_fst.continuousAt.comp hLb) hLb0
      refine hc.congr ?_
      filter_upwards [hhalf (mem_chart_source ℂ y₀)
        (by rw [sub_self, norm_zero]; linarith), heb,
        isOpen_ne.mem_nhds hab] with y hy hyL hyb'
      have hfy := hfst y hyb' hyL.2.2
      have hne1 := hyL.2.1
      by_cases hy' : y = y₀
      · subst hy'
        simp only [divisorQuotient, if_neg hyb', if_pos, hyL.2.2, ← hφ, Prod.smul_fst, smul_eq_mul]
        field_simp
      · simp only [divisorQuotient, if_neg hyb', if_neg hy', hinner y hy.1 hy.2, pointPair, ← hφ,
          if_pos hy.1]
        have hv : φ y - φ y₀ ≠ 0 := fun e =>
          hy' (φ.injOn hy.1 (mem_chart_source ℂ y₀) (sub_eq_zero.1 e))
        have hv' : (φ y - φ y₀) - (φ b - φ y₀) ≠ 0 := fun e =>
          hyb' (φ.injOn hy.1 hb (sub_left_inj.1 (sub_eq_zero.1 e)))
        have hQ := congrArg Prod.fst hyL.2.2
        simp only [pointPair, ← hψ, Prod.smul_fst, smul_eq_mul] at hQ
        rw [hQ]
        field_simp
        ring
    · have hLb0 : (Lb y₀).1 ≠ 0 := hfst y₀ hyb (heb.self_of_nhds).2.2
      have hc : ContinuousAt (fun y => (La y).1 / (divisorShift a b R y * (Lb y).1)) y₀ :=
        (continuous_fst.continuousAt.comp hLa).div
          ((continuousAt_divisorShift hR hball hb hδ hyb).mul
            (continuous_fst.continuousAt.comp hLb))
          (mul_ne_zero (divisorShift_ne_zero hR hb hδ hya hyb) hLb0)
      refine hc.congr ?_
      filter_upwards [hea, heb, isOpen_ne.mem_nhds hya, isOpen_ne.mem_nhds hyb] with y hA hB h1 h2
      have hfy := hfst y h2 hB.2.2
      have hs := divisorShift_ne_zero hR hb hδ h1 h2
      have hca := hA.2.1
      have hcb := hB.2.1
      simp only [divisorQuotient, if_neg h1, if_neg h2, hA.2.2, hB.2.2, Prod.smul_fst, smul_eq_mul]
      field_simp

/-! ### The winding about two nearby points -/

variable [T2Space S] {d : ℕ} {X : Type*} [TopologicalSpace X] {q : (Fin d → S) → X}
  {f : ℂ → X} {n m : ℤ}

/-- For two points of a chart disc the windings differ by that of the product of the shifts of
the entries along the boundary. -/
theorem HasDiscWinding.add_shift (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    (hf : ContinuousOn f (closedBall 0 1)) (hR : 0 < R)
    (hball : closedBall (chartAt ℂ a a) R ⊆ (chartAt ℂ a).target)
    (hb : b ∈ (chartAt ℂ a).source) (hδ : ‖chartAt ℂ a b - chartAt ℂ a a‖ < R / 2)
    (hab : a ≠ b)
    (hoff : ∀ z ∈ sphere (0 : ℂ) 1, ∀ p, q p = f z → ∀ k, p k ≠ a ∧ p k ≠ b)
    (h : HasDiscWinding q b f n) {v : ℂ → ℂ} (hv : HasWinding v m)
    (hvp : ∀ z ∈ sphere (0 : ℂ) 1, ∀ p, q p = f z → v z = ∏ k, divisorShift a b R (p k)) :
    HasDiscWinding q a f (n + m) := by
  obtain ⟨Gb, hGb, hGbl, hGbw⟩ := h
  obtain ⟨Ga, hGa, hGal⟩ := exists_lift a hq hfib (isCompact_closedBall (0 : ℂ) 1)
    (fun z hz t ht => (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem
      (mem_closedBall_self zero_le_one) hz ht) hf
  refine ⟨Ga, hGa, hGal, ?_⟩
  -- the quotient of the two sections
  set rep : ℂ → Fin d → S := fun z => (hq.surjective (f z)).choose with hrep
  have hrepq : ∀ z, q (rep z) = f z := fun z => (hq.surjective (f z)).choose_spec
  set Q : ℂ → (Fin d → S) → ℂ := fun z p =>
    pairing (coordVec a p) (Ga z) / pairing (coordVec a p) (coordVec a p) /
      (pairing (coordVec b p) (Gb z) / pairing (coordVec b p) (coordVec b p)) *
        ∏ k, divisorQuotient a b R (p k) with hQ
  have hQperm : ∀ z p, q p = f z → Q z p = Q z (rep z) := fun z p hp => by
    obtain ⟨σ, rfl⟩ := (hfib (rep z) p).1 ((hrepq z).trans hp.symm)
    have h1 : ∀ w : S, coordVec w (rep z ∘ σ) = coordVec w (rep z) := fun w =>
      tupleVec_comp_perm (fun k => pointPair w (rep z k)) σ
    simp only [hQ, h1, Function.comp_apply]
    rw [Equiv.prod_comp σ fun k => divisorQuotient a b R (rep z k)]
  have hscal : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, q p = f z → ∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧
      Ga z = α • coordVec a p ∧ Gb z = β • coordVec b p ∧
      Q z (rep z) = α / β * ∏ k, divisorQuotient a b R (p k) := fun z hz p hp => by
    obtain ⟨α, hα, hαe⟩ := hGal z hz p hp
    obtain ⟨β, hβ, hβe⟩ := hGbl z hz p hp
    refine ⟨α, β, hα, hβ, hαe, hβe, ?_⟩
    rw [← hQperm z p hp]
    simp only [hQ, hαe, hβe, pairing_smul_div (coordVec_ne_zero _ p)]
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, Q z (rep z) ≠ 0 := fun z hz => by
    obtain ⟨α, β, hα, hβ, -, -, he⟩ := hscal z hz _ (hrepq z)
    rw [he]
    exact mul_ne_zero (div_ne_zero hα hβ)
      (Finset.prod_ne_zero_iff.2 fun k _ => divisorQuotient_ne_zero hR hb hδ hab _)
  have hcont : ContinuousOn (fun z => Q z (rep z)) (closedBall 0 1) := by
    intro z₀ hz₀
    set p₀ := rep z₀ with hp₀
    choose La Lb ca cb hLa hLb hev hquot using
      fun k => exists_divisorQuotient_local hR hball hb hδ hab (p₀ k)
    set Φ : ℂ × (Fin d → S) → ℂ := fun x =>
      pairing (tupleVec fun k => La k (x.2 k)) (Ga x.1) /
          pairing (tupleVec fun k => La k (x.2 k)) (tupleVec fun k => La k (x.2 k)) /
        (pairing (tupleVec fun k => Lb k (x.2 k)) (Gb x.1) /
          pairing (tupleVec fun k => Lb k (x.2 k)) (tupleVec fun k => Lb k (x.2 k))) *
        ∏ k, divisorQuotient a b R (x.2 k) * cb k (x.2 k) / ca k (x.2 k) with hΦ
    have hevp : ∀ᶠ p in 𝓝 p₀, ∀ k,
        (La k (p k) ≠ 0 ∧ ca k (p k) ≠ 0 ∧ pointPair a (p k) = ca k (p k) • La k (p k)) ∧
          Lb k (p k) ≠ 0 ∧ cb k (p k) ≠ 0 ∧ pointPair b (p k) = cb k (p k) • Lb k (p k) :=
      eventually_all.2 fun k => (continuous_apply k).continuousAt.eventually (hev k)
    have hrel : ∀ p, (∀ k,
        (La k (p k) ≠ 0 ∧ ca k (p k) ≠ 0 ∧ pointPair a (p k) = ca k (p k) • La k (p k)) ∧
          Lb k (p k) ≠ 0 ∧ cb k (p k) ≠ 0 ∧ pointPair b (p k) = cb k (p k) • Lb k (p k)) →
        ∀ z ∈ closedBall (0 : ℂ) 1, q p = f z → Φ (z, p) = Q z (rep z) ∧
          pairing (tupleVec fun k => Lb k (p k)) (Gb z) ≠ 0 := by
      intro p hk z hz hp
      obtain ⟨α, β, hα, hβ, hαe, hβe, he⟩ := hscal z hz p hp
      have hA : coordVec a p = (∏ k, ca k (p k)) • tupleVec fun k => La k (p k) := by
        rw [coordVec, ← tupleVec_smul]
        exact congrArg tupleVec (funext fun k => (hk k).1.2.2)
      have hB : coordVec b p = (∏ k, cb k (p k)) • tupleVec fun k => Lb k (p k) := by
        rw [coordVec, ← tupleVec_smul]
        exact congrArg tupleVec (funext fun k => (hk k).2.2.2)
      have hca : ∏ k, ca k (p k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => (hk k).1.2.1
      have hcb : ∏ k, cb k (p k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => (hk k).2.2.1
      have hta : (tupleVec fun k => La k (p k)) ≠ 0 := tupleVec_ne_zero fun k => (hk k).1.1
      have htb : (tupleVec fun k => Lb k (p k)) ≠ 0 := tupleVec_ne_zero fun k => (hk k).2.1
      have hsb := pairing_smul_div htb (β * ∏ k, cb k (p k))
      refine ⟨?_, fun h0 => ?_⟩
      · simp only [hΦ]
        rw [hαe, hβe, hA, hB, smul_smul, smul_smul, pairing_smul_div hta, hsb, he,
          Finset.prod_div_distrib, Finset.prod_mul_distrib]
        field_simp
      · rw [hβe, hB, smul_smul] at h0
        rw [h0, zero_div] at hsb
        exact mul_ne_zero hβ hcb hsb.symm
    obtain ⟨hΦ0, hden⟩ := hrel p₀ hevp.self_of_nhds z₀ hz₀ (hrepq z₀)
    have hΦc : ContinuousWithinAt Φ (closedBall 0 1 ×ˢ univ) (z₀, p₀) := by
      have hG : ∀ (G : ℂ → Fin (d + 1) → ℂ), ContinuousOn G (closedBall 0 1) → ∀ i,
          ContinuousWithinAt (fun x : ℂ × (Fin d → S) => G x.1 i) (closedBall 0 1 ×ˢ univ)
            (z₀, p₀) := fun G hG i =>
        ContinuousWithinAt.comp (g := fun z => G z i)
          (f := fun x : ℂ × (Fin d → S) => x.1) (t := closedBall 0 1)
          (((continuous_apply i).comp_continuousOn hG) z₀ hz₀) continuousWithinAt_fst
          fun x hx => hx.1
      have hT : ∀ (L : Fin d → S → ℂ × ℂ), (∀ k, ContinuousAt (L k) (p₀ k)) → ∀ i,
          ContinuousAt (fun x : ℂ × (Fin d → S) => tupleVec (fun k => L k (x.2 k)) i) (z₀, p₀) :=
        fun L hL i => ((continuous_apply i).comp continuous_tupleVec).continuousAt.comp
          (continuousAt_pi.2 fun k => ((hL k).comp_of_eq
            ((continuous_apply k).comp continuous_snd).continuousAt rfl))
      have hpair : ∀ (L : Fin d → S → ℂ × ℂ), (∀ k, ContinuousAt (L k) (p₀ k)) →
          ∀ (G : ℂ → Fin (d + 1) → ℂ), ContinuousOn G (closedBall 0 1) →
          ContinuousWithinAt (fun x : ℂ × (Fin d → S) =>
            pairing (tupleVec fun k => L k (x.2 k)) (G x.1)) (closedBall 0 1 ×ˢ univ) (z₀, p₀) :=
        fun L hL G hG' => tendsto_finsetSum _ fun i _ =>
          ((continuous_conj.continuousAt.comp (hT L hL i)).continuousWithinAt).mul (hG G hG' i)
      have hself : ∀ (L : Fin d → S → ℂ × ℂ), (∀ k, ContinuousAt (L k) (p₀ k)) →
          ContinuousAt (fun x : ℂ × (Fin d → S) =>
            pairing (tupleVec fun k => L k (x.2 k)) (tupleVec fun k => L k (x.2 k))) (z₀, p₀) :=
        fun L hL => tendsto_finsetSum _ fun i _ =>
          (continuous_conj.continuousAt.comp (hT L hL i)).mul (hT L hL i)
      have hne0 := fun k => (hevp.self_of_nhds k)
      have hsa := pairing_self_ne_zero (tupleVec_ne_zero fun k => (hne0 k).1.1)
      have hsb := pairing_self_ne_zero (tupleVec_ne_zero fun k => (hne0 k).2.1)
      exact (((hpair La hLa Ga hGa).div (hself La hLa).continuousWithinAt hsa).div
        ((hpair Lb hLb Gb hGb).div (hself Lb hLb).continuousWithinAt hsb)
        (div_ne_zero hden hsb)).mul
        (tendsto_finsetProd _ fun k _ =>
          (ContinuousAt.comp_of_eq (f := fun x : ℂ × (Fin d → S) => x.2 k) (x := (z₀, p₀))
            (hquot k) ((continuous_apply k).comp continuous_snd).continuousAt
            rfl).continuousWithinAt)
    rw [ContinuousWithinAt, tendsto_def]
    intro O hO
    rw [← hΦ0] at hO
    have h1 := hΦc hO
    rw [Filter.mem_map, nhdsWithin_prod_eq, nhdsWithin_univ, mem_prod_iff] at h1
    obtain ⟨Z, hZ, N, hN, hsub⟩ := h1
    have himg : q '' (N ∩ {p | ∀ k,
        (La k (p k) ≠ 0 ∧ ca k (p k) ≠ 0 ∧ pointPair a (p k) = ca k (p k) • La k (p k)) ∧
          Lb k (p k) ≠ 0 ∧ cb k (p k) ≠ 0 ∧ pointPair b (p k) = cb k (p k) • Lb k (p k)}) ∈
        𝓝 (f z₀) := by
      rw [← hrepq z₀]
      exact (MultiplicityUnique.isOpenMap_of_fibres hq hfib).image_mem_nhds (inter_mem hN hevp)
    filter_upwards [hZ, hf z₀ hz₀ himg, self_mem_nhdsWithin] with z hz1 hz2 hz3
    obtain ⟨p, ⟨hpN, hpk⟩, hp⟩ := hz2
    have := hsub (mk_mem_prod hz1 hpN)
    rwa [mem_preimage, (hrel p hpk z hz3 hp).1] at this
  -- on the boundary
  have h0 := hasWinding_zero_of_forall_ne_zero hcont hne
  have hkey : HasWinding (fun z => Ga z 0) (0 + (n + m)) :=
    (h0.mul (hGbw.mul hv)).congr fun z hz => by
      have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
      have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hz
      obtain ⟨α, β, hα, hβ, hαe, hβe, he⟩ := hscal z hzb _ (hrepq z)
      have hprod : (∏ k, divisorQuotient a b R (rep z k)) * (∏ k, (pointPair b (rep z k)).1) *
          ∏ k, divisorShift a b R (rep z k) = ∏ k, (pointPair a (rep z k)).1 := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        obtain ⟨h1, h2⟩ := hoff z hzs _ (hrepq z) k
        have hs := divisorShift_ne_zero hR hb hδ h1 h2
        have hp : (pointPair b (rep z k)).1 ≠ 0 := fun e =>
          h2 ((pointPair_fst_eq_zero_iff b).1 e)
        simp only [divisorQuotient, if_neg h1, if_neg h2]
        field_simp
      simp only [he, hαe, hβe, hvp z hzs _ (hrepq z), Pi.smul_apply, smul_eq_mul, coordVec,
        tupleVec_zero]
      rw [← hprod]
      field_simp
  simpa using hkey

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] in
/-- Every point off the boundary has a neighbourhood that no entry of the boundary meets. -/
theorem exists_mem_nhds_forall_notMem (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    (hf : ContinuousOn f (closedBall 0 1))
    (ha : ∀ z ∈ sphere (0 : ℂ) 1, ∀ p, q p = f z → ∀ k, p k ≠ a) :
    ∃ D ∈ 𝓝 a, ∀ z ∈ sphere (0 : ℂ) 1, ∀ p, q p = f z → ∀ k, p k ∉ D := by
  refine (isCompact_sphere (0 : ℂ) 1).induction_on
    (p := fun s => ∃ D ∈ 𝓝 a, ∀ z ∈ s, ∀ p, q p = f z → ∀ k, p k ∉ D)
    ⟨univ, univ_mem, fun z hz => hz.elim⟩
    (fun s t hst ⟨D, hD, h⟩ => ⟨D, hD, fun z hz => h z (hst hz)⟩)
    (fun s t ⟨D, hD, h⟩ ⟨D', hD', h'⟩ => ⟨D ∩ D', inter_mem hD hD', fun z hz p hp k hk =>
      hz.elim (fun hz => h z hz p hp k hk.1) fun hz => h' z hz p hp k hk.2⟩) fun z₀ hz₀ => ?_
  obtain ⟨p₀, hp₀⟩ := hq.surjective (f z₀)
  choose A B hA hB haA hpB hAB using fun k => t2_separation (ha z₀ hz₀ p₀ hp₀ k).symm
  have himg : q '' univ.pi B ∈ 𝓝 (f z₀) := by
    rw [← hp₀]
    exact (MultiplicityUnique.isOpenMap_of_fibres hq hfib).image_mem_nhds
      ((isOpen_set_pi finite_univ fun k _ => hB k).mem_nhds fun k _ => hpB k)
  have hfz : ContinuousWithinAt f (sphere 0 1) z₀ :=
    (hf.mono sphere_subset_closedBall) z₀ hz₀
  refine ⟨_, hfz himg, ⋂ k, A k, iInter_mem.2 fun k => (hA k).mem_nhds (haA k),
    fun z hz p hp k hk => ?_⟩
  obtain ⟨p', hp', hp'q⟩ := hz
  obtain ⟨σ, rfl⟩ := (hfib p' p).1 (hp'q.trans hp.symm)
  exact Set.disjoint_left.1 (hAB (σ k)) (mem_iInter.1 hk (σ k)) (hp' (σ k) trivial)

/-- The winding about the divisor is locally constant in the point. -/
theorem HasDiscWinding.eventually (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    (hf : ContinuousOn f (closedBall 0 1))
    (ha : ∀ z ∈ sphere (0 : ℂ) 1, ∀ p, q p = f z → ∀ k, p k ≠ a)
    (h : HasDiscWinding q a f n) :
    ∀ᶠ b in 𝓝 a, (∀ z ∈ sphere (0 : ℂ) 1, ∀ p, q p = f z → ∀ k, p k ≠ b) ∧
      HasDiscWinding q b f n := by
  obtain ⟨D, hD, hDf⟩ := exists_mem_nhds_forall_notMem hq hfib hf ha
  have hs : (chartAt ℂ a).target ∩ (chartAt ℂ a).symm ⁻¹' D ∈ 𝓝 (chartAt ℂ a a) := by
    refine inter_mem ((chartAt ℂ a).open_target.mem_nhds (mem_chart_target ℂ a)) ?_
    exact ((chartAt ℂ a).continuousAt_symm (mem_chart_target ℂ a)).preimage_mem_nhds
      (by rwa [(chartAt ℂ a).left_inv (mem_chart_source ℂ a)])
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.1 hs
  have hnear : ∀ᶠ b in 𝓝 a, b ∈ (chartAt ℂ a).source ∧
      ‖chartAt ℂ a b - chartAt ℂ a a‖ < R / 2 :=
    (show ∀ᶠ b in 𝓝 a, b ∈ (chartAt ℂ a).source from
      (chartAt ℂ a).open_source.mem_nhds (mem_chart_source ℂ a)).and
      ((((chartAt ℂ a).continuousAt (mem_chart_source ℂ a)).sub
        continuousAt_const).norm.eventually
          (eventually_lt_nhds (by simpa using half_pos hR)))
  filter_upwards [hnear, hD] with b ⟨hb, hδ⟩ hbD
  have hb' : ∀ z ∈ sphere (0 : ℂ) 1, ∀ p, q p = f z → ∀ k, p k ≠ b :=
    fun z hz p hp k e => hDf z hz p hp k (e ▸ hbD)
  refine ⟨hb', ?_⟩
  by_cases hab : a = b
  · exact hab ▸ h
  obtain ⟨l, hl⟩ := exists_hasDiscWinding hq hfib hf hb'
  have hout : ∀ z ∈ sphere (0 : ℂ) 1, ∀ p, q p = f z → ∀ k,
      divisorShift a b R (p k) = 1 := fun z hz p hp k =>
    divisorShift_eq_one hR fun hys => by
      by_contra hlt
      have := hball (show chartAt ℂ a (p k) ∈ closedBall (chartAt ℂ a a) R by
        rw [mem_closedBall, dist_eq_norm]; exact (not_le.1 hlt).le)
      rw [mem_inter_iff, mem_preimage, (chartAt ℂ a).left_inv hys] at this
      exact hDf z hz p hp k this.2
  have key := hl.add_shift hq hfib hf hR (fun v hv => (hball hv).1) hb hδ hab
    (fun z hz p hp k => ⟨ha z hz p hp k, hb' z hz p hp k⟩) (hasWinding_const one_ne_zero)
    fun z hz p hp => by rw [Finset.prod_eq_one fun k _ => hout z hz p hp k]
  obtain rfl : n = l := by simpa using h.unique hq.surjective key
  exact hl

/-- The winding is constant on a preconnected set of points that the boundary avoids. -/
theorem HasDiscWinding.of_isPreconnected (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    (hf : ContinuousOn f (closedBall 0 1)) {C : Set S} (hC : IsPreconnected C)
    (hoff : ∀ w ∈ C, ∀ z ∈ sphere (0 : ℂ) 1, ∀ p, q p = f z → ∀ k, p k ≠ w)
    (haC : a ∈ C) (hbC : b ∈ C) (h : HasDiscWinding q a f n) : HasDiscWinding q b f n := by
  choose N hN using fun w : C => exists_hasDiscWinding hq hfib hf (hoff w w.2)
  have hlc : IsLocallyConstant N := (IsLocallyConstant.iff_eventually_eq _).2 fun w => by
    have := ((hN w).eventually hq hfib hf (hoff w w.2))
    have h' : ∀ᶠ x : C in 𝓝 w, HasDiscWinding q (x : S) f (N w) :=
      continuous_subtype_val.continuousAt.eventually (this.mono fun x hx => hx.2)
    filter_upwards [h'] with x hx
    exact (hN x).unique hq.surjective hx
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hC
  have := hlc.apply_eq_of_preconnectedSpace ⟨a, haC⟩ ⟨b, hbC⟩
  obtain rfl : n = N ⟨a, haC⟩ := h.unique hq.surjective (hN ⟨a, haC⟩)
  rw [this]
  exact hN ⟨b, hbC⟩

end FloerAnalysis
