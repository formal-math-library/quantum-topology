/-
Lemmas only: small discs in the double of a surface.
-/
import Canon.Lemmas.BareCurves.Double
import Canon.Lemmas.BareCurves.Regluing.Basic
import Canon.Lemmas.BareCurves.Regluing.Parts

/-!
# Small discs in the double of a surface

The discs and half discs round the points of a finite set in a surface are the traces of discs in
the double.

## Main definitions

* `BareCurves.Double.disc`: the disc of radius `ρ` round a point of the double.
* `BareCurves.Double.discs`: the union of the discs over a finite set.

## Main results

* `BareCurves.Double.eventually_isDiscs`: small discs are disjoint.
* `BareCurves.Double.discs_eq`: the discs of the surface.
-/

open EuclideanHalfSpace Metric Set Topology
open scoped ComplexConjugate

noncomputable section

namespace BareCurves.Double

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T]

/-- The disc of radius `ρ` round a point of the double, in the chart at this point. -/
def disc (ρ : ℝ) (x : Double T) (z : ℂ) : Double T :=
  (chartAt ℂ x).symm (chartAt ℂ x x + ρ * z)

theorem chartAt_swap (x : Double T) : chartAt ℂ (swap x) = chartAt ℂ x := by
  show chart (chartAt (EuclideanHalfSpace 2) (fold (swap x))) _ =
    chart (chartAt (EuclideanHalfSpace 2) (fold x)) _
  congr 1
  rw [fold_swap]

/-- In the chart the exchange of the copies is the conjugation. -/
theorem chartAt_apply_swap (x : Double T) {y : Double T} (hy : y ∈ (chartAt ℂ x).source) :
    swap y ∈ (chartAt ℂ x).source ∧ chartAt ℂ x (swap y) = conj (chartAt ℂ x y) := by
  refine ⟨?_, coord_swap (chart_mem_atlas _ _) hy⟩
  show fold (swap y) ∈ (chartAt (EuclideanHalfSpace 2) (fold x)).source
  rw [fold_swap]
  exact hy

/-- The discs respect the exchange of the copies. -/
theorem disc_swap {ρ : ℝ} {x : Double T} {z : ℂ}
    (h : chartAt ℂ x x + ρ * z ∈ (chartAt ℂ x).target) :
    disc ρ (swap x) (conj z) = swap (disc ρ x z) := by
  have h1 := chartAt_apply_swap x ((chartAt ℂ x).map_target h)
  rw [(chartAt ℂ x).right_inv h] at h1
  rw [disc, chartAt_swap, (chartAt_apply_swap x (mem_chart_source ℂ x)).2, disc,
    ← (chartAt ℂ x).left_inv h1.1, h1.2, map_add, map_mul, Complex.conj_ofReal]

/-- The first copy of a disc in the surface. -/
theorem disc_chartDiscCoord {ρ : ℝ} (hρ : ρ ≠ 0) {p q : T}
    (hq : q ∈ (chartAt (EuclideanHalfSpace 2) p).source) :
    disc ρ (upper p) (chartDiscCoord p ρ q) = upper q := by
  have h1 (t : T) : chartAt ℂ (upper p) (upper t) =
      toComplex (chartAt (EuclideanHalfSpace 2) p t) := coord_upper _ t
  rw [disc, chartDiscCoord, Complex.real_smul, Complex.ofReal_inv, mul_inv_cancel_left₀
    (Complex.ofReal_ne_zero.2 hρ), h1, add_sub_cancel, ← h1]
  exact (chartAt ℂ (upper p)).left_inv hq

/-- The discs lie over the discs of the surface. -/
theorem fold_disc_mem {ρ s : ℝ} (hρ : 0 < ρ) {x : Double T} {z : ℂ}
    (h : chartAt ℂ x x + ρ * z ∈ (chartAt ℂ x).target) (hz : ‖z‖ < s) :
    fold (disc ρ x z) ∈ chartDisc (fold x) (ρ * s) := by
  have h1 (y : Double T) : toComplex (chartAt (EuclideanHalfSpace 2) (fold x) (fold y)) =
      (chartAt ℂ x y).re + |(chartAt ℂ x y).im| * Complex.I := by
    rw [← up_coord]
    exact toComplex_ofComplex (by simp)
  refine ⟨(chartAt ℂ x).map_target h, ?_⟩
  rw [h1, h1, disc, (chartAt ℂ x).right_inv h]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hz hρ)
  have h2 : ρ * ‖z‖ = ‖(ρ * z : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have h3 := abs_abs_sub_abs_le_abs_sub (chartAt ℂ x x + ρ * z).im (chartAt ℂ x x).im
  rw [Complex.add_im, add_sub_cancel_left] at h3
  rw [h2, Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  refine Real.sqrt_le_sqrt (add_le_add (le_of_eq ?_) (sq_le_sq.2 ?_))
  · simp
  · simpa using h3

omit [BorderedRiemannSurface T] in
/-- There are finitely many points of the double over a finite set. -/
theorem finite_fold_mem (P : Finset T) : {x : Double T | fold x ∈ P}.Finite := by
  refine ((P.finite_toSet.image upper).union (P.finite_toSet.image lower)).subset fun x hx => ?_
  obtain ⟨t, ht, rfl | rfl⟩ := exists_of_fold_mem (show fold x ∈ (P : Set T) from hx)
  exacts [.inl ⟨t, ht, rfl⟩, .inr ⟨t, ht, rfl⟩]

/-- **Small discs** round the points over a finite set are disjoint. -/
theorem eventually_isDiscs (P : Finset T) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), IsDiscs (fun x : {x : Double T // fold x ∈ P} => disc ρ x.1) ∧
      ∀ x : Double T, fold x ∈ P → ∀ z ∈ ball (0 : ℂ) 1,
        chartAt ℂ x x + ρ * z ∈ (chartAt ℂ x).target := by
  have hQ := finite_fold_mem P
  obtain ⟨U, hU, hd⟩ := hQ.t2_separation
  have key : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x ∈ {x : Double T | fold x ∈ P}, ball (chartAt ℂ x x) ρ ⊆
      (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' U x := by
    refine hQ.eventually_all.2 fun x hx => ?_
    have h1 : (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' U x ∈ 𝓝 (chartAt ℂ x x) := by
      refine ((chartAt ℂ x).isOpen_inter_preimage_symm (hU x).2).mem_nhds ⟨mem_chart_target ℂ x, ?_⟩
      rw [mem_preimage, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
      exact (hU x).1
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
    filter_upwards [Ioo_mem_nhdsGT hε] with ρ hρ using (ball_subset_ball hρ.2.le).trans h2
  filter_upwards [key, self_mem_nhdsWithin] with ρ hρ hρ0
  have h1 {x : Double T} (hx : fold x ∈ P) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) := hρ x hx
    (show chartAt ℂ x x + ρ * z ∈ ball (chartAt ℂ x x) ρ by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hρ0)]
      exact mul_lt_of_lt_one_right hρ0 (mem_ball_zero_iff.1 hz))
  refine ⟨⟨fun x z hz => ?_, fun {x y z w} hz hw h => ?_⟩, fun x hx z hz => (h1 hx hz).1⟩
  · have h2 : DifferentiableAt ℂ (fun z : ℂ => chartAt ℂ x.1 x.1 + ρ * z) z := by fun_prop
    exact (((mdifferentiable_chart x.1).mdifferentiableAt_symm (h1 x.2 hz).1).comp z
      h2.mdifferentiableAt).mdifferentiableWithinAt
  · obtain rfl : x = y := Subtype.ext (by_contra fun h2 => disjoint_left.1 (hd x.2 y.2 h2)
      (h1 x.2 hz).2 (h.symm ▸ (h1 y.2 hw).2 : disc ρ x.1 z ∈ U y.1))
    have h2 := (chartAt ℂ x.1).symm.injOn (h1 x.2 hz).1 (h1 x.2 hw).1 h
    exact ⟨rfl, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (ne_of_gt hρ0)) (add_left_cancel h2)⟩

/-- The union of the discs of radius `r` over a finite set. -/
def discs (P : Finset T) (ρ r : ℝ) : Set (Double T) :=
  ⋃ x : {x : Double T // fold x ∈ P}, disc ρ x.1 '' ball 0 r

/-- **The discs are the preimage of the discs of the surface.** -/
theorem discs_eq {P : Finset T} {ρ r : ℝ} (hρ0 : 0 < ρ) (hρ : ∀ x : Double T, fold x ∈ P →
    ∀ z ∈ ball (0 : ℂ) 1, chartAt ℂ x x + ρ * z ∈ (chartAt ℂ x).target) (hr : r ≤ 1) :
    discs P ρ r = fold ⁻¹' ⋃ p ∈ P, chartDisc p (ρ * r) := by
  ext x
  constructor
  · intro h
    obtain ⟨y, z, hz, rfl⟩ := mem_iUnion.1 h
    exact mem_iUnion₂.2 ⟨fold y.1, y.2, fold_disc_mem hρ0 (hρ _ y.2 z (ball_subset_ball hr hz))
      (mem_ball_zero_iff.1 hz)⟩
  · intro h
    obtain ⟨p, hp, h1, h2⟩ := mem_iUnion₂.1 h
    have h3 : chartDiscCoord p ρ (fold x) ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, chartDiscCoord, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le,
        inv_mul_lt_iff₀ hρ0]
      exact h2
    have h4 := disc_chartDiscCoord hρ0.ne' h1
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := upper_or_lower x
    · exact mem_iUnion.2 ⟨⟨upper p, hp⟩, _, h3, h4⟩
    · refine mem_iUnion.2 ⟨⟨swap (upper p), hp⟩, conj (chartDiscCoord p ρ t), ?_, ?_⟩
      · rwa [mem_ball_zero_iff, Complex.norm_conj, ← mem_ball_zero_iff]
      · exact (disc_swap (hρ (upper p) hp _ (ball_subset_ball hr h3))).trans (congrArg swap h4)

end BareCurves.Double
