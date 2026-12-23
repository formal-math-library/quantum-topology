/-
The projection of the tuples of a small pair to the tuples of the diagram at a crossing.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreePairFunctions
import Canon.Lemmas.FloerAnalysis.LINK.FreeZone
import Canon.Lemmas.FloerAnalysis.Stab.BlockChart
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The projection at a crossing

Let `c` be a coordinate with image the disc of radius four and `ρ` small.  A tuple with one point
inside `‖ζ‖ < ρ` and the others outside `‖ζ‖ ≤ 2 ρ` projects to the others.  One with exactly two
points `a`, `w` inside `‖ζ‖ < 1` projects to the others with the point of coordinate
`β(‖w‖) a + β(‖a‖) w`, where `β` is a cut-off from one to zero between `ρ` and `2 ρ`, and has the
product `a w`.  The two rules agree where both apply.

## Main definitions

* `FloerAnalysis.Link.freeProjection`: the projection.
* `FloerAnalysis.Link.pairRegion`, `FloerAnalysis.Link.innerRegion`: the two open sets.

## Main results

* `FloerAnalysis.Link.contMDiffOn_freeProjection`, `FloerAnalysis.Link.contMDiffOn_discProd`,
  `FloerAnalysis.Link.contMDiffOn_discSum`: the projection, the product and the sum are smooth.
* `FloerAnalysis.Link.mdifferentiableAt_freeProjection_complex`: they are holomorphic where the
  norms avoid the band.
-/

open Set Metric Filter Topology SymmetricProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

/-! ### The sum at the roots of a quadratic -/

variable {β : ℝ → ℝ}

/-- The roots of the monic quadratic with lower coefficients `e`, by a root of the discriminant. -/
theorem roots_of_sq {e : Fin 2 → ℂ} {σ : ℂ} (hσ : σ ^ 2 = e 1 ^ 2 - 4 * e 0) :
    (monicPolynomial e).roots = {(-e 1 + σ) / 2, (-e 1 - σ) / 2} := by
  have h : monicPolynomial e = (Polynomial.X - Polynomial.C ((-e 1 + σ) / 2)) *
      (Polynomial.X - Polynomial.C ((-e 1 - σ) / 2)) := Polynomial.funext fun z => by
    rw [SymmetricProductSpace.eval_monicPolynomial, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination hσ / 4
  rw [h, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

/-- The cut-off of the norm is smooth. -/
theorem contDiff_cutoff_norm (hβ : ContDiff ℝ ∞ β) {ρ : ℝ} (hρ : 0 < ρ)
    (h1 : ∀ r ≤ ρ, β r = 1) : ContDiff ℝ ∞ fun z : ℂ => β ‖z‖ := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z = 0
  · subst hz
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with w hw
    exact h1 _ (mem_ball_zero_iff.1 hw).le
  · exact hβ.contDiffAt.comp z (contDiffAt_norm ℝ hz)

/-- Off a double root the two roots are locally analytic. -/
theorem exists_roots_near {e₀ : Fin 2 → ℂ} (h : e₀ 1 ^ 2 - 4 * e₀ 0 ≠ 0) :
    ∃ σ : (Fin 2 → ℂ) → ℂ, AnalyticAt ℂ σ e₀ ∧ ∀ e, σ e ^ 2 = e 1 ^ 2 - 4 * e 0 := by
  set D : (Fin 2 → ℂ) → ℂ := fun e => e 1 ^ 2 - 4 * e 0
  refine ⟨fun e => D e₀ ^ (2⁻¹ : ℂ) * (D e / D e₀) ^ (2⁻¹ : ℂ), ?_, fun e => ?_⟩
  · have hD : AnalyticAt ℂ (fun e => D e / D e₀) e₀ :=
      ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt e₀).pow 2).sub
        (analyticAt_const.mul
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ)
            0).analyticAt e₀))).div_const
    refine analyticAt_const.mul (hD.cpow analyticAt_const ?_)
    rw [show D e₀ / D e₀ = 1 from div_self h]
    exact Complex.one_mem_slitPlane
  · have hp : ∀ z : ℂ, (z ^ (2⁻¹ : ℂ)) ^ 2 = z := fun z => by
      exact Complex.cpow_ofNat_inv_pow z 2
    rw [mul_pow, hp, hp, mul_div_cancel₀ _ h]

/-- The sum of the roots is smooth where they are distinct or both small. -/
theorem contDiffAt_pairSum_roots (hβ : ContDiff ℝ ∞ β) {ρ : ℝ} (hρ : 0 < ρ)
    (h1 : ∀ r ≤ ρ, β r = 1) {e₀ : Fin 2 → ℂ}
    (h : e₀ 1 ^ 2 - 4 * e₀ 0 ≠ 0 ∨ ∀ z ∈ (monicPolynomial e₀).roots, ‖z‖ < ρ) :
    ContDiffAt ℝ ∞ (fun e => pairSum β (monicPolynomial e).roots) e₀ := by
  rcases h with h | h
  · obtain ⟨σ, hσ, hsq⟩ := exists_roots_near h
    simp only [fun e => roots_of_sq (hsq e), pairSum_pair]
    have hs : ContDiffAt ℝ ∞ σ e₀ := ((hσ.contDiffAt (n := ω)).restrict_scalars ℝ).of_le le_top
    have he : ContDiffAt ℝ ∞ (fun e : Fin 2 → ℂ => e 1) e₀ := contDiffAt_apply ..
    have hr := (he.neg.add hs).div_const 2
    have hr' := (he.neg.sub hs).div_const 2
    have hb := (contDiff_cutoff_norm hβ hρ h1)
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp e₀ (hb.contDiffAt.comp e₀ hr')).mul hr).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp e₀ (hb.contDiffAt.comp e₀ hr)).mul hr')
  · refine ((contDiffAt_apply ..).neg (f := fun e : Fin 2 → ℂ => e 1)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_setOf_roots_subset (W := ball (0 : ℂ) ρ) isOpen_ball).mem_nhds
      fun z hz => mem_ball_zero_iff.2 (h z hz)] with e he
    have hr := roots_of_sq (e := e) (σ := (e 1 ^ 2 - 4 * e 0) ^ (2⁻¹ : ℂ))
      (Complex.cpow_ofNat_inv_pow _ 2)
    rw [hr, pairSum_pair, h1 _ (mem_ball_zero_iff.1 (he _ (hr ▸ by simp))).le,
      h1 _ (mem_ball_zero_iff.1 (he _ (hr ▸ by simp))).le]
    simp only [Complex.ofReal_one]
    ring

/-- Where moreover the norms of the roots avoid the band it is holomorphic. -/
theorem contDiffAt_pairSum_roots_complex {ρ : ℝ} (h1 : ∀ r ≤ ρ, β r = 1)
    (h0 : ∀ r, 2 * ρ ≤ r → β r = 0) {e₀ : Fin 2 → ℂ}
    (h : e₀ 1 ^ 2 - 4 * e₀ 0 ≠ 0 ∨ ∀ z ∈ (monicPolynomial e₀).roots, ‖z‖ < ρ)
    (hband : ∀ z ∈ (monicPolynomial e₀).roots, ‖z‖ < ρ ∨ 2 * ρ < ‖z‖) :
    ContDiffAt ℂ ω (fun e => pairSum β (monicPolynomial e).roots) e₀ := by
  rcases h with h | h
  · obtain ⟨σ, hσ, hsq⟩ := exists_roots_near h
    have he : AnalyticAt ℂ (fun e : Fin 2 → ℂ => e 1) e₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt e₀
    have hr : AnalyticAt ℂ (fun e => (-e 1 + σ e) / 2) e₀ := (he.neg.add hσ).div_const
    have hr' : AnalyticAt ℂ (fun e => (-e 1 - σ e) / 2) e₀ := (he.neg.sub hσ).div_const
    have hm : (-e₀ 1 + σ e₀) / 2 ∈ (monicPolynomial e₀).roots := by simp [roots_of_sq (hsq e₀)]
    have hm' : (-e₀ 1 - σ e₀) / 2 ∈ (monicPolynomial e₀).roots := by simp [roots_of_sq (hsq e₀)]
    have hconst : ∀ {f : (Fin 2 → ℂ) → ℂ}, ContinuousAt f e₀ →
        (‖f e₀‖ < ρ ∨ 2 * ρ < ‖f e₀‖) → ∀ᶠ e in 𝓝 e₀, β ‖f e‖ = β ‖f e₀‖ := by
      intro f hf hcase
      rcases hcase with hcase | hcase
      · filter_upwards [hf.norm.eventually_lt_const hcase] with e he
        rw [h1 _ he.le, h1 _ hcase.le]
      · filter_upwards [hf.norm.eventually_const_lt hcase] with e he
        rw [h0 _ he.le, h0 _ hcase.le]
    refine ((((analyticAt_const (v := ((β ‖(-e₀ 1 - σ e₀) / 2‖ : ℝ) : ℂ))).mul hr).add
      ((analyticAt_const (v := ((β ‖(-e₀ 1 + σ e₀) / 2‖ : ℝ) : ℂ))).mul hr')).contDiffAt
      ).congr_of_eventuallyEq ?_
    filter_upwards [hconst hr.continuousAt (hband _ hm), hconst hr'.continuousAt (hband _ hm')]
      with e h2 h3
    rw [roots_of_sq (hsq e), pairSum_pair, h2, h3]
    rfl
  · refine ((contDiffAt_apply ..).neg (f := fun e : Fin 2 → ℂ => e 1)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_setOf_roots_subset (W := ball (0 : ℂ) ρ) isOpen_ball).mem_nhds
      fun z hz => mem_ball_zero_iff.2 (h z hz)] with e he
    have hr := roots_of_sq (e := e) (σ := (e 1 ^ 2 - 4 * e 0) ^ (2⁻¹ : ℂ))
      (Complex.cpow_ofNat_inv_pow _ 2)
    rw [hr, pairSum_pair, h1 _ (mem_ball_zero_iff.1 (he _ (hr ▸ by simp))).le,
      h1 _ (mem_ball_zero_iff.1 (he _ (hr ▸ by simp))).le]
    simp only [Complex.ofReal_one]
    ring

/-! ### The projection and the product -/

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c : BoundaryCoordinates X 1) {d : ℕ}

open Classical in
/-- **The projection**: two points of the unit disc are replaced by the point of coordinate their
sum, and otherwise the point in the disc of radius `2 ρ` is forgotten. -/
def freeProjection [Nonempty X] (β : ℝ → ℝ) (ρ : ℝ) (y : SymmetricProductSpace X (d + 1)) :
    SymmetricProductSpace X d :=
  if h : Multiset.card ((points y).filter (· ∈ coordDisc c 1)) = 2 then
    ⟨(c.coord 0).symm (pairSum β (discValues c 1 y)) ::ₘ
      (points y).filter (· ∉ coordDisc c 1), by
      have h' := congrArg Multiset.card (Multiset.filter_add_not (· ∈ coordDisc c 1) (points y))
      rw [Multiset.card_add, h, card_points] at h'
      rw [Multiset.card_cons]
      omega⟩
  else ((Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
    (disjoint_coordOuter_coordDisc c _)).symm y).1

open Classical in
/-- The tuples with two points in the unit disc, distinct or both inside `‖ζ‖ < ρ`, whose sum is
in the image of the coordinate, and the others off the disc of radius two. -/
def pairRegion (β : ℝ → ℝ) (ρ : ℝ) : Set (SymmetricProductSpace X (d + 1)) :=
  {y | ∃ x : SymmetricProductSpace X 2, ∃ r : Multiset X, points y = points x + r ∧
    (∀ a ∈ r, a ∈ (closure (coordDisc c 2))ᶜ) ∧ (∀ a ∈ points x, a ∈ coordDisc c 1) ∧
    ((points x).Nodup ∨ ∀ a ∈ points x, a ∈ coordDisc c ρ) ∧
    pairSum β ((points x).map (c.coord 0)) ∈ (c.coord 0).target}

/-- The tuples with one point inside `‖ζ‖ < ρ` and the others outside `‖ζ‖ ≤ 2 ρ`. -/
def innerRegion [Nonempty X] (ρ : ℝ) : Set (SymmetricProductSpace X (d + 1)) :=
  (Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
      (disjoint_coordOuter_coordDisc c _)).target ∩
    (Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
      (disjoint_coordOuter_coordDisc c _)).symm ⁻¹' (univ ×ˢ coordDisc c ρ)

omit [RiemannSurface X] in
/-- The disc grows with its radius. -/
theorem coordDisc_mono {r r' : ℝ} (h : r ≤ r') : coordDisc c r ⊆ coordDisc c r' :=
  inter_subset_inter_right _ (preimage_mono (ball_subset_ball h))

variable [Nonempty X] {c} {ρ : ℝ} {y : SymmetricProductSpace X (d + 1)}

omit [RiemannSurface X] in
/-- The value at two points of the unit disc. -/
theorem points_freeProjection_of_pair {a b : X} {r : Multiset X}
    (hy : points y = ({a, b} : Multiset X) + r) (ha : a ∈ coordDisc c 1) (hb : b ∈ coordDisc c 1)
    (hr : ∀ x ∈ r, x ∉ coordDisc c 1) :
    points (freeProjection c β ρ y) =
        (c.coord 0).symm (pairSum β {c.coord 0 a, c.coord 0 b}) ::ₘ r ∧
      discValues c 1 y = {c.coord 0 a, c.coord 0 b} := by
  classical
  have hab : ∀ x ∈ ({a, b} : Multiset X), x ∈ coordDisc c 1 := by simp [ha, hb]
  have h1 : (points y).filter (· ∈ coordDisc c 1) = {a, b} := by
    rw [hy, Multiset.filter_add, Multiset.filter_eq_self.2 hab, Multiset.filter_eq_nil.2 hr,
      add_zero]
  have h2 : (points y).filter (· ∉ coordDisc c 1) = r := by
    rw [hy, Multiset.filter_add, Multiset.filter_eq_self.2 hr,
      Multiset.filter_eq_nil.2 fun x hx => not_not.2 (hab x hx), zero_add]
  have hv : discValues c 1 y = {c.coord 0 a, c.coord 0 b} := by
    rw [discValues, h1]
    simp
  refine ⟨?_, hv⟩
  have hcard : Multiset.card ((points y).filter (· ∈ coordDisc c 1)) = 2 := by rw [h1]; rfl
  refine (congrArg points (dif_pos hcard : freeProjection c β ρ y = _)).trans ?_
  show _ ::ₘ _ = _
  rw [h2, hv]

omit [RiemannSurface X] in
/-- The value at one point near the centre and the others outside. -/
theorem freeProjection_of_inner (hρ' : 2 * ρ ≤ 1) (h1 : ∀ r ≤ ρ, β r = 1)
    (h0 : ∀ r, 2 * ρ ≤ r → β r = 0) (hy : y ∈ innerRegion c ρ) :
    freeProjection c β ρ y = ((Stab.splitChart (d := d) (coordOuter c (2 * ρ))
      (isOpen_coordDisc c (2 * ρ)) (disjoint_coordOuter_coordDisc c _)).symm y).1 := by
  classical
  set Θ := Stab.splitChart (d := d) (coordOuter c (2 * ρ))
    (isOpen_coordDisc c (2 * ρ)) (disjoint_coordOuter_coordDisc c _)
  obtain ⟨hyT, -, hw⟩ := hy
  obtain ⟨hx, hw2⟩ := (Stab.mem_splitChart_source _ _ _).1 (Θ.map_target hyT)
  have hpts : points y = (Θ.symm y).2 ::ₘ points (Θ.symm y).1 := by
    conv_lhs => rw [← Θ.right_inv hyT]
    rw [Stab.splitChart_apply, points_appendPoint, points_map]
    simp [coordOuter]
  by_cases h : Multiset.card ((points y).filter (· ∈ coordDisc c 1)) = 2
  · have hw1 : (Θ.symm y).2 ∈ coordDisc c 1 := coordDisc_mono c hρ' hw2
    have hcount := h
    rw [hpts, Multiset.filter_cons_of_pos _ hw1, Multiset.card_cons, Nat.succ_inj,
      Multiset.card_eq_one] at hcount
    obtain ⟨a, ha⟩ := hcount
    have haf := Multiset.mem_filter.1 (ha ▸ Multiset.mem_singleton_self a :
      a ∈ (points (Θ.symm y).1).filter (· ∈ coordDisc c 1))
    have hsplit : points (Θ.symm y).1 =
        a ::ₘ (points (Θ.symm y).1).filter (· ∉ coordDisc c 1) := by
      conv_lhs => rw [← Multiset.filter_add_not (· ∈ coordDisc c 1) (points (Θ.symm y).1), ha]
      rfl
    refine SymmetricProductSpace.ext ?_
    have hy2 : points y = ({(Θ.symm y).2, a} : Multiset X) +
        (points (Θ.symm y).1).filter (· ∉ coordDisc c 1) := by
      rw [hpts]
      conv_lhs => rw [hsplit]
      simp
    rw [(points_freeProjection_of_pair hy2 hw1 haf.2
      fun x hx => (Multiset.mem_filter.1 hx).2).1, pairSum_pair,
      h1 _ (mem_ball_zero_iff.1 hw.2).le,
      h0 _ (le_norm_of_mem_coordOuter (hx a haf.1) haf.2.1)]
    simpa [(c.coord 0).left_inv haf.2.1] using hsplit.symm
  · exact dif_neg h

omit [RiemannSurface X] in
/-- The second region is open. -/
theorem isOpen_innerRegion : IsOpen (innerRegion (d := d) c ρ) :=
  (OpenPartialHomeomorph.continuousOn_symm _).isOpen_inter_preimage
    (OpenPartialHomeomorph.open_target _) (isOpen_univ.prod (isOpen_coordDisc c ρ))

/-- The block of two points in the unit disc and the others off the disc of radius two. -/
def pairChart (c : BoundaryCoordinates X 1) (m : ℕ) :
    OpenPartialHomeomorph (SymmetricProductSpace X m × SymmetricProductSpace X 2)
      (SymmetricProductSpace X (m + 1 + 1)) :=
  Stab.blockChart (a := m) (b := 2) (U := (closure (coordDisc c 2))ᶜ) (W := coordDisc c 1)
    isClosed_closure.isOpen_compl (isOpen_coordDisc c 1)
    (disjoint_left.2 fun _ hx hx1 =>
      hx (subset_closure (coordDisc_mono c one_le_two hx1)))

omit [RiemannSurface X] [Nonempty X] in
/-- Off one point the region is empty. -/
theorem exists_succ_of_mem_pairRegion (hy : y ∈ pairRegion c β ρ) : ∃ m, d = m + 1 := by
  obtain ⟨x, r, hyr, -⟩ := hy
  have h := congrArg Multiset.card hyr
  rw [Multiset.card_add, card_points, card_points] at h
  exact ⟨d - 1, by omega⟩

variable {m : ℕ}

omit [RiemannSurface X] in
/-- The region in the block. -/
theorem mem_pairRegion_iff {y : SymmetricProductSpace X (m + 1 + 1)} :
    y ∈ pairRegion c β ρ ↔ y ∈ (pairChart c m).target ∧
      ((points ((pairChart c m).symm y).2).Nodup ∨
        ∀ a ∈ points ((pairChart c m).symm y).2, a ∈ coordDisc c ρ) ∧
      pairSum β ((points ((pairChart c m).symm y).2).map (c.coord 0)) ∈
        (c.coord 0).target := by
  constructor
  · rintro ⟨x, r, hyr, hr, hx, hn, hZ⟩
    have hcard := congrArg Multiset.card hyr
    rw [Multiset.card_add, card_points, card_points] at hcard
    let r' : SymmetricProductSpace X m := ⟨r, by omega⟩
    have hsrc : (r', x) ∈ (pairChart c m).source :=
      (Stab.mem_blockChart_source _ _ _).2 ⟨hr, hx⟩
    have he : pairChart c m (r', x) = y := SymmetricProductSpace.ext (by
      show points (Stab.appendTuple (r', x)) = _
      rw [Stab.points_appendTuple, hyr]
      exact add_comm _ _)
    rw [← he, (pairChart c m).left_inv hsrc]
    exact ⟨(pairChart c m).map_source hsrc, hn, hZ⟩
  · rintro ⟨hT, hn, hZ⟩
    obtain ⟨hr, hx⟩ := (Stab.mem_blockChart_source _ _ _).1 ((pairChart c m).map_target hT)
    refine ⟨_, points ((pairChart c m).symm y).1, ?_, hr, hx, hn, hZ⟩
    conv_lhs => rw [← (pairChart c m).right_inv hT]
    exact (Stab.points_appendTuple _).trans (add_comm _ _)

omit [RiemannSurface X] [Nonempty X] in
/-- The coordinates of two points in the coordinate with their conditions. -/
theorem pair_coefficients {x : SymmetricProductSpace X 2}
    (hx : ∀ a ∈ points x, a ∈ (c.coord 0).source)
    (hn : (points x).Nodup ∨ ∀ a ∈ points x, a ∈ coordDisc c ρ) :
    coefficients (c.coord 0) x 1 ^ 2 - 4 * coefficients (c.coord 0) x 0 ≠ 0 ∨
      ∀ z ∈ (monicPolynomial (coefficients (c.coord 0) x)).roots, ‖z‖ < ρ := by
  rw [roots_monicPolynomial_coefficients]
  refine hn.imp (fun hn h => ?_) fun hn z hz => ?_
  · obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.1 (card_points x)
    obtain ⟨hne, -⟩ : a ≠ b ∧ True := ⟨fun hab' => by simp [hab, hab'] at hn, trivial⟩
    refine hne ((c.coord 0).injOn (hx a (by simp [hab])) (hx b (by simp [hab])) ?_)
    have h0 : ∀ i : Fin 2, coefficients (c.coord 0) x i =
        ((Polynomial.X - Polynomial.C (c.coord 0 a)) *
          (Polynomial.X - Polynomial.C (c.coord 0 b))).coeff i := fun i => by
      rw [coefficients, hab]
      simp
    rw [h0, h0] at h
    simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ] at h
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h))
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
    exact mem_ball_zero_iff.1 (hn a ha).2

omit [Nonempty X] in
/-- The tuples of two distinct points or of two points near the centre, in the domain of the
coordinate, form an open set. -/
theorem isOpen_pairCondition (hβ : ContDiff ℝ ∞ β) (hρ : 0 < ρ) (h1 : ∀ r ≤ ρ, β r = 1) :
    IsOpen {x : SymmetricProductSpace X 2 | x ∈ (chart (c.coord 0)).source ∧
      ((points x).Nodup ∨ ∀ a ∈ points x, a ∈ coordDisc c ρ) ∧
      pairSum β ((points x).map (c.coord 0)) ∈ (c.coord 0).target} := by
  have hopen : IsOpen ((chart (d := 2) (c.coord 0)).source ∩
      {x | (points x).Nodup ∨ ∀ a ∈ points x, a ∈ coordDisc c ρ}) :=
    (chart (c.coord 0)).open_source.inter
      (isOpen_setOf_nodup.union (isOpen_setOf_forall_mem (isOpen_coordDisc c ρ)))
  have hc : ContinuousOn (fun x => pairSum β ((points x).map (c.coord 0)))
      ((chart (d := 2) (c.coord 0)).source ∩
        {x | (points x).Nodup ∨ ∀ a ∈ points x, a ∈ coordDisc c ρ}) := fun x hx =>
    ((((contDiffAt_pairSum_roots hβ hρ h1 (pair_coefficients hx.1 hx.2)).continuousAt).comp
      ((chart (d := 2) (c.coord 0)).continuousAt hx.1)).congr (Eventually.of_forall fun z =>
        congrArg (pairSum β) (roots_monicPolynomial_coefficients (c.coord 0) z))).continuousWithinAt
  convert hc.isOpen_inter_preimage hopen (c.coord 0).open_target using 1
  ext x
  exact and_assoc.symm

/-- The first region is open. -/
theorem isOpen_pairRegion (hβ : ContDiff ℝ ∞ β) (hρ : 0 < ρ) (h1 : ∀ r ≤ ρ, β r = 1) :
    IsOpen (pairRegion (d := d) c β ρ) := by
  refine isOpen_iff_forall_mem_open.2 fun y hy => ?_
  obtain ⟨m, rfl⟩ := exists_succ_of_mem_pairRegion hy
  refine ⟨_, subset_rfl, ?_, hy⟩
  have : pairRegion (d := m + 1) c β ρ = (pairChart c m).target ∩ (pairChart c m).symm ⁻¹'
      (univ ×ˢ {x | x ∈ (chart (c.coord 0)).source ∧
        ((points x).Nodup ∨ ∀ a ∈ points x, a ∈ coordDisc c ρ) ∧
        pairSum β ((points x).map (c.coord 0)) ∈ (c.coord 0).target}) := by
    ext y
    rw [mem_pairRegion_iff]
    refine ⟨fun h => ⟨h.1, mem_univ _, fun a ha => ?_, h.2⟩, fun h => ⟨h.1, h.2.2.2⟩⟩
    exact (((Stab.mem_blockChart_source _ _ _).1 ((pairChart c m).map_target h.1)).2 a ha).1
  rw [this]
  exact (pairChart c m).continuousOn_symm.isOpen_inter_preimage (pairChart c m).open_target
    (isOpen_univ.prod (isOpen_pairCondition hβ hρ h1))

omit [RiemannSurface X] in
/-- In the block the values in the unit disc are the roots of the quadratic of the pair. -/
theorem discValues_eq_roots {y : SymmetricProductSpace X (m + 1 + 1)}
    (hy : y ∈ (pairChart c m).target) :
    discValues c 1 y =
      (monicPolynomial (coefficients (c.coord 0) ((pairChart c m).symm y).2)).roots := by
  classical
  obtain ⟨hr, hx⟩ := (Stab.mem_blockChart_source _ _ _).1 ((pairChart c m).map_target hy)
  rw [roots_monicPolynomial_coefficients, discValues]
  congr 1
  conv_lhs => rw [← (pairChart c m).right_inv hy]
  show Multiset.filter _ (points (Stab.appendTuple _)) = _
  rw [Stab.points_appendTuple, Multiset.filter_add, Multiset.filter_eq_self.2 hx,
    Multiset.filter_eq_nil.2 fun a ha ha1 =>
      hr a ha (subset_closure (coordDisc_mono c one_le_two ha1)), zero_add]

omit [RiemannSurface X] in
/-- In the block the projection adds the point of the sum. -/
theorem freeProjection_eq_appendPoint {y : SymmetricProductSpace X (m + 1 + 1)}
    (hy : y ∈ (pairChart c m).target) :
    freeProjection c β ρ y = appendPoint (((pairChart c m).symm y).1, (c.coord 0).symm
        (pairSum β (monicPolynomial
          (coefficients (c.coord 0) ((pairChart c m).symm y).2)).roots)) ∧
      (discValues c 1 y).prod = coefficients (c.coord 0) ((pairChart c m).symm y).2 0 := by
  classical
  obtain ⟨hr, hx⟩ := (Stab.mem_blockChart_source _ _ _).1 ((pairChart c m).map_target hy)
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.1 (card_points ((pairChart c m).symm y).2)
  have hpts : points y = ({a, b} : Multiset X) + points ((pairChart c m).symm y).1 := by
    conv_lhs => rw [← (pairChart c m).right_inv hy]
    exact ((Stab.points_appendTuple _).trans (add_comm _ _)).trans (by rw [hab])
  obtain ⟨h1, h2⟩ := points_freeProjection_of_pair (β := β) (ρ := ρ) hpts
    (hx a (by simp [hab])) (hx b (by simp [hab]))
    fun z hz hz1 => hr z hz (subset_closure (coordDisc_mono c one_le_two hz1))
  refine ⟨SymmetricProductSpace.ext ?_, ?_⟩
  · rw [h1, points_appendPoint, roots_monicPolynomial_coefficients, hab]
    simp
  · rw [h2, coefficients, hab]
    simp

/-- The block is smooth and the coordinates of the pair are smooth. -/
theorem contMDiffAt_pairCoefficients {y : SymmetricProductSpace X (m + 1 + 1)}
    (hy : y ∈ (pairChart c m).target) :
    ContMDiffAt 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞
        (fun y => ((pairChart c m).symm y).1) y ∧
      ContMDiffAt 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞
        (fun y => coefficients (c.coord 0) ((pairChart c m).symm y).2) y := by
  have hs := (Stab.contMDiffOn_blockChart_symm_real (a := m) (b := 2) _ _ _).contMDiffAt
    ((pairChart c m).open_target.mem_nhds hy)
  refine ⟨contMDiffAt_fst.comp y hs, ?_⟩
  have hsrc : ((pairChart c m).symm y).2 ∈ (chart (c.coord 0)).source := fun a ha =>
    (((Stab.mem_blockChart_source _ _ _).1 ((pairChart c m).map_target hy)).2 a ha).1
  exact ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
    (chart_mem_atlas_symmetricProduct (c.coord_mem 0)))).contMDiffAt
      ((chart (c.coord 0)).open_source.mem_nhds hsrc)).comp y (contMDiffAt_snd.comp y hs)

/-- The same over the complex numbers. -/
theorem contMDiffAt_pairCoefficients_complex {y : SymmetricProductSpace X (m + 1 + 1)}
    (hy : y ∈ (pairChart c m).target) :
    ContMDiffAt 𝓘(ℂ, Fin (m + 1 + 1) → ℂ) 𝓘(ℂ, Fin m → ℂ) ω
        (fun y => ((pairChart c m).symm y).1) y ∧
      ContMDiffAt 𝓘(ℂ, Fin (m + 1 + 1) → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω
        (fun y => coefficients (c.coord 0) ((pairChart c m).symm y).2) y := by
  have hs := (Stab.contMDiffOn_blockChart_symm (a := m) (b := 2) _ _ _).contMDiffAt
    ((pairChart c m).open_target.mem_nhds hy)
  refine ⟨contMDiffAt_fst.comp y hs, ?_⟩
  have hsrc : ((pairChart c m).symm y).2 ∈ (chart (c.coord 0)).source := fun a ha =>
    (((Stab.mem_blockChart_source _ _ _).1 ((pairChart c m).map_target hy)).2 a ha).1
  exact ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
    (chart_mem_atlas_symmetricProduct (c.coord_mem 0)))).contMDiffAt
      ((chart (c.coord 0)).open_source.mem_nhds hsrc)).comp y (contMDiffAt_snd.comp y hs)

/-- The projection is smooth. -/
theorem contMDiffOn_freeProjection (hρ : 0 < ρ) (hρ' : 2 * ρ ≤ 1) (hβ : ContDiff ℝ ∞ β)
    (h1 : ∀ r ≤ ρ, β r = 1) (h0 : ∀ r, 2 * ρ ≤ r → β r = 0) :
    ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (freeProjection (d := d) c β ρ)
      (pairRegion c β ρ ∪ innerRegion c ρ) := by
  intro y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  rcases hy with hy | hy
  · obtain ⟨m, rfl⟩ := exists_succ_of_mem_pairRegion hy
    obtain ⟨hT, hn, hZ⟩ := mem_pairRegion_iff.1 hy
    rw [← roots_monicPolynomial_coefficients] at hZ
    obtain ⟨hA, hB⟩ := contMDiffAt_pairCoefficients hT
    have hsrc : ∀ a ∈ points ((pairChart c m).symm y).2, a ∈ (c.coord 0).source := fun a ha =>
      (((Stab.mem_blockChart_source _ _ _).1 ((pairChart c m).map_target hT)).2 a ha).1
    have hg := (contMDiffAt_iff_contDiffAt.2
      (contDiffAt_pairSum_roots hβ hρ h1 (pair_coefficients hsrc hn))).comp y hB
    have hsym := ((contMDiffOn_symm_of_mem_maximalAtlas
      (mem_maximalAtlas_real (c.coord_mem 0))).contMDiffAt
        ((c.coord 0).open_target.mem_nhds hZ)).comp y hg
    refine ((contMDiffAt_appendPoint_real _).comp y (hA.prodMk hsym)).congr_of_eventuallyEq ?_
    filter_upwards [(pairChart c m).open_target.mem_nhds hT] with z hz
    exact (freeProjection_eq_appendPoint hz).1
  · refine (contMDiffAt_fst.comp y ((Stab.contMDiffOn_splitChart_symm _ _ _
      (contMDiffOn_coordOuter c (2 * ρ)).1 (contMDiffOn_coordOuter c (2 * ρ)).2).contMDiffAt
        ((OpenPartialHomeomorph.open_target _).mem_nhds hy.1))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_innerRegion.mem_nhds hy] with z hz
    exact freeProjection_of_inner hρ' h1 h0 hz

/-- The product is smooth on the first region. -/
theorem contMDiffOn_discProd :
    ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ) ∞
      (fun y : SymmetricProductSpace X (d + 1) => (discValues c 1 y).prod) (pairRegion c β ρ) := by
  intro y hy
  obtain ⟨m, rfl⟩ := exists_succ_of_mem_pairRegion hy
  have hT := (mem_pairRegion_iff.1 hy).1
  refine ContMDiffAt.contMDiffWithinAt ?_
  refine ((contMDiffAt_iff_contDiffAt.2 (contDiffAt_apply (𝕜 := ℝ) (E := ℂ) (0 : Fin 2) _)).comp y
    (contMDiffAt_pairCoefficients hT).2).congr_of_eventuallyEq ?_
  filter_upwards [(pairChart c m).open_target.mem_nhds hT] with z hz
  exact (freeProjection_eq_appendPoint (β := β) (ρ := ρ) hz).2

/-- The sum is smooth on the first region. -/
theorem contMDiffOn_discSum (hρ : 0 < ρ) (hβ : ContDiff ℝ ∞ β) (h1 : ∀ r ≤ ρ, β r = 1) :
    ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ) ∞
      (fun y : SymmetricProductSpace X (d + 1) => pairSum β (discValues c 1 y))
      (pairRegion c β ρ) := by
  intro y hy
  obtain ⟨m, rfl⟩ := exists_succ_of_mem_pairRegion hy
  obtain ⟨hT, hn, -⟩ := mem_pairRegion_iff.1 hy
  have hsrc : ∀ a ∈ points ((pairChart c m).symm y).2, a ∈ (c.coord 0).source := fun a ha =>
    (((Stab.mem_blockChart_source _ _ _).1 ((pairChart c m).map_target hT)).2 a ha).1
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hg := (contMDiffAt_iff_contDiffAt.2 (contDiffAt_pairSum_roots hβ hρ h1
    (pair_coefficients hsrc hn))).comp y (contMDiffAt_pairCoefficients hT).2
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [(pairChart c m).open_target.mem_nhds hT] with z hz
  simp only [Function.comp_apply, discValues_eq_roots hz]

/-- Where the two coordinates avoid the band the projection, the product and the sum are
holomorphic. -/
theorem mdifferentiableAt_freeProjection_complex (h1 : ∀ r ≤ ρ, β r = 1)
    (h0 : ∀ r, 2 * ρ ≤ r → β r = 0) (hy : y ∈ pairRegion c β ρ)
    (hband : ∀ a ∈ points y, a ∈ coordDisc c 1 → ‖c.coord 0 a‖ < ρ ∨ 2 * ρ < ‖c.coord 0 a‖) :
    MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) (freeProjection c β ρ) y ∧
      MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) (fun y => (discValues c 1 y).prod) y ∧
      MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ)
        (fun y => pairSum β (discValues c 1 y)) y := by
  obtain ⟨m, rfl⟩ := exists_succ_of_mem_pairRegion hy
  obtain ⟨hT, hn, hZ⟩ := mem_pairRegion_iff.1 hy
  rw [← roots_monicPolynomial_coefficients] at hZ
  obtain ⟨hA, hB⟩ := contMDiffAt_pairCoefficients_complex hT
  obtain ⟨-, hx⟩ := (Stab.mem_blockChart_source _ _ _).1 ((pairChart c m).map_target hT)
  have hroots : ∀ z ∈ (monicPolynomial (coefficients (c.coord 0)
      ((pairChart c m).symm y).2)).roots, ‖z‖ < ρ ∨ 2 * ρ < ‖z‖ := by
    intro z hz
    rw [roots_monicPolynomial_coefficients] at hz
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
    refine hband a ?_ (hx a ha)
    rw [← (pairChart c m).right_inv hT]
    show a ∈ points (Stab.appendTuple _)
    rw [Stab.points_appendTuple]
    exact Multiset.mem_add.2 (Or.inr ha)
  have hg := (contMDiffAt_iff_contDiffAt.2 (contDiffAt_pairSum_roots_complex h1 h0
    (pair_coefficients (fun a ha => (hx a ha).1) hn) hroots)).comp y hB
  refine ⟨?_, ?_, ?_⟩
  · have hsym := ((contMDiffOn_symm_of_mem_maximalAtlas (c.coord_mem 0)).contMDiffAt
      ((c.coord 0).open_target.mem_nhds hZ)).comp y hg
    refine (((contMDiffAt_appendPoint _).comp y (hA.prodMk hsym)).congr_of_eventuallyEq
      ?_).mdifferentiableAt (by simp)
    filter_upwards [(pairChart c m).open_target.mem_nhds hT] with z hz
    exact (freeProjection_eq_appendPoint hz).1
  · refine (((contMDiffAt_iff_contDiffAt.2 (contDiffAt_apply (𝕜 := ℂ) (E := ℂ) (0 : Fin 2) _)).comp
      y hB).congr_of_eventuallyEq ?_).mdifferentiableAt (show (ω : WithTop ℕ∞) ≠ 0 by simp)
    filter_upwards [(pairChart c m).open_target.mem_nhds hT] with z hz
    exact (freeProjection_eq_appendPoint (β := β) (ρ := ρ) hz).2
  · refine (hg.congr_of_eventuallyEq ?_).mdifferentiableAt (show (ω : WithTop ℕ∞) ≠ 0 by simp)
    filter_upwards [(pairChart c m).open_target.mem_nhds hT] with z hz
    simp only [Function.comp_apply, discValues_eq_roots hz]

end FloerAnalysis.Link

end
