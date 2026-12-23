/-
The cyclic branched covers of a trivial knot are 3-spheres.
-/
import Canon.Lemmas.BranchedCover.GreatCircleTame
import Canon.Lemmas.BranchedCover.TubeLift
import Canon.Lemmas.Checks.Knot.CyclicCovers
import Mathlib.Analysis.Complex.CoveringMap

/-!
# The cyclic branched covers of a trivial knot

In complex coordinates of the 3-sphere the great circle `w = 0` is a trivial knot.  The map that
multiplies the argument of `w` by `n` and keeps `z` and the absolute value of `w` is an `n`-fold
cyclic covering branched along it.  So every `n`-fold cyclic branched cover of a trivial knot is
homeomorphic to the 3-sphere.

The map is not written down: its inverse images are the `n`-th roots of `w`, and the space of the
points with such a root is again a 3-sphere.

## Main statements

* `Checks.CyclicCovers.exists_isCyclicBranchedCoveringOverKnot_greatCircle`
* `Checks.CyclicCovers.nonempty_homeomorph_sphere`
-/

open scoped Manifold ContDiff
open Set Topology Metric

noncomputable section

namespace Checks.CyclicCovers

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The second complex coordinate of a point of the 3-sphere. -/
def coord (y : S3) : ℂ := ⟨y.1 2, y.1 3⟩

/-- The points of the 3-sphere with an `n`-th root of their second complex coordinate. -/
abbrev Roots (n : ℕ) : Type := {x : S3 × ℂ // coord x.1 = x.2 ^ n}

/-- The second complex coordinate is continuous. -/
theorem continuous_coord : Continuous coord := by
  refine Complex.equivRealProdCLM.symm.continuous.comp
    (Continuous.prodMk (f := fun x : S3 => x.1 2) (g := fun x : S3 => x.1 3) ?_ ?_) <;> fun_prop

/-- A point lies on the great circle when its second complex coordinate vanishes. -/
theorem coord_eq_zero_iff (y : S3) : coord y = 0 ↔ y ∈ Sphere3.greatCircle :=
  ⟨fun h => ⟨congrArg Complex.re h, congrArg Complex.im h⟩, fun h => Complex.ext h.1 h.2⟩

/-- The length of a point in terms of its coordinates. -/
theorem sq_add_sq_add_norm_sq (y : S3) : y.1 0 ^ 2 + y.1 1 ^ 2 + ‖coord y‖ ^ 2 = 1 := by
  have h := Sphere3.sum_sq_eq_one y
  rw [Complex.sq_norm, Complex.normSq_apply, coord]
  linarith

/-- The point with given first two real coordinates and given second complex coordinate. -/
def mk (y : S3) (w : ℂ) (hw : ‖w‖ = ‖coord y‖) : S3 :=
  ⟨!₂[y.1 0, y.1 1, w.re, w.im], Sphere3.mem_sphere_of_sum_sq (by
    have h := sq_add_sq_add_norm_sq y
    rw [← hw, Complex.sq_norm, Complex.normSq_apply] at h
    simp only [Matrix.cons_val]
    linarith)⟩

variable (n : ℕ) [NeZero n]

/-- The space of the `n`-th roots is compact. -/
theorem compactSpace_roots : CompactSpace (Roots n) := by
  refine isCompact_iff_compactSpace.1 ?_
  refine (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset
    (isClosed_eq (continuous_coord.comp continuous_fst) (continuous_snd.pow n))
    fun x hx => ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩
  rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne n), ← norm_pow,
    ← show coord x.1 = x.2 ^ n from hx, ← sq_le_one_iff₀ (norm_nonneg _)]
  linarith [sq_add_sq_add_norm_sq x.1, sq_nonneg (x.1.1 0), sq_nonneg (x.1.1 1)]

/-- **The space of the `n`-th roots is a 3-sphere**: the absolute value of the root is replaced by
its `n`-th power. -/
theorem exists_homeomorph_roots : ∃ Q : Roots n ≃ₜ S3, ∀ x,
    (Q x).1 0 = x.1.1.1 0 ∧ (Q x).1 1 = x.1.1.1 1 ∧ coord (Q x) = ‖x.1.2‖ ^ (n - 1) * x.1.2 := by
  have := compactSpace_roots n
  have hnorm : ∀ u : ℂ, ‖(‖u‖ ^ (n - 1) * u : ℂ)‖ = ‖u‖ ^ n := fun u => by
    rw [norm_mul, norm_pow, Complex.norm_real, norm_norm, pow_sub_one_mul (NeZero.ne n)]
  let q : Roots n → S3 := fun x => mk x.1.1 (‖x.1.2‖ ^ (n - 1) * x.1.2) (by
    rw [hnorm, x.2, norm_pow])
  have hcq : ∀ x, coord (q x) = ‖x.1.2‖ ^ (n - 1) * x.1.2 := fun x => Complex.eta _
  have hq : Continuous q := by
    refine Continuous.subtype_mk ?_ _
    have h0 : Continuous fun x : Roots n => x.1.1.1 0 := by fun_prop
    have h1 : Continuous fun x : Roots n => x.1.1.1 1 := by fun_prop
    fun_prop
  have hi : Function.Injective q := by
    intro x x' h
    have h0 : (q x).1 0 = (q x').1 0 := by rw [h]
    have h1 : (q x).1 1 = (q x').1 1 := by rw [h]
    have hw : (‖x.1.2‖ ^ (n - 1) * x.1.2 : ℂ) = ‖x'.1.2‖ ^ (n - 1) * x'.1.2 := by
      rw [← hcq, ← hcq, h]
    have hn : ‖x.1.2‖ = ‖x'.1.2‖ := by
      have := congrArg norm hw
      rw [hnorm, hnorm] at this
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (NeZero.ne n)).1 this
    have hu : x.1.2 = x'.1.2 := by
      by_cases h : ‖x'.1.2‖ = 0
      · rw [norm_eq_zero.1 h, norm_eq_zero.1 (hn.trans h)]
      · rw [hn] at hw
        exact mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 h)) hw
    have hc : coord x.1.1 = coord x'.1.1 := by rw [x.2, x'.2, hu]
    exact Subtype.ext (Prod.ext (Sphere3.ext_coord h0 h1 (congrArg Complex.re hc)
      (congrArg Complex.im hc)) hu)
  have hs : Function.Surjective q := by
    intro y
    set r : ℝ := ‖coord y‖ ^ ((n : ℝ)⁻¹) with hr
    have hr0 : 0 ≤ r := by positivity
    have hrn : r ^ n = ‖coord y‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) (NeZero.ne n)
    set u : ℂ := r * Complex.exp ((coord y).arg * Complex.I) with hu
    have hun : ‖u‖ = r := by
      rw [hu, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr0]
    have hw : (‖u‖ ^ (n - 1) * u : ℂ) = coord y := by
      rw [hun, hu, ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        pow_sub_one_mul (NeZero.ne n), hrn, Complex.norm_mul_exp_arg_mul_I]
    refine ⟨⟨(mk y (u ^ n) (by rw [norm_pow, hun, hrn]), u), Complex.eta _⟩, ?_⟩
    exact Sphere3.ext_coord rfl rfl (congrArg Complex.re hw) (congrArg Complex.im hw)
  exact ⟨hq.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q ⟨hi, hs⟩), fun x =>
    ⟨rfl, rfl, hcq x⟩⟩

/-- The angle of a point off the great circle is the direction of its second complex coordinate. -/
theorem coe_toCircle (x : ↥Sphere3.greatCircleᶜ) :
    (Sphere3.toCircle x : ℂ) = coord x / ‖coord x‖ := by
  show ((Real.sqrt (x.1.1 2 ^ 2 + x.1.1 3 ^ 2))⁻¹ : ℝ) * coord x = _
  rw [div_eq_inv_mul, Complex.norm_eq_sqrt_sq_add_sq, Complex.ofReal_inv]
  rfl

omit [NeZero n] in
/-- Under a map of the 3-sphere to itself that multiplies the angle around the great circle by `n`,
the loops of class divisible by `n` lift to loops. -/
theorem range_map_eq {f : S3 → S3} (hf : Continuous f)
    (hpre : f ⁻¹' Sphere3.greatCircleᶜ = Sphere3.greatCircleᶜ)
    (hn : ∀ x : ↥(f ⁻¹' Sphere3.greatCircleᶜ),
      Sphere3.toCircle (Sphere3.greatCircleᶜ.restrictPreimage f x) =
        Sphere3.toCircle (Homeomorph.setCongr hpre x) ^ (n : ℤ))
    (x : ↥(f ⁻¹' Sphere3.greatCircleᶜ)) :
    (FundamentalGroup.map ⟨Sphere3.greatCircleᶜ.restrictPreimage f, hf.restrictPreimage⟩ x).range =
      Abelianization.kerModPow _ n := by
  have hcomp : Sphere3.toCircle.comp
      ⟨Sphere3.greatCircleᶜ.restrictPreimage f, hf.restrictPreimage⟩ =
        (Circle.zpowMap n).comp (Sphere3.toCircle.comp (Homeomorph.setCongr hpre : C(_, _))) :=
    ContinuousMap.ext hn
  have key : ∀ g, Sphere3.fundamentalGroupGreatCircleCompl _ (FundamentalGroup.map
      ⟨Sphere3.greatCircleᶜ.restrictPreimage f, hf.restrictPreimage⟩ x g) =
        (Sphere3.fundamentalGroupGreatCircleCompl _ (FundamentalGroup.map
          (Homeomorph.setCongr hpre : C(_, _)) x g)) ^ n := by
    intro g
    have h5 : ∀ k k' : C(↥(f ⁻¹' Sphere3.greatCircleᶜ), Circle), k = (Circle.zpowMap n).comp k' →
        Circle.fundamentalGroupEquiv (k x) (FundamentalGroup.map k x g) =
          (Circle.fundamentalGroupEquiv (k' x) (FundamentalGroup.map k' x g)) ^ n := by
      rintro _ k' rfl
      rw [FundamentalGroup.map_comp_apply, ← zpow_natCast]
      exact Circle.fundamentalGroupEquiv_map_zpow n (k' x) _
    have h6 := h5 _ _ hcomp
    rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply] at h6
    rw [Sphere3.fundamentalGroupGreatCircleCompl_apply,
      Sphere3.fundamentalGroupGreatCircleCompl_apply]
    exact h6
  rw [Abelianization.kerModPow, BranchedCover.comap_range_powMonoidHom_abelianization
    (Sphere3.fundamentalGroupGreatCircleCompl _) n]
  ext h
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, (key g).symm⟩
  · rintro ⟨m, hm⟩
    obtain ⟨g, hg⟩ := (FundamentalGroup.map_homeomorph_bijective (Homeomorph.setCongr hpre) x).2
      ((Sphere3.fundamentalGroupGreatCircleCompl _).symm m)
    refine ⟨g, (Sphere3.fundamentalGroupGreatCircleCompl _).injective ?_⟩
    rw [key, hg, MulEquiv.apply_symm_apply]
    exact hm

/-- **The 3-sphere is the `n`-fold cyclic branched cover of the great circle.** -/
theorem exists_isCyclicBranchedCoveringOverKnot_greatCircle :
    ∃ f : S3 → S3, IsCyclicBranchedCoveringOverKnot Sphere3.greatCircle n f := by
  obtain ⟨Q, hQ⟩ := exists_homeomorph_roots n
  set f : S3 → S3 := fun y => (Q.symm y).1.1 with hfdef
  have hf : Continuous f := continuous_fst.comp (continuous_subtype_val.comp Q.symm.continuous)
  have hcoord : ∀ y, coord y = ‖(Q.symm y).1.2‖ ^ (n - 1) * (Q.symm y).1.2 := fun y => by
    rw [← (hQ _).2.2, Q.apply_symm_apply]
  have hcf : ∀ y, coord (f y) = (Q.symm y).1.2 ^ n := fun y => (Q.symm y).2
  have hmem : ∀ y, f y ∈ Sphere3.greatCircle ↔ y ∈ Sphere3.greatCircle := fun y => by
    rw [← coord_eq_zero_iff, ← coord_eq_zero_iff, hcf, hcoord, pow_eq_zero_iff (NeZero.ne n)]
    refine ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.1 h).elim (fun h => ?_) id⟩
    exact norm_eq_zero.1 (Complex.ofReal_eq_zero.1 (eq_zero_of_pow_eq_zero h))
  have hpre : f ⁻¹' Sphere3.greatCircleᶜ = Sphere3.greatCircleᶜ :=
    Set.ext fun y => (hmem y).not
  have hfin : ∀ y, (f ⁻¹' {y}).Finite := fun y => by
    refine Set.Finite.of_finite_image (f := fun z => (Q.symm z).1.2)
      ((Polynomial.nthRoots n (coord y)).toFinset.finite_toSet.subset ?_) ?_
    · rintro _ ⟨z, hz, rfl⟩
      rw [SetLike.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (NeZero.pos n), ← hcf,
        show f z = y from hz]
    · intro z hz z' hz' h
      exact Q.symm.injective (Subtype.ext (Prod.ext (Eq.trans hz (Eq.symm hz')) h))
  have hs : Function.Surjective f := fun x => by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (coord x) (NeZero.pos n)
    exact ⟨Q ⟨(x, w), hw.symm⟩, by rw [hfdef]; simp only [Q.symm_apply_apply]⟩
  have := Sphere3.locallyConnectedSpace_sphere
  refine ⟨f, BranchedCover.isBranchedCoveringOverLink_of_finite Sphere3.isClassicalLink_greatCircle
    hf hs hfin (fun y hy => ?_) fun x hx => ?_, Sphere3.isTame_greatCircle,
    by rw [hpre]; exact Sphere3.isConnected_compl_greatCircle,
    range_map_eq n hf hpre fun x => Circle.ext ?_⟩
  · exact ((BranchedCover.isEvenlyCovered_pullback_fst continuous_coord (isCoveringMapOn_npow n
      (Nat.cast_ne_zero.2 (NeZero.ne n)) (coord y) fun h => hy ((coord_eq_zero_iff y).1
        h))).comp_homeomorph Q.symm).to_isEvenlyCovered_preimage
  · rw [hpre]
    exact Sphere3.hasBasis_nhds_of_mem_greatCircle ((hmem x).1 hx)
  · have hu : (Q.symm x.1).1.2 ≠ 0 := fun h => x.2 ((coord_eq_zero_iff _).1 (by
      rw [hcf, h, zero_pow (NeZero.ne n)]))
    rw [Circle.coe_zpow, coe_toCircle, coe_toCircle]
    show coord (f x.1) / ‖coord (f x.1)‖ = (coord x.1 / ‖coord x.1‖) ^ (n : ℤ)
    have hu' : (‖(Q.symm x.1).1.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu)
    rw [hcf, hcoord, norm_pow, norm_mul, norm_pow, Complex.norm_real, norm_norm, zpow_natCast,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
      mul_div_mul_left _ _ (pow_ne_zero _ hu'), div_pow]

/-- **The cyclic branched covers of a trivial knot are 3-spheres.**  A knot is trivial when a
homeomorphism of the 3-sphere carries the great circle to it. -/
theorem nonempty_homeomorph_sphere {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {K : Knot.Link (𝓡 3) S3 1}
    {o : Manifold.Orientation (𝓡 3) M} {p : M → S3} (h : Knot.IsSmoothCyclicBranchedCover n K o p)
    (g : S3 ≃ₜ S3) (hg : g '' Sphere3.greatCircle = K.carrier) : Nonempty (M ≃ₜ S3) := by
  obtain ⟨f, hf⟩ := exists_isCyclicBranchedCoveringOverKnot_greatCircle n
  obtain ⟨Φ, -⟩ := exists_homeomorph g hg hf h.1
  exact ⟨Φ.symm⟩

end Checks.CyclicCovers
