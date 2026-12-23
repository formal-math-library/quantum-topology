/-
The values of a domain at the pushes of a crossing to the two sides, and its point measures.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.CLS.Jump
import Canon.Lemmas.FloerAnalysis.CLS.Sides
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.FloerAnalysis.IND.Maslov
import Canon.Lemmas.FloerAnalysis.IND.Push
import Canon.Lemmas.Manifold3.CrossingChart

/-!
# Pushed crossings and point measures

At a crossing the domain of a class takes four values on the quarters of a straightened chart.
Across the first curve the jumps just after and just before the crossing differ by one for a
point of the source generator and by minus one for a point of the target, which fixes the
alternating sum of the four values.  A push along a field transverse to both curves and the
opposite push land in two opposite quarters, so the two values average to the point measure,
corrected by a quarter of this alternating sum with the sign of the turning term.

## Main results

* `FloerAnalysis.Index.eventually_push_average`: the average at one crossing.
* `FloerAnalysis.Index.eventually_sum_push_average`: the sum over the points of both generators.
-/

noncomputable section

namespace FloerAnalysis

namespace Index

open Set Filter Metric Topology Complex HeegaardFloer HeegaardFloer.ModelDisk
  HeegaardFloer.CurveFamily TransverseField
open scoped Manifold ContDiff Real ComplexConjugate

/-! ### Quarters -/

/-- The middle of a quarter lies in it. -/
theorem quarterMiddle_mem_sector (j : ZMod 4) :
    (1 + I) / 2 * I ^ j.val ∈ sector j := by
  have h : (1 + I) / 2 * I ^ j.val * (-I) ^ j.val = (1 + I) / 2 := by
    rw [mul_assoc, ← mul_pow, mul_neg, I_mul_I, neg_neg, one_pow, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, norm_pow, norm_I, one_pow, mul_one, norm_div, Complex.norm_two]
    have h1 : ‖(1 + I : ℂ)‖ ^ 2 = 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num
    nlinarith [norm_nonneg (1 + I : ℂ)]
  · rw [h]; norm_num
  · rw [h]; norm_num

/-- A point with signed coordinates lies in the quarter of these signs. -/
theorem mem_sector_of_signs (j : ZMod 4) {z : ℂ} (hz : ‖z‖ < 1)
    (hre : 0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * z.re) (him : 0 < (-1 : ℝ) ^ (j.val / 2) * z.im) :
    z ∈ sector j :=
  (Manifold3.mem_sector_iff j z).2 ⟨hz, hre, him⟩

/-- The determinant of a real linear map of the plane through the images of `1` and `i`. -/
theorem im_conj_mul_eq_det (L : ℂ →L[ℝ] ℂ) : (conj (L 1) * L I).im = L.det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI,
    ContinuousLinearMap.coe_coe, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [mul_im, conj_re, conj_im]
  ring

open Classical in
/-- The whole turns of two angles on either side of a third differ by one exactly when the first
is the third modulo a turn. -/
theorem eventually_floor_sub_floor (θ s : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ⌊(s - θ + h) / (2 * π)⌋ - ⌊(s - θ - h) / (2 * π)⌋ =
      if Circle.exp s = Circle.exp θ then 1 else 0 := by
  have h2π : 0 < 2 * π := Real.two_pi_pos
  set X := (s - θ) / (2 * π) with hX
  have hadd : ∀ h : ℝ, (s - θ + h) / (2 * π) = X + h / (2 * π) := fun h => by
    rw [hX]; ring
  have hsub : ∀ h : ℝ, (s - θ - h) / (2 * π) = X - h / (2 * π) := fun h => by
    rw [hX]; ring
  by_cases hs : Circle.exp s = Circle.exp θ
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hs
    have hXm : X = (m : ℝ) := by rw [hX, hm]; field_simp; ring
    filter_upwards [Ioo_mem_nhdsGT h2π] with h hh
    have h1 : 0 < h / (2 * π) := div_pos hh.1 h2π
    have h2 : h / (2 * π) < 1 := (div_lt_one h2π).2 hh.2
    rw [if_pos hs, hadd, hsub, hXm,
      Int.floor_eq_iff.2 (⟨by linarith, by linarith⟩ : (m : ℝ) ≤ (m : ℝ) + h / (2 * π) ∧
        (m : ℝ) + h / (2 * π) < (m : ℝ) + 1),
      Int.floor_eq_iff.2 (⟨by push_cast; linarith, by push_cast; linarith⟩ :
        ((m - 1 : ℤ) : ℝ) ≤ (m : ℝ) - h / (2 * π) ∧
          (m : ℝ) - h / (2 * π) < ((m - 1 : ℤ) : ℝ) + 1)]
    ring
  · have hne : Int.fract X ≠ 0 := fun h0 => hs <| Circle.exp_eq_exp.2 ⟨⌊X⌋, by
      have h1 := Int.floor_add_fract X
      rw [h0, add_zero, hX, eq_div_iff h2π.ne'] at h1
      linarith⟩
    have hpos : 0 < Int.fract X := lt_of_le_of_ne (Int.fract_nonneg X) hne.symm
    have hlt : 0 < 1 - Int.fract X := sub_pos.2 (Int.fract_lt_one X)
    filter_upwards [Ioo_mem_nhdsGT (mul_pos h2π (lt_min hpos hlt))] with h hh
    have h1 : 0 < h / (2 * π) := div_pos hh.1 h2π
    have h2 : h / (2 * π) < min (Int.fract X) (1 - Int.fract X) :=
      (div_lt_iff₀ h2π).2 (by linarith [hh.2])
    obtain ⟨h3, h4⟩ := lt_min_iff.1 h2
    have h5 := Int.floor_add_fract X
    rw [if_neg hs, hadd, hsub,
      Int.floor_eq_iff.2 (⟨by linarith, by linarith⟩ : (⌊X⌋ : ℝ) ≤ X + h / (2 * π) ∧
        X + h / (2 * π) < (⌊X⌋ : ℝ) + 1),
      Int.floor_eq_iff.2 (⟨by linarith, by linarith⟩ : (⌊X⌋ : ℝ) ≤ X - h / (2 * π) ∧
        X - h / (2 * π) < (⌊X⌋ : ℝ) + 1)]
    ring

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The sum of the values on the quarters does not depend on the crossing chart, for a function
constant on the connected sets off the two sets. -/
theorem sum_quadrantPoint_eq {A B : Set S} {p : S} {f : S → ℤ}
    (hf : ∀ T : Set S, IsPreconnected T → T ⊆ (A ∪ B)ᶜ → ∀ z ∈ T, ∀ z' ∈ T, f z = f z')
    {c c' : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : Manifold3.IsCrossingChart univ A B p c) (hc' : Manifold3.IsCrossingChart univ A B p c') :
    ∑ j, f (quadrantPoint c j) = ∑ j, f (quadrantPoint c' j) := by
  obtain ⟨σ, hσ⟩ := hc.exists_perm_inter_nonempty hc'
  have hsub : ∀ {e : OpenPartialHomeomorph (univ : Set S) ℂ},
      Manifold3.IsCrossingChart univ A B p e → ∀ j, cornerSet e j ⊆ (A ∪ B)ᶜ := fun he j =>
    (he.cornerSet_subset j).trans (compl_eq_univ_sdiff _).symm.subset
  have hmid : ∀ (e : OpenPartialHomeomorph (univ : Set S) ℂ) (j : ZMod 4),
      quadrantPoint e j ∈ cornerSet e j := fun e j => ⟨_, quarterMiddle_mem_sector j, rfl⟩
  rw [← Equiv.sum_comp σ fun j => f (quadrantPoint c' j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨z, hz, hz'⟩ := hσ j
  exact (hf _ (hc.isPreconnected_cornerSet j) (hsub hc j) _ (hmid c j) _ hz).trans
    (hf _ (hc'.isPreconnected_cornerSet _) (hsub hc' _) _ hz' _ (hmid c' _))

/-- A chart of the surface onto the disc in which two sets are the axes is a crossing chart of
the whole surface. -/
theorem exists_crossingChart {A B : Set S} {p : S} {Ψ : OpenPartialHomeomorph S ℂ}
    (htgt : Ψ.target = ball 0 1) (hp : Ψ.symm 0 = p)
    (hax : ∀ z ∈ ball (0 : ℂ) 1, (Ψ.symm z ∈ A ↔ z.im = 0) ∧ (Ψ.symm z ∈ B ↔ z.re = 0)) :
    ∃ c : OpenPartialHomeomorph (univ : Set S) ℂ, Manifold3.IsCrossingChart univ A B p c ∧
      ∀ j, quadrantPoint c j = Ψ.symm ((1 + I) / 2 * I ^ j.val) := by
  refine ⟨(Homeomorph.Set.univ S).transOpenPartialHomeomorph Ψ, ⟨?_, hp, hax⟩, fun j => rfl⟩
  simp [htgt]

/-- A function constant on the connected sets off the axes of a chart onto the disc is constant on
each quarter. -/
theorem eq_of_mem_sector {A B : Set S} {Ψ : OpenPartialHomeomorph S ℂ} {f : S → ℤ}
    (hf : ∀ T : Set S, IsPreconnected T → T ⊆ (A ∪ B)ᶜ → ∀ z ∈ T, ∀ z' ∈ T, f z = f z')
    (htgt : Ψ.target = ball 0 1)
    (hax : ∀ z ∈ ball (0 : ℂ) 1, (Ψ.symm z ∈ A ↔ z.im = 0) ∧ (Ψ.symm z ∈ B ↔ z.re = 0))
    {j : ZMod 4} {z z' : ℂ} (hz : z ∈ sector j) (hz' : z' ∈ sector j) :
    f (Ψ.symm z) = f (Ψ.symm z') := by
  refine hf (Ψ.symm '' sector j) ?_ ?_ _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
  · refine IsPreconnected.image ?_ _ (Ψ.continuousOn_symm.mono ?_)
    · have he : sector j = {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
          0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * z.re ∧ 0 < (-1 : ℝ) ^ (j.val / 2) * z.im} := by
        ext w; simp [Manifold3.mem_sector_iff]
      rw [he]
      refine Convex.isPreconnected ((convex_ball 0 1).inter (Convex.inter ?_ ?_))
      · exact (convex_Ioi (0 : ℝ)).linear_preimage
          ((-1 : ℝ) ^ ((j.val + 1) / 2) • Complex.reLm)
      · exact (convex_Ioi (0 : ℝ)).linear_preimage ((-1 : ℝ) ^ (j.val / 2) • Complex.imLm)
    · rw [htgt]; exact Manifold3.sector_subset_ball j
  · rintro _ ⟨w, hw, rfl⟩ (h | h)
    · exact Manifold3.im_ne_zero_of_mem_sector hw
        ((hax w (Manifold3.sector_subset_ball j hw)).1.1 h)
    · exact Manifold3.re_ne_zero_of_mem_sector hw
        ((hax w (Manifold3.sector_subset_ball j hw)).2.1 h)

variable [ChartedSpace ℂ S] [RiemannSurface S]

/-- At a crossing chart the jump across the first curve at a nearby parameter is the difference
of the two adjacent quarters. -/
theorem hasJump_straightening {c : Circle → S} (hinj : Function.Injective c)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) {θ r : ℝ} (hr : 0 < r) {A B : Set S}
    {Ψ : OpenPartialHomeomorph S ℂ}
    (hΨ : IsStraightening 1 (c (Circle.exp θ)) Ψ)
    (hsa : ∀ u : ℝ, |u| < 1 → Ψ.symm u = c (Circle.exp (θ + r * u)))
    (hax : ∀ z ∈ ball (0 : ℂ) 1, (Ψ.symm z ∈ A ↔ z.im = 0) ∧ (Ψ.symm z ∈ B ↔ z.re = 0))
    {f : S → ℤ}
    (hf : ∀ T : Set S, IsPreconnected T → T ⊆ (A ∪ B)ᶜ → ∀ z ∈ T, ∀ z' ∈ T, f z = f z')
    {u : ℝ} (hu : |u| < 1) {jp jm : ZMod 4}
    (hjp : ∀ᶠ η : ℝ in 𝓝[>] 0, (u : ℂ) + η * I ∈ sector jp)
    (hjm : ∀ᶠ η : ℝ in 𝓝[>] 0, (u : ℂ) + (-η : ℝ) * I ∈ sector jm) (hu0 : u ≠ 0) :
    HasJump f c (θ + r * u) (f (Ψ.symm ((1 + I) / 2 * I ^ jp.val)) -
      f (Ψ.symm ((1 + I) / 2 * I ^ jm.val))) := by
  set p := c (Circle.exp θ) with hp
  set φ := chartAt ℂ p with hφ
  have hub : (u : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hu
  have hut : (u : ℂ) ∈ Ψ.target := hΨ.target_eq ▸ hub
  have hq : c (Circle.exp (θ + r * u)) ∈ Ψ.source := hsa u hu ▸ Ψ.map_target hut
  -- the function is locally constant off the curve near the point
  have hloc : ∀ᶠ y in 𝓝 (c (Circle.exp (θ + r * u))), y ∉ range c →
      ∀ᶠ z in 𝓝 y, f z = f y := by
    have h1 : ∀ᶠ y in 𝓝 (c (Circle.exp (θ + r * u))), y ∈ Ψ.source ∧ (Ψ y).re ≠ 0 := by
      refine Eventually.and (Ψ.open_source.mem_nhds hq) ?_
      refine (Complex.continuous_re.continuousAt.comp (Ψ.continuousAt hq)).eventually_ne ?_
      rw [Function.comp_apply, ← hsa u hu, Ψ.right_inv hut, Complex.ofReal_re]
      exact hu0
    filter_upwards [h1] with y hy hyc
    have hyb : Ψ y ∈ ball (0 : ℂ) 1 := hΨ.target_eq ▸ Ψ.map_source hy.1
    have him : (Ψ y).im ≠ 0 := fun h0 => hyc <| by
      have hre : |(Ψ y).re| < 1 := (abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 hyb)
      refine ⟨Circle.exp (θ + r * (Ψ y).re), ?_⟩
      rw [← hsa _ hre, show ((Ψ y).re : ℂ) = Ψ y from Complex.ext rfl (by simp [h0]),
        Ψ.left_inv hy.1]
    obtain ⟨j, hj⟩ := Manifold3.exists_mem_sector (mem_ball_zero_iff.1 hyb) hy.2 him
    have hopen : IsOpen (sector j) := by
      have he : sector j = ball (0 : ℂ) 1 ∩
          ({z : ℂ | 0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * z.re} ∩
            {z : ℂ | 0 < (-1 : ℝ) ^ (j.val / 2) * z.im}) := by
        ext w; simp [Manifold3.mem_sector_iff]
      rw [he]
      exact isOpen_ball.inter ((isOpen_lt continuous_const (by fun_prop)).inter
        (isOpen_lt continuous_const (by fun_prop)))
    filter_upwards [Ψ.open_source.mem_nhds hy.1,
      (Ψ.continuousAt hy.1).preimage_mem_nhds (hopen.mem_nhds hj)] with z hz hzj
    have := eq_of_mem_sector hf hΨ.target_eq hax hzj hj
    rwa [Ψ.left_inv hz, Ψ.left_inv hy.1] at this
  have hsrc : c (Circle.exp (θ + r * u)) ∈ φ.source := hΨ.source_subset hq
  obtain ⟨m, -, hm⟩ := exists_eventually_hasJump hinj hc hv hsrc hloc
  obtain ⟨hJ, hpath⟩ := hm.self_of_nhds
  -- the vertical segment crosses from the right to the left
  set G := φ ∘ Ψ.symm with hG
  have hGd : HasFDerivAt G (fderiv ℝ G u) (u : ℂ) :=
    ((hΨ.contDiffOn.differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds hub)).hasFDerivAt
  have hl : HasDerivAt (fun η : ℝ => (u : ℂ) + η * I) I 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).const_add (u : ℂ)
  have hw : HasDerivAt (fun η : ℝ => φ (Ψ.symm ((u : ℂ) + η * I))) (fderiv ℝ G u I) 0 :=
    hGd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hσ0 : Ψ.symm ((u : ℂ) + ((0 : ℝ) : ℂ) * I) = c (Circle.exp (θ + r * u)) := by
    simp [hsa u hu]
  have hσc : ContinuousAt (fun η : ℝ => Ψ.symm ((u : ℂ) + η * I)) 0 :=
    (Ψ.continuousAt_symm hut).comp_of_eq (by fun_prop) (by simp)
  have hvel : fderiv ℝ G u 1 = r * coordVelocity c p (Circle.exp (θ + r * u)) := by
    have h1 : HasDerivAt (fun s : ℝ => G s) (fderiv ℝ G u 1) u := by
      simpa [Function.comp_def] using hGd.comp_hasDerivAt_of_eq u
        (Complex.ofRealCLM.hasDerivAt (x := u)) (by simp)
    have h2 := (hasDerivAt_coordVelocity hc hsrc).scomp_of_eq u
      (((hasDerivAt_id u).const_mul r).const_add θ) (by simp)
    have h3 := h1.congr_of_eventuallyEq (f₁ := fun s : ℝ => φ (c (Circle.exp (θ + r * s)))) ?_
    · rw [h3.unique (by simpa [Function.comp_def] using h2)]
      simp
    · filter_upwards [(continuous_abs.continuousAt (x := u)).eventually (eventually_lt_nhds hu)]
        with s hs
      simp [hG, hsa s hs]
  have hsign : 0 < (conj (coordVelocity c p (Circle.exp (θ + r * u))) * fderiv ℝ G u I).im := by
    have hd := hΨ.det_pos u hub
    rw [← im_conj_mul_eq_det, show fderiv ℝ (chartAt ℂ p ∘ Ψ.symm) u = fderiv ℝ G u from rfl,
      hvel, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul] at hd
    exact pos_of_mul_pos_right hd hr.le
  have hev := (hpath (fun η : ℝ => Ψ.symm ((u : ℂ) + η * I)) hσ0 hσc _ hw).1 hsign
  obtain ⟨η, he, hep, hem⟩ := (hev.and (hjp.and hjm)).exists
  rw [eq_of_mem_sector hf hΨ.target_eq hax hep (quarterMiddle_mem_sector jp),
    eq_of_mem_sector hf hΨ.target_eq hax hem (quarterMiddle_mem_sector jm)] at he
  rw [he]
  exact hJ

variable [Nonempty S]

open Classical in
/-- **The average at one crossing.**  For small positive times the values of a domain at the two
opposite pushes of a crossing add up to twice the point measure, plus half the difference of the
numbers of occurrences in the two generators with the sign of the turning term. -/
theorem eventually_push_average {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) {x y : SymmetricProductSpace S d}
    {ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {f : S → ℤ}
    (hf : IsDomain (range ∘ a) (range ∘ b) ψ f) {V : S → ℂ}
    (hVa : ∀ k t, (conj (velocity (a k) t) * V (a k t)).im ≠ 0)
    (hVb : ∀ k t, (conj (velocity (b k) t) * V (b k t)).im ≠ 0) {Φ : ℝ → S → S}
    (hΦ : IsPush Φ V) {i j : Fin d} {s t : Circle} (hst : a i s = b j t) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, (f (Φ e (a i s)) : ℚ) + f (Φ (-e) (a i s)) =
      2 * pointMeasureAt (range ∘ a) (range ∘ b) f (a i s) +
        ((if a i s ∈ SymmetricProductSpace.points x then 1 else 0) -
          (if a i s ∈ SymmetricProductSpace.points y then 1 else 0)) / 2 *
          (2 * (turnTerm a b V (a i s) : ℚ) - 1) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨θ', rfl⟩ := Circle.exp_surjective t
  set p := a i (Circle.exp θ) with hp
  set A : Set S := curveUnion (range ∘ a) with hA
  set B : Set S := curveUnion (range ∘ b) with hB
  have hca : ∀ k, IsClosed ((range ∘ a) k) := fun k => (isCompact_range (ha.continuous k)).isClosed
  have hcb : ∀ k, IsClosed ((range ∘ b) k) := fun k => (isCompact_range (hb.continuous k)).isClosed
  have hconst : ∀ T : Set S, IsPreconnected T → T ⊆ (A ∪ B)ᶜ → ∀ z ∈ T, ∀ z' ∈ T, f z = f z' :=
    fun T hT hTs z hz z' hz' => hf.eq_of_mem_connectedComponentIn hca hcb (hTs hz')
      (hT.subset_connectedComponentIn hz' hTs hz)
  -- the chart
  obtain ⟨r, σ, Ψ, hr, -, -, hσ, hΨ, -, hsa, hsb, hax'⟩ :=
    exists_straightening_crossing (n := 1) one_ne_zero ha hb hab
      (fun k => by exact_mod_cast ha.contMDiff k) (fun k => by exact_mod_cast hb.contMDiff k)
      hst univ_mem
  have hax : ∀ z ∈ ball (0 : ℂ) 1, (Ψ.symm z ∈ A ↔ z.im = 0) ∧ (Ψ.symm z ∈ B ↔ z.re = 0) :=
    fun z hz => by
      have hzt : z ∈ Ψ.target := hΨ.target_eq ▸ hz
      have h := hax' (Ψ.symm z) (Ψ.map_target hzt)
      rw [Ψ.right_inv hzt] at h
      exact h
  have hp0 : Ψ.symm 0 = p := by rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
  set q : ZMod 4 → ℤ := fun j => f (Ψ.symm ((1 + I) / 2 * I ^ j.val)) with hq
  have hquarter : ∀ (j : ZMod 4) (z : ℂ), z ∈ sector j → f (Ψ.symm z) = q j := fun j z hz =>
    eq_of_mem_sector hconst hΨ.target_eq hax hz (quarterMiddle_mem_sector j)
  have hmean : 4 * pointMeasureAt (range ∘ a) (range ∘ b) f p =
      (q 0 : ℚ) + q 1 + q 2 + q 3 := by
    obtain ⟨c, hc, hcq⟩ := exists_crossingChart hΨ.target_eq hp0 hax
    have hx : IsCrossing (range ∘ a) (range ∘ b) p := ⟨c, hc⟩
    have h0 : Manifold3.IsCrossingChart univ A B p (crossingChart hx) := Classical.choose_spec hx
    have hs := sum_quadrantPoint_eq hconst h0 hc
    simp only [hcq] at hs
    have h4 : ∀ g : ZMod 4 → ℤ, ∑ k, g k = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
    rw [pointMeasureAt, dif_pos hx, ← Int.cast_sum, hs, h4]
    simp only [hq]
    push_cast
    ring
  -- the alternating sum
  have halt : (q 0 - q 3) - (q 1 - q 2) =
      (if p ∈ SymmetricProductSpace.points x then (1 : ℤ) else 0) -
        if p ∈ SymmetricProductSpace.points y then 1 else 0 := by
    obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
    have harc : ∀ t ∈ Icc (-(π / 2)) (π / 2),
        diskExtension u (Complex.exp (t * Complex.I)) ∈ torus (range ∘ a) := fun t ht => by
      have hn : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
      rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hn.le)]
      refine hu.2.2.1 ⟨_, mem_closedBall_zero_iff.2 hn.le⟩ hn ?_
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht
    obtain ⟨va, hva⟩ := exists_isBoundaryLift ha harc
    have hwind : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → HasWindingAt w u (f w) :=
      fun w hwa hwb => (CLS.hasClassMultiplicity_iff_hasWindingAt hwa hwb hu).1
        ((hf w (by simp [offCurves, curveUnion, hwa, hwb]) (f w)).2 rfl)
    set tx := va i (-(π / 2)) with htx
    set ty := va i (π / 2) with hty
    have hend : ∀ (τ : ℝ) (z : SymmetricProductSpace S d),
        SymmetricProductSpace.mk (fun k => a k (Circle.exp (va k τ))) = z →
        (p ∈ SymmetricProductSpace.points z ↔ Circle.exp (va i τ) = Circle.exp θ) := by
      rintro τ z rfl
      rw [SymmetricProductSpace.mem_points_mk]
      refine ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨i, by rw [h]⟩⟩
      have hki : k = i := by
        by_contra hne
        exact Set.disjoint_left.1 (ha.disjoint hne) ⟨_, hk⟩ ⟨_, rfl⟩
      subst hki
      exact ha.injective k hk
    have hxm := hva.2 _ (left_mem_Icc.2 neg_pi_div_two_le_pi_div_two)
    have hym := hva.2 _ (right_mem_Icc.2 neg_pi_div_two_le_pi_div_two)
    rw [HeegaardFloer.ModelDisk.exp_neg_pi_div_two_mul_I, diskExtension, dif_pos (by simp),
      hu.1 _ rfl] at hxm
    rw [exp_pi_div_two_mul_I', diskExtension, dif_pos (by simp), hu.2.1 _ rfl] at hym
    rw [if_congr (hend _ _ hxm) rfl rfl, if_congr (hend _ _ hym) rfl rfl]
    have key : ∀ (u' : ℝ), |u'| < 1 → u' ≠ 0 → ∀ jp jm : ZMod 4,
        (∀ᶠ η : ℝ in 𝓝[>] 0, (u' : ℂ) + η * I ∈ sector jp) →
        (∀ᶠ η : ℝ in 𝓝[>] 0, (u' : ℂ) + (-η : ℝ) * I ∈ sector jm) →
        crossCount (θ + r * u') tx ty = q jp - q jm := fun u' hu' hu0 jp jm hjp hjm => by
      refine HasJump.unique (hasJump_lower ha hb hu hva hwind i (θ + r * u') fun l hl => ?_)
        (hasJump_straightening (ha.injective i) (ha.contMDiff i) (ha.velocity_ne_zero i) hr
          hΨ hsa hax hconst hu' hjp hjm hu0)
      rw [← hsa u' hu'] at hl
      have := (hax u' (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hu')
        ).2.1 (mem_iUnion.2 ⟨l, hl⟩)
      exact hu0 (by simpa using this)
    have hsmall : ∀ u' : ℝ, 0 < u' → u' < 1 →
        crossCount (θ + r * u') tx ty = q 0 - q 3 ∧
          crossCount (θ + r * -u') tx ty = q 1 - q 2 := by
      intro u' h0 h1
      have hu' : |u'| < 1 := by rwa [abs_of_pos h0]
      have hn : ∀ {v : ℝ}, |v| < 1 → ∀ᶠ η : ℝ in 𝓝[>] 0,
          0 < η ∧ ‖(v : ℂ) + η * I‖ < 1 ∧ ‖(v : ℂ) + (-η : ℝ) * I‖ < 1 := fun {v} hv => by
        have hlim : ∀ g : ℝ → ℂ, Continuous g → g 0 = v → ∀ᶠ η in 𝓝[>] (0 : ℝ), ‖g η‖ < 1 :=
          fun g hg hg0 => (hg.norm.continuousAt.eventually (eventually_lt_nhds
            (by change ‖g 0‖ < 1; rw [hg0, Complex.norm_real, Real.norm_eq_abs]
                exact hv))).filter_mono
              nhdsWithin_le_nhds
        filter_upwards [self_mem_nhdsWithin, hlim (fun η : ℝ => (v : ℂ) + η * I) (by fun_prop)
          (by simp), hlim (fun η : ℝ => (v : ℂ) + (-η : ℝ) * I) (by fun_prop) (by simp)]
          with η h2 h3 h4
        exact ⟨h2, h3, h4⟩
      refine ⟨key u' hu' h0.ne' 0 3 ?_ ?_, key (-u') (by simpa using hu') (by simpa using h0.ne')
        1 2 ?_ ?_⟩
      · filter_upwards [hn hu'] with η hη
        exact mem_sector_of_signs 0 hη.2.1 (by simp [h0]) (by simp [hη.1])
      · filter_upwards [hn hu'] with η hη
        exact mem_sector_of_signs 3 hη.2.2 (by simp [show (3 : ZMod 4).val = 3 from rfl, h0])
          (by simp [show (3 : ZMod 4).val = 3 from rfl, hη.1])
      · filter_upwards [hn (v := -u') (by simpa using hu')] with η hη
        exact mem_sector_of_signs 1 hη.2.1 (by simp [show (1 : ZMod 4).val = 1 from rfl, h0])
          (by simp [show (1 : ZMod 4).val = 1 from rfl, hη.1])
      · filter_upwards [hn (v := -u') (by simpa using hu')] with η hη
        exact mem_sector_of_signs 2 hη.2.2 (by simp [show (2 : ZMod 4).val = 2 from rfl, h0])
          (by simp [show (2 : ZMod 4).val = 2 from rfl, hη.1])
    obtain ⟨h, hfx, hfy, hh⟩ := ((eventually_floor_sub_floor θ tx).and
      ((eventually_floor_sub_floor θ ty).and (Ioo_mem_nhdsGT hr))).exists
    obtain ⟨e₁, e₂⟩ := hsmall (h / r) (div_pos hh.1 hr) ((div_lt_one hr).2 hh.2)
    rw [← e₁, ← e₂, ← hfx, ← hfy]
    simp only [crossCount, mul_neg, mul_div_cancel₀ _ hr.ne', ← sub_eq_add_neg]
    rw [show ∀ z, z - (θ + h) = z - θ - h from fun z => by ring,
      show ∀ z, z - (θ + h) = z - θ - h from fun z => by ring]
    rw [show ty - (θ - h) = ty - θ + h by ring, show tx - (θ - h) = tx - θ + h by ring]
    ring
  -- the velocity of the push in the chart
  set φ := chartAt ℂ p with hφ
  have hpφ : p ∈ φ.source := mem_chart_source ℂ p
  obtain ⟨W, H, hW, hW0, -, hH, hHe, hH0⟩ :=
    hΦ.exists_quotient φ (IsManifold.chart_mem_maximalAtlas p)
  have hcΦ : Continuous fun e => Φ e p :=
    hΦ.continuous.comp (by fun_prop : Continuous fun e : ℝ => (e, p))
  have hdV : HasDerivAt (fun e => φ (Φ e p)) (V p) 0 := by
    have hlim : Tendsto (fun e : ℝ => H (e, p)) (𝓝[≠] 0) (𝓝 (V p)) := by
      have h := ((hH.continuousAt (hW.mem_nhds (hW0 p hpφ))).comp_of_eq
        (f := fun e : ℝ => (e, p)) (by fun_prop) rfl).tendsto
      rw [Function.comp_apply, hH0 p hpφ, component_chartAt] at h
      exact h.mono_left nhdsWithin_le_nhds
    rw [hasDerivAt_iff_tendsto_slope]
    refine hlim.congr' ?_
    filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds
      ((by fun_prop : Continuous fun e : ℝ => (e, p)).continuousAt.preimage_mem_nhds
        (hW.mem_nhds (hW0 p hpφ))), self_mem_nhdsWithin] with e he he0
    have := hHe _ he
    simp only at this
    rw [slope_def_module, hΦ.apply_zero, sub_zero, this, smul_smul,
      inv_mul_cancel₀ (show e ≠ 0 from he0), one_smul]
  -- the direction of the push in the straightened coordinates
  set G := φ ∘ Ψ.symm with hG
  set L := fderiv ℝ G 0 with hL
  have hGd : HasFDerivAt G L 0 := ((hΨ.contDiffOn.differentiableOn (by simp)).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasFDerivAt
  have himg : φ '' Ψ.source ∈ 𝓝 (φ p) :=
    (φ.isOpen_image_of_subset_source Ψ.open_source hΨ.source_subset).mem_nhds
      ⟨p, hΨ.mem_source, rfl⟩
  have hMd : DifferentiableAt ℝ (Ψ ∘ φ.symm) (φ p) :=
    (hΨ.contDiffOn_symm.differentiableOn (by simp)).differentiableAt himg
  have hzd : DifferentiableAt ℝ (fun e => Ψ (Φ e p)) 0 := by
    refine ((DifferentiableAt.comp (g := Ψ ∘ φ.symm) (0 : ℝ)
      (by simpa [hΦ.apply_zero] using hMd) hdV.differentiableAt)).congr_of_eventuallyEq ?_
    filter_upwards [hcΦ.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds
      (by rw [hΦ.apply_zero]; exact hpφ))] with e he
    simp [φ.left_inv he]
  set Z := deriv (fun e => Ψ (Φ e p)) 0 with hZ
  have hLZ : L Z = V p := by
    have h1 := hGd.comp_hasDerivAt_of_eq (0 : ℝ) hzd.hasDerivAt
      (by rw [hΦ.apply_zero, hΨ.map_self])
    refine (h1.congr_of_eventuallyEq ?_).unique hdV
    filter_upwards [hcΦ.continuousAt.preimage_mem_nhds (Ψ.open_source.mem_nhds
      (by rw [hΦ.apply_zero]; exact hΨ.mem_source))] with e he
    simp [hG, Ψ.left_inv he]
  set va' := velocity (a i) (Circle.exp θ) with hva'
  set vb' := velocity (b j) (Circle.exp θ') with hvb'
  have hL1 : L 1 = r * va' := by
    have h1 : HasDerivAt (fun e : ℝ => G e) (L 1) 0 := by
      simpa [Function.comp_def] using hGd.comp_hasDerivAt_of_eq (0 : ℝ)
        (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))) (by simp)
    refine (h1.congr_of_eventuallyEq ?_).unique (hasDerivAt_curve (ha.contMDiff i) θ r)
    filter_upwards [(continuous_abs.continuousAt (x := (0 : ℝ))).eventually
      (eventually_lt_nhds (show |(0 : ℝ)| < 1 by norm_num))] with e he
    simp [hG, hφ, hp, hsa e he]
  have hLI : L I = σ * vb' := by
    have h1 : HasDerivAt (fun e : ℝ => G (e * I)) (L I) 0 := by
      simpa [Function.comp_def] using hGd.comp_hasDerivAt_of_eq (0 : ℝ)
        ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I) (by simp)
    have h2 := hasDerivAt_curve (hb.contMDiff j) θ' σ
    rw [← hst] at h2
    refine (h1.congr_of_eventuallyEq ?_).unique h2
    filter_upwards [(continuous_abs.continuousAt (x := (0 : ℝ))).eventually
      (eventually_lt_nhds (show |(0 : ℝ)| < 1 by norm_num))] with e he
    simp [hG, hφ, hp, hsb e he]
  have hV : V p = (Z.re * r : ℝ) * va' + (Z.im * σ : ℝ) * vb' := by
    rw [← hLZ]
    conv_lhs => rw [← Complex.re_add_im Z]
    rw [show (Z.re : ℂ) + Z.im * I = Z.re • (1 : ℂ) + Z.im • I by
      simp [Complex.real_smul], map_add, map_smul, map_smul, hL1, hLI]
    simp [Complex.real_smul]
    ring
  have e₁ : (conj (V p) * va').im = -(Z.im * σ) * (conj va' * vb').im := by
    rw [hV]; simp [mul_im]; ring
  have e₂ : (conj (V p) * vb').im = Z.re * r * (conj va' * vb').im := by
    rw [hV]; simp [mul_im]; ring
  have hanti : ∀ v w : ℂ, (conj v * w).im ≠ 0 → (conj w * v).im ≠ 0 := fun v w h h0 => h <| by
    simp [mul_im] at h0 ⊢; linarith
  have hZre : Z.re ≠ 0 := fun h0 => hanti _ _ (hVb j (Circle.exp θ'))
    (by rw [← hst, ← hvb', e₂, h0]; ring)
  have hZim : Z.im ≠ 0 := fun h0 => hanti _ _ (hVa i (Circle.exp θ))
    (by rw [← hva', ← hp, e₁, h0]; ring)
  -- the turning term
  have hturn : (2 * (turnTerm a b V p : ℚ) - 1) = if 0 < Z.re * Z.im then 1 else -1 := by
    rw [turnTerm_eq ha hb V rfl hst.symm, ← hva', ← hvb', e₁, e₂]
    set κ := (conj va' * vb').im
    have hpos : 0 < σ * κ * (κ * κ) * r :=
      mul_pos (mul_pos hσ (mul_self_pos.2 fun h0 => by simp [h0] at hσ)) hr
    rw [if_congr (P := κ * (-(Z.im * σ) * κ) * (Z.re * r * κ) < 0) (Q := 0 < Z.re * Z.im)
      ?_ rfl rfl]
    · split_ifs <;> norm_num
    · rw [show κ * (-(Z.im * σ) * κ) * (Z.re * r * κ) =
        -((Z.re * Z.im) * (σ * κ * (κ * κ) * r)) by ring, neg_lt_zero]
      exact mul_pos_iff_of_pos_right hpos
  -- where the pushes land
  have hz0 : Ψ (Φ 0 p) = 0 := by rw [hΦ.apply_zero, hΨ.map_self]
  have hslope := hasDerivAt_iff_tendsto_slope.1 hzd.hasDerivAt
  have hside : ∀ g : ℂ →L[ℝ] ℝ, g Z ≠ 0 →
      ∀ᶠ e in 𝓝[≠] (0 : ℝ), 0 < g (Ψ (Φ e p)) * (e * g Z) := fun g hg => by
    have h := ((g.continuous.tendsto Z).comp hslope).mul_const (g Z)
    filter_upwards [h.eventually (eventually_gt_nhds (mul_self_pos.2 hg)), self_mem_nhdsWithin]
      with e he he0
    simp only [Function.comp_apply, slope_def_module, hz0, sub_zero, map_smul, smul_eq_mul] at he
    have h2 := mul_pos he (mul_self_pos.2 (show e ≠ 0 from he0))
    calc (0 : ℝ) < _ := h2
      _ = e⁻¹ * e * (g (Ψ (Φ e p)) * (e * g Z)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (show e ≠ 0 from he0), one_mul]
  have hnear : ∀ᶠ e in 𝓝[≠] (0 : ℝ), Φ e p ∈ Ψ.source ∧ ‖Ψ (Φ e p)‖ < 1 := by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine Eventually.and (hcΦ.continuousAt.preimage_mem_nhds (Ψ.open_source.mem_nhds
      (by rw [hΦ.apply_zero]; exact hΨ.mem_source))) ?_
    exact hzd.continuousAt.norm.eventually (eventually_lt_nhds
      (show ‖Ψ (Φ 0 p)‖ < 1 by rw [hz0, norm_zero]; exact one_pos))
  have hall := (hnear.and ((hside Complex.reCLM hZre).and (hside Complex.imCLM hZim)))
  have hneg : Tendsto (fun e : ℝ => -e) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e (he : (0 : ℝ) < e)
      exact neg_ne_zero.2 he.ne'
  filter_upwards [hall.filter_mono (nhdsWithin_mono _ fun (e : ℝ) (he : e ∈ Ioi (0 : ℝ)) =>
      (ne_of_gt he : e ≠ 0)),
    hneg.eventually hall, self_mem_nhdsWithin] with e hP hN (he : (0 : ℝ) < e)
  obtain ⟨⟨hPs, hPn⟩, hPr, hPi⟩ := hP
  obtain ⟨⟨hNs, hNn⟩, hNr, hNi⟩ := hN
  simp only [Complex.reCLM_apply] at hPr hNr
  simp only [Complex.imCLM_apply] at hPi hNi
  have hval : ∀ (e' : ℝ) (k : ZMod 4), Φ e' p ∈ Ψ.source → Ψ (Φ e' p) ∈ sector k →
      f (Φ e' p) = q k := fun e' k hs hk => by
    rw [← hquarter k _ hk, Ψ.left_inv hs]
  have hδ : ((q 0 : ℚ) - q 3) - ((q 1 : ℚ) - q 2) =
      (if p ∈ SymmetricProductSpace.points x then 1 else 0) -
        if p ∈ SymmetricProductSpace.points y then 1 else 0 := by
    have h := congrArg (fun n : ℤ => (n : ℚ)) halt
    push_cast at h
    exact h
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have v2 : (2 : ZMod 4).val = 2 := rfl
  have v3 : (3 : ZMod 4).val = 3 := rfl
  have spos : ∀ {w c : ℝ}, 0 < w * (e * c) → 0 < c → 0 < w := fun h hc =>
    pos_of_mul_pos_left h (mul_pos he hc).le
  have sneg : ∀ {w c : ℝ}, 0 < w * (e * c) → c < 0 → w < 0 := fun h hc =>
    neg_of_mul_pos_left h (mul_neg_of_pos_of_neg he hc).le
  have spos' : ∀ {w c : ℝ}, 0 < w * (-e * c) → c < 0 → 0 < w := fun h hc =>
    pos_of_mul_pos_left h (mul_pos_of_neg_of_neg (neg_lt_zero.2 he) hc).le
  have sneg' : ∀ {w c : ℝ}, 0 < w * (-e * c) → 0 < c → w < 0 := fun h hc =>
    neg_of_mul_pos_left h (mul_neg_of_neg_of_pos (neg_lt_zero.2 he) hc).le
  rw [hturn]
  rcases hZre.lt_or_gt with hX | hX <;> rcases hZim.lt_or_gt with hY | hY
  · rw [hval e 2 hPs (mem_sector_of_signs 2 hPn (by simp [v2, sneg hPr hX])
        (by simp [v2, sneg hPi hY])),
      hval (-e) 0 hNs (mem_sector_of_signs 0 hNn (by simp [spos' hNr hX])
        (by simp [spos' hNi hY])),
      if_pos (mul_pos_of_neg_of_neg hX hY)]
    linarith
  · rw [hval e 1 hPs (mem_sector_of_signs 1 hPn (by simp [v1, sneg hPr hX])
        (by simp [v1, spos hPi hY])),
      hval (-e) 3 hNs (mem_sector_of_signs 3 hNn (by simp [v3, spos' hNr hX])
        (by simp [v3, sneg' hNi hY])),
      if_neg (not_lt.2 (mul_neg_of_neg_of_pos hX hY).le)]
    linarith
  · rw [hval e 3 hPs (mem_sector_of_signs 3 hPn (by simp [v3, spos hPr hX])
        (by simp [v3, sneg hPi hY])),
      hval (-e) 1 hNs (mem_sector_of_signs 1 hNn (by simp [v1, sneg' hNr hX])
        (by simp [v1, spos' hNi hY])),
      if_neg (not_lt.2 (mul_neg_of_pos_of_neg hX hY).le)]
    linarith
  · rw [hval e 0 hPs (mem_sector_of_signs 0 hPn (by simp [spos hPr hX])
        (by simp [spos hPi hY])),
      hval (-e) 2 hNs (mem_sector_of_signs 2 hNn (by simp [v2, sneg' hNr hX])
        (by simp [v2, sneg' hNi hY])),
      if_pos (mul_pos hX hY)]
    linarith

open Classical in
/-- **The sum over both generators.**  For small positive times the values of a domain at the
pushes in both directions of the points of `x` and of `y` average to the two point measures plus
half the difference of the turning terms. -/
theorem eventually_sum_push_average {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) {x y : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {f : S → ℤ}
    (hf : IsDomain (range ∘ a) (range ∘ b) ψ f) {V : S → ℂ}
    (hVa : ∀ k t, (conj (velocity (a k) t) * V (a k t)).im ≠ 0)
    (hVb : ∀ k t, (conj (velocity (b k) t) * V (b k t)).im ≠ 0) {Φ : ℝ → S → S}
    (hΦ : IsPush Φ V) {px py : Fin d → S} (hpx : SymmetricProductSpace.mk px = x)
    (hpy : SymmetricProductSpace.mk py = y) :
    ∀ᶠ e : ℝ in 𝓝[>] 0,
      ((∑ k, ((f (Φ e (px k)) : ℚ) + f (Φ (-e) (px k)))) +
        ∑ k, ((f (Φ e (py k)) : ℚ) + f (Φ (-e) (py k)))) / 2 =
        pointMeasure (range ∘ a) (range ∘ b) f x + pointMeasure (range ∘ a) (range ∘ b) f y +
          ((∑ k, (turnTerm a b V (px k) : ℚ)) - ∑ k, (turnTerm a b V (py k) : ℚ)) / 2 := by
  have hcross : ∀ {z : SymmetricProductSpace S d}, z ∈ torus (range ∘ a) ∩ torus (range ∘ b) →
      ∀ {P : Fin d → S}, SymmetricProductSpace.mk P = z →
      Function.Injective P ∧ ∀ k, ∃ i j s t, a i s = P k ∧ a i s = b j t := by
    intro z hz P hP
    obtain ⟨⟨Pa, hPa, hqa⟩, ⟨Pb, hPb, hqb⟩⟩ := hz
    obtain ⟨α, hα⟩ := (mk_fibres Pa P).1 (hqa.trans hP.symm)
    obtain ⟨β, hβ⟩ := (mk_fibres Pb P).1 (hqb.trans hP.symm)
    refine ⟨fun k l hkl => ?_, fun k => ?_⟩
    · have h : Pa (α k) = Pa (α l) := by simpa [hα] using hkl
      by_contra hne
      exact Set.disjoint_left.1 (ha.disjoint (α.injective.ne hne)) (hPa (α k))
        (h ▸ hPa (α l))
    · obtain ⟨s, hs⟩ := hPa (α k)
      obtain ⟨t, ht⟩ := hPb (β k)
      exact ⟨α k, β k, s, t, by rw [hs, hα]; rfl,
        by rw [hs, ht]; exact (congrFun hα k).symm.trans (congrFun hβ k)⟩
  obtain ⟨hix, hcx⟩ := hcross hx hpx
  obtain ⟨hiy, hcy⟩ := hcross hy hpy
  set pm := pointMeasureAt (range ∘ a) (range ∘ b) f with hpm
  set g : S → ℚ := fun p => 2 * (turnTerm a b V p : ℚ) - 1 with hg
  set mx : S → ℚ := fun p => if p ∈ SymmetricProductSpace.points x then 1 else 0 with hmx
  set my : S → ℚ := fun p => if p ∈ SymmetricProductSpace.points y then 1 else 0 with hmy
  have hone : ∀ {P : Fin d → S}, (∀ k, ∃ i j s t, a i s = P k ∧ a i s = b j t) →
      ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ k, (f (Φ e (P k)) : ℚ) + f (Φ (-e) (P k)) =
        2 * pm (P k) + (mx (P k) - my (P k)) / 2 * g (P k) := fun {P} h =>
    eventually_all.2 fun k => by
      obtain ⟨i, j, s, t, hs, hst⟩ := h k
      rw [← hs]
      exact eventually_push_average ha hb hab hf hVa hVb hΦ hst
  filter_upwards [hone hcx, hone hcy] with e h1 h2
  simp only [h1, h2]
  set X := Finset.univ.image px with hX
  set Y := Finset.univ.image py with hY
  have hmX : ∀ p, p ∈ SymmetricProductSpace.points x ↔ p ∈ X := fun p => by
    simp [hX, ← hpx, SymmetricProductSpace.mem_points_mk]
  have hmY : ∀ p, p ∈ SymmetricProductSpace.points y ↔ p ∈ Y := fun p => by
    simp [hY, ← hpy, SymmetricProductSpace.mem_points_mk]
  have hpart : ∀ {P : Fin d → S} {z : SymmetricProductSpace S d},
      SymmetricProductSpace.mk P = z →
      pointMeasure (range ∘ a) (range ∘ b) f z = ∑ k, pm (P k) := by
    rintro P z rfl
    rw [pointMeasure, SymmetricProductSpace.points_mk, Multiset.map_coe, Multiset.sum_coe,
      List.map_ofFn, List.sum_ofFn]
    rfl
  have hsum : ∀ {P : Fin d → S}, Function.Injective P → ∀ F : S → ℚ,
      ∑ k, F (P k) = ∑ p ∈ Finset.univ.image P, F p := fun hP F =>
    (Finset.sum_image fun k _ l _ h => hP h).symm
  have hdiff : (∑ k, (mx (px k) - my (px k)) * g (px k)) +
      (∑ k, (mx (py k) - my (py k)) * g (py k)) = (∑ k, g (px k)) - ∑ k, g (py k) := by
    rw [hsum hix fun p => (mx p - my p) * g p, hsum hiy fun p => (mx p - my p) * g p,
      hsum hix g, hsum hiy g, ← hX, ← hY]
    simp only [hmx, hmy, hmX, hmY, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_self, Finset.inter_comm Y X]
    ring
  have hgs : ∀ P : Fin d → S,
      ∑ k, g (P k) = 2 * (∑ k, (turnTerm a b V (P k) : ℚ)) - d := fun P => by
    simp [hg, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hgs, hgs] at hdiff
  rw [hpart hpx, hpart hpy]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, div_mul_eq_mul_div, ← Finset.sum_div]
  linarith

end Index

end FloerAnalysis
