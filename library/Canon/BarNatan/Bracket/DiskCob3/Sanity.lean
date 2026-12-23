/-
Tests for the category of smoothings in a disc and of topological cobordisms.
-/
import Canon.BarNatan.Bracket.DiskCob3
import Canon.Lemmas.BarNatan.DiskCob3.Components
import Canon.Lemmas.BarNatan.DiskCob3.CrossingFunction
import Canon.Lemmas.TopManifold.FlatSheet

/-!
# Tests for the category `Cob³(B)` with topological cobordisms

**Smoothings.** Examples are the empty curve, a round loop, two loops side by side, the real
diameter with two boundary points, and the two smoothings of a crossing with four. A smoothing meets
the circle exactly in its boundary points. A pair of curves that cross is not a smoothing, and
neither is a curve that ends inside the disc; one boundary point alone is impossible. A smooth
smoothing that is radial near the circle is one.

**Cobordisms.** Examples are the curtains, the saddle between the two smoothings of a crossing, a
cap from a loop to the empty smoothing, and closed surfaces inside the cylinder. A cobordism from
`S` to `S'` meets the top disc in `S`, the bottom disc in `S'` and the wall in the vertical segments
over the boundary points. Neither a disc inside the cylinder nor two sheets that cross are a
cobordism. A smooth cobordism that is straight near the boundary is one, and a smooth isotopy that
fixes the boundary is an isotopy.

**Morphisms.** Two spheres at different heights are the same morphism, but surfaces count as
subsets of the cylinder: two nested spheres are another morphism than two spheres one above the
other. A loop is no retract of the empty smoothing. Isotopies fix the boundary: half a turn of two
loops side by side is not their identity.
-/

namespace BarNatan

namespace DiskCob3

open Set Metric Filter Topology CategoryTheory TopManifold
open CylinderCobordism (solidCylinder)
open scoped ContDiff

variable {B : Set ℂ}

/-! ### Smoothings -/

/-- A smoothing meets the unit circle exactly in its boundary points. -/
theorem IsSmoothing.inter_sphere {T : Set ℂ} (hT : IsSmoothing B T) : T ∩ sphere 0 1 = B := by
  obtain ⟨-, hB, -, -, -, h⟩ := hT
  have h := h.self_of_nhdsWithin self_mem_Iic
  ext z
  refine ⟨fun hz => (h z hz.2).1 (by simpa using hz.1), fun hz => ⟨?_, hB hz⟩⟩
  simpa using (h z (hB hz)).2 hz

/-- The curve that a smooth function without critical zeros cuts out of the disc is a smoothing, if
near the circle it consists of radial segments. -/
theorem isSmoothing_zeroSet {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ z, g z = 0 → fderiv ℝ g z ≠ 0) (hB : B.Finite) (hB1 : B ⊆ sphere 0 1)
    (h : ∀ᶠ r : ℝ in 𝓝[≤] 1, ∀ b ∈ sphere (0 : ℂ) 1, (g (r • b) = 0 ↔ b ∈ B)) :
    IsSmoothing B {z | ‖z‖ ≤ 1 ∧ g z = 0} := by
  refine ⟨hB, hB1, (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    ((isClosed_le continuous_norm continuous_const).inter (isClosed_eq hg.continuous
      continuous_const)) fun z hz => mem_closedBall_zero_iff.2 hz.1,
    fun z hz => mem_closedBall_zero_iff.2 hz.1, fun z hz hz1 => ?_, ?_⟩
  · refine hasFlatChartAt_of_fderiv_ne_zero Complex.finrank_real_complex
      (hg.contDiffAt.of_le (by simp)) (hg' z hz.2) ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz1] with w hw
    exact and_iff_right (le_of_lt hw)
  · filter_upwards [h, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos)]
      with r hr hr1 hr0 b hb
    refine (and_iff_right ?_).trans (hr b hb)
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hb, mul_one, Real.norm_of_nonneg (le_of_lt hr0)]
    exact hr1

/-- The empty curve is a smoothing without boundary points. -/
theorem isSmoothing_empty : IsSmoothing ∅ ∅ :=
  ⟨finite_empty, empty_subset _, isCompact_empty, empty_subset _, fun _ hz => hz.elim,
    .of_forall fun _ _ _ => Iff.rfl⟩

/-- The empty smoothing. -/
def emptySmoothing : Smoothing ∅ :=
  ⟨∅, isSmoothing_empty⟩

/-- **A round loop** is a smoothing without boundary points. -/
theorem isSmoothing_loop : IsSmoothing ∅ (sphere (0 : ℂ) (1 / 2)) := by
  have e : {z : ℂ | ‖z‖ ≤ 1 ∧ ‖z‖ ^ 2 - 1 / 4 = 0} = sphere (0 : ℂ) (1 / 2) := by
    ext z
    rw [mem_sphere_zero_iff_norm]
    have := norm_nonneg z
    refine ⟨fun h => ?_, fun h => ⟨by linarith, by rw [h]; norm_num⟩⟩
    nlinarith [h.2]
  rw [← e]
  refine isSmoothing_zeroSet ((contDiff_norm_sq ℝ).sub contDiff_const) (fun z hz => ?_) finite_empty
    (empty_subset _) ?_
  · have hd : Differentiable ℝ fun z : ℂ => ‖z‖ ^ 2 - 1 / 4 :=
      ((contDiff_norm_sq ℝ (n := 1)).sub contDiff_const).differentiable one_ne_zero
    have hs : HasDerivAt (fun s : ℝ => (1 + s) ^ 2) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow 2
    have e : (fun s : ℝ => ‖((1 + s : ℝ) : ℂ) * z‖ ^ 2 - 1 / 4) =
        fun s : ℝ => (1 + s) ^ 2 * ‖z‖ ^ 2 - 1 / 4 := by
      funext s
      rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    simpa using fderiv_ne_zero_of_hasDerivAt (hd _) (hasDerivAt_radial z)
      (e ▸ (hs.mul_const (‖z‖ ^ 2)).sub_const (1 / 4)) (by linarith)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (a := (1 / 2 : ℝ)) (by norm_num))]
      with r hr b hb
    have hr : 1 / 2 < r := hr
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hb, mul_one, Real.norm_of_nonneg (by linarith)]
    exact iff_of_false (by nlinarith) (by simp)

/-- **Two loops side by side**: the oval of Cassini with the foci `1 / 2` and `-1 / 2`. -/
theorem isSmoothing_oval :
    IsSmoothing ∅ {z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ 2 - 1 / 4‖ ^ 2 - 1 / 64 = 0} := by
  have hg : ContDiff ℝ ∞ fun z : ℂ => ‖z ^ 2 - 1 / 4‖ ^ 2 - 1 / 64 :=
    ((contDiff_norm_sq ℝ).comp ((contDiff_id.pow 2).sub contDiff_const)).sub contDiff_const
  refine isSmoothing_zeroSet hg (fun z hz => ?_) finite_empty (empty_subset _) ?_
  · have hw : z ^ 2 - 1 / 4 ≠ 0 := fun h => by norm_num [h] at hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      norm_num at hz
    set w := z ^ 2 - 1 / 4 with hw'
    have hγ : HasDerivAt (fun s : ℝ => z + s * (w / (2 * z))) (w / (2 * z)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (w / (2 * z))).const_add z
    have h2 : HasDerivAt (fun s : ℝ => (z + s * (w / (2 * z))) ^ 2 - 1 / 4) w 0 := by
      refine ((hγ.fun_pow 2).sub_const (1 / 4)).congr_deriv ?_
      have : z * (w / (2 * z)) = w / 2 := by field_simp
      simp only [Complex.ofReal_zero, zero_mul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one,
        pow_one]
      rw [mul_assoc, this]
      ring
    have h3 := (h2.norm_sq.sub_const (1 / 64))
    simp only [Complex.ofReal_zero, zero_mul, add_zero, ← hw', real_inner_self_eq_norm_sq] at h3
    simpa using fderiv_ne_zero_of_hasDerivAt (hg.differentiable (by simp) _) hγ h3 (by positivity)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num))]
      with r hr b hb
    have hr : 3 / 4 < r := hr
    refine iff_of_false (fun h => ?_) (notMem_empty b)
    have h1 : ‖(r • b) ^ 2‖ = r ^ 2 := by
      rw [norm_pow, norm_smul, mem_sphere_zero_iff_norm.1 hb, mul_one,
        Real.norm_of_nonneg (by linarith)]
    have h2 := norm_sub_norm_le ((r • b) ^ 2) (1 / 4)
    rw [h1] at h2
    have h3 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [h3] at h2
    have h4 : 5 / 16 < ‖(r • b) ^ 2 - 1 / 4‖ := by nlinarith
    nlinarith

/-- **The real diameter** is a smoothing with the two boundary points `1` and `-1`. -/
theorem isSmoothing_diameter : IsSmoothing {1, -1} {z : ℂ | ‖z‖ ≤ 1 ∧ z.im = 0} := by
  have hb : ∀ b : ℂ, ‖b‖ = 1 → (b.im = 0 ↔ b = 1 ∨ b = -1) := fun b hb => by
    refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> simp⟩
    have h1 : b = b.re := Complex.ext rfl h
    have h2 : |b.re| = 1 := by rw [← hb, h1, Complex.norm_real, Complex.ofReal_re]; rfl
    rcases (abs_eq zero_le_one).1 h2 with h2 | h2
    · exact Or.inl (by rw [h1, h2, Complex.ofReal_one])
    · exact Or.inr (by rw [h1, h2, Complex.ofReal_neg, Complex.ofReal_one])
  refine isSmoothing_zeroSet (g := Complex.imCLM) Complex.imCLM.contDiff (fun z _ h => ?_)
    ((finite_singleton _).insert _) ?_ ?_
  · rw [ContinuousLinearMap.fderiv] at h
    simpa using congr($h Complex.I)
  · rintro z (rfl | rfl) <;> simp
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (a := (0 : ℝ)) one_pos)]
      with r hr b hb1
    have hr : 0 < r := hr
    rw [Complex.imCLM_apply, Complex.smul_im, smul_eq_mul, mul_eq_zero, or_iff_right hr.ne',
      hb b (mem_sphere_zero_iff_norm.1 hb1)]
    rfl

/-- **The smoothings of a crossing**, with four boundary points: for each number `c` other than `0`
the zero set of `Re z² - c β(z)`, where `β` is `1` at the centre and `0` away from it. -/
theorem isSmoothing_crossingFun {c : ℝ} (hc : c ≠ 0) :
    IsSmoothing {b : ℂ | ‖b‖ = 1 ∧ (b ^ 2).re = 0} {z | ‖z‖ ≤ 1 ∧ crossingFun c z = 0} := by
  refine isSmoothing_zeroSet (contDiff_crossingFun.comp (contDiff_prodMk_right c))
    (fun z hz => fderiv_crossingFun_ne_zero hc hz) ?_ (fun b hb => mem_sphere_zero_iff_norm.2 hb.1)
    ?_
  · refine (Polynomial.nthRoots 4 (-1 : ℂ)).toFinset.finite_toSet.subset fun b hb => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (by norm_num)]
    have h1 : (b ^ 2).im ^ 2 = 1 := by
      have h2 : ‖b ^ 2‖ ^ 2 = 1 := by rw [norm_pow, hb.1]; norm_num
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hb.2] at h2
      linarith
    have h3 : b ^ 2 = (b ^ 2).im * Complex.I := Complex.ext (by simpa using hb.2) (by simp)
    calc b ^ 4 = (b ^ 2) ^ 2 := by ring
      _ = ((b ^ 2).im ^ 2 : ℝ) * Complex.I ^ 2 := by rw [h3, mul_pow]; push_cast; simp
      _ = -1 := by rw [h1]; simp
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (a := (3 / 4 : ℝ)) (by norm_num))]
      with r hr b hb
    have hr : 3 / 4 < r := hr
    have hb : ‖b‖ = 1 := mem_sphere_zero_iff_norm.1 hb
    rw [crossingFun_of_lt (by
      rwa [norm_smul, hb, mul_one, Real.norm_of_nonneg (by linarith)]), Complex.real_smul, mul_pow,
      ← Complex.ofReal_pow, Complex.re_ofReal_mul, mul_eq_zero, or_iff_right (by positivity)]
    exact (and_iff_right hb).symm

/-- Two curves that cross are not a smoothing, whatever the boundary points are. -/
theorem not_isSmoothing_cross (B : Set ℂ) :
    ¬ IsSmoothing B {z : ℂ | ‖z‖ ≤ 1 ∧ (z.im = 0 ∨ z.re = 0)} := by
  rintro ⟨-, -, -, -, hf, -⟩
  have h0 := hf ((0 : ℝ) : ℂ) (by simp) (by simp)
  have := h0.image_mem_nhdsWithin (f := ((↑) : ℝ → ℂ)) (Module.finrank_self ℝ) isOpen_Ioo
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1) 1) Complex.continuous_ofReal.continuousOn
    Complex.ofReal_injective.injOn fun x hx =>
      ⟨by simpa using (abs_lt.2 hx).le, Or.inl (Complex.ofReal_im x)⟩
  have hc : Tendsto (fun t : ℝ => (t * Complex.I : ℂ)) (𝓝[>] 0)
      (𝓝[{z : ℂ | ‖z‖ ≤ 1 ∧ (z.im = 0 ∨ z.re = 0)}] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ => (t * Complex.I : ℂ) := by fun_prop
      simpa using this.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      exact ⟨by simpa using (abs_of_pos ht.1).trans_le ht.2.le, Or.inr (by simp)⟩
  obtain ⟨t, ⟨x, -, hx⟩, ht⟩ := ((hc.eventually_mem this).and self_mem_nhdsWithin).exists
  have := congrArg Complex.im hx
  simp at this
  exact (ne_of_gt ht) this.symm

/-- A curve that ends inside the disc is not a smoothing, whatever the boundary points are. -/
theorem not_isSmoothing_radius (B : Set ℂ) :
    ¬ IsSmoothing B ((fun x : ℝ => (x : ℂ)) '' Icc 0 1) := by
  rintro ⟨-, -, -, -, hf, -⟩
  have h0 : (0 : ℂ) ∈ (fun x : ℝ => (x : ℂ)) '' Icc 0 1 := ⟨0, by simp, by simp⟩
  have h := (hf 0 h0 (by simp)).image_mem_nhds h0 one_le_two (Module.finrank_self ℝ)
    Complex.continuous_re.continuousOn (by
      rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ h
      simpa using h)
  obtain ⟨t, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, ht⟩ :=
    ((eventually_mem_set.2 (mem_nhdsWithin_of_mem_nhds h)).and
      (self_mem_nhdsWithin (s := Iio (Complex.re 0)))).exists
  exact not_lt.2 hx.1 (by simpa using ht)

/-- **Arcs have two ends**: one point of the circle is not the boundary of a smoothing. -/
theorem not_isSmoothing_singleton (T : Set ℂ) : ¬ IsSmoothing {1} T := fun hT => by
  have h1 : (1 : ℂ) ∈ T := (hT.inter_sphere.superset rfl).1
  rcases isJordanCurve_or_isArc (S := ⟨T, hT⟩) (finite_singleton 1) (by simp) h1 with
    ⟨-, h⟩ | ⟨p, hp, q, hq, hpq, -⟩
  · simpa using h (mem_connectedComponentIn h1)
  · exact hpq (hp.trans hq.symm)

/-- **A smooth smoothing that is radial near the circle** is a smoothing. -/
theorem isSmoothing_of_smooth {T : Set ℂ} (hT : CylinderCobordism.IsSmoothing B T)
    (h : ∀ᶠ r : ℝ in 𝓝[≤] 1, ∀ b ∈ sphere (0 : ℂ) 1, (r • b ∈ T ↔ b ∈ B)) : IsSmoothing B T := by
  obtain ⟨hB, hc, hT1, hT2, hT3⟩ := hT
  refine ⟨hB, hT3 ▸ inter_subset_right, hc, hT1, fun z hz hz1 => ?_, h⟩
  obtain ⟨U, g, hU, hzU, hg, hg', hTU⟩ := hT2 z hz
  obtain ⟨v, -, hv⟩ := hg' z hzU
  refine hasFlatChartAt_of_fderiv_ne_zero Complex.finrank_real_complex
    (hg.contDiffAt.of_le (by simp)) (fun h => hv (by rw [h]; rfl)) ?_
  filter_upwards [hU.mem_nhds hzU, (isOpen_lt continuous_norm continuous_const).mem_nhds hz1]
    with w hw hw1
  have := congr(w ∈ $hTU)
  simp only [mem_inter_iff, hw, and_true, eq_iff_iff] at this
  exact this.trans ⟨fun h => h.2.2, fun h => ⟨hw, mem_closedBall_zero_iff.2 (le_of_lt hw1), h⟩⟩

/-! ### Cobordisms -/

variable {S S' : Smoothing B} {C C' D : Set (ℂ × ℝ)}

/-- A cobordism from `S` to `S'` meets the top disc in `S`, the bottom disc in `S'`, and the wall in
the vertical segments over the boundary points. -/
theorem IsCobordism.boundary (hC : IsCobordism S S' C) :
    (∀ z, (z, (1 : ℝ)) ∈ C ↔ z ∈ S.curve) ∧ (∀ z, (z, (0 : ℝ)) ∈ C ↔ z ∈ S'.curve) ∧
      ∀ b ∈ sphere (0 : ℂ) 1, ∀ t, ((b, t) ∈ C ↔ b ∈ B ∧ t ∈ Icc (0 : ℝ) 1) := by
  refine ⟨hC.top.self_of_nhdsWithin self_mem_Iic, hC.bottom.self_of_nhdsWithin self_mem_Ici,
    fun b hb t => ?_⟩
  have h := hC.wall.self_of_nhdsWithin self_mem_Iic b hb t
  rw [one_smul] at h
  exact ⟨fun h' => ⟨(h (hC.subset_solidCylinder h').2).1 h', (hC.subset_solidCylinder h').2⟩,
    fun h' => (h h'.2).2 h'.1⟩

/-- The surface that a smooth function without critical zeros cuts out of the solid cylinder, if it
is straight near the boundary. -/
theorem isCobordism_zeroSet {F : ℂ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hF' : ∀ p, F p = 0 → fderiv ℝ F p ≠ 0)
    (htop : ∀ᶠ t : ℝ in 𝓝[≤] 1, ∀ z, (‖z‖ ≤ 1 ∧ F (z, t) = 0 ↔ z ∈ S.curve))
    (hbottom : ∀ᶠ t : ℝ in 𝓝[≥] 0, ∀ z, (‖z‖ ≤ 1 ∧ F (z, t) = 0 ↔ z ∈ S'.curve))
    (hwall : ∀ᶠ r : ℝ in 𝓝[≤] 1, ∀ b ∈ sphere (0 : ℂ) 1, ∀ t, (F (r • b, t) = 0 ↔ b ∈ B)) :
    IsCobordism S S' {p | p ∈ solidCylinder ∧ F p = 0} := by
  refine ⟨((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).of_isClosed_subset
    ((isClosed_closedBall.prod isClosed_Icc).inter (isClosed_eq hF.continuous continuous_const))
    fun p hp => hp.1, fun p hp => hp.1, fun p hp hp' => ?_, ?_, ?_, ?_⟩
  · refine hasFlatChartAt_of_fderiv_ne_zero
      (by rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self])
      (hF.contDiffAt.of_le (by simp)) (hF' p hp.2) ?_
    filter_upwards [isOpen_interior.mem_nhds hp'] with q hq
    exact and_iff_right (interior_subset hq)
  · filter_upwards [htop, Icc_mem_nhdsLE zero_lt_one] with t ht ht' z
    rw [← ht z]
    exact and_congr_left' (EmbeddedCob3.mem_solidCylinder.trans (and_iff_left ht'))
  · filter_upwards [hbottom, Icc_mem_nhdsGE zero_lt_one] with t ht ht' z
    rw [← ht z]
    exact and_congr_left' (EmbeddedCob3.mem_solidCylinder.trans (and_iff_left ht'))
  · filter_upwards [hwall, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos)]
      with r hr hr1 hr0 b hb t ht
    refine (and_iff_right (EmbeddedCob3.mem_solidCylinder.2 ⟨?_, ht⟩)).trans (hr b hb t)
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hb, mul_one, Real.norm_of_nonneg (le_of_lt hr0)]
    exact hr1

/-- **The saddle** between the two smoothings of a crossing is a cobordism. -/
theorem isCobordism_saddle {S S' : Smoothing {b : ℂ | ‖b‖ = 1 ∧ (b ^ 2).re = 0}}
    (hS : S.curve = {z : ℂ | ‖z‖ ≤ 1 ∧ crossingFun 1 z = 0})
    (hS' : S'.curve = {z : ℂ | ‖z‖ ≤ 1 ∧ crossingFun (-1) z = 0}) :
    IsCobordism S S' {p | p ∈ solidCylinder ∧ crossingFun (ramp (-1) 1 p.2) p.1 = 0} := by
  refine isCobordism_zeroSet (contDiff_saddleFun _ _)
    (fun p hp => fderiv_saddleFun_ne_zero (neg_ne_zero.2 one_ne_zero) one_ne_zero hp) ?_ ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (a := (2 / 3 : ℝ)) (by norm_num))]
      with t ht z
    rw [ramp_of_ge (le_of_lt ht), hS]
    rfl
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num))]
      with t ht z
    rw [ramp_of_le (le_of_lt ht), hS']
    rfl
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (a := (3 / 4 : ℝ)) (by norm_num))]
      with r hr b hb t
    have hr : 3 / 4 < r := hr
    have hb : ‖b‖ = 1 := mem_sphere_zero_iff_norm.1 hb
    rw [crossingFun_of_lt (by
      rwa [norm_smul, hb, mul_one, Real.norm_of_nonneg (by linarith)]), Complex.real_smul, mul_pow,
      ← Complex.ofReal_pow, Complex.re_ofReal_mul, mul_eq_zero, or_iff_right (by positivity)]
    exact (and_iff_right hb).symm

/-- The function `‖z‖² - φ(t)` has no critical zeros if the function `φ` has none. -/
theorem fderiv_turned_ne_zero {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h : ∀ t, φ t = 0 → deriv φ t ≠ 0) {p : ℂ × ℝ} (hp : ‖p.1‖ ^ 2 - φ p.2 = 0) :
    fderiv ℝ (fun p : ℂ × ℝ => ‖p.1‖ ^ 2 - φ p.2) p ≠ 0 := by
  have hd : Differentiable ℝ fun p : ℂ × ℝ => ‖p.1‖ ^ 2 - φ p.2 :=
    (((contDiff_norm_sq ℝ).comp contDiff_fst).sub (hφ.comp contDiff_snd)).differentiable (by simp)
  obtain ⟨z, t⟩ := p
  dsimp only at hp
  rcases eq_or_ne z 0 with rfl | hz
  · have ht : φ t = 0 := by simpa using hp
    have hs : HasDerivAt (fun s : ℝ => t + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add t
    have hφt : HasDerivAt φ (deriv φ t) (t + 0) := by
      rw [add_zero]
      exact (hφ.differentiable (by simp) t).hasDerivAt
    have e : HasDerivAt (fun s : ℝ => ‖(0 : ℂ)‖ ^ 2 - φ (t + s)) (-(deriv φ t * 1)) 0 :=
      (hφt.comp 0 hs).const_sub _
    simpa using fderiv_ne_zero_of_hasDerivAt (γ := fun s : ℝ => ((0 : ℂ), t + s)) (hd _)
      ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).prodMk hs) e (by simpa using h t ht)
  · have hs : HasDerivAt (fun s : ℝ => (1 + s) ^ 2) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow 2
    have e : (fun s : ℝ => ‖((1 + s : ℝ) : ℂ) * z‖ ^ 2 - φ t) =
        fun s : ℝ => (1 + s) ^ 2 * ‖z‖ ^ 2 - φ t := by
      funext s
      rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    simpa using fderiv_ne_zero_of_hasDerivAt (γ := fun s : ℝ => (((1 + s : ℝ) : ℂ) * z, t)) (hd _)
      ((hasDerivAt_radial z).prodMk (hasDerivAt_const (0 : ℝ) t))
      (e ▸ (hs.mul_const (‖z‖ ^ 2)).sub_const (φ t)) (by positivity)

/-- **A cap** is a cobordism from a round loop to the empty smoothing. -/
theorem isCobordism_cap {S S' : Smoothing ∅} (hS : S.curve = sphere (0 : ℂ) (1 / 2))
    (hS' : S'.curve = ∅) :
    IsCobordism S S' {p | p ∈ solidCylinder ∧ ‖p.1‖ ^ 2 - ramp (-1) (1 / 4) p.2 = 0} := by
  have hφ := contDiff_ramp (-1) (1 / 4)
  refine isCobordism_zeroSet (((contDiff_norm_sq ℝ).comp contDiff_fst).sub (hφ.comp contDiff_snd))
    (fun p hp => fderiv_turned_ne_zero hφ (fun t ht => ?_) hp) ?_ ?_ ?_
  · obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_ramp (by norm_num) (by norm_num) ht
    rwa [hd'.deriv]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (2 / 3 : ℝ) < 1 by norm_num))]
      with t ht z
    rw [ramp_of_ge (le_of_lt ht), hS, mem_sphere_zero_iff_norm]
    have := norm_nonneg z
    exact ⟨fun h => by nlinarith [h.2], fun h => ⟨by linarith, by rw [h]; norm_num⟩⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num))]
      with t ht z
    rw [ramp_of_le (le_of_lt ht), hS']
    exact iff_of_false (fun h => by nlinarith [h.2, sq_nonneg ‖z‖]) (notMem_empty z)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))]
      with s hs b hb t
    have hs : 1 / 2 < s := hs
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hb, mul_one, Real.norm_of_nonneg (by linarith)]
    have h1 : ramp (-1) (1 / 4) t ≤ 1 / 4 := by
      have := Real.smoothTransition.le_one (3 * t - 1)
      unfold ramp
      linarith
    exact iff_of_false (fun h' => by nlinarith) (notMem_empty b)

/-- A compact locally flat surface inside the cylinder is a cobordism between empty smoothings. -/
theorem isCobordism_of_subset_interior {E E' : Smoothing ∅} (hE : E.curve = ∅) (hE' : E'.curve = ∅)
    (hC : IsCompact C) (hC1 : C ⊆ interior solidCylinder) (hf : ∀ p ∈ C, HasFlatChartAt 3 2 C p) :
    IsCobordism E E' C := by
  have hf1 : ∀ {f : ℂ × ℝ → ℝ} {a : ℝ}, Continuous f → (∀ p ∈ C, f p < a) →
      ∃ b < a, ∀ p ∈ C, f p ≤ b := fun {f a} hfc hfa => by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a - 1, by linarith, by simp⟩
    · obtain ⟨p, hp, hpm⟩ := hC.exists_isMaxOn hne hfc.continuousOn
      exact ⟨f p, hfa p hp, fun q hq => hpm hq⟩
  have hin := fun p hp => mem_interior_solidCylinder.1 (hC1 (a := p) hp)
  refine ⟨hC, hC1.trans interior_subset, fun p hp _ => hf p hp, ?_, ?_, ?_⟩
  · obtain ⟨b, hb, h⟩ := hf1 continuous_snd fun p hp => (hin p hp).2.2
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hb)] with t ht z
    rw [hE]
    exact iff_of_false (fun h' => not_lt.2 (h _ h') ht) (notMem_empty z)
  · obtain ⟨b, hb, h⟩ := hf1 (f := fun p => -p.2) (a := 0) (by fun_prop) fun p hp => by
      linarith [(hin p hp).2.1]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (neg_pos.2 hb))] with t ht z
    rw [hE']
    exact iff_of_false (fun h' => by linarith [h _ h', show t < -b from ht]) (notMem_empty z)
  · obtain ⟨b, hb, h⟩ := hf1 (f := fun p => ‖p.1‖) (by fun_prop) fun p hp => (hin p hp).1
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (max_lt hb one_pos))]
      with r hr u hu t ht
    refine iff_of_false (fun h' => ?_) (notMem_empty u)
    have h1 := h _ h'
    have hr0 : 0 < r := (le_max_right _ _).trans_lt hr
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_of_nonneg hr0.le] at h1
    exact not_lt.2 h1 ((le_max_left _ _).trans_lt hr)

/-- **A round sphere** inside the cylinder is a cobordism between empty smoothings. -/
theorem isCobordism_sphere {E E' : Smoothing ∅} (hE : E.curve = ∅) (hE' : E'.curve = ∅) {h r : ℝ}
    (hr : 0 < r) (h0 : r < h) (h1 : r < 1 - h) :
    IsCobordism E E' {p | ‖p.1‖ ^ 2 + (p.2 - h) ^ 2 = r ^ 2} := by
  have hin : {p : ℂ × ℝ | ‖p.1‖ ^ 2 + (p.2 - h) ^ 2 = r ^ 2} ⊆ interior solidCylinder := by
    intro p hp
    have hp : ‖p.1‖ ^ 2 + (p.2 - h) ^ 2 = r ^ 2 := hp
    exact mem_interior_solidCylinder.2 ⟨by nlinarith [sq_nonneg (p.2 - h)],
      by nlinarith [sq_nonneg ‖p.1‖], by nlinarith [sq_nonneg ‖p.1‖]⟩
  have hφ : ContDiff ℝ ∞ fun t : ℝ => r ^ 2 - (t - h) ^ 2 := by fun_prop
  refine isCobordism_of_subset_interior hE hE' (((isCompact_closedBall (0 : ℂ) 1).prod
    isCompact_Icc).of_isClosed_subset (isClosed_eq (by fun_prop) continuous_const)
    (hin.trans interior_subset)) hin fun p hp => hasFlatChartAt_of_fderiv_ne_zero
    (by rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self])
    (f := fun p => ‖p.1‖ ^ 2 - (r ^ 2 - (p.2 - h) ^ 2))
    ((((contDiff_norm_sq ℝ).comp contDiff_fst).sub (hφ.comp contDiff_snd)).contDiffAt.of_le
      (by simp)) (fderiv_turned_ne_zero hφ (fun t ht => ?_) ?_) (.of_forall fun q => ?_)
  · have hd : HasDerivAt (fun t : ℝ => r ^ 2 - (t - h) ^ 2) (-(2 * (t - h))) t := by
      simpa using (((hasDerivAt_id t).sub_const h).fun_pow 2).const_sub (r ^ 2)
    rw [hd.deriv]
    intro h2
    have : t - h = 0 := by linarith
    rw [this] at ht
    nlinarith
  · have hp : ‖p.1‖ ^ 2 + (p.2 - h) ^ 2 = r ^ 2 := hp
    linarith
  · show ‖q.1‖ ^ 2 + (q.2 - h) ^ 2 = r ^ 2 ↔ _
    constructor <;> intro h <;> linarith

/-- A closed surface inside the cylinder may be added to a cobordism. -/
theorem IsCobordism.union {E E' : Smoothing ∅} (hC : IsCobordism S S' C) (hD : IsCobordism E E' D)
    (hE : E.curve = ∅) (hE' : E'.curve = ∅) (hCD : Disjoint C D) : IsCobordism S S' (C ∪ D) := by
  refine ⟨hC.isCompact.union hD.isCompact,
    union_subset hC.subset_solidCylinder hD.subset_solidCylinder, fun p hp hp' => ?_, ?_, ?_, ?_⟩
  · rcases hp with hp | hp
    · refine (hC.isFlat p hp hp').of_inter_eq hD.isCompact.isClosed.isOpen_compl
        (hCD.notMem_of_mem_left hp) ?_
      ext q
      exact and_congr_left fun hq => (or_iff_left hq).symm
    · refine (hD.isFlat p hp hp').of_inter_eq hC.isCompact.isClosed.isOpen_compl
        (hCD.notMem_of_mem_right hp) ?_
      ext q
      exact and_congr_left fun hq => (or_iff_right hq).symm
  · filter_upwards [hC.top, hD.top] with t ht ht' z
    rw [hE] at ht'
    exact (or_iff_left fun h => (ht' z).1 h).trans (ht z)
  · filter_upwards [hC.bottom, hD.bottom] with t ht ht' z
    rw [hE'] at ht'
    exact (or_iff_left fun h => (ht' z).1 h).trans (ht z)
  · filter_upwards [hC.wall, hD.wall] with r hr hr' b hb t ht
    exact (or_iff_left fun h => (hr' b hb t ht).1 h).trans (hr b hb t ht)

/-- A disc inside the cylinder is not a cobordism, for it has an edge. -/
theorem not_isCobordism_disc :
    ¬ IsCobordism S S' {p : ℂ × ℝ | ‖p.1‖ ≤ 1 / 4 ∧ p.2 = 1 / 2} := by
  intro hC
  have h0 : ((1 / 4 : ℂ), (1 / 2 : ℝ)) ∈ {p : ℂ × ℝ | ‖p.1‖ ≤ 1 / 4 ∧ p.2 = 1 / 2} := by
    norm_num
  have h := (hC.isFlat _ h0 (mem_interior_solidCylinder.2 (by norm_num))).image_mem_nhds h0
    (by norm_num) Complex.finrank_real_complex continuous_fst.continuousOn
    fun p hp q hq hpq => Prod.ext hpq (hp.2.trans hq.2.symm)
  have hc : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (1 / 4)) (𝓝 (1 / 4)) := by
    simpa using (Complex.continuous_ofReal.tendsto (1 / 4)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨p, hp, hpt⟩, ht⟩ := ((hc.eventually_mem h).and self_mem_nhdsWithin).exists
  have h1 := hp.1
  rw [hpt, Complex.norm_real] at h1
  exact not_lt.2 ((le_abs_self t).trans h1) ht

/-- Two sheets that cross are not a cobordism: a sphere in the cylinder cannot be added to a curtain
that cuts it. -/
theorem not_isCobordism_cross : ¬ IsCobordism S S' {p : ℂ × ℝ | p ∈ solidCylinder ∧
    (p.1.im = 0 ∨ ‖p.1‖ ^ 2 + (p.2 - 1 / 2) ^ 2 = (1 / 4) ^ 2)} := by
  intro hC
  let f : ℂ → ℂ × ℝ := fun w => (w.re, w.im)
  have hf : Continuous f := by fun_prop
  have hf0 : f (1 / 4 + (1 / 2 : ℝ) * Complex.I) = (1 / 4, 1 / 2) := by
    simp [f]
  have hI : f (1 / 4 + (1 / 2 : ℝ) * Complex.I) ∈ interior solidCylinder := by
    rw [hf0]
    exact mem_interior_solidCylinder.2 (by norm_num)
  have h1 := (hC.isFlat _ ⟨interior_subset hI, Or.inl (by simp [f])⟩ hI).image_mem_nhdsWithin
    Complex.finrank_real_complex (isOpen_interior.preimage hf) hI hf.continuousOn
    (fun a _ b _ hab => Complex.ext (by simpa [f] using congrArg (fun p : ℂ × ℝ => p.1.re) hab)
      (congrArg Prod.snd hab)) fun w hw => ⟨interior_subset hw, Or.inl (by simp [f])⟩
  rw [hf0] at h1
  have hc : Tendsto (fun s : ℝ => (1 / 4 * Complex.exp (s * Complex.I), (1 / 2 : ℝ))) (𝓝[>] 0)
      (𝓝[{p : ℂ × ℝ | p ∈ solidCylinder ∧
        (p.1.im = 0 ∨ ‖p.1‖ ^ 2 + (p.2 - 1 / 2) ^ 2 = (1 / 4) ^ 2)}] (1 / 4, 1 / 2)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun s => ?_⟩
    · have h2 : Continuous fun s : ℝ => (1 / 4 * Complex.exp (s * Complex.I), (1 / 2 : ℝ)) := by
        fun_prop
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    · have h2 : ‖1 / 4 * Complex.exp (s * Complex.I)‖ = 1 / 4 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
        norm_num
      exact ⟨EmbeddedCob3.mem_solidCylinder'.2 (by norm_num [h2]), Or.inr (by norm_num [h2])⟩
  obtain ⟨s, ⟨w, -, hw⟩, hs⟩ :=
    ((hc.eventually_mem h1).and (Ioo_mem_nhdsGT Real.pi_pos)).exists
  have h2 := congrArg (fun p : ℂ × ℝ => p.1.im) hw
  exact (Real.sin_pos_of_mem_Ioo hs).ne' (by simpa [f, Complex.exp_ofReal_mul_I_im] using h2)

/-- **A smooth cobordism that is straight near the boundary** is a cobordism.  (The smooth notion
lists the bottom edge first.) -/
theorem isCobordism_of_smooth (hC : CylinderCobordism.IsCobordism B S'.curve S.curve C)
    (hv : EmbeddedCob3.IsVertical C) (h : ∀ᶠ r : ℝ in 𝓝[≤] 1, ∀ b ∈ sphere (0 : ℂ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1, ((r • b, t) ∈ C ↔ b ∈ B)) : IsCobordism S S' C := by
  obtain ⟨-, -, hc, hsub, hn, h0, h1, -⟩ := hC
  obtain ⟨ε, hε, hv⟩ := hv
  refine ⟨hc, hsub, fun p hp hp' => ?_, ?_, ?_, h⟩
  · obtain ⟨U, g, hU, hpU, hg, hg', hCU⟩ := hn p hp
    obtain ⟨v, -, hv⟩ := hg' p hpU
    refine hasFlatChartAt_of_fderiv_ne_zero
      (by rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self])
      (hg.contDiffAt.of_le (by simp)) (fun h => hv (by rw [h]; rfl)) ?_
    filter_upwards [hU.mem_nhds hpU, isOpen_interior.mem_nhds hp'] with q hq hq'
    have := congr(q ∈ $hCU)
    simp only [mem_inter_iff, hq, and_true, eq_iff_iff] at this
    exact this.trans ⟨fun h => h.2.2, fun h => ⟨hq, interior_subset hq', h⟩⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds
      (show 1 - ε < 1 by linarith))] with t ht ht' z
    exact ((hv z t).2 ht' ht).trans (h1 z)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)]
      with t ht ht' z
    exact ((hv z t).1 ht ht').trans (h0 z)

/-- **A smooth isotopy that fixes the boundary** is an isotopy. -/
theorem isotopic_of_smooth (hC : C ⊆ solidCylinder) (h : CylinderCobordism.Isotopic C C') :
    Isotopic C C' := by
  classical
  obtain ⟨H, G, hH, -, hs, -, rfl⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := hs 1 ⟨zero_le_one, le_rfl⟩
  have hK : IsCompact solidCylinder := (isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc
  have hcont : ContinuousOn (H 1) solidCylinder :=
    hH.continuousOn.comp (f := fun p : ℂ × ℝ => ((1 : ℝ), p)) (by fun_prop)
      fun p hp => ⟨⟨zero_le_one, le_rfl⟩, hp⟩
  have hoff : ∀ p ∉ interior solidCylinder, solidCylinder.piecewise (H 1) id p = p := fun p hp => by
    by_cases hp' : p ∈ solidCylinder
    · rw [piecewise_eq_of_mem _ _ _ hp']
      refine h4 p hp' ?_
      obtain ⟨a, b, c⟩ := EmbeddedCob3.mem_solidCylinder'.1 hp'
      rw [mem_interior_solidCylinder] at hp
      by_contra! hne
      exact hp ⟨a.lt_of_ne hne.1, b.lt_of_ne' hne.2.1, c.lt_of_ne hne.2.2⟩
    · exact piecewise_eq_of_notMem _ _ _ hp'
  have hf : Continuous (solidCylinder.piecewise (H 1) id) :=
    continuous_piecewise (fun p hp => by
      rw [← piecewise_eq_of_mem solidCylinder (H 1) id (hK.isClosed.frontier_subset hp)]
      exact hoff p hp.2) (by rwa [hK.isClosed.closure_eq]) continuousOn_id
  have hb : Function.Bijective (solidCylinder.piecewise (H 1) id) := by
    refine ⟨(injective_piecewise_iff _).2 ⟨LeftInvOn.injOn fun p hp => (h3 p hp).1,
      Function.injective_id.injOn, fun p hp q hq he => hq (by
        rw [← show H 1 p = q from he]
        exact h1 hp)⟩, fun p => ?_⟩
    by_cases hp : p ∈ solidCylinder
    · exact ⟨G 1 p, (piecewise_eq_of_mem _ _ _ (h2 hp)).trans (h3 p hp).2⟩
    · exact ⟨p, piecewise_eq_of_notMem _ _ _ hp⟩
  refine isotopic_iff.2 ⟨(IsHomeomorph.of_eq_off_isCompact hf hb hK fun p hp =>
    piecewise_eq_of_notMem _ _ _ hp).homeomorph, hoff, ?_⟩
  exact image_congr fun p hp => piecewise_eq_of_mem _ _ _ (hC hp)

/-! ### Morphisms -/

/-- **Two round spheres at different heights** are the same morphism. -/
theorem isotopic_sphere : Isotopic {p : ℂ × ℝ | ‖p.1‖ ^ 2 + (p.2 - 1 / 4) ^ 2 = (1 / 8) ^ 2}
    {p : ℂ × ℝ | ‖p.1‖ ^ 2 + (p.2 - 3 / 4) ^ 2 = (1 / 8) ^ 2} := by
  have hS : ∀ h : ℝ, h = 1 / 4 ∨ h = 3 / 4 → IsCobordism emptySmoothing emptySmoothing
      {p | ‖p.1‖ ^ 2 + (p.2 - h) ^ 2 = (1 / 8) ^ 2} := by
    rintro h (rfl | rfl) <;>
      exact isCobordism_sphere rfl rfl (by norm_num) (by norm_num) (by norm_num)
  refine isotopic_of_reparam (φ := fun t => min (5 * t) (min (t + 1 / 2) (1 - (1 - t) / 5)))
    (hS _ (Or.inl rfl)) (hS _ (Or.inr rfl)) (by fun_prop)
    (fun a _ b _ h => min_lt_min (by linarith) (min_lt_min (by linarith) (by linarith)))
    (by norm_num) (by norm_num) fun z t ht => ?_
  have hz := sq_nonneg ‖z‖
  show ‖z‖ ^ 2 + (t - 1 / 4) ^ 2 = (1 / 8) ^ 2 ↔
    ‖z‖ ^ 2 + (min (5 * t) (min (t + 1 / 2) (1 - (1 - t) / 5)) - 3 / 4) ^ 2 = (1 / 8) ^ 2
  rcases lt_or_ge t (1 / 8) with h | h
  · rw [min_eq_left (le_min (by linarith) (by linarith))]
    exact iff_of_false (fun h' => by nlinarith) fun h' => by nlinarith
  rcases lt_or_ge (3 / 8) t with h2 | h2
  · rw [min_eq_right (min_le_of_right_le (by linarith)), min_eq_right (by linarith)]
    exact iff_of_false (fun h' => by nlinarith) fun h' => by nlinarith
  · rw [min_eq_right (min_le_of_left_le (by linarith)), min_eq_left (by linarith),
      show t + 1 / 2 - 3 / 4 = t - 1 / 4 by ring]

/-- An isotopy does not change whether all of a surface can be reached from above the cylinder. -/
theorem Isotopic.subset_closure_iff (h : Isotopic C C') :
    C ⊆ closure (connectedComponentIn Cᶜ (0, 2)) ↔
      C' ⊆ closure (connectedComponentIn C'ᶜ (0, 2)) := by
  obtain ⟨g, hg, rfl⟩ := isotopic_iff.1 h
  have h0 : g (0, 2) = (0, 2) := hg _ fun h => by
    have := (mem_interior_solidCylinder.1 h).2.2
    norm_num at this
  by_cases hC : ((0 : ℂ), (2 : ℝ)) ∈ Cᶜ
  · have h1 := g.image_connectedComponentIn hC
    rw [h0, image_compl_eq g.bijective] at h1
    rw [← h1, ← g.image_closure, image_subset_image_iff g.injective]
  · have hC' : ((0 : ℂ), (2 : ℝ)) ∉ (g '' C)ᶜ := by
      rw [← image_compl_eq g.bijective, ← h0, g.injective.mem_set_image]
      exact hC
    rw [connectedComponentIn_eq_empty hC, connectedComponentIn_eq_empty hC']
    simp

/-- A point of a surface can be reached from above the cylinder if a horizontal ray that starts at
the point does not meet the surface again. -/
theorem mem_closure_of_ray (hC : C ⊆ solidCylinder) {z u : ℂ} {t : ℝ} (hu : ‖u‖ = 1)
    (h : ∀ s : ℝ, 0 < s → (z + s * u, t) ∉ C) :
    (z, t) ∈ closure (connectedComponentIn Cᶜ (0, 2)) := by
  have hray : IsPreconnected ((fun s : ℝ => (z + s * u, t)) '' Ioi 0) :=
    isPreconnected_Ioi.image _ (by fun_prop)
  have hside : IsPreconnected {p : ℂ × ℝ | 1 < (starRingEnd ℂ u * p.1).re} := by
    refine (convex_halfSpace_gt (IsLinearMap.mk (fun p q => ?_) fun c p => ?_) 1).isPreconnected
    · simp [mul_add]
    · simp
      ring
  have habove : IsPreconnected {p : ℂ × ℝ | 1 < p.2} :=
    (convex_halfSpace_gt (IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl) 1).isPreconnected
  have huu : starRingEnd ℂ u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  -- a point of the ray beside the cylinder
  obtain ⟨s, hs, hs1⟩ : ∃ s : ℝ, 0 < s ∧ 1 < (starRingEnd ℂ u * (z + s * u)).re := by
    have e : ∀ s : ℝ, (starRingEnd ℂ u * (z + s * u)).re = (starRingEnd ℂ u * z).re + s := by
      intro s
      rw [mul_add, mul_left_comm, huu, mul_one, Complex.add_re, Complex.ofReal_re]
    refine ⟨1 + |1 - (starRingEnd ℂ u * z).re|, by positivity, ?_⟩
    rw [e]
    linarith [le_abs_self (1 - (starRingEnd ℂ u * z).re)]
  have h1 : IsPreconnected ((fun s : ℝ => (z + s * u, t)) '' Ioi 0 ∪
      ({p : ℂ × ℝ | 1 < (starRingEnd ℂ u * p.1).re} ∪ {p | 1 < p.2})) := by
    refine hray.union (z + s * u, t) (mem_image_of_mem _ hs) (Or.inl hs1) ?_
    refine hside.union (2 * u, 2) ?_ ?_ habove
    · show 1 < (starRingEnd ℂ u * (2 * u)).re
      rw [mul_left_comm, huu]
      norm_num
    · show (1 : ℝ) < 2
      norm_num
  have h2 := h1.subset_connectedComponentIn (x := (0, 2)) (F := Cᶜ)
    (Or.inr (Or.inr (show (1 : ℝ) < 2 by norm_num))) ?_
  · have hc : Tendsto (fun s : ℝ => (z + s * u, t)) (𝓝[>] 0) (𝓝 (z, t)) := by
      have : Continuous fun s : ℝ => (z + s * u, t) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hc ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact h2 (Or.inl (mem_image_of_mem _ hs))
  · rintro p (⟨s, hs, rfl⟩ | hp | hp) hpC
    · exact h s hs hpC
    · have h3 := (EmbeddedCob3.mem_solidCylinder'.1 (hC hpC)).1
      have h4 := (Complex.re_le_norm (starRingEnd ℂ u * p.1))
      rw [norm_mul, RCLike.norm_conj, hu, one_mul] at h4
      exact not_lt.2 (h4.trans h3) hp
    · exact not_lt.2 (EmbeddedCob3.mem_solidCylinder'.1 (hC hpC)).2.2 hp

/-- **Surfaces are embedded**: two spheres, one inside the other, are another morphism than two
spheres one above the other. -/
theorem not_isotopic_nested : ¬ Isotopic
    ({p : ℂ × ℝ | ‖p.1‖ ^ 2 + (p.2 - 1 / 2) ^ 2 = (1 / 4) ^ 2} ∪
      {p | ‖p.1‖ ^ 2 + (p.2 - 1 / 2) ^ 2 = (1 / 8) ^ 2})
    ({p : ℂ × ℝ | ‖p.1‖ ^ 2 + (p.2 - 1 / 4) ^ 2 = (1 / 8) ^ 2} ∪
      {p | ‖p.1‖ ^ 2 + (p.2 - 3 / 4) ^ 2 = (1 / 8) ^ 2}) := by
  intro h
  have h1 := h.subset_closure_iff.2 fun p hp => ?_
  · -- the inner sphere cannot be reached from above the cylinder
    have hG : Continuous fun p : ℂ × ℝ => ‖p.1‖ ^ 2 + (p.2 - 1 / 2) ^ 2 := by fun_prop
    have hm : ((1 / 8 : ℂ), (1 / 2 : ℝ)) ∈
        {p : ℂ × ℝ | ‖p.1‖ ^ 2 + (p.2 - 1 / 2) ^ 2 = (1 / 8) ^ 2} := by
      show ‖(1 / 8 : ℂ)‖ ^ 2 + ((1 / 2 : ℝ) - 1 / 2) ^ 2 = (1 / 8) ^ 2
      norm_num
    have h2 := closure_minimal (t := {p : ℂ × ℝ | (1 / 4) ^ 2 ≤ ‖p.1‖ ^ 2 + (p.2 - 1 / 2) ^ 2})
      (fun p hp => ?_) (isClosed_le continuous_const hG)
      (h1 (Or.inr hm))
    · norm_num at h2
    by_contra hneg
    have hneg : ‖p.1‖ ^ 2 + (p.2 - 1 / 2) ^ 2 < (1 / 4) ^ 2 := not_le.1 hneg
    have h02 := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨p, hp⟩)
    obtain ⟨q, hq, hq'⟩ := (isPreconnected_connectedComponentIn.image _ hG.continuousOn).Icc_subset
      (mem_image_of_mem _ hp) (mem_image_of_mem _ h02)
      (⟨hneg.le, by norm_num⟩ : ((1 / 4) ^ 2 : ℝ) ∈ Icc _ _)
    exact connectedComponentIn_subset _ _ hq (Or.inl hq')
  · -- two spheres one above the other can be reached along horizontal rays
    obtain ⟨z, t⟩ := p
    obtain ⟨u, hu, hz⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ z = ‖z‖ * u := by
      rcases eq_or_ne z 0 with rfl | hz
      · exact ⟨1, norm_one, by simp⟩
      · exact ⟨z / ‖z‖, by simp [hz], (mul_div_cancel₀ z (by simpa using hz)).symm⟩
    have hn : ∀ s : ℝ, 0 < s → ‖z + s * u‖ = ‖z‖ + s := fun s hs => by
      nth_rewrite 1 [hz]
      rw [← add_mul, norm_mul, hu, mul_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have h0 := norm_nonneg z
    refine mem_closure_of_ray (fun q hq => ?_) hu fun s hs h' => ?_
    · rcases hq with hq | hq <;> have hq := (show _ + _ = (1 / 8 : ℝ) ^ 2 from hq) <;>
        exact EmbeddedCob3.mem_solidCylinder'.2 ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rcases hp with hp | hp <;> rcases h' with h' | h' <;>
        have hp := (show _ + _ = (1 / 8 : ℝ) ^ 2 from hp) <;>
        have h' := (show ‖z + s * u‖ ^ 2 + _ = (1 / 8 : ℝ) ^ 2 from h') <;> rw [hn s hs] at h' <;>
        dsimp only at hp h' <;> nlinarith

/-- An isotopy does not change which boundary points of the cylinder lie in one component of the
surface. -/
theorem Isotopic.mem_connectedComponentIn_iff (h : Isotopic C C') {p q : ℂ × ℝ}
    (hp : p ∉ interior solidCylinder) (hq : q ∉ interior solidCylinder) :
    q ∈ connectedComponentIn C p ↔ q ∈ connectedComponentIn C' p := by
  obtain ⟨g, hg, rfl⟩ := isotopic_iff.1 h
  by_cases hpC : p ∈ C
  · have h1 := g.image_connectedComponentIn hpC
    rw [hg p hp] at h1
    rw [← h1, ← hg q hq, g.injective.mem_set_image, hg q hq]
  · rw [connectedComponentIn_eq_empty hpC, connectedComponentIn_eq_empty]
    rwa [← hg p hp, g.injective.mem_set_image]

/-- **A loop is no retract of the empty smoothing**: a cobordism from the loop to the empty
smoothing, followed by one back to the loop, is not the identity of the loop. -/
theorem comp_ne_id {S E : DiskCob3 ∅} (hS : S.curve = sphere (0 : ℂ) (1 / 2)) (hE : E.curve = ∅)
    (f : S ⟶ E) (g : E ⟶ S) : f ≫ g ≠ 𝟙 S := by
  obtain ⟨C, hC, rfl⟩ := exists_eq_homMk f
  obtain ⟨D, hD, rfl⟩ := exists_eq_homMk g
  rw [homMk_comp_homMk, id_eq_homMk, Ne, homMk_eq_homMk]
  intro h
  have hn : (1 / 2 : ℂ) ∈ S.curve := by rw [hS]; simp
  have hout : ∀ t : ℝ, t = 0 ∨ t = 1 → ((1 / 2 : ℂ), t) ∉ interior solidCylinder := by
    rintro t ht h
    have := (mem_interior_solidCylinder.1 h).2
    rcases ht with rfl | rfl <;> simp at this
  have h1 : ((1 / 2 : ℂ), (1 : ℝ)) ∈ connectedComponentIn (EmbeddedCob3.curtain S.curve)
      (1 / 2, 0) :=
    (isPreconnected_singleton.prod isPreconnected_Icc).subset_connectedComponentIn
      (mk_mem_prod (mem_singleton _) (left_mem_Icc.2 zero_le_one))
      (prod_mono (singleton_subset_iff.2 hn) le_rfl)
      (mk_mem_prod (mem_singleton _) (right_mem_Icc.2 zero_le_one))
  rw [← h.mem_connectedComponentIn_iff (hout 0 (Or.inl rfl)) (hout 1 (Or.inr rfl))] at h1
  have h0 : ((1 / 2 : ℂ), (0 : ℝ)) ∈ EmbeddedCob3.stack C D :=
    connectedComponentIn_nonempty_iff.1 ⟨_, h1⟩
  obtain ⟨p, hp, hp'⟩ := (isPreconnected_connectedComponentIn.image Prod.snd
    continuous_snd.continuousOn).Icc_subset (mem_image_of_mem _ (mem_connectedComponentIn h0))
    (mem_image_of_mem _ h1) (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
  have := connectedComponentIn_subset _ _ hp
  obtain ⟨z, t⟩ := p
  obtain rfl : t = 1 / 2 := hp'
  rw [EmbeddedCob3.mem_stack] at this
  norm_num at this
  rcases this with h | h
  · exact (hE ▸ (hD.boundary.1 z).1 h : z ∈ (∅ : Set ℂ))
  · exact (hE ▸ (hC.boundary.2.1 z).1 h : z ∈ (∅ : Set ℂ))

/-- The homeomorphism that turns the disc at height `t` by the angle `π σ(t)`, where `σ` runs from
`0` to `1` between the heights `1 / 3` and `2 / 3`. -/
noncomputable def halfTurn : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) where
  toFun p := (Complex.exp ((Real.pi * ramp 0 1 p.2 : ℝ) * Complex.I) * p.1, p.2)
  invFun p := (Complex.exp (-((Real.pi * ramp 0 1 p.2 : ℝ) * Complex.I)) * p.1, p.2)
  left_inv p := by
    ext1
    · dsimp only
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    · rfl
  right_inv p := by
    ext1
    · dsimp only
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    · rfl
  continuous_toFun := by
    have := (contDiff_ramp 0 1).continuous
    fun_prop
  continuous_invFun := by
    have := (contDiff_ramp 0 1).continuous
    fun_prop

theorem halfTurn_apply (p : ℂ × ℝ) :
    halfTurn p = (Complex.exp ((Real.pi * ramp 0 1 p.2 : ℝ) * Complex.I) * p.1, p.2) :=
  rfl

theorem norm_halfTurn (p : ℂ × ℝ) : ‖(halfTurn p).1‖ = ‖p.1‖ := by
  rw [halfTurn_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem halfTurn_of_le {z : ℂ} {t : ℝ} (ht : t ≤ 1 / 3) : halfTurn (z, t) = (z, t) := by
  rw [halfTurn_apply, ramp_of_le ht]
  simp

theorem halfTurn_of_ge {z : ℂ} {t : ℝ} (ht : 2 / 3 ≤ t) : halfTurn (z, t) = (-z, t) := by
  rw [halfTurn_apply, ramp_of_ge ht, mul_one, Complex.exp_pi_mul_I, neg_one_mul]

/-- **Half a turn**: the curtain over a closed curve that is symmetric about the centre, turned by
half a turn between the two discs, is a cobordism again. -/
theorem isCobordism_halfTurn {S : Smoothing ∅} (hS : ∀ z, -z ∈ S.curve ↔ z ∈ S.curve) :
    IsCobordism S S (halfTurn '' EmbeddedCob3.curtain S.curve) := by
  refine ⟨(isCobordism_curtain S).isCompact.image halfTurn.continuous, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have := EmbeddedCob3.mem_solidCylinder'.1 ((isCobordism_curtain S).subset_solidCylinder hp)
    exact EmbeddedCob3.mem_solidCylinder'.2 (by rwa [norm_halfTurn])
  · rintro _ ⟨p, hp, rfl⟩ hp'
    refine ((isCobordism_curtain S).isFlat p hp ?_).image_homeomorph halfTurn
    rw [mem_interior_solidCylinder, norm_halfTurn] at hp'
    exact mem_interior_solidCylinder.2 hp'
  · filter_upwards [(isCobordism_curtain S).top,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (2 / 3 : ℝ) < 1 by norm_num))] with t ht ht' z
    have h := halfTurn_of_ge (z := -z) (le_of_lt ht')
    rw [neg_neg] at h
    rw [← h, halfTurn.injective.mem_set_image, ht, hS]
  · filter_upwards [(isCobordism_curtain S).bottom,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num))] with t ht ht' z
    have h := halfTurn.injective.mem_set_image (s := EmbeddedCob3.curtain S.curve) (a := (z, t))
    rw [halfTurn_of_le (le_of_lt ht')] at h
    exact h.trans (ht z)
  · filter_upwards [(isCobordism_curtain S).wall] with r hr b hb t ht
    set u := (Real.pi * ramp 0 1 t : ℝ) * Complex.I
    have hb' : Complex.exp (-u) * b ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.1 hb, mul_one,
        show -u = (-(Real.pi * ramp 0 1 t) : ℝ) * Complex.I by simp [u],
        Complex.norm_exp_ofReal_mul_I]
    have e : halfTurn (r • (Complex.exp (-u) * b), t) = (r • b, t) := by
      rw [halfTurn_apply]
      dsimp only
      rw [mul_smul_comm, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    rw [← e, halfTurn.injective.mem_set_image, hr _ hb' t ht]
    exact iff_of_false (notMem_empty _) (notMem_empty _)

/-- **Isotopies fix the boundary.**  A homeomorphism of the cylinder carries the identity of two
loops side by side to a cobordism of these loops with themselves that is not the identity: it
interchanges the loops. -/
theorem homMk_halfTurn_ne_id {S : DiskCob3 ∅}
    (hS : S.curve = {z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ 2 - 1 / 4‖ ^ 2 - 1 / 64 = 0}) :
    halfTurn '' solidCylinder = solidCylinder ∧
      ∃ hC : IsCobordism S S (halfTurn '' EmbeddedCob3.curtain S.curve), homMk _ hC ≠ 𝟙 S := by
  refine ⟨?_, isCobordism_halfTurn fun z => by rw [hS]; simp, fun h => ?_⟩
  · ext p
    obtain ⟨q, rfl⟩ := halfTurn.surjective p
    rw [halfTurn.injective.mem_set_image, EmbeddedCob3.mem_solidCylinder',
      EmbeddedCob3.mem_solidCylinder', norm_halfTurn]
    rfl
  rw [id_eq_homMk, homMk_eq_homMk] at h
  -- a point of the right loop
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 < b ∧ b ^ 2 = 3 / 8 :=
    ⟨√(3 / 8), by positivity, Real.sq_sqrt (by norm_num)⟩
  have hbS : (b : ℂ) ∈ S.curve := by
    rw [hS]
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg hb0.le]
      nlinarith
    · rw [← Complex.ofReal_pow, hb]
      norm_num
  have hout : ∀ z : ℂ, ∀ t : ℝ, t = 0 ∨ t = 1 → (z, t) ∉ interior solidCylinder := by
    rintro z t ht h
    have := (mem_interior_solidCylinder.1 h).2
    rcases ht with rfl | rfl <;> simp at this
  have h1 : (-(b : ℂ), (1 : ℝ)) ∈
      connectedComponentIn (halfTurn '' EmbeddedCob3.curtain S.curve) (b, 0) := by
    have h2 := ((isPreconnected_singleton (x := (b : ℂ))).prod (isPreconnected_Icc (a := (0 : ℝ))
      (b := 1))).image halfTurn halfTurn.continuous.continuousOn
    refine h2.subset_connectedComponentIn ?_ (image_mono (prod_mono (singleton_subset_iff.2 hbS)
      le_rfl)) ?_
    · exact ⟨(b, 0), ⟨rfl, by simp⟩, halfTurn_of_le (by norm_num)⟩
    · exact ⟨(b, 1), ⟨rfl, by simp⟩, halfTurn_of_ge (by norm_num)⟩
  rw [h.mem_connectedComponentIn_iff (hout _ 0 (Or.inl rfl)) (hout _ 1 (Or.inr rfl))] at h1
  -- the curtain does not join the two loops
  have h0 : ((b : ℂ), (0 : ℝ)) ∈ EmbeddedCob3.curtain S.curve :=
    connectedComponentIn_nonempty_iff.1 ⟨_, h1⟩
  obtain ⟨p, hp, hp'⟩ := (isPreconnected_connectedComponentIn.image (fun p : ℂ × ℝ => p.1.re)
    (by fun_prop)).Icc_subset (mem_image_of_mem _ h1)
    (mem_image_of_mem _ (mem_connectedComponentIn h0))
    (⟨by simpa using hb0.le, by simpa using hb0.le⟩ : (0 : ℝ) ∈ Icc _ _)
  have hpS := (connectedComponentIn_subset _ _ hp).1
  rw [hS] at hpS
  have h3 : p.1 = p.1.im * Complex.I := Complex.ext (by simpa using hp') (by simp)
  have h4 : p.1 ^ 2 - 1 / 4 = ((-(p.1.im ^ 2) - 1 / 4 : ℝ) : ℂ) := by
    rw [h3, mul_pow, Complex.I_sq]
    push_cast
    simp
  have h5 := hpS.2
  rw [h4, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h5
  nlinarith [sq_nonneg p.1.im]

end DiskCob3

end BarNatan
