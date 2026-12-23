/-
Local planarity of the example ribbons.
-/
import Canon.Lemmas.Knot.LocallyPlanar
import Canon.Topology.Knot.KnottedTrivalentGraph.Sanity
import Canon.Topology.Knot.KnottedTrivalentGraph.Widening.ExampleSquareRings
import Canon.Topology.Knot.KnottedTrivalentGraph.Widening.ExampleThetaOperations
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The example ribbons are locally planar

The ribbons of the examples of knotted trivalent graphs lie on the surface of a cube, on a square
tube, on the zero slice of a thickened annulus, or on a Möbius band; each of these is locally
planar.  For the Möbius band the charts are given explicitly, and with them the thickened band is
a ribbon graph, `Knot.KTG.moebiusGraph`.
-/

open Set Metric Topology

namespace Knot.KTG

/-! ### The zero slice of a thickened annulus -/

/-- The zero slice of the thickened annulus `(ℝ × AddCircle 3) × ℝ` is locally planar. -/
theorem isLocallyPlanar_annulusSlice :
    IsLocallyPlanar {p : (ℝ × AddCircle (3 : ℝ)) × ℝ | p.2 = 0} := by
  rintro ⟨⟨x, θ⟩, z⟩ -
  have := KTGOperationPairs.fact_three_pos
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective θ
  set c := ((AddCircle.openPartialHomeomorphCoe (3 : ℝ) (a - 1)).symm) with hc
  refine ⟨((OpenPartialHomeomorph.refl ℝ).prod c).prod (OpenPartialHomeomorph.refl ℝ),
    ⟨⟨mem_univ _, ?_⟩, mem_univ _⟩, fun y hy => hy.2⟩
  show (a : AddCircle (3 : ℝ)) ∈ ({((a - 1 : ℝ) : AddCircle (3 : ℝ))}ᶜ : Set (AddCircle (3 : ℝ)))
  intro h
  have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (3 : ℝ)) (a := a - 1)
    ⟨by linarith, by linarith⟩ ⟨le_refl _, by linarith⟩).1 h
  linarith

/-! ### The square tube -/

/-- The square tube `SquareCylinder.cyl · · 1` is locally planar. -/
theorem isLocallyPlanar_range_cyl :
    IsLocallyPlanar (range fun q : ℝ × ℝ => SquareCylinder.cyl q.1 q.2 1) := by
  refine (isLocallyPlanar_squareTube.image
    (Homeomorph.addRight (((0, 1 / 2), -1) : (ℝ × ℝ) × ℝ)).isOpenEmbedding).mono ?_
  rintro _ ⟨⟨x, θ⟩, rfl⟩
  refine ⟨((x, (SquareCylinder.Q θ).1), (SquareCylinder.Q θ).2), ?_, ?_⟩
  · have h := SquareCylinder.norm_Q θ
    rwa [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h
  · simp [SquareCylinder.cyl, add_comm]

/-! ### The Möbius band -/

/-- The radius of the point `(t, s, u)` of the thickened Möbius band. -/
noncomputable def moebiusRadius (q : (ℝ × ℝ) × ℝ) : ℝ :=
  3 + q.1.2 * Real.cos (Real.pi * q.1.1) - q.2 * Real.sin (Real.pi * q.1.1)

/-- The thickened Möbius band, the map `RibbonTrivalentGraph.mobius`, is a product of its radius
and a point of the unit circle, beside its height. -/
theorem mobius_apply (q : (ℝ × ℝ) × ℝ) :
    RibbonTrivalentGraph.mobius q =
      ((moebiusRadius q : ℂ) * Complex.exp (((2 * Real.pi * q.1.1 : ℝ) : ℂ) * Complex.I),
        q.1.2 * Real.sin (Real.pi * q.1.1) + q.2 * Real.cos (Real.pi * q.1.1)) :=
  rfl

/-- The thickened Möbius band is continuous. -/
theorem continuous_mobius : Continuous RibbonTrivalentGraph.mobius := by
  unfold RibbonTrivalentGraph.mobius
  fun_prop

/-- The thickened Möbius band closes up after one turn, both of its other coordinates changing
sign. -/
theorem mobius_add_one (t s u : ℝ) :
    RibbonTrivalentGraph.mobius ((t + 1, s), u) = RibbonTrivalentGraph.mobius ((t, -s), -u) := by
  have h1 : Real.pi * (t + 1) = Real.pi * t + Real.pi := by ring
  have h2 : ((2 * Real.pi * (t + 1) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
  simp only [mobius_apply, moebiusRadius, h1, h2, Real.cos_add_pi, Real.sin_add_pi,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Prod.mk.injEq]
  exact ⟨by push_cast; ring, by ring⟩

/-- The angle coordinate of the chart of the thickened Möbius band round the turn `t₀`. -/
noncomputable def moebiusTurn (t₀ : ℝ) (w : ℂ) : ℝ :=
  t₀ + Complex.arg (w * Complex.exp (((-(2 * Real.pi * t₀) : ℝ) : ℂ) * Complex.I)) / (2 * Real.pi)

/-- The angle coordinate of a point at the turn `t`, for `t` less than half a turn from `t₀`,
is `t`. -/
theorem moebiusTurn_mul_exp {t₀ t r : ℝ} (hr : 0 < r) (ht : t - t₀ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    moebiusTurn t₀ ((r : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)) = t := by
  have hπ := Real.pi_pos
  have e : (r : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-(2 * Real.pi * t₀) : ℝ) : ℂ) * Complex.I) =
      (r : ℂ) * (Real.cos (2 * Real.pi * (t - t₀)) + Real.sin (2 * Real.pi * (t - t₀)) * Complex.I) := by
    rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      show 2 * Real.pi * t + -(2 * Real.pi * t₀) = 2 * Real.pi * (t - t₀) by ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [moebiusTurn, e, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.arg_mul_cos_add_sin_mul_I hr ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩]
  field_simp
  ring

/-- The chart of the thickened Möbius band round the turn `t₀`: its source is space without the
half plane opposite to the turn `t₀`, and its inverse is the thickened Möbius band. -/
noncomputable def moebiusChart (t₀ : ℝ) : OpenPartialHomeomorph (ℂ × ℝ) ((ℝ × ℝ) × ℝ) where
  toFun p := ((moebiusTurn t₀ p.1,
      (‖p.1‖ - 3) * Real.cos (Real.pi * moebiusTurn t₀ p.1) +
        p.2 * Real.sin (Real.pi * moebiusTurn t₀ p.1)),
    -(‖p.1‖ - 3) * Real.sin (Real.pi * moebiusTurn t₀ p.1) +
      p.2 * Real.cos (Real.pi * moebiusTurn t₀ p.1))
  invFun := RibbonTrivalentGraph.mobius
  source := {p | p.1 * Complex.exp (((-(2 * Real.pi * t₀) : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane}
  target := {q | q.1.1 - t₀ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ 0 < moebiusRadius q}
  map_source' := by
    rintro ⟨w, h⟩ hw
    have hπ := Real.pi_pos
    obtain ⟨ha, hne⟩ := Complex.mem_slitPlane_iff_arg.1 hw
    have hw0 : w ≠ 0 := fun e => hne (by simp [e])
    have h1 := Complex.neg_pi_lt_arg
      (w * Complex.exp (((-(2 * Real.pi * t₀) : ℝ) : ℂ) * Complex.I))
    have h2 := lt_of_le_of_ne (Complex.arg_le_pi _) ha
    refine ⟨?_, ?_⟩
    · simp only [moebiusTurn, add_sub_cancel_left]
      exact ⟨by rw [lt_div_iff₀ (by positivity)]; linarith,
        by rw [div_lt_iff₀ (by positivity)]; linarith⟩
    · have e : moebiusRadius ((moebiusTurn t₀ w, (‖w‖ - 3) * Real.cos (Real.pi * moebiusTurn t₀ w) +
          h * Real.sin (Real.pi * moebiusTurn t₀ w)),
          -(‖w‖ - 3) * Real.sin (Real.pi * moebiusTurn t₀ w) +
            h * Real.cos (Real.pi * moebiusTurn t₀ w)) = ‖w‖ := by
        simp only [moebiusRadius]
        linear_combination (‖w‖ - 3) * Real.sin_sq_add_cos_sq (Real.pi * moebiusTurn t₀ w)
      rw [e]
      exact norm_pos_iff.2 hw0
  map_target' := by
    rintro ⟨⟨t, s⟩, u⟩ ⟨ht, hr⟩
    have hπ := Real.pi_pos
    show _ ∈ Complex.slitPlane
    rw [mobius_apply, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      show 2 * Real.pi * t + -(2 * Real.pi * t₀) = 2 * Real.pi * (t - t₀) by ring,
      Complex.exp_mul_I, Complex.mem_slitPlane_iff_arg,
      Complex.arg_mul_cos_add_sin_mul_I hr ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩]
    refine ⟨by nlinarith [ht.2], mul_ne_zero (by exact_mod_cast hr.ne') ?_⟩
    rw [← Complex.exp_mul_I]
    exact Complex.exp_ne_zero _
  left_inv' := by
    rintro ⟨w, h⟩ -
    set t := moebiusTurn t₀ w with ht
    have e : moebiusRadius ((t, (‖w‖ - 3) * Real.cos (Real.pi * t) + h * Real.sin (Real.pi * t)),
        -(‖w‖ - 3) * Real.sin (Real.pi * t) + h * Real.cos (Real.pi * t)) = ‖w‖ := by
      simp only [moebiusRadius]
      linear_combination (‖w‖ - 3) * Real.sin_sq_add_cos_sq (Real.pi * t)
    have hnorm : ‖w * Complex.exp (((-(2 * Real.pi * t₀) : ℝ) : ℂ) * Complex.I)‖ = ‖w‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have harg := Complex.norm_mul_exp_arg_mul_I
      (w * Complex.exp (((-(2 * Real.pi * t₀) : ℝ) : ℂ) * Complex.I))
    rw [hnorm] at harg
    rw [mobius_apply, e]
    refine Prod.ext ?_ ?_
    · show (‖w‖ : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) = w
      have e2 : ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I =
          (Complex.arg (w * Complex.exp (((-(2 * Real.pi * t₀) : ℝ) : ℂ) * Complex.I)) : ℂ) *
            Complex.I + ((2 * Real.pi * t₀ : ℝ) : ℂ) * Complex.I := by
        rw [← add_mul, ← Complex.ofReal_add]
        congr 2
        rw [ht, moebiusTurn]
        field_simp
        ring
      rw [e2, Complex.exp_add, ← mul_assoc, harg, mul_assoc, ← Complex.exp_add, ← add_mul,
        ← Complex.ofReal_add, neg_add_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        mul_one]
    · show _ * Real.sin (Real.pi * t) + _ * Real.cos (Real.pi * t) = h
      linear_combination h * Real.sin_sq_add_cos_sq (Real.pi * t)
  right_inv' := by
    rintro ⟨⟨t, s⟩, u⟩ ⟨ht, hr⟩
    have hn : ‖(moebiusRadius ((t, s), u) : ℂ) *
        Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)‖ = moebiusRadius ((t, s), u) := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
    rw [mobius_apply]
    simp only [moebiusTurn_mul_exp hr ht, hn]
    simp only [moebiusRadius]
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · linear_combination s * Real.sin_sq_add_cos_sq (Real.pi * t)
    · linear_combination u * Real.sin_sq_add_cos_sq (Real.pi * t)
  open_source := Complex.isOpen_slitPlane.preimage (by fun_prop)
  open_target := by
    have h1 : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.1 - t₀ := by fun_prop
    have h2 : Continuous moebiusRadius := by unfold moebiusRadius; fun_prop
    exact (isOpen_Ioo.preimage h1).inter (isOpen_lt continuous_const h2)
  continuousOn_toFun := by
    have hturn : ContinuousOn (fun p : ℂ × ℝ => moebiusTurn t₀ p.1)
        {p | p.1 * Complex.exp (((-(2 * Real.pi * t₀) : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane} := by
      refine continuousOn_const.add (ContinuousOn.div_const ?_ _)
      exact continuousOn_of_forall_continuousAt fun p hp =>
        (Complex.continuousAt_arg hp).comp (f := fun p : ℂ × ℝ =>
          p.1 * Complex.exp (((-(2 * Real.pi * t₀) : ℝ) : ℂ) * Complex.I)) (by fun_prop)
    have hn : ContinuousOn (fun p : ℂ × ℝ => ‖p.1‖ - 3)
        {p | p.1 * Complex.exp (((-(2 * Real.pi * t₀) : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane} := by
      fun_prop
    have hc := Real.continuous_cos.comp_continuousOn (continuousOn_const (c := Real.pi) |>.mul hturn)
    have hs := Real.continuous_sin.comp_continuousOn (continuousOn_const (c := Real.pi) |>.mul hturn)
    exact (hturn.prodMk ((hn.mul hc).add (continuousOn_snd.mul hs))).prodMk
      ((hn.neg.mul hs).add (continuousOn_snd.mul hc))
  continuousOn_invFun := continuous_mobius.continuousOn

/-- The radius of the thickened Möbius band is positive on the strip of width `2` and height
`2`. -/
theorem moebiusRadius_pos {q : (ℝ × ℝ) × ℝ} (hs : q.1.2 ∈ Icc (-1 : ℝ) 1)
    (hu : q.2 ∈ Icc (-1 : ℝ) 1) : 0 < moebiusRadius q := by
  have h1 : |q.1.2 * Real.cos (Real.pi * q.1.1)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_le.2 hs) (abs_nonneg _) (Real.abs_cos_le_one _)
  have h2 : |q.2 * Real.sin (Real.pi * q.1.1)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_le.2 hu) (abs_nonneg _) (Real.abs_sin_le_one _)
  rw [moebiusRadius]
  linarith [abs_le.1 h1, abs_le.1 h2]

/-- The thickened Möbius band is injective on one turn. -/
theorem mobius_injOn :
    InjOn RibbonTrivalentGraph.mobius ((Ico 0 1 ×ˢ Icc (-1) 1) ×ˢ Icc (-1) 1) := by
  rintro q ⟨⟨ht, hs⟩, hu⟩ q' ⟨⟨ht', hs'⟩, hu'⟩ h
  exact (moebiusChart ((q.1.1 + q'.1.1) / 2)).symm.injOn
    ⟨⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩, moebiusRadius_pos hs hu⟩
    ⟨⟨by linarith [ht'.1, ht.2], by linarith [ht'.2, ht.1]⟩, moebiusRadius_pos hs' hu'⟩ h

/-- The Möbius band as a ribbon graph in space: no vertices, and one closed band which closes
up with a half turn. -/
noncomputable def moebiusGraph : RibbonTrivalentGraph (ℂ × ℝ) where
  nV := 0
  nE := 0
  nC := 1
  ends p := p.1.elim0
  card_ends v := v.elim0
  disc := Fin.elim0
  band := Fin.elim0
  ring _ q := RibbonTrivalentGraph.mobius (q, 0)
  twist _ := -1
  continuousOn_disc v := v.elim0
  continuousOn_band i := i.elim0
  continuous_ring _ := continuous_mobius.comp (by fun_prop)
  ring_periodic _ t s := by simp [mobius_add_one]
  band_end i := i.elim0
  injOn_end := by
    rintro ⟨⟨i, _⟩, _⟩
    exact i.elim0
  injOn := by
    rintro ⟨c, q⟩ hq ⟨c', q'⟩ hq' h
    rcases c with v | i | j
    · exact v.elim0
    · exact i.elim0
    rcases c' with v | i | j'
    · exact v.elim0
    · exact i.elim0
    obtain rfl := Subsingleton.elim j j'
    have := mobius_injOn (x₁ := (q, 0)) (x₂ := (q', 0)) ⟨hq, by norm_num⟩ ⟨hq', by norm_num⟩ h
    rw [(Prod.mk.inj this).1]
  tame := ⟨Fin.elim0, Fin.elim0, fun _ => RibbonTrivalentGraph.mobius, fun v => v.elim0,
    fun i => i.elim0, fun _ => continuous_mobius,
    fun _ t s u => by simp [mobius_add_one], fun v => v.elim0, fun i => i.elim0,
    fun _ _ => rfl, by
      rintro ⟨c, q⟩ hq ⟨c', q'⟩ hq' h
      rcases c with v | i | j
      · exact v.elim0
      · exact i.elim0
      rcases c' with v | i | j'
      · exact v.elim0
      · exact i.elim0
      obtain rfl := Subsingleton.elim j j'
      have e : q = q' := mobius_injOn hq hq' h
      rw [e]⟩

/-- The Möbius band is locally planar. -/
theorem isLocallyPlanar_moebiusGraph : IsLocallyPlanar moebiusGraph.ribbon := by
  intro x hx
  obtain ⟨t₀, s₀, hs₀, rfl⟩ : ∃ t s, s ∈ Icc (-1 : ℝ) 1 ∧
      RibbonTrivalentGraph.mobius ((t, s), 0) = x := by
    rcases hx with (hx | hx) | hx
    · obtain ⟨v, -⟩ := mem_iUnion.1 hx
      exact v.elim0
    · obtain ⟨i, -⟩ := mem_iUnion.1 hx
      exact i.elim0
    · obtain ⟨j, ⟨t, s⟩, ⟨-, hs⟩, rfl⟩ := mem_iUnion.1 hx
      exact ⟨t, s, hs, rfl⟩
  refine ⟨moebiusChart t₀, (moebiusChart t₀).map_target (x := ((t₀, s₀), 0))
    ⟨by norm_num, moebiusRadius_pos hs₀ (by norm_num)⟩, ?_⟩
  rintro y ⟨-, hy⟩
  rcases hy with (hy | hy) | hy
  · obtain ⟨v, -⟩ := mem_iUnion.1 hy
    exact v.elim0
  · obtain ⟨i, -⟩ := mem_iUnion.1 hy
    exact i.elim0
  obtain ⟨j, ⟨t, s⟩, ⟨-, hs⟩, rfl⟩ := mem_iUnion.1 hy
  show (moebiusChart t₀ (RibbonTrivalentGraph.mobius ((t, s), 0))).2 = 0
  have hr := moebiusRadius_pos (q := ((t, s), 0)) hs (by norm_num)
  set τ := moebiusTurn t₀ (RibbonTrivalentGraph.mobius ((t, s), 0)).1 with hτ
  show -(‖(RibbonTrivalentGraph.mobius ((t, s), 0)).1‖ - 3) * Real.sin (Real.pi * τ) +
    (RibbonTrivalentGraph.mobius ((t, s), 0)).2 * Real.cos (Real.pi * τ) = 0
  obtain ⟨k, hk⟩ : ∃ k : ℤ, τ = t + k := by
    have hπ := Real.pi_pos
    rw [hτ, moebiusTurn, mobius_apply]
    dsimp only
    rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      show 2 * Real.pi * t + -(2 * Real.pi * t₀) = 2 * Real.pi * (t - t₀) by ring,
      Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]
    refine ⟨-toIocDiv Real.two_pi_pos (-Real.pi) (2 * Real.pi * (t - t₀)), ?_⟩
    rw [← self_sub_toIocDiv_zsmul, zsmul_eq_mul]
    push_cast
    field_simp
    ring
  rw [mobius_apply, hk]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr.le]
  simp only [moebiusRadius, zero_mul, add_zero, sub_zero]
  rw [show Real.pi * (t + k) = Real.pi * t + k * Real.pi by ring, Real.sin_add_int_mul_pi,
    Real.cos_add_int_mul_pi]
  ring

end Knot.KTG
