import Canon.Lemmas.DiscEmbedding.Good.TraceFilling
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# Discs with prescribed collar made of a planar surface and given discs

A circle in an open set `U`, with a collar `c`, whose class is in the normal closure of the rims
of discs `q i`, bounds a continuous disc equal to `c` near its boundary, which outside finitely
many holes lies in `U` and on each hole is one of the discs in a smooth chart.

## Main results

* `DiscEmbedding.exists_planarDisc`: the disc.
-/

open Set Metric Function FundamentalGroup Topology
open scoped ContDiff unitInterval Topology

noncomputable section

namespace DiscEmbedding

/-- The nearest point of the unit square. -/
def squareClamp (z : ℂ) : ℂ := ⟨max 0 (min 1 z.re), max 0 (min 1 z.im)⟩

theorem continuous_squareClamp : Continuous squareClamp := by
  rw [show squareClamp = fun z : ℂ => ((max 0 (min 1 z.re) : ℝ) : ℂ) +
    ((max 0 (min 1 z.im) : ℝ) : ℂ) * Complex.I from
    funext fun z => (Complex.re_add_im (squareClamp z)).symm]
  fun_prop

theorem squareClamp_mem (z : ℂ) : squareClamp z ∈ fillSquare :=
  ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem squareClamp_eq_self {z : ℂ} (hz : z ∈ fillSquare) : squareClamp z = z := by
  apply Complex.ext <;> simp [squareClamp, hz.1.1, hz.1.2, hz.2.1, hz.2.2]

theorem squareClamp_notMem {z : ℂ} (hz : z ∉ fillInterior) : squareClamp z ∉ fillInterior := by
  rintro ⟨⟨h1, h2⟩, h3, h4⟩
  simp only [squareClamp, lt_max_iff, lt_self_iff_false, false_or, lt_min_iff, max_lt_iff,
    min_lt_iff] at h1 h2 h3 h4
  exact hz ⟨⟨h1.2, h2.2⟩, h3.2, h4.2⟩

/-- The direction of a point of the plane, `1` at the origin. -/
def radialDirection (x : ℂ) : Circle :=
  if h : x = 0 then 1 else ⟨(‖x‖⁻¹ : ℝ) • x, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)])⟩

theorem coe_radialDirection {x : ℂ} (hx : x ≠ 0) : (radialDirection x : ℂ) = (‖x‖⁻¹ : ℝ) • x := by
  simp [radialDirection, hx]

theorem continuousOn_radialDirection : ContinuousOn radialDirection {x | x ≠ 0} := by
  refine (IsInducing.subtypeVal (t := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)).continuousOn_iff.2 ?_
  refine ContinuousOn.congr ?_ fun x hx => coe_radialDirection hx
  exact (continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 hx).smul continuousOn_id

theorem radialDirection_mul {ρ : ℝ} (hρ : 0 < ρ) (z : Circle) :
    radialDirection ((ρ : ℂ) * z) = z := by
  refine Subtype.ext ?_
  rw [coe_radialDirection (mul_ne_zero (by exact_mod_cast hρ.ne') (Circle.coe_ne_zero z)), norm_mul,
    Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hρ.ne', Complex.ofReal_one, one_mul]

theorem norm_mul_radialDirection {x : ℂ} (hx : x ≠ 0) : (‖x‖ : ℂ) * radialDirection x = x := by
  rw [coe_radialDirection hx, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), Complex.ofReal_one, one_mul]

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {U : Set M} {q : ι → ℂ → M} {δ : ℝ}

/-- **The planar disc.** A circle in `U` with collar `c`, killed in `U` by the rims of the discs
`q i`, bounds a disc with that collar which off finitely many holes in the disc of radius `1 / 2`
lies in `U` and on the holes is given by the discs. -/
theorem exists_planarDisc (hq : ∀ i, ContinuousOn (q i) (closedBall 0 1)) (hδ : 0 < δ)
    (hcollar : ∀ i, ∀ x : ℂ, 1 - δ < ‖x‖ → ‖x‖ ≤ 1 → q i x ∈ U) {c : ℝ × ℝ → M}
    (hc : Continuous c) (hper : ∀ s ρ, c (s + 1, ρ) = c (s, ρ)) (hU : IsOpen U)
    (hcU : ∀ s, c (s, 0) ∈ U) {γ : C(Circle, ↥U)}
    (hγ : ∀ s : ℝ, (γ (Circle.exp (2 * Real.pi * s)) : M) = c (s, 0)) (old : ι → C(Circle, ↥U))
    (hold : ∀ i (s : ℝ), (old i (Circle.exp (2 * Real.pi * s)) : M) =
      q i (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)))
    {y : ↥U} {g : FundamentalGroup (↥U) y} (hg : RepresentsLoop g γ)
    (hmem : g ∈ Subgroup.normalClosure {a | ∃ i, RepresentsLoop a (old i)}) :
    ∃ (f : ℂ → M) (ε : ℝ) (κ : Type) (_ : Finite κ) (h : κ → Hole ι),
      0 < ε ∧ ε < 1 / 4 ∧ Continuous f ∧
      (∀ s ρ : ℝ, |ρ| ≤ ε → f (((1 - ρ : ℝ) : ℂ) * Circle.exp (2 * Real.pi * s)) = c (s, ρ)) ∧
      (∀ k, (h k).IsGood ∧ (h k).region ⊆ ball 0 (1 / 2)) ∧
      (Pairwise fun k l => Disjoint (h k).region (h l).region) ∧
      (∀ k, ∀ x ∈ (h k).region, f x = q (h k).index ((h k).chart x)) ∧
      ∀ x, (∀ k, x ∉ (h k).core δ) → f x ∈ U := by
  classical
  obtain ⟨p, ℓ, rfl, hp, hℓγ⟩ := representsLoop_iff_exists_homotopic.1 hg
  obtain ⟨F, κ, _, h, hF⟩ := isFilled_of_mem_normalClosure hq hδ hcollar old hold hmem
  -- a thin collar inside `U`
  obtain ⟨ε, hε, hε4, hεU⟩ : ∃ ε, 0 < ε ∧ ε < 1 / 4 ∧ ∀ s ρ : ℝ, |ρ| ≤ ε → c (s, ρ) ∈ U := by
    obtain ⟨V, W, -, hW, hIV, h0W, hVW⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
      (b := 1)) (isCompact_singleton (x := (0 : ℝ))) (hU.preimage hc) fun z ⟨_, hz⟩ => by
        rw [mem_preimage, show z = (z.1, (0 : ℝ)) from Prod.ext rfl hz]; exact hcU _
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW 0 (h0W rfl)
    refine ⟨min (r / 2) (1 / 8), lt_min (half_pos hr) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun s ρ hρ => ?_⟩
    have hfr : c (s, ρ) = c (Int.fract s, ρ) := by
      have hper' : Periodic (fun t => c (t, ρ)) 1 := fun t => hper t ρ
      rw [Int.fract]
      simpa using (hper'.sub_int_mul_eq ⌊s⌋ (x := s)).symm
    rw [hfr]
    refine hVW ⟨hIV ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hrW ?_⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact (hρ.trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  obtain ⟨K, hK⟩ := exists_cylinder_of_square
    ⟨fun z : I × I => (⟨c ((z.2 : ℝ), (2 * (z.1 : ℝ) - 1) * ε), hεU _ _ (by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_left hε.le
        (abs_le.2 ⟨by linarith [z.1.2.1], by linarith [z.1.2.2]⟩))⟩ : ↥U), by fun_prop⟩
    fun s => Subtype.ext (by simpa using (hper 0 _).symm)
  -- the filling, extended over the plane
  set A := affineRescale (1 / 2) 4 (1 / 2) 4
  have hAc : Continuous A := (contDiff_affineRescale _ _ _ _).continuous
  set inner : ℂ → M := fun x => F (squareClamp (A x))
  have hinnerc : Continuous inner :=
    hF.continuousOn.comp_continuous (continuous_squareClamp.comp hAc) fun x => squareClamp_mem _
  have hinnerU : ∀ x, (∀ k, x ∉ ((h k).comap (1 / 2) 4 (1 / 2) 4).core δ) → inner x ∈ U :=
    fun x hx => hF.mem _ (squareClamp_mem _) fun k hk => by
      by_cases hA : A x ∈ fillInterior
      · exact hx k (by rwa [squareClamp_eq_self (fillInterior_subset hA)] at hk)
      · exact squareClamp_notMem hA (hF.region_subset k hk.1)
  have hbig : ∀ z : Circle, A ((1 / 2 : ℝ) * (z : ℂ)) ∉ fillInterior := fun z ⟨⟨h1, h2⟩, h3, h4⟩ => by
    have hn : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe z
      rw [Complex.normSq_apply] at this
      linarith
    simp only [A, affineRescale_re, affineRescale_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      at h1 h2 h3 h4
    nlinarith
  have hrimU : ∀ z : Circle, inner ((1 / 2 : ℝ) * (z : ℂ)) ∈ U := fun z =>
    hinnerU _ fun k hk => hbig z (hF.region_subset k hk.1)
  set γ₀ : C(Circle, ↥U) := ⟨fun z => ⟨inner ((1 / 2 : ℝ) * (z : ℂ)), hrimU z⟩,
    (hinnerc.comp (by fun_prop)).subtype_mk _⟩
  -- on the circle the filling runs along the lower edge
  set k : ℝ → ℝ := fun t => if t ≤ 1 / 2 then 0 else
    max 0 (min 1 (1 / 2 + 2 * Real.cos (2 * Real.pi * t))) with hkdef
  have hkc : Continuous k := by
    refine Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const
      fun t ht => ?_
    rw [show t = 1 / 2 from ht]
    norm_num [show 2 * Real.pi * (1 / 2) = Real.pi by ring]
  have hval : ∀ t : I, γ₀ (Circle.exp (2 * Real.pi * t)) = p.extend (k t) := fun t => by
    refine Subtype.ext ?_
    show F (squareClamp (A _)) = _
    set θ := 2 * Real.pi * (t : ℝ) with hθ
    have hA : A ((1 / 2 : ℝ) * (Circle.exp θ : ℂ)) =
        ⟨1 / 2 + 2 * Real.cos θ, 1 / 2 + 2 * Real.sin θ⟩ := by
      rw [Circle.coe_exp]
      refine Complex.ext ?_ ?_
      · simp only [A, affineRescale_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; ring
      · simp only [A, affineRescale_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]; ring
    have hsq := Real.cos_sq_add_sin_sq θ
    rw [hA]
    set w := squareClamp ⟨1 / 2 + 2 * Real.cos θ, 1 / 2 + 2 * Real.sin θ⟩ with hw
    have hy : ∀ r, r = 0 ∨ r = 1 → (p.extend r : M) = (y : M) := fun r hr => by
      rcases hr with rfl | rfl <;> simp
    by_cases hlow : 1 / 2 + 2 * Real.sin θ ≤ 0
    · have ht : ¬ (t : ℝ) ≤ 1 / 2 := fun ht => by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ θ by rw [hθ]; exact mul_nonneg Real.two_pi_pos.le t.2.1)
          (show θ ≤ Real.pi by rw [hθ]; nlinarith [Real.pi_pos])
        linarith
      rw [show k t = max 0 (min 1 (1 / 2 + 2 * Real.cos θ)) by rw [hkdef]; exact if_neg ht,
        show w = ((max 0 (min 1 (1 / 2 + 2 * Real.cos θ)) : ℝ) : ℂ) from Complex.ext rfl (by
          rw [hw, squareClamp, Complex.ofReal_im]
          show max 0 (min 1 (1 / 2 + 2 * Real.sin θ)) = 0
          rw [min_eq_right (hlow.trans zero_le_one), max_eq_left hlow])]
      exact hF.bottom _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    · have hside : w.re = 0 ∨ w.re = 1 ∨ w.im = 1 := by
        rcases le_or_gt 1 (1 / 2 + 2 * Real.sin θ) with h1 | h1
        · exact .inr (.inr (show max 0 (min 1 (1 / 2 + 2 * Real.sin θ)) = 1 by
            rw [min_eq_left h1, max_eq_right zero_le_one]))
        rcases le_or_gt (Real.cos θ) 0 with hc' | hc'
        · have : 1 / 2 + 2 * Real.cos θ ≤ 0 := by nlinarith
          exact .inl (show max 0 (min 1 (1 / 2 + 2 * Real.cos θ)) = 0 by
            rw [min_eq_right (this.trans zero_le_one), max_eq_left this])
        · have : 1 ≤ 1 / 2 + 2 * Real.cos θ := by nlinarith
          exact .inr (.inl (show max 0 (min 1 (1 / 2 + 2 * Real.cos θ)) = 1 by
            rw [min_eq_left this, max_eq_right zero_le_one]))
      rw [hF.sides _ (squareClamp_mem _) hside, hy]
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · exact .inl (by rw [hkdef]; exact if_pos ht)
      · simp only [hkdef, if_neg ht, ← hθ]
        have hlow' := not_le.1 hlow
        have hθπ : Real.pi ≤ θ := by rw [hθ]; nlinarith [Real.pi_pos, not_le.1 ht]
        have hsin : Real.sin θ ≤ 0 := by
          rw [← Real.sin_sub_two_pi]
          exact Real.sin_nonpos_of_nonpos_of_neg_pi_le
            (by rw [hθ]; nlinarith [t.2.2, Real.pi_pos]) (by linarith)
        rcases le_or_gt (Real.cos θ) 0 with hc' | hc'
        · have : 1 / 2 + 2 * Real.cos θ ≤ 0 := by nlinarith
          exact .inl (by rw [min_eq_right (this.trans zero_le_one), max_eq_left this])
        · have : 1 ≤ 1 / 2 + 2 * Real.cos θ := by nlinarith
          exact .inr (by rw [min_eq_left this, max_eq_right zero_le_one])
  have hk0 : k 0 = 0 := by norm_num [hkdef]
  have hk1 : k 1 = 1 := by norm_num [hkdef]
  have hγ₀ℓ : γ₀.Homotopic ℓ := by
    refine homotopic_of_square ⟨fun z : I × I =>
      p.extend ((1 - (z.1 : ℝ)) * k z.2 + (z.1 : ℝ) * z.2), by fun_prop⟩ (fun s => ?_)
      (fun t => ?_) fun t => ?_
    · simp [hk0, hk1]
    · rw [hval]; simp
    · rw [show ℓ (Circle.exp (2 * Real.pi * t)) = p t from (hp t).symm]
      simp [Path.extend_apply _ t.2]
  set γ₁ : C(Circle, ↥U) := K.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  have hmid : ∀ z : Circle, K (⟨1 / 2, by constructor <;> norm_num⟩, z) = γ z := fun z => by
    obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    rw [hK]
    refine Subtype.ext ?_
    simp [hγ]
  have hγγ₁ : γ.Homotopic γ₁ := by
    refine ⟨{ toFun := fun z : I × Circle =>
                K (⟨(1 + (z.1 : ℝ)) / 2, by constructor <;> linarith [z.1.2.1, z.1.2.2]⟩, z.2)
              continuous_toFun := by fun_prop
              map_zero_left := fun z => by simpa using hmid z
              map_one_left := fun z => by
                show K _ = K (1, z)
                congr 2
                exact Subtype.ext (by norm_num) }⟩
  obtain ⟨Φ⟩ := (hγ₀ℓ.trans hℓγ).trans hγγ₁
  -- the disc
  set outer : ℂ → M := fun x => if ‖x‖ ≤ 3 / 4
    then (Φ (Set.projIcc 0 1 zero_le_one (4 * (‖x‖ - 1 / 2)), radialDirection x) : M)
    else K (Set.projIcc 0 1 zero_le_one ((1 + (1 - ‖x‖) / ε) / 2), radialDirection x)
  have hdir : ∀ {s : Set ℂ}, (∀ x ∈ s, 1 / 2 ≤ ‖x‖) → ContinuousOn radialDirection s := fun hs =>
    continuousOn_radialDirection.mono fun x hx h0 => by
      have := hs x hx
      rw [h0, norm_zero] at this
      linarith
  have houterc : ContinuousOn outer {x | 1 / 2 ≤ ‖x‖} := by
    refine continuousOn_ite_le continuous_norm _ ?_ ?_ fun x hx he => ?_
    · exact (continuous_subtype_val.comp Φ.continuous).comp_continuousOn
        ((Continuous.continuousOn (by fun_prop)).prodMk (hdir fun x hx => hx.1))
    · exact (continuous_subtype_val.comp K.continuous).comp_continuousOn
        ((Continuous.continuousOn (by fun_prop)).prodMk (hdir fun x hx => hx.1))
    · rw [he, Set.projIcc_of_right_le _ (show (1 : ℝ) ≤ 4 * (3 / 4 - 1 / 2) by norm_num),
        Set.projIcc_of_right_le _ (show (1 : ℝ) ≤ (1 + (1 - 3 / 4) / ε) / 2 by
          have : 1 ≤ (1 - 3 / 4) / ε := by rw [le_div_iff₀ hε]; linarith
          linarith)]
      exact congrArg Subtype.val (Φ.map_one_left _)
  refine ⟨fun x => if ‖x‖ ≤ 1 / 2 then inner x else outer x, ε, κ, ‹_›,
    fun j => (h j).comap (1 / 2) 4 (1 / 2) 4, hε, hε4, ?_, fun s ρ hρ => ?_, fun j => ?_,
    fun j l hjl => (hF.disjoint hjl).preimage _, fun j x hx => ?_, fun x hx => ?_⟩
  · rw [← continuousOn_univ]
    refine continuousOn_ite_le continuous_norm _ hinnerc.continuousOn
      (houterc.mono fun x hx => hx.2) fun x _ he => ?_
    have hx0 : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at he; norm_num at he
    have hxe : x = ((1 / 2 : ℝ) : ℂ) * radialDirection x := by
      conv_lhs => rw [← norm_mul_radialDirection hx0, he]
    simp only [outer, he]
    norm_num
    rw [show inner x = (γ₀ (radialDirection x) : M) from congrArg inner hxe]
  · have hρ' := abs_le.1 hρ
    have hpos : (0 : ℝ) < 1 - ρ := by linarith
    have hn : ‖((1 - ρ : ℝ) : ℂ) * Circle.exp (2 * Real.pi * s)‖ = 1 - ρ := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    simp only [outer, hn, radialDirection_mul hpos, if_neg (show ¬ (1 - ρ ≤ 1 / 2) by linarith),
      if_neg (show ¬ (1 - ρ ≤ 3 / 4) by linarith)]
    have hu : (1 + (1 - (1 - ρ)) / ε) / 2 ∈ Icc (0 : ℝ) 1 := by
      rw [sub_sub_cancel]
      have h1 : -1 ≤ ρ / ε := by rw [le_div_iff₀ hε]; linarith
      have h2 : ρ / ε ≤ 1 := by rw [div_le_one hε]; linarith
      constructor <;> linarith
    rw [Set.projIcc_of_mem _ hu, show Circle.exp (2 * Real.pi * s) =
      Circle.exp (2 * Real.pi * (⟨Int.fract s, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ : I)) by
        rw [Circle.exp_eq_exp]; exact ⟨⌊s⌋, by
          show _ = 2 * Real.pi * Int.fract s + _
          rw [Int.fract]; ring⟩, hK]
    show c (Int.fract s, _) = c (s, ρ)
    have hper' : Periodic (fun t => c (t, ρ)) 1 := fun t => hper t ρ
    rw [show (2 * ((1 + (1 - (1 - ρ)) / ε) / 2) - 1) * ε = ρ by field_simp; ring]
    exact (congrArg (fun t => c (t, ρ)) (by rw [Int.fract, mul_one])).trans
      (hper'.sub_int_mul_eq ⌊s⌋ (x := s))
  · refine ⟨(hF.good j).comap (by norm_num) (by norm_num), fun x hx => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF.region_subset j hx
    simp only [affineRescale_re, affineRescale_im] at h1 h2 h3 h4
    rw [mem_ball_zero_iff]
    calc ‖x‖ ≤ |x.re| + |x.im| := Complex.norm_le_abs_re_add_abs_im x
      _ < 1 / 8 + 1 / 8 := add_lt_add (abs_lt.2 ⟨by linarith, by linarith⟩)
          (abs_lt.2 ⟨by linarith, by linarith⟩)
      _ ≤ 1 / 2 := by norm_num
  · have hAx : A x ∈ fillInterior := hF.region_subset j hx
    have hsmall : ‖x‖ ≤ 1 / 2 := by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hAx
      simp only [A, affineRescale_re, affineRescale_im] at h1 h2 h3 h4
      calc ‖x‖ ≤ |x.re| + |x.im| := Complex.norm_le_abs_re_add_abs_im x
        _ ≤ 1 / 8 + 1 / 8 := add_le_add (abs_le.2 ⟨by linarith, by linarith⟩)
            (abs_le.2 ⟨by linarith, by linarith⟩)
        _ ≤ 1 / 2 := by norm_num
    simp only [if_pos hsmall, inner, squareClamp_eq_self (fillInterior_subset hAx)]
    exact hF.eq_disc j _ hx
  · simp only [outer]
    split_ifs
    exacts [hinnerU x hx, (Φ _).2, (K _).2]

end DiscEmbedding
