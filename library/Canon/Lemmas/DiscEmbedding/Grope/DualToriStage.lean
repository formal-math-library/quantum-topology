import Canon.Lemmas.DiscEmbedding.Grope.DualToriCircles
import Canon.Lemmas.DiscEmbedding.Grope.StageSet

/-!
# Dual tori of the children of a stage

A disc attached along one line of a torus of a stage meets the normal circle tori over a parallel
of the dual line once, in its collar. When the two pushed loops are null-homotopic this gives dual
tori for all discs attached along parallel lines of different tori, and for the stages made from
such discs, whatever else has been built away from the parallels of the dual lines.

## Main results

* `DiscEmbedding.exists_dualTori_of_grid`: dual tori from framed tori in `X`.
* `DiscEmbedding.TubedDiscs.exists_dualToriOf`: dual tori of the children of tubed discs, or of
  the stages made from them.
-/

open Set Metric Function Complex Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A tube with its fibres rescaled is a tube. -/
theorem IsTube.smul_fibre {Λ : AddSubgroup ℂ} {R : ℂ × ℂ → M} (h : IsTube J Λ R) {u : ℂ}
    (hu : u ≠ 0) : IsTube J Λ fun p => R (p.1, u * p.2) := by
  refine isTube_comp (φ := fun p => (p.1, u * p.2)) isOpen_univ h.contMDiff.contMDiffOn
    (fun p _ => h.bijective_mfderiv p) (fun p _ => h.mem_interior p)
    (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)) (fun p => ?_) (fun _ => mem_univ _)
    fun p q => ?_
  · refine ⟨(ContinuousLinearMap.fst ℝ ℂ ℂ).prod (u • ContinuousLinearMap.snd ℝ ℂ ℂ), ?_,
      (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
    · exact hasFDerivAt_fst.prodMk
        (((u • ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt).congr_of_eventuallyEq
          (.of_forall fun q => by simp))
    · simp [Prod.ext_iff, hu] at hv
      exact Prod.ext hv.1 hv.2
  · rw [h.eq_iff]
    simp [hu]

/-- In a neighbourhood of a framed circle lie all thin enough tubes of it. -/
theorem IsTube.eventually_mem {C : ℂ × ℂ → M} (h : IsTube J circlePeriods C) {U : Set M}
    (hU : IsOpen U) (hCU : ∀ s : ℝ, C (s, 0) ∈ U) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ → C (z, w) ∈ U := by
  obtain ⟨δ₀, hδ₀, hmem⟩ := h.exists_circle_mem hU hCU
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hδ₀)] with δ hδ z w hz hw
  exact hmem z w (hz.trans hδ) (hw.trans hδ)

/-- A point of the line through `c + x * a` along `b` lies on the line through `c` along `a` only
over a whole turn. -/
theorem exists_int_of_sub_mem_gaussLattice {a b : ℂ} (hab : a = 1 ∧ b = I ∨ a = I ∧ b = 1)
    {c : ℂ} {x t r s : ℝ}
    (h : c + a * s - (c + x * a + b * (t + r * I)) ∈ gaussLattice) : ∃ n : ℤ, t = n := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 h
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hab
  · simp at hn
    exact ⟨-n, by push_cast; linarith⟩
  · simp at hm
    exact ⟨-m, by push_cast; linarith⟩

/-- **Dual tori from framed tori in `X`.** The disc `k` leaves the torus `R k` from the line
through `c` along `a`; near the parallel through `c + x * a` of the dual line the set `X` is that
torus, and the loops pushed off this parallel are null-homotopic off `X`. -/
theorem exists_dualTori_of_grid [T2Space M] {κ : Type*} [Finite κ] {X : Set M}
    {D : PlumbedDiscs J M κ} {S : κ → Set M} {O : Set M} (R : κ → ℂ × ℂ → M) (hR : ∀ k, IsTube J gaussLattice (R k))
    (hdisj : ∀ i k, i ≠ k → ∀ z z' : ℂ, R i (z, 0) ≠ R k (z', 0))
    {a b : ℂ} (hab : a = 1 ∧ b = I ∨ a = I ∧ b = 1) (c : ℂ) (x : ℝ)
    (hflat : ∀ k, ∃ F : Set M, IsClosed F ∧ X ⊆ range (fun z => R k (z, 0)) ∪ F ∧
      ∀ s : ℝ, R k (c + x * a + b * s, 0) ∉ F)
    (hin : ∃ δ > (0 : ℝ), ∀ k, ∀ (s : ℝ) (e : ℂ), ‖e‖ < δ → R k (c + x * a + b * s + e, 0) ∈ X)
    (hX : ∀ j y, ‖y‖ ≤ 1 → D.toFun j (y, 0) ∈ S j → ∀ k (s : ℝ),
      D.toFun j (y, 0) = R k (c + x * a + b * s, 0) → ‖y‖ = 1)
    (hSc : ∀ j, IsClosed (S j)) (hSO : ∀ j, S j ⊆ D.disc j ∪ O)
    (hSD : ∀ j, ∃ δ > (0 : ℝ), ∀ y : ℂ, 1 - δ ≤ ‖y‖ → ‖y‖ ≤ 1 → D.toFun j (y, 0) ∈ S j)
    (hcollar : ∀ k, ∃ η, D.HasCollar k (gridCircle (R k) c a η))
    (hfst : ∀ k, ∀ ε₀ > (0 : ℝ), ∃ ε ∈ Ioo 0 ε₀, IsNullIn (J.interior M \ X)
      (circleTorus (gridCircle (R k) (c + x * a) b (1 / 4)) ε) (I / 2) 1 0)
    (hsnd : ∀ k, ∀ ε₀ > (0 : ℝ), ∃ ε ∈ Ioo 0 ε₀, IsNullIn (J.interior M \ X)
      (circleTorus (gridCircle (R k) (c + x * a) b (1 / 4)) ε) (1 / 2) I 0)
    (hO : IsClosed O) (hOline : ∀ k (s : ℝ), R k (c + x * a + b * s, 0) ∉ O) :
    ∃ T : DualToriOf J X S, ∀ k p, T.torus k p ∉ O := by
  classical
  have hb : b = 1 ∨ b = I := by obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := hab <;> simp
  choose γ hγ hSD using hSD
  set C : κ → ℂ × ℂ → M := fun k => gridCircle (R k) (c + x * a) b (1 / 4) with hC_def
  have hC : ∀ k, IsTube J circlePeriods (C k) := fun k =>
    (hR k).gridCircle _ hb (by norm_num) (by norm_num)
  set off : ℝ → ℝ := fun t => OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) t with hoff
  have hCeq : ∀ k z w, C k (z, w) = R k (c + x * a + b * (z.re + off z.im * I), w) := fun k z w =>
    rfl
  have hoff0 : off 0 = 0 := by simp [hoff]
  have hline : ∀ k (s : ℝ), C k (s, 0) = R k (c + x * a + b * s, 0) := fun k s => by
    simp [hCeq, hoff0]
  obtain ⟨δ₁, hδ₁, hin⟩ := hin
  have hcompact : ∀ k, IsCompact (range fun s : ℝ => C k (s, 0)) := fun k => by
    have : range (fun s : ℝ => C k (s, 0)) = (fun s : ℝ => C k (s, 0)) '' Icc 0 1 := by
      refine Subset.antisymm ?_ (image_subset_range _ _)
      rintro _ ⟨s, rfl⟩
      refine ⟨Int.fract s, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      have := (hC k).apply_add (mem_circlePeriods.2 ⟨⌊s⌋, rfl⟩) ((Int.fract s : ℝ) : ℂ) 0
      rw [show ((Int.fract s : ℝ) : ℂ) + (⌊s⌋ : ℂ) = s from
        Complex.ext (by simp) (by simp)] at this
      exact this.symm
    rw [this]
    exact isCompact_Icc.image ((hC k).contMDiff.continuous.comp (by fun_prop))
  have h_ne : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i k, i ≠ k → ∀ z w z' w' : ℂ,
      |z.im| < δ → ‖w‖ < δ → |z'.im| < δ → ‖w'‖ < δ → C i (z, w) ≠ C k (z', w') := by
    refine eventually_all.2 fun i => eventually_all.2 fun k => ?_
    by_cases hik : i = k
    · exact .of_forall fun δ h => absurd hik h
    obtain ⟨U, V, hU, hV, hiU, hkV, hUV⟩ :=
      SeparatedNhds.of_isCompact_isCompact (hcompact i) (hcompact k) (by
        rw [disjoint_left]
        rintro _ ⟨s, rfl⟩ ⟨s', he⟩
        simp only [hline] at he
        exact hdisj i k hik _ _ he.symm)
    filter_upwards [(hC i).eventually_mem hU fun s => hiU (mem_range_self s),
      (hC k).eventually_mem hV fun s => hkV (mem_range_self s)] with δ h1 h2 _ z w z' w' hz hw
      hz' hw' he
    exact disjoint_left.1 hUV (h1 z w hz hw) (he ▸ h2 z' w' hz' hw')
  have h_flat : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ →
      (C k (z, w) ∈ X ↔ w = 0) := by
    refine eventually_all.2 fun k => ?_
    obtain ⟨F, hF, hXF, hkF⟩ := hflat k
    have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t : ℝ, |t| < δ → ‖b * (off t * I)‖ < δ₁ := by
      have hoffc : Continuous off :=
        (OpenPartialHomeomorph.contDiff_univBall (n := 0)).continuous
      have hc : Continuous fun t : ℝ => b * (off t * I) := by fun_prop
      obtain ⟨r, hr, hr'⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0)) δ₁ hδ₁
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hr)] with δ hδ t ht
      simpa [hoff0] using hr' (x := t) (by simpa using ht.trans hδ)
    filter_upwards [(hC k).eventually_mem hF.isOpen_compl (fun s => by
      simpa [hline] using hkF s), hsmall] with δ h1 h2 z w hz hw
    constructor
    · intro hm
      obtain ⟨y, hy⟩ | h := hXF hm
      · rw [hCeq] at hy
        exact ((((hR k).eq_iff _ _).1 hy).1).symm
      · exact absurd h (h1 z w hz hw)
    · rintro rfl
      rw [hCeq, mul_add, ← add_assoc]
      exact hin k z.re _ (h2 z.im hz)
  -- the collar of a disc
  choose η hη using hcollar
  choose δc hδc hcol using hη
  have hcollar : ∀ k (s ρ : ℝ), |ρ| < δc k → D.toFun k
      ((1 - ρ : ℝ) * exp ((2 * Real.pi * s : ℝ) * I), 0) = R k (c + a * s, (ρ : ℂ)) := by
    intro k s ρ hρ
    refine (hcol k s ρ 0 hρ (by simpa using hδc k)).trans ?_
    have h0 : OpenPartialHomeomorph.univBall (0 : ℝ) (η k) 0 = 0 := by simp
    simp only [gridCircle, zero_re, zero_im, h0, ofReal_zero, zero_mul, add_zero]
    congr 1
  have hrim : ∀ k y, ‖y‖ = 1 → ∃ z, D.toFun k (y, 0) = R k (z, 0) := fun k y hy => by
    refine ⟨c + a * ((arg y / (2 * Real.pi) : ℝ)), ?_⟩
    have h := hcollar k (arg y / (2 * Real.pi)) 0 (by simpa using hδc k)
    rw [show (2 * Real.pi * (arg y / (2 * Real.pi)) : ℝ) = arg y by field_simp] at h
    have h' := Complex.norm_mul_exp_arg_mul_I y
    simp [hy] at h'
    simpa [h'] using h
  have hdiscs : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k j, ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ →
      C k (z, w) ∉ O → C k (z, w) ∈ S j → k = j ∧ (∃ n : ℤ, z.re = n) ∧ w.im = 0 ∧ 0 ≤ w.re := by
    refine eventually_all.2 fun k => eventually_all.2 fun j => ?_
    set r : ℝ := if k = j then 1 - min (δc k) (1 / 2) / 2 else 1 with hr
    have hr1 : r ≤ 1 := by
      rw [hr]
      split_ifs <;> [linarith [lt_min (hδc k) one_half_pos]; rfl]
    have hK : IsClosed ((fun y => D.toFun j (y, 0)) '' closedBall 0 r ∩ S j) := by
      refine IsClosed.inter ?_ (hSc j)
      exact ((isCompact_closedBall 0 r).image_of_continuousOn
        ((D.contMDiffOn j).continuousOn.comp (by fun_prop) fun y hy =>
          ⟨closedBall_subset_ball (hr1.trans_lt one_lt_two) hy,
            by simpa using D.radius_pos⟩)).isClosed
    have havoid : ∀ s : ℝ,
        C k (s, 0) ∈ ((fun y => D.toFun j (y, 0)) '' closedBall 0 r ∩ S j)ᶜ := by
      rintro s ⟨⟨y, hy, he⟩, heS⟩
      have hy1 : ‖y‖ ≤ 1 := (mem_closedBall_zero_iff.1 hy).trans hr1
      have he' : D.toFun j (y, 0) = C k (s, 0) := he
      have hy' : ‖y‖ = 1 := hX j y hy1 (he' ▸ heS) k s (he'.trans (hline k s))
      by_cases hkj : k = j
      · have := mem_closedBall_zero_iff.1 hy
        rw [hr, if_pos hkj] at this
        linarith [lt_min (hδc k) one_half_pos]
      · obtain ⟨z', hz'⟩ := hrim j y hy'
        exact hdisj k j hkj _ _ ((hline k s).symm.trans (he.symm.trans hz'))
    filter_upwards [(hC k).eventually_mem hK.isOpen_compl havoid]
      with δ h1 z w hz hw hno hm
    obtain ⟨y, hy, he⟩ := (hSO j hm).resolve_right hno
    have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
    have hyr : r < ‖y‖ := not_le.1 fun hle =>
      h1 z w hz hw ⟨⟨y, mem_closedBall_zero_iff.2 hle, he⟩, hm⟩
    obtain rfl : k = j := by
      by_contra hne
      simp only [hr, if_neg hne] at hyr
      linarith
    rw [hr, if_pos rfl] at hyr
    have hρ : |1 - ‖y‖| < δc k := by
      rw [abs_of_nonneg (by linarith)]
      linarith [min_le_left (δc k) (1 / 2)]
    have h := hcollar k (arg y / (2 * Real.pi)) (1 - ‖y‖) hρ
    rw [show (2 * Real.pi * (arg y / (2 * Real.pi)) : ℝ) = arg y by field_simp,
      show (1 - (1 - ‖y‖) : ℝ) = ‖y‖ by ring, Complex.norm_mul_exp_arg_mul_I] at h
    obtain ⟨h2, h3⟩ := ((hR k).eq_iff _ _).1 ((hCeq k z w).symm.trans (he.symm.trans h))
    dsimp only at h2 h3
    exact ⟨rfl, exists_int_of_sub_mem_gaussLattice hab h3, by simp [h2], by simp [h2]; linarith⟩
  have hdmin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, δ < min (min (δc k) (γ k)) (1 / 2) :=
    eventually_all.2 fun k =>
      nhdsWithin_le_nhds (eventually_lt_nhds (lt_min (lt_min (hδc k) (hγ k)) one_half_pos))
  have hmiss : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ → C k (z, w) ∉ O :=
    eventually_all.2 fun k => (hC k).eventually_mem hO.isOpen_compl fun s => by
      simpa [hline] using hOline k s
  obtain ⟨δ, ⟨⟨⟨⟨hne, hflat'⟩, hdisc⟩, hdm⟩, hmiss⟩, hδ⟩ :=
    ((((h_ne.and h_flat).and hdiscs).and hdmin).and hmiss |>.and self_mem_nhdsWithin).exists
  refine (exists_dualTori_of_circles C hC hδ hne hflat'
    (fun k j z w hz hw => hdisc k j z w hz hw (hmiss k z w hz hw)) (fun k t ρ _ hρ hρδ => ?_)
    (fun k => hfst k δ hδ) fun k => hsnd k δ hδ).imp fun T hT k p => by
      obtain ⟨z, w, he, hz, hw⟩ := hT k p
      exact he ▸ hmiss k z w hz hw
  have hρ' : |ρ| < δc k := by
    rw [abs_of_pos hρ]
    linarith [hdm k, min_le_left (min (δc k) (γ k)) (1 / 2), min_le_left (δc k) (γ k)]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, c + x * a + b * ((off t : ℝ) * I) = c + a * s := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hab
    · exact ⟨x - off t, by push_cast; linear_combination (off t : ℂ) * I_mul_I⟩
    · exact ⟨x + off t, by push_cast; ring⟩
  have hρ2 := hdm k
  rw [lt_min_iff, lt_min_iff] at hρ2
  have hn : ‖((1 - ρ : ℝ) : ℂ) * exp ((2 * Real.pi * s : ℝ) * I)‖ = 1 - ρ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg (by linarith)]
  convert hSD k _ (by rw [hn]; linarith) (by rw [hn]; linarith) using 1
  rw [hcollar k s ρ hρ', hCeq]
  simp [← hs]

namespace TubedDiscs

variable {ι : Type*}

/-- The parallel through `(1 + i) / 2 - a / 4` of the middle line along `b` keeps a quarter from
the lattice. -/
theorem quarter_le_norm_parallel_sub {a b : ℂ} (hab : a = 1 ∧ b = I ∨ a = I ∧ b = 1) (s : ℝ)
    {l : ℂ} (hl : l ∈ gaussLattice) :
    (1 : ℝ) / 4 ≤ ‖(1 + I) / 2 + (-(1 / 4) : ℝ) * a + b * s - l‖ := by
  set p₀ : ℂ := (1 + I) / 2 + (-(1 / 4) : ℝ) * a
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
  have key : ∀ k : ℤ, (1 : ℝ) / 4 ≤ |1 / 4 - (k : ℝ)| := fun k => by
    rcases le_or_gt k 0 with h | h
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hab
  · refine le_trans ?_ (abs_re_le_norm _)
    rw [show (p₀ + I * (s : ℂ) - l).re = 1 / 4 - (m : ℝ) by simp [p₀, hm]; norm_num]
    exact key m
  · refine le_trans ?_ (abs_im_le_norm _)
    rw [show (p₀ + 1 * (s : ℂ) - l).im = 1 / 4 - (n : ℝ) by simp [p₀, hn]; norm_num]
    exact key n

/-- Along such a parallel on the torus of a pair, the stages and a set off it are that torus alone:
everything else lies in a closed set off the parallel. -/
theorem exists_closed_parallel [T2Space M] [Finite ι] (T : TubedDiscs J M ι) {Z : Set M}
    (hZ : IsClosed Z) {pq : (ι × ℂ) × (ι × ℂ)} (hpq : pq ∈ T.pairs) {a b : ℂ}
    (hab : a = 1 ∧ b = I ∨ a = I ∧ b = 1)
    (hline : ∀ s : ℝ, T.torus pq ((1 + I) / 2 + (-(1 / 4) : ℝ) * a + b * s, 0) ∉ Z) :
    ∃ S : Set M, IsClosed S ∧ Z ∪ ⋃ i, T.stage i ⊆ range (fun z => T.torus pq (z, 0)) ∪ S ∧
      ∀ s : ℝ, T.torus pq ((1 + I) / 2 + (-(1 / 4) : ℝ) * a + b * s, 0) ∉ S := by
  classical
  set p₀ : ℂ := (1 + I) / 2 + (-(1 / 4) : ℝ) * a
  have hfar : ∀ (s : ℝ), ∀ l ∈ gaussLattice, (1 : ℝ) / 4 ≤ ‖p₀ + b * s - l‖ := fun s l hl =>
    quarter_le_norm_parallel_sub hab s hl
  refine ⟨Z ∪ ((⋃ i, (fun y => T.toFun i (y, 0)) '' T.kept i) ∪
    ((⋃ pq' ∈ T.pairs, T.tube pq') ∪ ⋃ pq' ∈ T.pairs.erase pq, T.punctured pq')), ?_, ?_, ?_⟩
  · refine hZ.union ((isClosed_iUnion_of_finite fun i =>
      ((T.isCompact_kept i).image_of_continuousOn ((T.continuousOn_toFun i).comp (by fun_prop)
        fun y hy => T.mk_mem_domain (T.kept_subset_closedBall i hy)
          (by simpa using T.radius_pos))).isClosed).union (IsClosed.union ?_ ?_))
    · exact isClosed_biUnion_finset fun pq' h => (T.isCompact_tube h).isClosed
    · exact isClosed_biUnion_finset fun pq' h =>
        (T.isCompact_punctured (Finset.mem_of_mem_erase h)).isClosed
  · refine union_subset (fun y hy => Or.inr (Or.inl hy)) (iUnion_subset fun i y hy => ?_)
    obtain ⟨y', hy', rfl⟩ | ⟨pq', h, -, ht | hp⟩ := T.mem_stage_iff.1 hy
    · exact Or.inr (Or.inr (Or.inl (mem_iUnion.2 ⟨i, y', hy', rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_biUnion h ht))))
    · by_cases he : pq' = pq
      · obtain ⟨z, -, rfl⟩ := hp
        exact Or.inl ⟨z, by simp [he]⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (mem_biUnion (Finset.mem_erase.2 ⟨he, h⟩) hp))))
  · intro s
    simp only [mem_union, mem_iUnion, not_or, not_exists]
    have hz : ∀ l ∈ gaussLattice, T.tubeRadius ≤ ‖p₀ + b * s - l‖ := fun l hl =>
      T.tubeRadius_pos.2.2.le.trans (hfar s l hl)
    refine ⟨hline s, fun i ⟨y, hy, he⟩ => T.kept_ne_punctured hpq hy hz he, ?_, ?_⟩
    · rintro pq' h ⟨⟨v, t⟩, ⟨hv, ht⟩, he⟩
      obtain ⟨-, -, l, hl, hvl⟩ := T.torus_mem_tube _ hpq pq' h _ v t ht
        (mem_sphere_zero_iff_norm.1 hv).le he.symm
      have h4 := hfar s l hl
      rw [hvl, mem_sphere_zero_iff_norm.1 hv] at h4
      linarith [T.tubeRadius_pos.2.2]
    · rintro pq' h ⟨z, -, he⟩
      exact T.torus_disjoint _ (Finset.mem_of_mem_erase h) _ hpq (Finset.ne_of_mem_erase h)
        z _ he

/-- **Dual tori of the children of tubed discs.** The children leave different tori along the
lines through `(1 + i) / 2` along `a`, on the side `u`; besides the stages only `Z` lies below
them, off the parallels through `(1 + i) / 2 - a / 4` of the dual lines. The pieces `S j` are the
discs, or closed sets which agree with them near the circles and otherwise lie in `O`; the tori
avoid this closed set, which misses the parallels. -/
theorem exists_dualToriOf [T2Space M] [Finite ι] (T : TubedDiscs J M ι) {κ : Type*} [Finite κ]
    {Z : Set M} (hZ : IsClosed Z) {D : PlumbedDiscs J M κ} {S : κ → Set M} {O : Set M}
    {f : κ → (ι × ℂ) × (ι × ℂ)}
    (hf : Injective f) (hfp : ∀ k, f k ∈ T.pairs) {a b u : ℂ}
    (hab : a = 1 ∧ b = I ∨ a = I ∧ b = 1) (hu : u ≠ 0)
    (hline : ∀ k (s : ℝ), T.torus (f k) ((1 + I) / 2 + (-(1 / 4) : ℝ) * a + b * s, 0) ∉ Z)
    (hX : ∀ j x, ‖x‖ ≤ 1 → D.toFun j (x, 0) ∈ S j → D.toFun j (x, 0) ∈ ⋃ i, T.stage i → ‖x‖ = 1)
    (hSc : ∀ j, IsClosed (S j)) (hSO : ∀ j, S j ⊆ D.disc j ∪ O)
    (hSD : ∀ j, ∃ δ > (0 : ℝ), ∀ y : ℂ, 1 - δ ≤ ‖y‖ → ‖y‖ ≤ 1 → D.toFun j (y, 0) ∈ S j)
    (hcollar : ∀ k, ∃ η, D.HasCollar k
      (gridCircle (fun p => T.torus (f k) (p.1, u * p.2)) ((1 + I) / 2) a η))
    (hfst : ∀ k, ∀ ε₀ > (0 : ℝ), ∃ ε ∈ Ioo 0 ε₀, IsNullIn (J.interior M \ (Z ∪ ⋃ i, T.stage i))
      (circleTorus (gridCircle (fun p => T.torus (f k) (p.1, u * p.2))
        ((1 + I) / 2 + (-(1 / 4) : ℝ) * a) b (1 / 4)) ε) (I / 2) 1 0)
    (hsnd : ∀ k, ∀ ε₀ > (0 : ℝ), ∃ ε ∈ Ioo 0 ε₀, IsNullIn (J.interior M \ (Z ∪ ⋃ i, T.stage i))
      (circleTorus (gridCircle (fun p => T.torus (f k) (p.1, u * p.2))
        ((1 + I) / 2 + (-(1 / 4) : ℝ) * a) b (1 / 4)) ε) (1 / 2) I 0)
    (hO : IsClosed O)
    (hOline : ∀ k (s : ℝ), T.torus (f k) ((1 + I) / 2 + (-(1 / 4) : ℝ) * a + b * s, 0) ∉ O) :
    ∃ T' : DualToriOf J (Z ∪ ⋃ i, T.stage i) S, ∀ k p, T'.torus k p ∉ O := by
  have hT : ∀ k, IsTube J gaussLattice fun p => T.torus (f k) (p.1, u * p.2) := fun k =>
    (T.isTube_torus _ (hfp k)).smul_fibre hu
  refine exists_dualTori_of_grid (fun k p => T.torus (f k) (p.1, u * p.2)) hT
    (fun i k hik z z' => ?_) hab _ _ (fun k => ?_) ⟨1 / 4 - T.tubeRadius, ?_, ?_⟩
    (fun j y hy hS k s he => hX j y hy hS ?_) hSc hSO hSD hcollar hfst hsnd hO
    fun k s => by simpa using hOline k s
  · simpa using T.torus_disjoint _ (hfp i) _ (hfp k) (hf.ne hik) z z'
  · obtain ⟨F, hF, hsub, hoff⟩ := T.exists_closed_parallel hZ (hfp k) hab (hline k)
    exact ⟨F, hF, by simpa using hsub, fun s => by simpa using hoff s⟩
  · linarith [T.tubeRadius_pos.2.2]
  · intro k s e he
    refine Or.inr (mem_iUnion.2 ⟨(f k).1.1, T.mem_stage_iff.2 (Or.inr
      ⟨f k, hfp k, rfl, Or.inr ⟨(1 + I) / 2 + (-(1 / 4) : ℝ) * a + b * s + e, fun l hl => ?_,
        by simp⟩⟩)⟩)
    have h1 := quarter_le_norm_parallel_sub hab s hl
    have h2 := norm_le_norm_add_norm_sub' ((1 + I) / 2 + (-(1 / 4) : ℝ) * a + b * s - l)
      ((1 + I) / 2 + (-(1 / 4) : ℝ) * a + b * s + e - l)
    rw [show (1 + I) / 2 + (-(1 / 4) : ℝ) * a + b * s - l -
      ((1 + I) / 2 + (-(1 / 4) : ℝ) * a + b * s + e - l) = -e by ring, norm_neg] at h2
    linarith
  · rw [he]
    exact mem_iUnion.2 ⟨(f k).1.1, T.mem_stage_iff.2 (Or.inr
      ⟨f k, hfp k, rfl, Or.inr ⟨(1 + I) / 2 + (-(1 / 4) : ℝ) * a + b * s, fun l hl =>
        T.tubeRadius_pos.2.2.le.trans (quarter_le_norm_parallel_sub hab s hl), by simp⟩⟩)⟩

end TubedDiscs

end DiscEmbedding
