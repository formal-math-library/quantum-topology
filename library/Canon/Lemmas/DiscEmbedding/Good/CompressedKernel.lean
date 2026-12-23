import Canon.Lemmas.DiscEmbedding.Good.BandKernel
import Canon.Lemmas.DiscEmbedding.Good.CommutatorKer
import Canon.Lemmas.DiscEmbedding.Good.DiscKernel
import Canon.Lemmas.DiscEmbedding.Grope.DualTori

/-!
# Loops in the kernel of a compressed torus

Let `E` be a plumbed disc leaving the slab `Q` over the level `N` of a torus family `R` along
the line `Im z = 1/2` at the height `η₀`.  A set `P` inside `Q` and a thin open set about `E`,
which over the line `Re z = 1/2` of the slab lies in the band of `BandLoops`, is what a torus
compressed along parallels of `E` leaves.  Loops which die in `W` off the slab, and miss `E`,
then lie off `P` in the commutator subgroup of the kernel of `π₁ (W \ P) → π₁ W`: their disc
crosses `E`, whose meridian is the loop round the band.

## Main results

* `DiscEmbedding.exists_open_forall_mem_commutator_ker`.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff unitInterval
open FundamentalGroup (fromPath RepresentsLoop fundamentalGroupMulEquivOfPath)

noncomputable section

namespace DiscEmbedding

/-- The retraction of the line to `[-a, a]`. -/
def clampLine (a s : ℝ) : ℝ := max (-a) (min a s)

theorem continuous_clampLine (a : ℝ) : Continuous (clampLine a) := by
  unfold clampLine
  fun_prop

theorem abs_clampLine_le {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : |clampLine a s| ≤ a :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clampLine_of_abs_le {a s : ℝ} (h : |s| ≤ a) : clampLine a s = s := by
  rw [clampLine, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem eq_zero_of_clampLine_eq_zero {a s : ℝ} (ha : 0 < a) (h : clampLine a s = 0) : s = 0 := by
  unfold clampLine at h
  rcases max_cases (-a) (min a s) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    rcases min_cases a s with ⟨h2, -⟩ | ⟨h2, -⟩ <;> linarith

theorem nonneg_of_clampLine_nonneg {a s : ℝ} (ha : 0 < a) (h : 0 ≤ clampLine a s) : 0 ≤ s := by
  unfold clampLine at h
  rcases max_cases (-a) (min a s) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases min_cases a s with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> linarith

/-- The circle of radius `r` round a strip at a positive height misses the band. -/
theorem circle_notMem_bandSet {c e r h : ℝ} (he : 0 ≤ e) (hr : e / 2 < r) (hr' : r < 1 / 2)
    (hh : 0 < h) (s : ℝ) :
    (c + r * Real.cos (2 * Real.pi * s), (⟨r * Real.sin (2 * Real.pi * s), h⟩ : ℂ)) ∉
      bandSet c e := by
  rintro ⟨h1, h2 | ⟨-, n, hn⟩⟩
  · exact hh.ne' h2
  have hr0 : 0 < r := by linarith
  have hsin : Real.sin (2 * Real.pi * s) = 0 := (mul_eq_zero.1 h1).resolve_left hr0.ne'
  have hcos : Real.cos (2 * Real.pi * s) = 1 ∨ Real.cos (2 * Real.pi * s) = -1 := by
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    rw [hsin] at this
    exact sq_eq_one_iff.1 (by linarith)
  have hn' : |r * Real.cos (2 * Real.pi * s) - n| ≤ e / 2 := by simpa using hn
  rw [abs_le] at hn'
  rcases le_or_gt n 0 with h3 | h3
  · rcases lt_or_eq_of_le h3 with h4 | h4
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h4
      rcases hcos with hc' | hc' <;> rw [hc'] at hn' <;> linarith
    · subst h4
      rcases hcos with hc' | hc' <;> rw [hc'] at hn' <;> norm_num at hn' <;> linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h3
    rcases hcos with hc' | hc' <;> rw [hc'] at hn' <;> linarith

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The slab of the torus family `R` over the level `N`, from `-ε` to `η` in the imaginary
direction. -/
def slab (R : ℂ × ℂ → M) (N ε η : ℝ) : Set M :=
  R '' {p | |p.2.re - N| ≤ ε ∧ p.2.im ∈ Icc (-ε) η}

/-- A slab is compact. -/
theorem isCompact_slab {R : ℂ × ℂ → M} (hR : IsTube J gaussLattice R) (N ε η : ℝ) :
    IsCompact (slab R N ε η) := by
  have he : slab R N ε η = (fun p : (ℝ × ℝ) × (ℝ × ℝ) => R (⟨p.1.1, p.1.2⟩, ⟨p.2.1, p.2.2⟩)) ''
      ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ (Icc (N - ε) (N + ε) ×ˢ Icc (-ε) η)) := by
    ext y
    constructor
    · rintro ⟨⟨z, w⟩, ⟨hre, him⟩, rfl⟩
      refine ⟨((Int.fract z.re, Int.fract z.im), (w.re, w.im)),
        ⟨⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
          Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
          ⟨by linarith [(abs_le.1 hre).1], by linarith [(abs_le.1 hre).2]⟩, him⟩, ?_⟩
      refine (hR.eq_iff _ _).2 ⟨Complex.ext rfl rfl, mem_gaussLattice.2 ⟨⟨⌊z.re⌋, ?_⟩, ⌊z.im⌋, ?_⟩⟩
      · simp [Int.self_sub_fract]
      · simp [Int.self_sub_fract]
    · rintro ⟨⟨⟨a, b⟩, c, d⟩, ⟨-, hc, hd⟩, rfl⟩
      exact ⟨(⟨a, b⟩, ⟨c, d⟩), ⟨abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩, hd⟩, rfl⟩
  rw [he]
  refine ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)).image
    (hR.contMDiff.continuous.comp ?_)
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

/-- The point at the turn `s` of the circle of radius `r` round the band over the line
`Re z = 1/2`, at the height `η` over the level `N`. -/
def bandCircle (R : ℂ × ℂ → M) (N r η s : ℝ) : M :=
  R (1 / 2 + (1 / 2 + r * Real.cos (2 * Real.pi * s) : ℝ) * Complex.I,
    ⟨N + r * Real.sin (2 * Real.pi * s), η⟩)

theorem continuous_bandCircle {R : ℂ × ℂ → M} (hR : IsTube J gaussLattice R) (N r : ℝ) :
    Continuous fun p : ℝ × ℝ => bandCircle R N r p.1 p.2 := by
  refine hR.contMDiff.continuous.comp ?_
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

/-- **The circle round the band, slid up to a height, lies in the commutator subgroup of the
kernel.** -/
theorem mem_commutator_ker_of_slide {W P : Set M} {R : ℂ × ℂ → M} (hR : IsTube J gaussLattice R)
    {N a e r η₁ : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hr : e / 2 < r) (hra : r ≤ a) (hr' : r < 1 / 4)
    (hη₁ : a ≤ η₁)
    (hline : ∀ (y : ℝ) (w : ℂ), |w.re - N| ≤ a → |w.im| ≤ a → R (1 / 2 + y * Complex.I, w) ∈ W)
    (hslice : ∀ (y : ℝ) (w : ℂ), |w.re - N| ≤ a → |w.im| ≤ a →
      R (1 / 2 + y * Complex.I, w) ∈ P → (y, w - (N : ℂ)) ∈ bandSet (1 / 2) e)
    (hnull : IsNullIn W R (1 / 2) Complex.I ⟨N, -a⟩)
    (hup : ∀ η ∈ Icc a η₁, ∀ s : ℝ, bandCircle R N r η s ∈ W \ P)
    {b : ↥(W \ P)} (μ : Path b b) (hμ : ∀ t : I, (μ t : M) = bandCircle R N r η₁ t) :
    fromPath (Path.Homotopic.Quotient.mk μ) ∈
      ⁅(inclusionHom (sdiff_subset : W \ P ⊆ W) b).ker,
        (inclusionHom (sdiff_subset : W \ P ⊆ W) b).ker⁆ := by
  set G : ℝ × ℂ → M := fun p =>
    R (1 / 2 + p.1 * Complex.I, ⟨N + clampLine a p.2.re, clampLine a p.2.im⟩) with hG
  have hGc : Continuous G := by
    refine hR.contMDiff.continuous.comp ?_
    simp only [Complex.mk_eq_add_mul_I]
    have h1 := continuous_clampLine a
    fun_prop
  have hGre : ∀ w : ℂ, |(⟨N + clampLine a w.re, clampLine a w.im⟩ : ℂ).re - N| ≤ a :=
    fun w => by simpa using abs_clampLine_le ha.le w.re
  have hGim : ∀ w : ℂ, |(⟨N + clampLine a w.re, clampLine a w.im⟩ : ℂ).im| ≤ a :=
    fun w => abs_clampLine_le ha.le w.im
  have hGW : ∀ p, G p ∈ W := fun p => hline _ _ (hGre _) (hGim _)
  have hGS : ∀ p ∉ bandSet (1 / 2) e, G p ∈ W \ P := fun p hp => by
    refine ⟨hGW p, fun h => hp ?_⟩
    obtain ⟨h1, h2⟩ := hslice _ _ (hGre _) (hGim _) h
    refine ⟨eq_zero_of_clampLine_eq_zero ha (by simpa using h1),
      h2.imp (fun h3 => ?_) fun h3 => ⟨?_, ?_⟩⟩
    · exact eq_zero_of_clampLine_eq_zero ha (by simpa using h3)
    · exact nonneg_of_clampLine_nonneg ha (by simpa using h3.1)
    · simpa using h3.2
  have hGper : ∀ p, G (p.1 + 1, p.2) = G p := fun p => (hR.eq_iff _ _).2 ⟨rfl,
    mem_gaussLattice.2 ⟨⟨0, by simp⟩, -1, by simp⟩⟩
  -- the circle at the height `a`
  have hFmem : ∀ p : I × I, bandCircle R N r (a + (p.1 : ℝ) * (η₁ - a)) p.2 ∈ W \ P := fun p =>
    hup _ ⟨by nlinarith [p.1.2.1], by nlinarith [p.1.2.2]⟩ _
  let F : C(I × I, ↥(W \ P)) :=
    ⟨fun p => ⟨bandCircle R N r (a + (p.1 : ℝ) * (η₁ - a)) p.2, hFmem p⟩,
      ((continuous_bandCircle hR N r).comp
        (f := fun p : I × I => (a + (p.1 : ℝ) * (η₁ - a), (p.2 : ℝ))) (by fun_prop)).subtype_mk _⟩
  have hFends : ∀ s : I, F (s, 0) = F (s, 1) := fun s => Subtype.ext (by simp [F, bandCircle])
  let x : ↥(W \ P) := F (0, 0)
  let μ₀ : Path x x :=
    { toFun := fun t => F (0, t)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := (hFends 0).symm }
  let side : Path x b :=
    { toFun := fun τ => F (τ, 0)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := Subtype.ext (by
        rw [← μ.source, hμ]
        simp [F]) }
  obtain ⟨vγ, hvγ, hvnull⟩ := hnull
  let xv : W := ⟨G (0, ⟨0, -1 * a⟩), hGW _⟩
  have hclamp : clampLine a (-a) = -a := clampLine_of_abs_le (by rw [abs_neg, abs_of_pos ha])
  let v : Path xv xv :=
    { toFun := fun t => ⟨G (0 + (t : ℝ), ⟨0, -1 * a⟩), hGW _⟩
      continuous_toFun := (hGc.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp [xv])
      target' := Subtype.ext (by
        show G (0 + ((1 : I) : ℝ), _) = G (0, _)
        rw [show ((1 : I) : ℝ) = 1 from rfl]
        exact hGper (0, _)) }
  have hv1 : fromPath (Path.Homotopic.Quotient.mk v) = 1 := by
    refine (FundamentalGroup.representsLoop_fromPath v vγ fun t => Subtype.ext ?_)
      |>.eq_one_iff_nullhomotopic.2 hvnull
    rw [hvγ]
    show R _ = R _
    congr 2
    · simp
    · apply Complex.ext <;> simp [clampLine_of_abs_le (show |(0 : ℝ)| ≤ a by simp [ha.le]),
        hclamp]
  have hmain : fundamentalGroupMulEquivOfPath side (fromPath (Path.Homotopic.Quotient.mk μ₀)) ∈
      ⁅(inclusionHom (sdiff_subset : W \ P ⊆ W) b).ker,
        (inclusionHom (sdiff_subset : W \ P ⊆ W) b).ker⁆ := by
    refine mem_commutator_ker_of_band (sdiff_subset : W \ P ⊆ W) he (by linarith) hGc hGW hGS
      hGper hr (by linarith) ha (μ := μ₀) (fun t => ?_) (w₁ := ⟨0, -1 * a⟩) (by simpa using ha) (v := v)
      (fun t => rfl) hv1 side
    show bandCircle R N r _ _ = R _
    have hs : |r * Real.sin (2 * Real.pi * t)| ≤ a := by
      rw [abs_mul, abs_of_pos (show 0 < r by linarith)]
      nlinarith [Real.abs_sin_le_one (2 * Real.pi * t), abs_nonneg (Real.sin (2 * Real.pi * t))]
    simp [bandCircle, clampLine_of_abs_le hs, clampLine_of_abs_le (show |a| ≤ a by simp [abs_of_pos ha])]
  obtain ⟨ℓ₀, hℓ₀⟩ := FundamentalGroup.exists_circleMap μ₀
  obtain ⟨ℓ₁, hℓ₁⟩ := FundamentalGroup.exists_circleMap μ
  have hhom : ℓ₀.Homotopic ℓ₁ := FundamentalGroup.homotopic_of_square F hFends
    (fun t => hℓ₀ t) (fun t => (hℓ₁ t).trans (Subtype.ext (by rw [hμ]; simp [F])))
  have h₀ : RepresentsLoop (fundamentalGroupMulEquivOfPath side
      (fromPath (Path.Homotopic.Quotient.mk μ₀))) ℓ₁ :=
    ((FundamentalGroup.representsLoop_mulEquivOfPath_iff side).2
      (FundamentalGroup.representsLoop_fromPath μ₀ ℓ₀ hℓ₀)).of_homotopic hhom
  obtain ⟨c, hc⟩ := isConj_iff.1 (h₀.isConj (FundamentalGroup.representsLoop_fromPath μ ℓ₁ hℓ₁))
  rw [← hc]
  exact Subgroup.Normal.conj_mem inferInstance _ hmain c

variable [T2Space M] [IsManifold J ∞ M] [LocallyPathConnectedSpace M]

/-- **Loops off a compressed torus lie in the commutator subgroup of the kernel.** -/
theorem exists_open_forall_mem_commutator_ker (hopen : IsOpen (J.interior M)) {W : Set M}
    (hW : IsOpen W) (hWJ : W ⊆ J.interior M) {R : ℂ × ℂ → M} (hR : IsTube J gaussLattice R)
    {N η₀ ε₀ : ℝ} (hη₀ : 0 < η₀) (hε₀ : 0 < ε₀)
    (hline : ∀ (y : ℝ) (w : ℂ), |w.re - N| ≤ ε₀ → w.im ∈ Icc (-ε₀) (η₀ + ε₀) →
      R (1 / 2 + y * Complex.I, w) ∈ W)
    {E : PlumbedDiscs J M Unit}
    (hE : ∀ x ∈ closedBall (0 : ℂ) 1,
      E.toFun () (x, 0) ∈ W \ slab R N ε₀ η₀ ↔ ‖x‖ < 1)
    (hgerm : ∃ ε > (0 : ℝ), ∀ (t : ℝ) (v : ℂ), 0 ≤ t → t < ε → ‖v‖ < ε →
      E.toFun () (-(Real.exp (-(2 * Real.pi * t)) : ℂ), v) =
        R (1 / 2 + (1 / 2 + v.re : ℝ) * Complex.I, ⟨N + v.im, η₀ + t⟩))
    {κ : Type*} [Finite κ] (γ : κ → C(Circle, ↥((W \ slab R N ε₀ η₀) \ E.support)))
    (hγ : ∀ k, ((ContinuousMap.inclusion (sdiff_subset :
      (W \ slab R N ε₀ η₀) \ E.support ⊆ W \ slab R N ε₀ η₀)).comp (γ k)).Nullhomotopic) :
    ∃ O, IsOpen O ∧ E.support ⊆ O ∧ ∃ e₀ > (0 : ℝ), ∀ W' P : Set M, ∀ e ∈ Ico 0 e₀,
      W \ slab R N ε₀ η₀ ⊆ W' →
      (∀ (y : ℝ) (w : ℂ), |w.re - N| ≤ ε₀ → w.im ∈ Icc (-ε₀) η₀ →
        R (1 / 2 + y * Complex.I, w) ∈ W') →
      (∀ w : ℂ, |w.re - N| ≤ ε₀ → w.im ∈ Icc (-ε₀) η₀ → IsNullIn W' R (1 / 2) Complex.I w) →
      P ⊆ slab R N ε₀ η₀ ∪ O →
      (∀ (y : ℝ) (w : ℂ), |w.re - N| ≤ ε₀ → w.im ∈ Icc (-ε₀) η₀ →
        R (1 / 2 + y * Complex.I, w) ∈ P → (y, w - (N : ℂ)) ∈ bandSet (1 / 2) e) →
      ∀ k, ∀ γ' : C(Circle, ↥(W' \ P)), (∀ z, (γ' z : M) = γ k z) →
        ∀ (y₀ : ↥(W' \ P)) (g : FundamentalGroup ↥(W' \ P) y₀), RepresentsLoop g γ' →
          g ∈ ⁅(inclusionHom (sdiff_subset : W' \ P ⊆ W') y₀).ker,
            (inclusionHom (sdiff_subset : W' \ P ⊆ W') y₀).ker⁆ := by
  obtain ⟨ε, hε, hgerm⟩ := hgerm
  have hQc : IsCompact (slab R N ε₀ η₀) := isCompact_slab hR N ε₀ η₀
  -- close to the rim the disc is outside the boxes of its pairs
  have hbox : ∀ᶠ t : ℝ in 𝓝 0, ∀ pq ∈ E.pairs,
      ‖pq.1.2‖ + E.radius < Real.exp (-(2 * Real.pi * t)) ∧
        ‖pq.2.2‖ + E.radius < Real.exp (-(2 * Real.pi * t)) := by
    have hc : Continuous fun t : ℝ => Real.exp (-(2 * Real.pi * t)) := by fun_prop
    have h1 : ∀ a : ℝ, a < 1 → ∀ᶠ t : ℝ in 𝓝 0, a < Real.exp (-(2 * Real.pi * t)) :=
      fun a ha => (isOpen_lt continuous_const hc).mem_nhds (show a < _ by simpa using ha)
    exact (Finset.eventually_all E.pairs).2 fun pq hpq =>
      (h1 _ (E.norm_pairs pq hpq).1).and (h1 _ (E.norm_pairs pq hpq).2)
  obtain ⟨τ, hτ, hτbox⟩ := Metric.eventually_nhds_iff.1 hbox
  set d := min (min (min ε τ) ε₀) (min (min E.radius (1 / 4)) η₀) with hd
  have hd0 : 0 < d :=
    lt_min (lt_min (lt_min hε hτ) hε₀) (lt_min (lt_min E.radius_pos (by norm_num)) hη₀)
  have hdε : d ≤ ε := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hdτ : d ≤ τ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hdε₀ : d ≤ ε₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hdrad : d ≤ E.radius := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hd4 : d ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hdη : d ≤ η₀ := (min_le_right _ _).trans (min_le_right _ _)
  set r := d / 2 with hr
  have hr0 : 0 < r := half_pos hd0
  -- the circles round the disc over the line, from the rim upwards
  set x : ℝ → ℂ := fun t => -(Real.exp (-(2 * Real.pi * t)) : ℂ) with hx
  set z : ℝ → ℂ := fun s => (r : ℂ) * Complex.exp (2 * Real.pi * s * Complex.I) with hz
  have hnorm : ∀ s, ‖z s‖ = r := fun s => by simp [hz, abs_of_pos hr0, Complex.norm_exp]
  have hzne : ∀ s, z s ≠ 0 := fun s h => hr0.ne' (by rw [← hnorm s, h, norm_zero])
  have hxnorm : ∀ t, 0 ≤ t → ‖x t‖ ≤ 1 := fun t ht => by
    simp only [hx, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have hxlt : ‖x r‖ < 1 := by
    simp only [hx, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have hcirc : ∀ t ∈ Icc 0 r, ∀ s : ℝ,
      E.toFun () (x t, z s) = bandCircle R N r (η₀ + t) s := fun t ht s => by
    rw [hgerm t (z s) ht.1 (by linarith [ht.2]) (by rw [hnorm]; linarith), bandCircle]
    simp [hz, Complex.exp_re, Complex.exp_im]
  have hxbox : ∀ t ∈ Icc 0 r, ∀ pq ∈ E.pairs,
      ¬‖x t - pq.1.2‖ < E.radius ∧ ¬‖x t - pq.2.2‖ < E.radius := fun t ht pq hpq => by
    have hb := hτbox (y := t)
      (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]; linarith [ht.2]) pq hpq
    have hn : ‖x t‖ = Real.exp (-(2 * Real.pi * t)) := by
      simp only [hx, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    constructor <;> intro h
    · linarith [hb.1, norm_le_norm_add_norm_sub' (x t) pq.1.2]
    · linarith [hb.2, norm_le_norm_add_norm_sub' (x t) pq.2.2]
  have hnotE : ∀ t, 0 ≤ t → t ≤ r → ∀ v : ℂ, ‖v‖ < E.radius → v ≠ 0 →
      E.toFun () (x t, v) ∉ E.support := fun t ht ht' v hv hv0 h => by
    obtain ⟨i, h⟩ := mem_iUnion.1 h
    obtain ⟨y, hy, hyv⟩ := h
    rcases E.eq_imp () () (x t) (mem_closedBall_zero_iff.2 (hxnorm t ht)) y hy v 0 hv
        (by simpa using E.radius_pos) hyv.symm with ⟨-, -, h3⟩ | ⟨pq, hpq, hp⟩
    · exact hv0 h3
    · have h := hxbox t ⟨ht, ht'⟩ pq hpq
      rcases hp with ⟨-, -, hp, -⟩ | ⟨-, -, hp, -⟩
      exacts [h.1 hp, h.2 hp]
  set tube : Set M := (fun p : ℝ × ℝ => bandCircle R N r p.1 p.2) '' (Icc η₀ (η₀ + r) ×ˢ Icc 0 1)
  have htubec : IsCompact tube :=
    (isCompact_Icc.prod isCompact_Icc).image (continuous_bandCircle hR N r)
  have htubemem : ∀ η ∈ Icc η₀ (η₀ + r), ∀ s : ℝ, bandCircle R N r η s ∈ tube := fun η hη s =>
    ⟨(η, Int.fract s), ⟨hη, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by
      simp only [bandCircle, Int.fract]
      rw [show 2 * Real.pi * (s - ⌊s⌋) = 2 * Real.pi * s - ⌊s⌋ * (2 * Real.pi) by ring,
        Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]⟩
  have htubeoff : Disjoint tube E.support := by
    rw [disjoint_left]
    rintro _ ⟨⟨η, s⟩, ⟨hη, -⟩, rfl⟩ h
    have ht : η - η₀ ∈ Icc 0 r := ⟨by linarith [hη.1], by linarith [hη.2]⟩
    have e := hcirc (η - η₀) ht s
    rw [add_sub_cancel] at e
    simp only at h
    rw [← e] at h
    exact hnotE _ ht.1 ht.2 _ (by rw [hnorm]; linarith) (hzne s) h
  -- the meridian at the height `η₀ + r`
  have hnotQ : ∀ (u w : ℂ), η₀ < w.im → R (u, w) ∉ (slab R N ε₀ η₀) := fun u w hw => by
    rintro ⟨⟨u', w'⟩, ⟨-, him⟩, he⟩
    have h2 := congrArg Complex.im ((hR.eq_iff _ _).1 he).1
    simp only at h2
    linarith [him.2]
  have hfibW : ∀ v : ℂ, ‖v‖ ≤ r → E.toFun () (x r, v) ∈ W \ (slab R N ε₀ η₀) := fun v hv => by
    rw [hgerm r v hr0.le (by linarith) (by linarith)]
    refine ⟨hline _ _ ?_ ⟨?_, ?_⟩, hnotQ _ _ (by simpa using hr0)⟩
    · simpa using ((Complex.abs_im_le_norm v).trans hv).trans (by linarith)
    all_goals (simp only; linarith)
  have hm : E.IsMeridian (W \ (slab R N ε₀ η₀))ᶜ () (x r) r := by
    refine ⟨hxlt, fun pq hpq => ⟨fun h => ?_, fun h => ?_⟩, ⟨hr0, by linarith⟩,
      fun v hv h => h (hfibW v hv),
      fun v hv h0 => hnotE r hr0.le le_rfl v (by linarith) h0⟩
    · exact (hxbox r (right_mem_Icc.2 hr0.le) pq hpq).1 (by simp [← h, E.radius_pos])
    · exact (hxbox r (right_mem_Icc.2 hr0.le) pq hpq).2 (by simp [← h, E.radius_pos])
  have hμmem : ∀ s : ℝ, bandCircle R N r (η₀ + r) s ∈ (W \ (slab R N ε₀ η₀)) \ E.support := fun s => by
    rw [← hcirc r (right_mem_Icc.2 hr0.le) s]
    exact ⟨hfibW _ (hnorm s).le, hnotE r hr0.le le_rfl _ (by rw [hnorm]; linarith) (hzne s)⟩
  let bE : ↥((W \ (slab R N ε₀ η₀)) \ E.support) := ⟨_, hμmem 0⟩
  let μ : Path bE bE :=
    { toFun := fun s => ⟨bandCircle R N r (η₀ + r) s, hμmem s⟩
      continuous_toFun := ((continuous_bandCircle hR N r).comp
        (f := fun s : I => (η₀ + r, (s : ℝ))) (by fun_prop)).subtype_mk _
      source' := rfl
      target' := Subtype.ext (by simp [bE, bandCircle]) }
  choose K hK hKW hKb hKμ hKR using fun k =>
    E.exists_isCompact_mem_normalClosure_meridian hopen (hW.sdiff hQc.isClosed)
      (sdiff_subset.trans hWJ) hE hm μ (fun s => (hcirc r (right_mem_Icc.2 hr0.le) s).symm) (γ k)
      (hγ k)
  set C : Set M := tube ∪ ⋃ k, K k
  have hCc : IsCompact C := htubec.union (isCompact_iUnion hK)
  refine ⟨Cᶜ, hCc.isClosed.isOpen_compl, fun y hy hyC => ?_, r, hr0,
    fun W' P e he hsub hline' hsnd hP hslice k γ' hγ' y₀ g hg => ?_⟩
  · rcases hyC with h | h
    · exact disjoint_left.1 htubeoff h hy
    · obtain ⟨k, h⟩ := mem_iUnion.1 h
      exact (hKW k h).2 hy
  have hKS : K k ⊆ W' \ P := fun y hy => ⟨hsub (hKW k hy).1, fun hyP => (hP hyP).elim (hKW k hy).1.2
    fun h => h (Or.inr (mem_iUnion.2 ⟨k, hy⟩))⟩
  let bR : ↥(W' \ P) := ⟨bE, hKS (hKb k)⟩
  let μR : Path bR bR :=
    { toFun := fun s => ⟨μ s, hKS (hKμ k s)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [bR])
      target' := Subtype.ext (by simp [bR]) }
  obtain ⟨hjoin, hclose⟩ := hKR k (W' \ P) hKS bR μR γ' (fun t => rfl) hγ'
  rcases hjoin with hnull | hjoin
  · rw [hg.eq_one_iff_nullhomotopic.2 hnull]
    exact one_mem _
  have hup : ∀ η ∈ Icc r (η₀ + r), ∀ s : ℝ, bandCircle R N r η s ∈ W' \ P := by
    intro η hη s
    have hsin : |r * Real.sin (2 * Real.pi * s)| ≤ ε₀ := by
      rw [abs_mul, abs_of_pos hr0]
      nlinarith [Real.abs_sin_le_one (2 * Real.pi * s), abs_nonneg (Real.sin (2 * Real.pi * s))]
    refine ⟨?_, fun hPη => ?_⟩
    · rcases le_or_gt η η₀ with hle | hlt
      · exact hline' _ _ (by simpa using hsin) ⟨by simp only; linarith [hη.1], hle⟩
      · exact hsub ⟨hline _ _ (by simpa using hsin) ⟨by simp only; linarith [hη.1],
          by simp only; linarith [hη.2]⟩, hnotQ _ _ hlt⟩
    rcases le_or_gt η η₀ with hle | hlt
    · have h := hslice _ _ (by simpa using hsin) ⟨by simp only; linarith [hη.1], hle⟩ hPη
      refine circle_notMem_bandSet (c := 1 / 2) (r := r) (h := η) he.1 (by linarith [he.1, he.2])
        (by linarith) (hr0.trans_le hη.1) s ?_
      have e' : (⟨N + r * Real.sin (2 * Real.pi * s), η⟩ : ℂ) - (N : ℂ) =
          ⟨r * Real.sin (2 * Real.pi * s), η⟩ := Complex.ext (by simp) (by simp)
      rwa [e'] at h
    · rcases hP hPη with hQ | hO
      · exact hnotQ _ _ hlt hQ
      · exact hO (Or.inl (htubemem η ⟨hlt.le, hη.2⟩ s))
  have hcomm : fromPath (Path.Homotopic.Quotient.mk μR) ∈
      ⁅(inclusionHom (sdiff_subset : W' \ P ⊆ W') bR).ker,
        (inclusionHom (sdiff_subset : W' \ P ⊆ W') bR).ker⁆ := by
    refine mem_commutator_ker_of_slide hR hr0 he.1 (by linarith [he.2]) le_rfl (by linarith)
      (by linarith) (fun y w h1 h2 => hline' y w (h1.trans (by linarith))
        ⟨by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2]⟩)
      (fun y w h1 h2 => hslice y w (h1.trans (by linarith))
        ⟨by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2]⟩)
      (hsnd _ (by simp [hε₀.le]) ⟨by simp only; linarith, by simp only; linarith⟩) hup μR
      fun t => rfl
  obtain ⟨q, hq⟩ := id hg
  obtain ⟨p⟩ := hjoin
  set path : Path bR y₀ := p.trans q.symm
  have hg' : RepresentsLoop (fundamentalGroupMulEquivOfPath path.symm g) γ' :=
    (FundamentalGroup.representsLoop_mulEquivOfPath_iff path.symm).2 hg
  have h := map_mem_commutator_ker (sdiff_subset : W' \ P ⊆ W') path
    (Subgroup.normalClosure_le_normal (singleton_subset_iff.2 hcomm) (hclose _ hg'))
  rwa [← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_congr
      (show (path.symm.trans path).Homotopic (Path.refl y₀) from
        ⟨(Path.Homotopy.reflSymmTrans path).symm⟩),
    FundamentalGroup.fundamentalGroupMulEquivOfPath_refl] at h

end DiscEmbedding
