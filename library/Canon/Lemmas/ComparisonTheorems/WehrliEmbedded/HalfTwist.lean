/-
Two tubes in the solid cylinder with a half twist.
-/
import Canon.BarNatan.EmbeddedCob3
import Canon.Lemmas.BarNatan.Reparam
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Two tubes with a half twist

Two loops in the disc are turned by a half turn on the way up through the solid cylinder.  This
gives two tubes, and each of them connects one of the loops at the bottom with the other one at the
top.  An isotopy that fixes the two discs does not carry them to the two straight tubes.

## Main results

* `ComparisonTheorems.WehrliEmbedded.isCobordism_of_horizontal`: surfaces given by one equation.
* `ComparisonTheorems.WehrliEmbedded.isCobordism_halfTwist`: the two tubes are a cobordism.
* `ComparisonTheorems.WehrliEmbedded.notMem_of_isPreconnected`: no connected part of them has both a point
  at the bottom and the point above it at the top.
-/

open Set Metric
open scoped ContDiff ComplexConjugate

namespace ComparisonTheorems.WehrliEmbedded

open BarNatan BarNatan.CylinderCobordism BarNatan.EmbeddedCob3

/-- A surface in the solid cylinder away from the side wall, given by one equation, is a cobordism
if the equation has a nonvanishing horizontal derivative on it. -/
theorem isCobordism_of_horizontal {g : ℂ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hd : ∀ q ∈ solidCylinder, g q = 0 → ‖q.1‖ < 1 ∧ ∃ v, fderiv ℝ g q (v, 0) ≠ 0) :
    IsCobordism ∅ {z | ‖z‖ ≤ 1 ∧ g (z, 0) = 0} {z | ‖z‖ ≤ 1 ∧ g (z, 1) = 0}
      {q | q ∈ solidCylinder ∧ g q = 0} := by
  have hcont : ∀ v : ℂ × ℝ, Continuous fun q => fderiv ℝ g q v := fun v =>
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hslice : ∀ t ∈ Icc (0 : ℝ) 1, IsSmoothing ∅ {z | ‖z‖ ≤ 1 ∧ g (z, t) = 0} := by
    intro t ht
    have hgt : ContDiff ℝ ∞ fun z : ℂ => g (z, t) := hg.comp (contDiff_id.prodMk contDiff_const)
    have hmem : ∀ {z : ℂ}, ‖z‖ ≤ 1 → (z, t) ∈ solidCylinder := fun h =>
      ⟨mem_closedBall_zero_iff.2 h, ht⟩
    refine ⟨finite_empty, (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_eq hgt.continuous continuous_const)) fun z hz => mem_closedBall_zero_iff.2 hz.1,
      fun z hz => mem_closedBall_zero_iff.2 hz.1, fun p hp => ?_, ?_⟩
    · obtain ⟨h1, v, hv⟩ := hd (p, t) (hmem hp.1) hp.2
      refine ⟨{z | ‖z‖ < 1 ∧ fderiv ℝ g (z, t) (v, 0) ≠ 0}, fun z => g (z, t),
        (isOpen_lt continuous_norm continuous_const).inter
          (isOpen_ne_fun ((hcont (v, 0)).comp (by fun_prop)) continuous_const), ⟨h1, hv⟩, hgt,
        fun q hq => ⟨v, fun h => absurd h hq.1.ne, ?_⟩, ?_⟩
      · have h2 : HasFDerivAt (fun z : ℂ => g (z, t))
            ((fderiv ℝ g (q, t)).comp ((ContinuousLinearMap.id ℝ ℂ).prod 0)) q :=
          (hg.differentiable (by simp) (q, t)).hasFDerivAt.comp q
            ((hasFDerivAt_id q).prodMk (hasFDerivAt_const t q))
        rw [h2.fderiv]
        exact hq.2
      · ext z
        exact ⟨fun h => ⟨h.2, mem_closedBall_zero_iff.2 h.1.1, h.1.2⟩,
          fun h => ⟨⟨h.1.1.le, h.2.2⟩, h.1⟩⟩
    · ext z
      refine ⟨fun h => ?_, fun h => absurd h (notMem_empty z)⟩
      exact absurd (mem_sphere_zero_iff_norm.1 h.2) (hd (z, t) (hmem h.1.1) h.1.2).1.ne
  refine ⟨hslice 0 ⟨le_rfl, zero_le_one⟩, hslice 1 ⟨zero_le_one, le_rfl⟩,
    ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).inter_right
      (isClosed_eq hg.continuous continuous_const), fun q hq => hq.1, fun p hp => ?_,
    fun z => ?_, fun z => ?_, fun z t hz => ?_⟩
  · obtain ⟨h1, v, hv⟩ := hd p hp.1 hp.2
    refine ⟨{q | ‖q.1‖ < 1 ∧ fderiv ℝ g q (v, 0) ≠ 0}, g,
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_ne_fun (hcont (v, 0)) continuous_const), ⟨h1, hv⟩, hg,
      fun q hq => ⟨(v, 0), ⟨fun h => absurd h hq.1.ne, fun _ => rfl⟩, hq.2⟩, ?_⟩
    ext q
    exact ⟨fun h => ⟨h.2, h.1.1, h.1.2⟩, fun h => ⟨⟨h.2.1, h.2.2⟩, h.1⟩⟩
  · exact ⟨fun h => ⟨mem_closedBall_zero_iff.1 h.1.1, h.2⟩,
      fun h => ⟨⟨mem_closedBall_zero_iff.2 h.1, le_rfl, zero_le_one⟩, h.2⟩⟩
  · exact ⟨fun h => ⟨mem_closedBall_zero_iff.1 h.1.1, h.2⟩,
      fun h => ⟨⟨mem_closedBall_zero_iff.2 h.1, zero_le_one, le_rfl⟩, h.2⟩⟩
  · exact ⟨fun h => absurd hz (hd (z, t) h.1 h.2).1.ne, fun h => absurd h.1 (notMem_empty z)⟩

/-- The rotation at the level `t`: it goes from `1`, up to the level `1 / 4`, to `-1`, from the
level `3 / 4` on. -/
noncomputable def halfTurn (t : ℝ) : ℂ :=
  Complex.exp ((Real.pi * Reparam.step (1 / 4) (3 / 4) t : ℝ) * Complex.I)

/-- The half turn is smooth. -/
theorem contDiff_halfTurn : ContDiff ℝ ∞ halfTurn :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Reparam.contDiff_step _ _))).mul
    contDiff_const).cexp

/-- The values of the half turn are rotations. -/
theorem norm_halfTurn (t : ℝ) : ‖halfTurn t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The half turn rests at `1` up to the level `1 / 4`. -/
theorem halfTurn_of_le {t : ℝ} (h : t ≤ 1 / 4) : halfTurn t = 1 := by
  rw [halfTurn, Reparam.step_of_le (by norm_num) h, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero]

/-- The half turn rests at `-1` from the level `3 / 4` on. -/
theorem halfTurn_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : halfTurn t = -1 := by
  rw [halfTurn, Reparam.step_of_ge (by norm_num) h, mul_one, Complex.exp_pi_mul_I]

/-- Two loops in the disc, one on each side of the imaginary axis. -/
def twoLoops : Set ℂ :=
  {z | ‖z ^ 2 - 1 / 4‖ = 3 / 16}

/-- A half turn of the disc exchanges the two loops. -/
theorem neg_mem_twoLoops {z : ℂ} : -z ∈ twoLoops ↔ z ∈ twoLoops := by
  show ‖(-z) ^ 2 - 1 / 4‖ = 3 / 16 ↔ ‖z ^ 2 - 1 / 4‖ = 3 / 16
  rw [neg_sq]

/-- The two loops lie inside the disc and do not meet the imaginary axis. -/
theorem norm_le_of_mem_twoLoops {z : ℂ} (h : z ∈ twoLoops) : ‖z‖ ≤ 2 / 3 ∧ z.re ≠ 0 := by
  have h : ‖z ^ 2 - 1 / 4‖ = 3 / 16 := h
  constructor
  · have h2 : ‖z‖ ^ 2 ≤ 7 / 16 := by
      rw [← norm_pow]
      calc ‖z ^ 2‖ = ‖(z ^ 2 - 1 / 4) + 1 / 4‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ 7 / 16 := by rw [h]; norm_num
    nlinarith [norm_nonneg z]
  · intro h0
    have h1 := Complex.abs_re_le_norm (z ^ 2 - 1 / 4)
    have h2 : (z ^ 2 - 1 / 4).re = -(z.im ^ 2) - 1 / 4 := by
      rw [Complex.sub_re, sq, Complex.mul_re, h0]
      norm_num [sq]
    rw [h, h2, abs_le] at h1
    nlinarith [sq_nonneg z.im]

/-- Two tubes around each other: at the level `t` the two loops are turned by `halfTurn t`. -/
def halfTwist : Set (ℂ × ℝ) :=
  {q | q ∈ solidCylinder ∧ q.1 * halfTurn q.2 ∈ twoLoops}

/-- The two tubes around each other are a cobordism from the two loops to themselves. -/
theorem isCobordism_halfTwist : IsCobordism ∅ twoLoops twoLoops halfTwist := by
  set f : ℂ × ℝ → ℂ := fun q => (q.1 * halfTurn q.2) ^ 2 - 1 / 4
  set g : ℂ × ℝ → ℝ := fun q => ‖f q‖ ^ 2 - 9 / 256
  have hf : ContDiff ℝ ∞ f :=
    ((contDiff_fst.mul (contDiff_halfTurn.comp contDiff_snd)).pow 2).sub contDiff_const
  have hg : ContDiff ℝ ∞ g := (hf.norm_sq ℝ).sub contDiff_const
  have hiff : ∀ q : ℂ × ℝ, g q = 0 ↔ q.1 * halfTurn q.2 ∈ twoLoops := fun q => by
    have h0 := norm_nonneg (f q)
    constructor
    · intro h
      have h : ‖f q‖ ^ 2 - 9 / 256 = 0 := h
      show ‖f q‖ = 3 / 16
      nlinarith
    · intro h
      have h : ‖f q‖ = 3 / 16 := h
      show ‖f q‖ ^ 2 - 9 / 256 = 0
      rw [h]
      norm_num
  have hn : ∀ z t, ‖z * halfTurn t‖ = ‖z‖ := fun z t => by rw [norm_mul, norm_halfTurn, mul_one]
  have key := isCobordism_of_horizontal hg fun q _ hq => by
    have hq := (hiff q).1 hq
    obtain ⟨h1, h2⟩ := norm_le_of_mem_twoLoops hq
    rw [hn] at h1
    refine ⟨by linarith, f q * conj (q.1 * halfTurn q.2) * conj (halfTurn q.2), ?_⟩
    have ht : HasFDerivAt (fun q : ℂ × ℝ => halfTurn q.2)
        ((fderiv ℝ halfTurn q.2).comp (ContinuousLinearMap.snd ℝ ℂ ℝ)) q :=
      (contDiff_halfTurn.differentiable (by simp) q.2).hasFDerivAt.comp q hasFDerivAt_snd
    have h3 := (((((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).mul ht).pow 2).sub_const
      (1 / 4)).norm_sq).sub_const (9 / 256)
    have h4 : 0 < ‖q.1 * halfTurn q.2‖ ^ 2 * ‖f q‖ ^ 2 := by
      have h5 : ‖f q‖ = 3 / 16 := hq
      have h6 : q.1 * halfTurn q.2 ≠ 0 := fun h => h2 (by rw [h, Complex.zero_re])
      rw [h5]
      have := norm_pos_iff.2 h6
      positivity
    have h5 : fderiv ℝ g q = _ := h3.fderiv
    rw [h5]
    simp only [ContinuousLinearMap.coe_comp, FunLike.coe_smul, _root_.add_apply, Pi.smul_apply,
      Function.comp_apply, innerSL_apply_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', map_zero, smul_zero, zero_add, Complex.inner]
    have h7 : (2 • (q.1 * halfTurn q.2) ^ (2 - 1)) • halfTurn q.2 •
        (f q * conj (q.1 * halfTurn q.2) * conj (halfTurn q.2)) * conj (f q) =
          ((2 * (‖q.1 * halfTurn q.2‖ ^ 2 * ‖f q‖ ^ 2) : ℝ) : ℂ) := by
      have h8 : halfTurn q.2 * conj (halfTurn q.2) = 1 := by
        rw [Complex.mul_conj', norm_halfTurn]
        norm_num
      push_cast
      rw [← Complex.mul_conj', ← Complex.mul_conj', smul_eq_mul, smul_eq_mul, nsmul_eq_mul, pow_one]
      push_cast
      linear_combination (2 * (q.1 * halfTurn q.2) * f q * conj (q.1 * halfTurn q.2) *
        conj (f q)) * h8
    refine smul_ne_zero two_ne_zero (ne_of_gt (h7 ▸ ?_ : 0 < Complex.re _))
    rw [Complex.ofReal_re]
    linarith
  have hs : ∀ t, halfTurn t = 1 ∨ halfTurn t = -1 → {z | ‖z‖ ≤ 1 ∧ g (z, t) = 0} = twoLoops := by
    intro t ht
    have h1 : ∀ z : ℂ, z * halfTurn t ∈ twoLoops ↔ z ∈ twoLoops := fun z => by
      rcases ht with h | h <;> rw [h]
      · rw [mul_one]
      · rw [mul_neg_one, neg_mem_twoLoops]
    ext z
    exact ⟨fun h => (h1 z).1 ((hiff (z, t)).1 h.2),
      fun h => ⟨(norm_le_of_mem_twoLoops h).1.trans (by norm_num), (hiff (z, t)).2 ((h1 z).2 h)⟩⟩
  rw [hs 0 (Or.inl (halfTurn_of_le (by norm_num))),
    hs 1 (Or.inr (halfTurn_of_ge (by norm_num)))] at key
  have h : halfTwist = {q | q ∈ solidCylinder ∧ g q = 0} := by
    ext q
    exact and_congr_right fun _ => (hiff q).symm
  rwa [h]

/-- The two tubes are vertical near their ends. -/
theorem isVertical_halfTwist : IsVertical halfTwist := by
  have key : ∀ (z : ℂ) (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      halfTurn s = halfTurn t → ((z, s) ∈ halfTwist ↔ (z, t) ∈ halfTwist) :=
    fun z s t hs ht h => and_congr ⟨fun h => ⟨h.1, ht⟩, fun h => ⟨h.1, hs⟩⟩ (by
      show z * halfTurn s ∈ twoLoops ↔ z * halfTurn t ∈ twoLoops
      rw [h])
  refine ⟨1 / 4, by norm_num, fun z t => ⟨fun h0 h1 => ?_, fun h0 h1 => ?_⟩⟩
  · refine key z t 0 ⟨h0, by linarith⟩ ⟨le_rfl, zero_le_one⟩ ?_
    rw [halfTurn_of_le h1.le, halfTurn_of_le (by norm_num)]
  · refine key z t 1 ⟨by linarith, h1⟩ ⟨zero_le_one, le_rfl⟩ ?_
    rw [halfTurn_of_ge (by linarith), halfTurn_of_ge (by norm_num)]

/-- No connected part of the two tubes contains a point of the bottom disc and the point of the top
disc above it. -/
theorem notMem_of_isPreconnected {K : Set (ℂ × ℝ)} (hK : IsPreconnected K) (h : K ⊆ halfTwist)
    {z : ℂ} (h0 : (z, (0 : ℝ)) ∈ K) : (z, (1 : ℝ)) ∉ K := by
  intro h1
  have hc : ContinuousOn (fun q : ℂ × ℝ => (q.1 * halfTurn q.2).re) K :=
    (Complex.continuous_re.comp (continuous_fst.mul
      (contDiff_halfTurn.continuous.comp continuous_snd))).continuousOn
  have h2 := hK.image _ hc
  have h3 : (z * halfTurn 0).re = z.re := by rw [halfTurn_of_le (by norm_num), mul_one]
  have h4 : (z * halfTurn 1).re = -z.re := by
    rw [halfTurn_of_ge (by norm_num), mul_neg_one, Complex.neg_re]
  have h5 : (0 : ℝ) ∈ uIcc (z * halfTurn 0).re (z * halfTurn 1).re := by
    rw [h3, h4]
    rcases le_total 0 z.re with h | h
    · exact mem_uIcc.2 (Or.inr ⟨by linarith, h⟩)
    · exact mem_uIcc.2 (Or.inl ⟨h, by linarith⟩)
  obtain ⟨q, hq, hq0⟩ := h2.ordConnected.uIcc_subset ⟨_, h0, rfl⟩ ⟨_, h1, rfl⟩ h5
  exact (norm_le_of_mem_twoLoops (h hq).2).2 hq0

/-- The half twist is undone by a continuous family of homeomorphisms of the cylinder which fix the
side wall and the bottom disc, but not the top disc. -/
theorem exists_untwist : ∃ H : ℝ → ℂ × ℝ → ℂ × ℝ, Continuous (fun x : ℝ × ℂ × ℝ => H x.1 x.2) ∧
    (∀ s, BijOn (H s) solidCylinder solidCylinder ∧
      ∀ p ∈ solidCylinder, ‖p.1‖ = 1 ∨ p.2 = 0 → H s p = p) ∧
    (∀ p, H 0 p = p) ∧ H 1 '' curtain twoLoops = halfTwist := by
  set a : ℝ → ℂ × ℝ → ℝ := fun s p =>
    s * -(Real.pi * Reparam.step (1 / 4) (3 / 4) p.2) * min 1 (3 * (1 - ‖p.1‖))
  set H : ℝ → ℂ × ℝ → ℂ × ℝ := fun s p => (p.1 * Complex.exp (a s p * Complex.I), p.2)
  have hn : ∀ s p, ‖(H s p).1‖ = ‖p.1‖ := fun s p => by
    show ‖p.1 * Complex.exp (a s p * Complex.I)‖ = ‖p.1‖
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have ha : ∀ s p q, ‖(p : ℂ × ℝ).1‖ = ‖(q : ℂ × ℝ).1‖ → p.2 = q.2 → a s p = a s q :=
    fun s p q h h' => by simp only [a, h, h']
  have hinv : ∀ s p, H (-s) (H s p) = p := fun s p => by
    refine Prod.ext ?_ rfl
    show p.1 * Complex.exp (a s p * Complex.I) * Complex.exp (a (-s) (H s p) * Complex.I) = p.1
    rw [ha (-s) (H s p) p (hn s p) rfl, mul_assoc, ← Complex.exp_add, ← add_mul,
      ← Complex.ofReal_add, show a s p + a (-s) p = 0 by simp only [a]; ring, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, mul_one]
  have hm : ∀ s, MapsTo (H s) solidCylinder solidCylinder := fun s p hp =>
    ⟨mem_closedBall_zero_iff.2 ((hn s p).trans_le (mem_closedBall_zero_iff.1 hp.1)), hp.2⟩
  have hid : ∀ s p, a s p = 0 → H s p = p := fun s p h => by
    refine Prod.ext ?_ rfl
    show p.1 * Complex.exp (a s p * Complex.I) = p.1
    rw [h, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  have hc : Continuous fun x : ℝ × ℂ × ℝ => a x.1 x.2 := by
    have := (Reparam.contDiff_step (1 / 4) (3 / 4)).continuous
    fun_prop
  refine ⟨H, ?_, fun s => ⟨⟨hm s, fun p _ q _ h => ?_, fun p hp => ⟨H (-s) p, hm (-s) hp, ?_⟩⟩,
    fun p _ hp => hid s p ?_⟩, fun p => hid 0 p ?_, ?_⟩
  · have hc' := Complex.continuous_ofReal.comp hc
    exact ((continuous_fst.comp continuous_snd).mul
      (Complex.continuous_exp.comp (hc'.mul continuous_const))).prodMk
        (continuous_snd.comp continuous_snd)
  · rw [← hinv s p, h, hinv s q]
  · have h := hinv (-s) p
    rwa [neg_neg] at h
  · rcases hp with hp | hp
    · simp only [a, hp, sub_self, mul_zero, min_eq_right zero_le_one]
    · simp only [a, hp, Reparam.step_of_le (by norm_num : (1 / 4 : ℝ) < 3 / 4)
        (by norm_num : (0 : ℝ) ≤ 1 / 4), mul_zero, neg_zero, zero_mul]
  · simp only [a, zero_mul]
  · have key : ∀ p : ℂ × ℝ, p.1 ∈ twoLoops → (H 1 p).1 * halfTurn p.2 = p.1 := fun p hp => by
      have h1 : min 1 (3 * (1 - ‖p.1‖)) = 1 :=
        min_eq_left (by linarith [(norm_le_of_mem_twoLoops hp).1])
      show p.1 * Complex.exp (a 1 p * Complex.I) * halfTurn p.2 = p.1
      rw [halfTurn, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
      simp only [a, h1, one_mul, mul_one, neg_add_cancel, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero]
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h1 : p ∈ solidCylinder :=
        ⟨mem_closedBall_zero_iff.2 ((norm_le_of_mem_twoLoops hp.1).1.trans (by norm_num)), hp.2⟩
      exact ⟨hm 1 h1, (key p hp.1).symm ▸ hp.1⟩
    · intro hq
      refine ⟨(q.1 * halfTurn q.2, q.2), ⟨hq.2, hq.1.2⟩, Prod.ext ?_ rfl⟩
      have h1 := key (q.1 * halfTurn q.2, q.2) hq.2
      refine mul_right_cancel₀ (norm_ne_zero_iff.1 ?_) h1
      rw [norm_halfTurn]
      exact one_ne_zero

end ComparisonTheorems.WehrliEmbedded
