/-
The two smoothings of a crossing as hyperbolas, and the saddle between them.
-/
import Canon.BarNatan.EmbeddedCob3

/-!
# Hyperbolas in the disc and the saddle between them

For `-1 < c < 1`, `c ≠ 0`, the hyperbola `re z² = c (1 - |z|²)` meets the closed unit disc in two
arcs.  Their four ends are the points of the circle with `re z² = 0`, for every `c`.  If `c` runs
through an interval about `0`, the hyperbolas sweep out a saddle.

## Main definitions and results

* `RefinedNotions.hyperbola c`: the two arcs.
* `RefinedNotions.diagonalPoints`: their four ends.
* `RefinedNotions.saddleSurface c`: the surface with the level `hyperbola (c t)` at the height `t`.
* `RefinedNotions.isSmoothing_hyperbola`, `RefinedNotions.isCobordism_saddleSurface`,
  `RefinedNotions.isVertical_saddleSurface`: they are a smoothing and a cobordism.
-/

open Set Metric BarNatan CylinderCobordism EmbeddedCob3
open scoped ContDiff

namespace RefinedNotions

/-- The part of the hyperbola `re z² = c (1 - |z|²)` in the closed unit disc. -/
def hyperbola (c : ℝ) : Set ℂ := {z | ‖z‖ ≤ 1 ∧ (z ^ 2).re = c * (1 - ‖z‖ ^ 2)}

/-- The four ends of the hyperbolas. -/
def diagonalPoints : Set ℂ := {z | ‖z‖ = 1 ∧ (z ^ 2).re = 0}

/-- The surface in the cylinder whose level at the height `t` is the hyperbola with the parameter
`c t`. -/
def saddleSurface (c : ℝ → ℝ) : Set (ℂ × ℝ) :=
  {p | p.1 ∈ hyperbola (c p.2) ∧ p.2 ∈ Icc (0 : ℝ) 1}

/-- The squared norm in real coordinates. -/
theorem sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]

/-- The real part of the square in real coordinates. -/
theorem re_sq_eq (z : ℂ) : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
  simp [pow_two]

/-- The hyperbola in real coordinates. -/
theorem mem_hyperbola_iff {c : ℝ} {z : ℂ} : z ∈ hyperbola c ↔
    ‖z‖ ≤ 1 ∧ (1 + c) * z.re ^ 2 - (1 - c) * z.im ^ 2 - c = 0 := by
  rw [hyperbola, mem_ofPred_eq, re_sq_eq, sq_norm_eq]
  exact and_congr_right fun _ => ⟨fun e => by linarith, fun e => by linarith⟩

/-- A point of the circle lies on every hyperbola or on none. -/
theorem mem_hyperbola_iff_of_norm_eq_one {c : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    z ∈ hyperbola c ↔ z ∈ diagonalPoints := by
  simp [hyperbola, diagonalPoints, hz]

/-- The differential of the function whose zeros are the saddle. -/
theorem exists_hasFDerivAt {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (q : ℂ × ℝ) :
    ∃ L : ℂ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun p : ℂ × ℝ =>
        (1 + c p.2) * p.1.re ^ 2 - (1 - c p.2) * p.1.im ^ 2 - c p.2) L q ∧
      ∀ v : ℂ × ℝ, L v = 2 * (1 + c q.2) * q.1.re * v.1.re - 2 * (1 - c q.2) * q.1.im * v.1.im +
        deriv c q.2 * v.2 * (q.1.re ^ 2 + q.1.im ^ 2 - 1) := by
  have h1 : HasFDerivAt (fun p : ℂ × ℝ => p.1.re) (Complex.reCLM.comp (.fst ℝ ℂ ℝ)) q :=
    Complex.reCLM.hasFDerivAt.comp q hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℂ × ℝ => p.1.im) (Complex.imCLM.comp (.fst ℝ ℂ ℝ)) q :=
    Complex.imCLM.hasFDerivAt.comp q hasFDerivAt_fst
  have h3 : HasFDerivAt (fun p : ℂ × ℝ => c p.2) (deriv c q.2 • .snd ℝ ℂ ℝ) q :=
    (hc.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_snd
  refine ⟨_, (((h3.const_add 1).mul (h1.pow 2)).sub ((h3.const_sub 1).mul (h2.pow 2))).sub h3,
    fun v => ?_⟩
  simp
  ring

/-- **The hyperbola is a smooth curve.**  Its equation has a differential that does not vanish along
the circles about the centre, off the two axes, nor along one of the axes, near the vertices. -/
theorem isNeatCurve_hyperbola {c : ℝ} (h0 : c ≠ 0) (h1 : |c| < 1) : IsNeatCurve (hyperbola c) := by
  have hL : ∀ q : ℂ, ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (fun z : ℂ =>
      (1 + c) * z.re ^ 2 - (1 - c) * z.im ^ 2 - c) L q ∧
      ∀ v : ℂ, L v = 2 * (1 + c) * q.re * v.re - 2 * (1 - c) * q.im * v.im := fun q => by
    obtain ⟨L, hL, hv⟩ := exists_hasFDerivAt (c := fun _ => c) contDiff_const (q, 0)
    exact ⟨L.comp (.inl ℝ ℂ ℝ), hL.comp q (f := fun z : ℂ => (z, (0 : ℝ)))
      (hasFDerivAt_prodMk_left q 0), fun v => by simp [hv]⟩
  obtain ⟨ha, hb⟩ := abs_lt.1 h1
  have key : ∀ (p : ℂ) (U : Set ℂ) (v : ℂ → ℂ), p ∈ U → IsOpen U →
      (∀ q ∈ U, IsTangentToDisc q (v q) ∧
        2 * (1 + c) * q.re * (v q).re - 2 * (1 - c) * q.im * (v q).im ≠ 0) →
      ∃ (U : Set ℂ) (g : ℂ → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ g ∧
        (∀ q ∈ U, ∃ v, IsTangentToDisc q v ∧ fderiv ℝ g q v ≠ 0) ∧
        hyperbola c ∩ U = {q | q ∈ U ∧ q ∈ closedBall (0 : ℂ) 1 ∧ g q = 0} := by
    intro p U v hp hU hv
    refine ⟨U, fun z => (1 + c) * z.re ^ 2 - (1 - c) * z.im ^ 2 - c, hU, hp,
      ((contDiff_const.mul (Complex.reCLM.contDiff.pow 2)).sub
        (contDiff_const.mul (Complex.imCLM.contDiff.pow 2))).sub contDiff_const, fun q hq => ?_, ?_⟩
    · obtain ⟨L, hL, h⟩ := hL q
      refine ⟨v q, (hv q hq).1, ?_⟩
      rw [hL.fderiv, h]
      exact (hv q hq).2
    · ext q
      rw [mem_inter_iff, mem_hyperbola_iff, ← mem_closedBall_zero_iff]
      exact and_comm
  intro p hp
  obtain ⟨hp1, hp2⟩ := mem_hyperbola_iff.1 hp
  by_cases h : p.re * p.im = 0
  · have hlt : ‖p‖ < 1 := hp1.lt_of_ne fun e => by
      have h' := sq_norm_eq p
      rw [e] at h'
      rcases mul_eq_zero.1 h with h | h <;> rw [h] at h' hp2 <;> nlinarith
    by_cases hre : p.re = 0
    · have him : p.im ≠ 0 := fun him => h0 (by rw [hre, him] at hp2; linarith)
      refine key p {q | ‖q‖ < 1 ∧ q.im ≠ 0} (fun _ => Complex.I) ⟨hlt, him⟩
        ((isOpen_lt continuous_norm continuous_const).inter
          (isOpen_ne_fun Complex.continuous_im continuous_const))
        fun q hq => ⟨fun e => absurd e hq.1.ne, ?_⟩
      have : 2 * (1 - c) * q.im ≠ 0 := mul_ne_zero (by linarith) hq.2
      simpa using this
    · refine key p {q | ‖q‖ < 1 ∧ q.re ≠ 0} (fun _ => 1) ⟨hlt, hre⟩
        ((isOpen_lt continuous_norm continuous_const).inter
          (isOpen_ne_fun Complex.continuous_re continuous_const))
        fun q hq => ⟨fun e => absurd e hq.1.ne, ?_⟩
      have : 2 * (1 + c) * q.re ≠ 0 := mul_ne_zero (by linarith) hq.2
      simpa using this
  · refine key p {q | q.re * q.im ≠ 0} (fun q => Complex.I * q) h
      (isOpen_ne_fun (Complex.continuous_re.mul Complex.continuous_im) continuous_const)
      fun q hq => ⟨fun _ => by simp; ring, ?_⟩
    have : 2 * (1 + c) * q.re * (Complex.I * q).re - 2 * (1 - c) * q.im * (Complex.I * q).im =
      -4 * (q.re * q.im) := by simp; ring
    rw [this]
    exact mul_ne_zero (by norm_num) hq

/-- **The two arcs are a smoothing** with the four diagonal points as its boundary. -/
theorem isSmoothing_hyperbola {c : ℝ} (h0 : c ≠ 0) (h1 : |c| < 1) :
    IsSmoothing diagonalPoints (hyperbola c) := by
  have hsub : hyperbola c ⊆ closedBall 0 1 := fun z hz => mem_closedBall_zero_iff.2 hz.1
  refine ⟨?_, (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ hsub, hsub,
    isNeatCurve_hyperbola h0 h1, ?_⟩
  · have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine (((toFinite ({1, -1} : Set ℝ)).prod (toFinite ({1, -1} : Set ℝ))).preimage
      (f := fun z : ℂ => (√2 * z.re, √2 * z.im)) fun z _ w _ h => ?_).subset fun z hz => ?_
    · have h0 : √2 ≠ 0 := by positivity
      exact Complex.ext (mul_left_cancel₀ h0 (Prod.ext_iff.1 h).1)
        (mul_left_cancel₀ h0 (Prod.ext_iff.1 h).2)
    · have e1 := sq_norm_eq z
      have e2 := re_sq_eq z
      rw [hz.1] at e1
      rw [hz.2] at e2
      exact ⟨sq_eq_one_iff.1 (by rw [mul_pow, h2]; linarith),
        sq_eq_one_iff.1 (by rw [mul_pow, h2]; linarith)⟩
  · exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_eq (by fun_prop) (by fun_prop))
  · ext z
    rw [mem_inter_iff, mem_sphere_zero_iff_norm]
    exact ⟨fun h => (mem_hyperbola_iff_of_norm_eq_one h.2).1 h.1,
      fun h => ⟨(mem_hyperbola_iff_of_norm_eq_one h.1).2 h, h.1⟩⟩

/-- **The saddle is a smooth surface** if `c` passes through `0` only with a derivative that is not
`0`, and not at the two ends. -/
theorem isNeatSurface_saddleSurface {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (h1 : ∀ t, |c t| < 1)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, c t = 0 → t ∈ Ioo (0 : ℝ) 1 ∧ deriv c t ≠ 0) :
    IsNeatSurface (saddleSurface c) := by
  have key : ∀ (p : ℂ × ℝ) (U : Set (ℂ × ℝ)) (v : ℂ × ℝ → ℂ × ℝ), p ∈ U → IsOpen U →
      (∀ q ∈ U, IsTangentToCylinder q (v q) ∧
        2 * (1 + c q.2) * q.1.re * (v q).1.re - 2 * (1 - c q.2) * q.1.im * (v q).1.im +
        deriv c q.2 * (v q).2 * (q.1.re ^ 2 + q.1.im ^ 2 - 1) ≠ 0) →
      ∃ (U : Set (ℂ × ℝ)) (g : ℂ × ℝ → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ g ∧
        (∀ q ∈ U, ∃ v, IsTangentToCylinder q v ∧ fderiv ℝ g q v ≠ 0) ∧
        saddleSurface c ∩ U = {q | q ∈ U ∧ q ∈ solidCylinder ∧ g q = 0} := by
    intro p U v hp hU hv
    have hc2 : ContDiff ℝ ∞ fun q : ℂ × ℝ => c q.2 := hc.comp contDiff_snd
    refine ⟨U, fun q => (1 + c q.2) * q.1.re ^ 2 - (1 - c q.2) * q.1.im ^ 2 - c q.2, hU, hp,
      (((contDiff_const.add hc2).mul ((Complex.reCLM.contDiff.comp contDiff_fst).pow 2)).sub
        ((contDiff_const.sub hc2).mul ((Complex.imCLM.contDiff.comp contDiff_fst).pow 2))).sub hc2,
      fun q hq => ?_, ?_⟩
    · obtain ⟨L, hL, h⟩ := exists_hasFDerivAt hc q
      refine ⟨v q, (hv q hq).1, ?_⟩
      rw [hL.fderiv, h]
      exact (hv q hq).2
    · ext q
      rw [mem_inter_iff, saddleSurface, mem_ofPred_eq, mem_hyperbola_iff, mem_ofPred_eq,
        mem_solidCylinder', mem_Icc]
      tauto
  rintro p ⟨hp, hp'⟩
  obtain ⟨hp1, hp2⟩ := mem_hyperbola_iff.1 hp
  have hball : IsOpen {q : ℂ × ℝ | ‖q.1‖ < 1} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have hre' : Continuous fun q : ℂ × ℝ => q.1.re := Complex.continuous_re.comp continuous_fst
  have him' : Continuous fun q : ℂ × ℝ => q.1.im := Complex.continuous_im.comp continuous_fst
  have hc1 : ∀ t, 1 + c t ≠ 0 ∧ 1 - c t ≠ 0 := fun t => by
    obtain ⟨ha, hb⟩ := abs_lt.1 (h1 t)
    exact ⟨by linarith, by linarith⟩
  by_cases h : p.1.re * p.1.im = 0
  · have hlt : ‖p.1‖ < 1 := hp1.lt_of_ne fun e => by
      have h' := sq_norm_eq p.1
      rw [e] at h'
      obtain ⟨ha, hb⟩ := abs_lt.1 (h1 p.2)
      rcases mul_eq_zero.1 h with h | h <;> rw [h] at h' hp2 <;> nlinarith
    by_cases hre : p.1.re = 0
    · by_cases him : p.1.im = 0
      · obtain ⟨ht, hd⟩ := h0 p.2 hp' (by rw [hre, him] at hp2; linarith)
        refine key p {q | ‖q.1‖ < 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 ∧ deriv c q.2 ≠ 0} (fun _ => (0, 1))
          ⟨hlt, ht, hd⟩ (hball.inter ((isOpen_Ioo.preimage continuous_snd).inter
          (isOpen_ne_fun ((hc.continuous_deriv (by simp)).comp continuous_snd) continuous_const)))
          fun q hq => ⟨⟨fun e => absurd e hq.1.ne, fun e => ?_⟩, ?_⟩
        · rcases e with e | e
          exacts [absurd e hq.2.1.1.ne', absurd e hq.2.1.2.ne]
        · have : q.1.re ^ 2 + q.1.im ^ 2 - 1 ≠ 0 := by
            nlinarith [norm_nonneg q.1, sq_norm_eq q.1, hq.1]
          simpa using ⟨hq.2.2, this⟩
      · refine key p {q | ‖q.1‖ < 1 ∧ q.1.im ≠ 0} (fun _ => (Complex.I, 0)) ⟨hlt, him⟩
          (hball.inter (isOpen_ne_fun him' continuous_const))
          fun q hq => ⟨⟨fun e => absurd e hq.1.ne, fun _ => rfl⟩, ?_⟩
        simpa using ⟨(hc1 q.2).2, hq.2⟩
    · refine key p {q | ‖q.1‖ < 1 ∧ q.1.re ≠ 0} (fun _ => (1, 0)) ⟨hlt, hre⟩
        (hball.inter (isOpen_ne_fun hre' continuous_const))
        fun q hq => ⟨⟨fun e => absurd e hq.1.ne, fun _ => rfl⟩, ?_⟩
      simpa using ⟨(hc1 q.2).1, hq.2⟩
  · refine key p {q | q.1.re * q.1.im ≠ 0} (fun q => (Complex.I * q.1, 0)) h
      (isOpen_ne_fun (hre'.mul him') continuous_const)
      fun q hq => ⟨⟨fun _ => by simp; ring, fun _ => rfl⟩, ?_⟩
    have : 2 * (1 + c q.2) * q.1.re * (Complex.I * q.1).re -
        2 * (1 - c q.2) * q.1.im * (Complex.I * q.1).im +
        deriv c q.2 * 0 * (q.1.re ^ 2 + q.1.im ^ 2 - 1) = -4 * (q.1.re * q.1.im) := by simp; ring
    rw [this]
    exact mul_ne_zero (by norm_num) hq

/-- **The saddle is a cobordism** between the two smoothings at its ends. -/
theorem isCobordism_saddleSurface {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (h1 : ∀ t, |c t| < 1)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, c t = 0 → t ∈ Ioo (0 : ℝ) 1 ∧ deriv c t ≠ 0) :
    IsCobordism diagonalPoints (hyperbola (c 0)) (hyperbola (c 1)) (saddleSurface c) := by
  have hsub : saddleSurface c ⊆ solidCylinder := fun p hp => mem_solidCylinder'.2 ⟨hp.1.1, hp.2⟩
  refine ⟨isSmoothing_hyperbola (fun h => (h0 0 (by simp) h).1.1.ne rfl) (h1 0),
    isSmoothing_hyperbola (fun h => (h0 1 (by simp) h).1.2.ne rfl) (h1 1),
    ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).of_isClosed_subset ?_ hsub, hsub,
    isNeatSurface_saddleSurface hc h1 h0, fun z => by simp [saddleSurface],
    fun z => by simp [saddleSurface],
    fun z t hz => and_congr_left fun _ => mem_hyperbola_iff_of_norm_eq_one hz⟩
  have hc' : Continuous fun p : ℂ × ℝ => c p.2 := hc.continuous.comp continuous_snd
  exact ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
    (isClosed_eq (f := fun p : ℂ × ℝ => (p.1 ^ 2).re)
      (g := fun p : ℂ × ℝ => c p.2 * (1 - ‖p.1‖ ^ 2)) (by fun_prop) (by fun_prop))).inter
    (isClosed_Icc.preimage continuous_snd)

/-- The saddle is vertical near the two discs if `c` is constant near `0` and near `1`. -/
theorem isVertical_saddleSurface {c : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (h0 : ∀ t ∈ Ico 0 ε, c t = c 0)
    (h1 : ∀ t ∈ Ioc (1 - ε) 1, c t = c 1) : IsVertical (saddleSurface c) := by
  refine ⟨min ε 1, lt_min hε one_pos, fun z t => ⟨fun ht ht' => ?_, fun ht ht' => ?_⟩⟩
  · obtain ⟨h2, h3⟩ := lt_min_iff.1 ht'
    simp [saddleSurface, h0 t ⟨ht, h2⟩, ht, h3.le]
  · have h2 : 1 - ε < t := by linarith [min_le_left ε 1]
    have h3 : 0 < t := by linarith [min_le_right ε 1]
    simp [saddleSurface, h1 t ⟨h2, ht'⟩, ht', h3.le]

end RefinedNotions
