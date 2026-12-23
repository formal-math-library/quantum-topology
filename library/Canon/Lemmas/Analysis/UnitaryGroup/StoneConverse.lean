/-
Every self-adjoint operator on a Hilbert space generates a unitary group.
-/
import Canon.Lemmas.Analysis.InnerProductSpace.EssentiallySelfAdjoint
import Canon.Lemmas.Analysis.UnitaryGroup.GeneratorGraph
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Self-adjoint operators generate unitary groups

The half of Stone's theorem that goes from operators to groups.  The Cayley transform `V` of a
self-adjoint operator `A` is unitary, and `exp (i t A) (1 - V) ^ 2` is a continuous function
of `V`.

## Main results

* `LinearPMap.exists_apply_add_smul_eq`: the operator `A + i r` is onto for real `r ≠ 0`.
* `UnitaryGroup.exists_cayleyTransform`: the Cayley transform of `A` is unitary.
* `UnitaryGroup.existsUnique_generator_eq`: exactly one unitary group has the generator `A`.
* `UnitaryGroup.bijOn_generator`: unitary groups and self-adjoint operators correspond.
-/

open scoped LinearPMap InnerProductSpace Topology
open Filter Complex

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace LinearPMap

variable {A : H →ₗ.[ℂ] H}

/-- For a symmetric operator `A` and real `r` the squared norm of `A x + i r x` is
`‖A x‖ ^ 2 + r ^ 2 ‖x‖ ^ 2`. -/
theorem norm_apply_add_smul_sq (hA : A.IsFormalAdjoint A) (r : ℝ) (x : A.domain) :
    ‖A x + (r * I : ℂ) • (x : H)‖ ^ 2 = ‖A x‖ ^ 2 + r ^ 2 * ‖(x : H)‖ ^ 2 := by
  have h : (⟪A x, (x : H)⟫_ℂ).im = 0 := by
    have h1 := congrArg im (hA x x)
    rw [← inner_conj_symm (x : H), conj_im] at h1
    linarith
  rw [@norm_add_sq ℂ, inner_smul_right, norm_smul, mul_pow]
  simp [h, sq_abs]

variable [CompleteSpace H]

/-- For a self-adjoint operator `A` and real `r ≠ 0` the operator `A + i r` is onto. -/
theorem exists_apply_add_smul_eq (hA : IsSelfAdjoint A) {r : ℝ} (hr : r ≠ 0) (y : H) :
    ∃ x : A.domain, A x + (r * I : ℂ) • (x : H) = y := by
  have hd := hA.dense_domain
  have hsymm : A.IsFormalAdjoint A := by
    simpa only [isSelfAdjoint_def.1 hA] using A.adjoint_isFormalAdjoint hd
  have hnorm := norm_apply_add_smul_sq hsymm
  let f : A.graph →L[ℂ] H :=
    (ContinuousLinearMap.snd ℂ H H + (r * I : ℂ) • ContinuousLinearMap.fst ℂ H H) ∘L
      A.graph.subtypeL
  have hf (x : A.domain) : f ⟨_, A.mem_graph x⟩ = A x + (r * I : ℂ) • (x : H) := rfl
  have hbound (p : A.graph) : ‖p‖ ≤ ((1 + |r|⁻¹).toNNReal : ℝ) * ‖f p‖ := by
    obtain ⟨⟨a, b⟩, hp⟩ := p
    obtain ⟨x, rfl, rfl⟩ := A.mem_graph_iff.1 hp
    have h1 := hnorm r x
    have h2 : ‖A x‖ ≤ ‖f ⟨_, A.mem_graph x⟩‖ := by
      rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, hf, h1]
      exact le_add_of_nonneg_right (by positivity)
    have h3 : ‖(x : H)‖ ≤ |r|⁻¹ * ‖f ⟨_, A.mem_graph x⟩‖ := by
      rw [← div_eq_inv_mul, le_div_iff₀ (abs_pos.2 hr),
        ← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero, hf, h1, mul_pow, sq_abs,
        mul_comm]
      exact le_add_of_nonneg_left (by positivity)
    have h4 := norm_nonneg (f ⟨_, A.mem_graph x⟩)
    rw [Real.coe_toNNReal _ (by positivity), add_mul, one_mul]
    exact max_le (h3.trans (le_add_of_nonneg_left h4))
      (h2.trans (le_add_of_nonneg_right (by positivity)))
  have := hA.isClosed.completeSpace_coe
  have hclosed : _root_.IsClosed (LinearMap.range f.toLinearMap : Set H) := by
    simpa using! (f.antilipschitz_of_bound hbound).isClosed_range f.uniformContinuous
  have := hclosed.completeSpace_coe
  have htop : LinearMap.range f.toLinearMap = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro y hy
    have hy' (x : A.domain) : ⟪(r * I : ℂ) • y, (x : H)⟫_ℂ = ⟪y, A x⟫_ℂ := by
      have h1 := (Submodule.mem_orthogonal' _ _).1 hy _ ⟨⟨_, A.mem_graph x⟩, rfl⟩
      have h2 : ⟪y, A x + (r * I : ℂ) • (x : H)⟫_ℂ = 0 := h1
      rw [inner_add_right, inner_smul_right] at h2
      rw [inner_smul_left, map_mul, conj_ofReal, conj_I]
      linear_combination -h2
    have hdom := A.mem_adjoint_domain_of_exists y ⟨_, hy'⟩
    have hmem : (y, (r * I : ℂ) • y) ∈ A†.graph := by
      simpa only [adjoint_apply_eq hd ⟨y, hdom⟩ hy'] using A†.mem_graph ⟨y, hdom⟩
    rw [isSelfAdjoint_def.1 hA] at hmem
    obtain ⟨x, rfl, hx⟩ := A.mem_graph_iff.1 hmem
    have h1 := hnorm (-r) x
    rw [hx, ofReal_neg, neg_mul, neg_smul, add_neg_cancel, norm_zero] at h1
    have h2 : 0 ≤ ‖(r * I : ℂ) • (x : H)‖ ^ 2 := by positivity
    have h3 : 0 < r ^ 2 := by positivity
    have h4 : ‖(x : H)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖(x : H)‖]
    simpa using h4
  obtain ⟨⟨⟨a, b⟩, hp⟩, rfl⟩ := LinearMap.range_eq_top.1 htop y
  obtain ⟨x, rfl, rfl⟩ := A.mem_graph_iff.1 hp
  exact ⟨x, rfl⟩

end LinearPMap

namespace UnitaryGroup

/-- The real number `a` with Cayley transform `z = (a - i) / (a + i)`, for `z ≠ 1` on the unit
circle. -/
private def cayleyParam (z : ℂ) : ℝ := (I * (1 + z) / (1 - z)).re

/-- The function `z ↦ exp (i t a) (1 - z) ^ 2` of the unit circle, where `a` is the real number with
Cayley transform `z`. -/
private def cayleyExp (t : ℝ) (z : ℂ) : ℂ := exp (I * (t * cayleyParam z : ℝ)) * (1 - z) ^ 2

/-- On the circle `a (1 - z) = i (1 + z)`. -/
private theorem sub_mul_cayleyParam {z : ℂ} (hz : ‖z‖ = 1) (h : z ≠ 1) :
    (1 - z) * cayleyParam z = I * (1 + z) := by
  have h1 : (1 - z) ≠ 0 := sub_ne_zero.2 h.symm
  have h2 : I * (1 + z) / (1 - z) = cayleyParam z := by
    refine ((conj_eq_iff_re).1 ?_).symm
    have h3 : z * (starRingEnd ℂ) z = 1 := by rw [mul_conj, normSq_eq_norm_sq, hz]; simp
    have h4 : 1 - (starRingEnd ℂ) z ≠ 0 := by
      rw [← map_one (starRingEnd ℂ), ← map_sub]
      exact (map_ne_zero _).2 h1
    rw [map_div₀, map_mul, _root_.map_add, map_sub, map_one, conj_I, div_eq_div_iff h4 h1]
    linear_combination 2 * I * h3
  rw [← h2, mul_div_cancel₀ _ h1]

/-- On the circle `|a| |1 - z| ≤ 2`. -/
private theorem abs_cayleyParam_mul_le {z : ℂ} (hz : ‖z‖ = 1) : |cayleyParam z| * ‖1 - z‖ ≤ 2 := by
  obtain rfl | h := eq_or_ne z 1
  · simp
  rw [← Real.norm_eq_abs, ← norm_real, ← norm_mul, mul_comm, sub_mul_cayleyParam hz h, norm_mul,
    norm_I, one_mul]
  exact (norm_add_le _ _).trans (by rw [norm_one, hz]; norm_num)

/-- The functions of the circle multiply like exponentials. -/
private theorem cayleyExp_mul (s t : ℝ) (z : ℂ) :
    cayleyExp s z * cayleyExp t z = cayleyExp (s + t) z * cayleyExp 0 z := by
  simp only [cayleyExp, add_mul, ofReal_add, mul_add, Complex.exp_add, zero_mul, ofReal_zero,
    mul_zero, exp_zero]
  ring

/-- The function has the modulus of `(1 - z) ^ 2`. -/
private theorem norm_cayleyExp (t : ℝ) (z : ℂ) : ‖cayleyExp t z‖ = ‖1 - z‖ ^ 2 := by
  rw [cayleyExp, norm_mul, norm_exp_I_mul_ofReal, one_mul, norm_pow]

/-- The function is continuous on the circle. -/
private theorem continuousOn_cayleyExp (t : ℝ) :
    ContinuousOn (cayleyExp t) (Metric.sphere 0 1) := by
  refine continuousOn_of_forall_continuousAt fun z _ => ?_
  obtain rfl | h := eq_or_ne z 1
  · have h0 : cayleyExp t 1 = 0 := by simp [cayleyExp]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_cayleyExp]
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  · have h1 : ContinuousAt cayleyParam z := continuous_re.continuousAt.comp
      (ContinuousAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.2 h.symm))
    unfold cayleyExp
    fun_prop

/-- The function has derivative `-(1 + z) (1 - z)` at `t = 0`, uniformly on the circle. -/
private theorem norm_cayleyExp_sub_le (t : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖cayleyExp t z - (1 - z) ^ 2 + t * ((1 + z) * (1 - z))‖ ≤ 8 * t ^ 2 := by
  obtain rfl | h := eq_or_ne z 1
  · simp [cayleyExp]
    positivity
  set a := cayleyParam z
  have h1 : cayleyExp t z - (1 - z) ^ 2 + t * ((1 + z) * (1 - z)) =
      (exp (I * (t * a : ℝ)) - 1 - I * (t * a : ℝ)) * (1 - z) ^ 2 := by
    rw [cayleyExp]
    push_cast
    linear_combination (I * t * (1 - z)) * sub_mul_cayleyParam hz h + t * (1 + z) * (1 - z) * I_sq
  have h2 (x : ℝ) : ‖exp (I * x) - 1 - I * x‖ ≤ 2 * x ^ 2 := by
    have h3 : ‖I * x‖ = |x| := by simp
    obtain h | h := le_total |x| 1
    · refine (norm_exp_sub_one_sub_id_le (h3.trans_le h)).trans ?_
      rw [h3, sq_abs]
      nlinarith [sq_nonneg x]
    · refine (norm_sub_le _ _).trans
        ((add_le_add Real.norm_exp_I_mul_ofReal_sub_one_le h3.le).trans ?_)
      rw [Real.norm_eq_abs, ← sq_abs]
      nlinarith
  rw [h1, norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_right (h2 _) (by positivity)).trans ?_
  have h3 := pow_le_pow_left₀ (by positivity) (abs_cayleyParam_mul_le hz) 2
  rw [mul_pow, sq_abs] at h3
  nlinarith [sq_nonneg t]

variable [CompleteSpace H] {A : H →ₗ.[ℂ] H}

/-- The Cayley transform of a self-adjoint operator is unitary. -/
theorem exists_cayleyTransform (hA : IsSelfAdjoint A) :
    ∃ V ∈ unitary (H →L[ℂ] H), ∀ x : A.domain,
      V (A x + I • (x : H)) = A x - I • (x : H) := by
  have hsymm : A.IsFormalAdjoint A := by
    simpa only [LinearPMap.isSelfAdjoint_def.1 hA] using A.adjoint_isFormalAdjoint hA.dense_domain
  let e (r : ℝ) : A.domain →ₗ[ℂ] H := A.toFun + (r * I : ℂ) • A.domain.subtype
  have he (r : ℝ) (x : A.domain) : e r x = A x + (r * I : ℂ) • (x : H) := rfl
  have hd (r : ℝ) (hr : r ≠ 0) : DenseRange (e r) :=
    Function.Surjective.denseRange (LinearPMap.exists_apply_add_smul_eq hA hr)
  have hn (x : A.domain) : ‖e (-1) (LinearEquiv.refl ℂ A.domain x)‖ = ‖e 1 x‖ := by
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, LinearEquiv.refl_apply, he, he,
      LinearPMap.norm_apply_add_smul_sq hsymm, LinearPMap.norm_apply_add_smul_sq hsymm]
    simp
  refine ⟨_, (Unitary.linearIsometryEquiv.symm ((LinearEquiv.refl ℂ A.domain).extendOfIsometry
    (e 1) (e (-1)) (hd _ one_ne_zero) (hd _ (by norm_num)) hn)).2, fun x => ?_⟩
  have h := LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl ℂ A.domain) (e 1) (e (-1))
    (hd _ one_ne_zero) (hd _ (by norm_num)) hn x
  simpa [he, sub_eq_add_neg] using h

/-- **Stone's theorem**, from operators to groups: every self-adjoint operator is the generator of
exactly one unitary group. -/
theorem existsUnique_generator_eq (hA : IsSelfAdjoint A) :
    ∃! U : ℝ → H →L[ℂ] H, UnitaryGroup U ∧ generator U = A := by
  obtain ⟨V, hV, hVA⟩ := exists_cayleyTransform hA
  have hsp {z : ℂ} (hz : z ∈ spectrum ℂ V) : ‖z‖ = 1 := by
    simpa using spectrum.subset_circle_of_unitary hV hz
  have hnormal : IsStarNormal V := ⟨by
    rw [commute_iff_eq, (Unitary.mem_iff.1 hV).1, (Unitary.mem_iff.1 hV).2]⟩
  have hc (t : ℝ) : ContinuousOn (cayleyExp t) (spectrum ℂ V) :=
    (continuousOn_cayleyExp t).mono fun z hz => by simpa using hsp hz
  let S (t : ℝ) : H →L[ℂ] H := cfc (cayleyExp t) V
  have hmul (s t : ℝ) (y : H) : S s (S t y) = S (s + t) (S 0 y) := by
    have h : S s * S t = S (s + t) * S 0 := by
      simp only [S]
      rw [← cfc_mul _ _ V (hc s) (hc t), ← cfc_mul _ _ V (hc _) (hc 0)]
      exact cfc_congr fun z _ => cayleyExp_mul s t z
    exact DFunLike.congr_fun h y
  have hnorm (t : ℝ) (y : H) : ‖S t y‖ = ‖S 0 y‖ := by
    have h (t : ℝ) : star (S t) * S t = cfc (fun z : ℂ => (‖1 - z‖ ^ 4 : ℝ) : ℂ → ℂ) V := by
      simp only [S]
      rw [← cfc_star, ← cfc_mul _ _ V (hc t).star (hc t)]
      refine cfc_congr fun z _ => ?_
      rw [star_def, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq, norm_cayleyExp, ← pow_mul]
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
      ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right,
      ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right]
    exact congrArg (fun T : H →L[ℂ] H => re ⟪y, T y⟫_ℂ) ((h t).trans (h 0).symm)
  have hone : cfc (fun z : ℂ => 1 - z) V = 1 - V := by
    rw [cfc_sub (fun _ : ℂ => 1) (fun z => z) V, cfc_const_one ℂ V, cfc_id' ℂ V]
  have hS0 : S 0 = (1 - V) ^ 2 := by
    rw [← hone, ← cfc_pow (fun z : ℂ => 1 - z) 2 V]
    exact cfc_congr fun z _ => by simp [cayleyExp]
  have hbound (t : ℝ) : ‖S t - S 0 + (t : ℂ) • ((1 + V) * (1 - V))‖ ≤ 8 * t ^ 2 := by
    have h : S t - S 0 + (t : ℂ) • ((1 + V) * (1 - V)) =
        cfc (fun z : ℂ => cayleyExp t z - (1 - z) ^ 2 + t * ((1 + z) * (1 - z))) V := by
      rw [cfc_add V (fun z => cayleyExp t z - (1 - z) ^ 2) (fun z => t * ((1 + z) * (1 - z)))
        ((hc t).sub (by fun_prop)), cfc_sub _ (fun z : ℂ => (1 - z) ^ 2) V (hc t),
        cfc_pow (fun z : ℂ => 1 - z) 2 V, cfc_const_mul (t : ℂ) (fun z => (1 + z) * (1 - z)) V,
        cfc_mul (fun z : ℂ => 1 + z) (fun z => 1 - z) V, cfc_add V (fun _ : ℂ => 1) (fun z => z),
        cfc_const_one ℂ V, cfc_id' ℂ V, hone, hS0]
    rw [h]
    exact norm_cfc_le (by positivity) fun z hz => norm_cayleyExp_sub_le t (hsp hz)
  have hderiv (y : H) : HasDerivAt (fun t => S t y) (-((1 + V) ((1 - V) y))) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine (Asymptotics.IsBigO.of_bound (8 * ‖y‖) (.of_forall fun t => ?_)).trans_isLittleO
      (Asymptotics.isLittleO_pow_id one_lt_two)
    have h := (S t - S 0 + (t : ℂ) • ((1 + V) * (1 - V))).le_of_opNorm_le (hbound t) y
    rw [zero_add, smul_neg, sub_neg_eq_add, norm_pow, Real.norm_eq_abs, sq_abs]
    exact h.trans_eq (by ring)
  have hrange (x : A.domain) : (1 - V) ((2 * I)⁻¹ • (A x + I • (x : H))) = x ∧
      I • (1 + V) ((2 * I)⁻¹ • (A x + I • (x : H))) = A x := by
    have h2 : (2 * I)⁻¹ * (2 * I) = 1 := inv_mul_cancel₀ (by simp)
    constructor
    · rw [map_smul, sub_apply, one_apply_eq_self, hVA]
      linear_combination (norm := module) h2 • (x : H)
    · rw [map_smul, add_apply, one_apply_eq_self, hVA]
      linear_combination (norm := module) h2 • A x
  have hd1 : DenseRange (1 - V : H →L[ℂ] H) := hA.dense_domain.mono fun x hx =>
    ⟨_, (hrange ⟨x, hx⟩).1⟩
  have hd : DenseRange (S 0) := by
    rw [hS0, pow_two]
    exact hd1.comp hd1 (1 - V).continuous
  let U (t : ℝ) : H →L[ℂ] H := (S t).toLinearMap.extendOfNorm (S 0).toLinearMap
  have hUS (t : ℝ) (y : H) : U t (S 0 y) = S t y :=
    LinearMap.extendOfNorm_eq hd ⟨1, fun y => by simpa using (hnorm t y).le⟩ y
  have hext {f g : H → H} (hf : Continuous f) (hg : Continuous g)
      (h : ∀ y, f (S 0 (S 0 y)) = g (S 0 (S 0 y))) (x : H) : f x = g x :=
    congrFun ((hd.comp hd (S 0).continuous).equalizer hf hg (funext h)) x
  have hiso (t : ℝ) (x : H) : ‖U t x‖ = ‖x‖ :=
    hd.induction (fun _ ⟨y, hy⟩ => by rw [← hy, hUS, hnorm])
      (isClosed_eq (U t).continuous.norm continuous_norm) x
  have hU : UnitaryGroup U := by
    refine ⟨?_, fun s t => ?_, hiso, fun x => ?_⟩
    · ext x
      exact hext (U 0).continuous continuous_id (fun y => hUS 0 _) x
    · ext x
      refine hext (U (s + t)).continuous ((U s).continuous.comp (U t).continuous) (fun y => ?_) x
      show U (s + t) _ = U s (U t _)
      have h := hmul 0 t y
      rw [zero_add] at h
      rw [hUS, hUS, ← hmul, ← h, hUS]
    · refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
      obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
      obtain ⟨y, hy⟩ := (hd.comp hd (S 0).continuous).exists_dist_lt x hε
      refine ⟨fun t => S t (S 0 y), continuous_iff_continuousAt.2 fun s => ?_, fun t => hεu ?_⟩
      · have h (t : ℝ) : S t (S 0 y) = S (t - s) (S s y) := by
          rw [hmul (t - s), sub_add_cancel]
        simp only [h]
        exact ContinuousAt.comp_of_eq (hderiv (S s y)).continuousAt (by fun_prop) (sub_self s)
      · show dist (U t x) (S t (S 0 y)) < ε
        rwa [← hUS t, dist_eq_norm, ← map_sub, hiso, ← dist_eq_norm]
  have hmem (w : H) : ((1 - V) w, I • (1 + V) w) ∈ (generator U).graph := by
    refine hd1.induction ?_
      (IsClosed.preimage (f := fun w => ((1 - V) w, I • (1 + V) w)) (by fun_prop)
        hU.isSelfAdjoint_generator'.isClosed) w
    rintro _ ⟨y, rfl⟩
    have h : (1 - V) ((1 - V) y) = S 0 y := by
      rw [hS0, pow_two]
      rfl
    rw [mem_graph_generator, h]
    simp only [hUS]
    exact (hderiv y).congr_deriv (by rw [smul_smul, I_mul_I, neg_one_smul])
  have hle : A ≤ generator U := LinearPMap.le_of_le_graph fun p hp => by
    obtain ⟨x, h1, h2⟩ := A.mem_graph_iff.1 hp
    have h := hmem ((2 * I)⁻¹ • (A x + I • (x : H)))
    rwa [(hrange x).1, (hrange x).2, h1, h2] at h
  have hge := LinearPMap.adjoint_le_adjoint hA.dense_domain hle
  rw [LinearPMap.isSelfAdjoint_def.1 hA, LinearPMap.isSelfAdjoint_def.1 hU.isSelfAdjoint_generator']
    at hge
  have heq := le_antisymm hge hle
  exact ⟨U, ⟨hU, heq⟩, fun W hW => hW.1.eq_of_generator_eq hU (hW.2.trans heq.symm)⟩

variable (H) in
/-- **Stone's theorem**: taking generators is a bijection from the strongly continuous unitary
groups on a Hilbert space onto its self-adjoint operators. -/
theorem bijOn_generator :
    Set.BijOn generator {U : ℝ → H →L[ℂ] H | UnitaryGroup U} {A : H →ₗ.[ℂ] H | IsSelfAdjoint A} :=
  ⟨fun _ hU => isSelfAdjoint_generator' hU, fun _ hU _ hV h => hU.eq_of_generator_eq hV h,
    fun _ hA => (existsUnique_generator_eq hA).exists⟩

end UnitaryGroup
