/-
An automorphism from a sequence of exponentials commuting with more and more of a chain.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.Homogeneity.Chain
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Asymptotically inner automorphisms along a chain

Let `y k` be fixed self-adjoint elements with `y k` commuting with `C (a k)`, and suppose that each
product `W k` of the exponentials of the earlier ones lies within `2 ^ (-k)` of `C (a k)`.  Then
the conjugations along the path through the `W k` converge, both ways, to an automorphism and its
inverse.

## Main results

* `CStarAlgebra.IsEquivariantMatrixChain.exists_limit_automorphism`.
-/

open Filter Topology

namespace CStarAlgebra

variable {B : Type*} [CStarAlgebra B]

/-- The unit interval's clamp. -/
noncomputable def clampUnit (t : ℝ) : ℝ := min 1 (max 0 t)

/-- The partial products of the path: exponentials switched on one after the other. -/
noncomputable def expPath (y : ℕ → B) : ℕ → ℝ → B
  | 0, _ => 1
  | N + 1, t => NormedSpace.exp (((clampUnit (t - N) : ℝ) : ℂ) • Complex.I • y N) * expPath y N t

/-- The partial products of the whole exponentials. -/
noncomputable def expProduct (y : ℕ → B) : ℕ → B
  | 0 => 1
  | N + 1 => NormedSpace.exp (Complex.I • y N) * expProduct y N

variable {y : ℕ → B}

/-- Past its last step the path is constant. -/
theorem expPath_of_le {N : ℕ} {t : ℝ} (ht : (N : ℝ) ≤ t) : expPath y N t = expProduct y N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    push_cast at ht
    rw [expPath, expProduct, ih (by linarith)]
    have : clampUnit (t - N) = 1 := by
      rw [clampUnit, max_eq_right (by linarith), min_eq_left (by linarith)]
    rw [this, Complex.ofReal_one, one_smul]

/-- Steps that have not begun do nothing. -/
theorem expPath_succ_eq {N : ℕ} {t : ℝ} (ht : t ≤ N) : expPath y (N + 1) t = expPath y N t := by
  have : clampUnit (t - N) = 0 := by
    rw [clampUnit, max_eq_left (by linarith), min_eq_right zero_le_one]
  rw [expPath, this, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, one_mul]

/-- The partial products agree once they have covered the time. -/
theorem expPath_eq_of_le {t : ℝ} {N M : ℕ} (hN : t ≤ N) (hNM : N ≤ M) :
    expPath y M t = expPath y N t := by
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ M hM ih => rw [expPath_succ_eq (hN.trans (Nat.cast_le.2 hM)), ih]

/-- The exponentials of self-adjoint elements times `I` are unitary. -/
theorem exp_mem_unitary {x : B} (hx : IsSelfAdjoint x) (r : ℝ) :
    NormedSpace.exp (((r : ℝ) : ℂ) • Complex.I • x) ∈ unitary B := by
  rw [smul_comm]
  exact (selfAdjoint.expUnitary ⟨((r : ℝ) : ℂ) • x,
    IsSelfAdjoint.smul (Complex.conj_ofReal r) hx⟩).2

/-- The path consists of unitaries. -/
theorem expPath_mem_unitary (hy : ∀ k, IsSelfAdjoint (y k)) (N : ℕ) (t : ℝ) :
    expPath y N t ∈ unitary B := by
  induction N with
  | zero => exact one_mem _
  | succ N ih => exact mul_mem (exp_mem_unitary (hy N) _) ih

/-- The path is continuous. -/
theorem continuous_expPath (y : ℕ → B) (N : ℕ) : Continuous (expPath y N) := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  induction N with
  | zero => exact continuous_const
  | succ N ih =>
    simp only [expPath]
    refine (NormedSpace.exp_continuous.comp ?_).mul ih
    exact (Complex.continuous_ofReal.comp
      (show Continuous fun t : ℝ => clampUnit (t - N) by unfold clampUnit; fun_prop)).smul
        continuous_const

variable {G : Type*} [Group G] {β : G → B ≃⋆ₐ[ℂ] B} {C : ℕ → StarSubalgebra ℂ B}

omit [Group G] in
/-- The path consists of fixed elements. -/
theorem apply_expPath (hy : ∀ k g, β g (y k) = y k) (g : G) (N : ℕ) (t : ℝ) :
    β g (expPath y N t) = expPath y N t := by
  induction N with
  | zero => exact map_one (β g)
  | succ N ih =>
    let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
    have hc : Continuous (β g) := AddMonoidHomClass.continuous_of_bound (β g) 1 fun a => by
      simpa using NonUnitalStarAlgHom.norm_apply_le (β g : B →⋆ₐ[ℂ] B) a
    rw [expPath, map_mul, ih, NormedSpace.map_exp (β g) hc, map_smul, map_smul, hy]

omit [Group G] in
/-- Conjugation by a unitary preserves norms. -/
theorem norm_unitary_conj {w : B} (hw : w ∈ unitary B) (x : B) : ‖w * x * star w‖ = ‖x‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hw),
    CStarRing.norm_mem_unitary_mul _ hw]

omit [Group G] in
/-- Conjugations by unitaries that converge on a dense set converge everywhere. -/
theorem exists_tendsto_of_dense {U : ℝ → B} (hU : ∀ t, U t ∈ unitary B) {s : Set B}
    (hs : Dense s)
    (h : ∀ x ∈ s, ∀ ε > (0 : ℝ), ∃ z, ∀ᶠ t in atTop, ‖U t * x * star (U t) - z‖ ≤ ε) (x : B) :
    ∃ z, Tendsto (fun t => U t * x * star (U t)) atTop (𝓝 z) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε => ?_⟩)
  obtain ⟨x', hx's, hxx'⟩ := Metric.mem_closure_iff.1 (hs x) (ε / 8) (by positivity)
  obtain ⟨z, hz⟩ := h x' hx's (ε / 8) (by positivity)
  refine ⟨_, image_mem_map hz, ?_⟩
  rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
  have key : ∀ r, ‖U r * x' * star (U r) - z‖ ≤ ε / 8 →
      ‖U r * x * star (U r) - z‖ ≤ ε / 4 := by
    intro r hr
    have h1 : ‖U r * (x - x') * star (U r)‖ < ε / 8 := by
      rw [norm_unitary_conj (hU r), ← dist_eq_norm]
      exact hxx'
    have h2 : U r * x * star (U r) - z =
        U r * (x - x') * star (U r) + (U r * x' * star (U r) - z) := by noncomm_ring
    rw [h2]
    exact (norm_add_le _ _).trans (by linarith)
  rw [dist_eq_norm, ← sub_sub_sub_cancel_right _ _ z]
  exact lt_of_le_of_lt (norm_sub_le _ _) (by linarith [key t ht, key t' ht'])

/-- **The limit automorphism** of a sequence of exponentials commuting with growing members of the
chain, with the finite products near those members. -/
theorem IsEquivariantMatrixChain.exists_limit_automorphism (hC : IsEquivariantMatrixChain β C)
    (a : ℕ → ℕ) (ha : ∀ k, k ≤ a k) (hy : ∀ k, IsSelfAdjoint (y k))
    (hyC : ∀ k, ∀ x ∈ C (a k), Commute x (y k)) (hyβ : ∀ k g, β g (y k) = y k)
    (hW : ∀ k, ∃ x ∈ C (a k), ‖expProduct y k - x‖ ≤ (1 / 2 : ℝ) ^ k) :
    ∃ (α : B ≃⋆ₐ[ℂ] B) (w : ℝ → B), Continuous w ∧ w 0 = 1 ∧ (∀ t, w t ∈ unitary B) ∧
      (∀ t g, β g (w t) = w t) ∧
      (∀ x, Tendsto (fun t => star (w t) * x * w t) atTop (𝓝 (α x))) ∧
      (∀ x, Tendsto (fun t => w t * x * star (w t)) atTop (𝓝 (α.symm x))) ∧
      ∀ j, ∀ x ∈ C j, ∀ k, j ≤ k → α x = star (expProduct y k) * x * expProduct y k := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  let w : ℝ → B := fun t => expPath y ⌈t⌉₊ t
  have hweq : ∀ N : ℕ, ∀ t : ℝ, t ≤ N → w t = expPath y N t := fun N t ht =>
    (expPath_eq_of_le (Nat.le_ceil t) (Nat.ceil_le.2 ht)).symm
  have hwu : ∀ t, w t ∈ unitary B := fun t => expPath_mem_unitary hy _ t
  have hwc : Continuous w := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    refine ((continuous_expPath y (⌈t⌉₊ + 1)).continuousAt).congr ?_
    have : Set.Iio ((⌈t⌉₊ + 1 : ℕ) : ℝ) ∈ 𝓝 t := Iio_mem_nhds (by
      push_cast
      linarith [Nat.le_ceil t])
    filter_upwards [this] with r hr
    exact (hweq _ r (le_of_lt hr)).symm
  have hexp : ∀ m (r : ℝ), ∀ x ∈ C (a m),
      Commute x (NormedSpace.exp ((r : ℂ) • Complex.I • y m)) := fun m r x hx =>
    (((hyC m x hx).smul_right _).smul_right _).exp_right
  -- forward conjugations are eventually constant
  have hfwd : ∀ j, ∀ x ∈ C j, ∀ k, j ≤ k → ∀ t : ℝ, (k : ℝ) ≤ t →
      star (w t) * x * w t = star (expProduct y k) * x * expProduct y k := by
    intro j x hx k hjk t ht
    suffices H : ∀ N, k ≤ N → star (expPath y N t) * x * expPath y N t =
        star (expProduct y k) * x * expProduct y k by
      exact H _ (Nat.cast_le.1 (ht.trans (Nat.le_ceil t)))
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => rw [expPath_of_le ht]
    | succ N hN ih =>
      rw [expPath, star_mul]
      set E := NormedSpace.exp (((clampUnit (t - N) : ℝ) : ℂ) • Complex.I • y N) with hE
      have hcx : Commute x E := hexp N _ x (hC.mono (hjk.trans (hN.trans (ha N))) hx)
      have hEu : star E * E = 1 := Unitary.star_mul_self_of_mem (exp_mem_unitary (hy N) _)
      calc star (expPath y N t) * star E * x * (E * expPath y N t)
          = star (expPath y N t) * (star E * (x * E)) * expPath y N t := by noncomm_ring
        _ = star (expPath y N t) * x * expPath y N t := by
            rw [hcx.eq, ← mul_assoc (star E), hEu, one_mul]
        _ = _ := ih
  -- backward conjugations are nearly constant
  have hbwd : ∀ j, ∀ x ∈ C j, ∀ k, j ≤ k → ∀ t : ℝ, (k : ℝ) ≤ t →
      ‖w t * x * star (w t) - expProduct y k * x * star (expProduct y k)‖ ≤
        12 * (1 / 2 : ℝ) ^ k * ‖x‖ := by
    intro j x hx k hjk t ht
    suffices H : ∀ N, k ≤ N →
        ‖expPath y N t * x * star (expPath y N t) -
          expProduct y k * x * star (expProduct y k)‖ ≤
            12 * ((1 / 2 : ℝ) ^ k - (1 / 2) ^ N) * ‖x‖ by
      refine (H _ (Nat.cast_le.1 (ht.trans (Nat.le_ceil t)))).trans ?_
      have : (0 : ℝ) ≤ (1 / 2) ^ ⌈t⌉₊ := by positivity
      gcongr
      linarith
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp [expPath_of_le ht]
    | succ N hN ih =>
      have hpow : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
      have hx0 := norm_nonneg x
      rcases le_or_gt t N with htN | htN
      · rw [expPath_succ_eq htN]
        refine ih.trans ?_
        gcongr 12 * (_ - ?_) * ‖x‖
        rw [pow_succ]
        linarith
      · rw [expPath, expPath_of_le htN.le]
        rw [expPath_of_le htN.le] at ih
        set E := NormedSpace.exp (((clampUnit (t - N) : ℝ) : ℂ) • Complex.I • y N) with hE
        set P := expProduct y N with hP
        obtain ⟨z, hz, hPz⟩ := hW N
        rw [← hP] at hPz
        have hPu : P ∈ unitary B := by
          rw [hP, ← expPath_of_le (y := y) (le_refl (N : ℝ))]
          exact expPath_mem_unitary hy N _
        have hmem : z * x * star z ∈ C (a N) :=
          mul_mem (mul_mem hz (hC.mono (hjk.trans (hN.trans (ha N))) hx)) (star_mem hz)
        have hEu := exp_mem_unitary (hy N) (clampUnit (t - N))
        have hEz : E * (z * x * star z) * star E = z * x * star z := by
          rw [← (hexp N _ _ hmem).eq, mul_assoc, Unitary.mul_star_self_of_mem hEu, mul_one]
        have h1 : (1 / 2 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hPn : ‖P‖ ≤ 1 := by
          have := CStarRing.norm_mem_unitary_mul (1 : B) hPu
          rw [mul_one] at this
          rw [this]
          rcases subsingleton_or_nontrivial B with h | h
          · simp [Subsingleton.elim (1 : B) 0]
          · rw [CStarRing.norm_one]
        have hzn : ‖z‖ ≤ 2 := by
          have := norm_le_norm_add_norm_sub P z
          linarith
        have hclose : ‖P * x * star P - z * x * star z‖ ≤ 3 * (1 / 2) ^ N * ‖x‖ := by
          have he : P * x * star P - z * x * star z =
              (P - z) * x * star P + z * x * star (P - z) := by rw [star_sub]; noncomm_ring
          rw [he]
          refine (norm_add_le _ _).trans ?_
          have hA : ‖(P - z) * x * star P‖ ≤ (1 / 2) ^ N * ‖x‖ * 1 :=
            (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right hPz hx0)) (by rwa [norm_star]) (norm_nonneg _)
              (by positivity))
          have hB : ‖z * x * star (P - z)‖ ≤ 2 * ‖x‖ * (1 / 2) ^ N :=
            (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right hzn hx0)) (by rwa [norm_star]) (norm_nonneg _)
              (by positivity))
          linarith
        have hstep : ‖E * P * x * star (E * P) - P * x * star P‖ ≤ 6 * (1 / 2) ^ N * ‖x‖ := by
          have he : E * P * x * star (E * P) - P * x * star P =
              E * (P * x * star P - z * x * star z) * star E +
                (z * x * star z - P * x * star P) := by
            rw [star_mul, mul_sub, sub_mul, hEz]
            noncomm_ring
          rw [he]
          refine (norm_add_le _ _).trans ?_
          rw [norm_unitary_conj hEu, norm_sub_rev (z * x * star z)]
          linarith
        refine (norm_sub_le_norm_sub_add_norm_sub _ (P * x * star P) _).trans
          ((add_le_add hstep ih).trans ?_)
        rw [pow_succ]
        linarith
  have hdense := hC.dense
  have hf : ∀ x, ∃ z, Tendsto (fun t => star (w t) * x * w t) atTop (𝓝 z) := by
    intro x
    have h := exists_tendsto_of_dense (U := fun t => star (w t))
      (fun t => Unitary.star_mem (hwu t)) hdense (fun x hx ε hε => ?_) x
    · simpa only [star_star] using h
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
    refine ⟨star (expProduct y j) * x * expProduct y j,
      (eventually_ge_atTop (j : ℝ)).mono fun t ht => ?_⟩
    rw [star_star, hfwd j x hj j le_rfl t ht, sub_self, norm_zero]
    exact hε.le
  have hg : ∀ x, ∃ z, Tendsto (fun t => w t * x * star (w t)) atTop (𝓝 z) := by
    intro x
    refine exists_tendsto_of_dense hwu hdense (fun x hx ε hε => ?_) x
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
    obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (12 * ‖x‖ + 1) by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨expProduct y (max j k₀) * x * star (expProduct y (max j k₀)),
      (eventually_ge_atTop ((max j k₀ : ℕ) : ℝ)).mono fun t ht =>
        (hbwd j x hj _ (le_max_left _ _) t ht).trans ?_⟩
    have h1 : (1 / 2 : ℝ) ^ max j k₀ ≤ (1 / 2) ^ k₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
    rw [lt_div_iff₀ (by positivity)] at hk₀
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg x)
    have h3 : (0 : ℝ) ≤ (1 / 2) ^ k₀ := by positivity
    linarith
  choose f hf using hf
  choose g hg using hg
  have hinv : ∀ (U : ℝ → B), (∀ t, U t ∈ unitary B) → ∀ x z,
      Tendsto (fun t => U t * x * star (U t)) atTop (𝓝 z) →
        Tendsto (fun t => star (U t) * z * U t) atTop (𝓝 x) := by
    intro U hU x z h
    rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
    refine h.congr fun t => ?_
    have e : star (U t) * z * U t - x = star (U t) * (z - U t * x * star (U t)) * U t := by
      simp only [mul_sub, sub_mul, ← mul_assoc]
      rw [Unitary.star_mul_self_of_mem (hU t), one_mul, mul_assoc x,
        Unitary.star_mul_self_of_mem (hU t), mul_one]
    rw [e, CStarRing.norm_mul_mem_unitary _ (hU t),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hU t)), norm_sub_rev]
  let α : B ≃⋆ₐ[ℂ] B :=
    { toFun := f
      invFun := g
      left_inv := fun x => tendsto_nhds_unique (hg (f x)) (by
        have := hinv (fun t => star (w t)) (fun t => Unitary.star_mem (hwu t)) x (f x)
          (by simpa only [star_star] using hf x)
        simpa only [star_star] using this)
      right_inv := fun x => tendsto_nhds_unique (hf (g x)) (hinv w hwu x (g x) (hg x))
      map_mul' := fun x x' => tendsto_nhds_unique (hf (x * x')) (((hf x).mul (hf x')).congr
        fun t => by
          have := Unitary.mul_star_self_of_mem (hwu t)
          calc star (w t) * x * w t * (star (w t) * x' * w t)
              = star (w t) * x * (w t * star (w t)) * x' * w t := by noncomm_ring
            _ = _ := by rw [this]; noncomm_ring)
      map_add' := fun x x' => tendsto_nhds_unique (hf (x + x')) (((hf x).add (hf x')).congr
        fun t => by noncomm_ring)
      map_star' := fun x => tendsto_nhds_unique (hf (star x)) ((hf x).star.congr
        fun t => by simp [star_mul, mul_assoc])
      map_smul' := fun r x => tendsto_nhds_unique (hf (r • x)) (((hf x).const_smul r).congr
        fun t => by simp) }
  refine ⟨α, w, hwc, ?_, hwu, fun t g => apply_expPath hyβ g _ t, hf, hg, fun j x hx k hjk => ?_⟩
  · change expPath y ⌈(0 : ℝ)⌉₊ 0 = 1
    rw [Nat.ceil_zero]
    rfl
  · exact tendsto_nhds_unique (hf x)
      (tendsto_const_nhds.congr' ((eventually_ge_atTop (k : ℝ)).mono fun t ht =>
        (hfwd j x hx k hjk t ht).symm))

end CStarAlgebra
