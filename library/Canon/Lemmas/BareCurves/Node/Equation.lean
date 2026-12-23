/-
The smoothings of a node, as solutions of an equation in spaces of series.
-/
import Canon.Lemmas.BareCurves.Node.Series
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The equation of a smoothed node

Near a node a curve is a double cover of a disc with coordinate `s`: its sheets are `A ± D` and
`α ± β D`, for holomorphic functions `A`, `α`, `β` and `D ^ 2` of `s`.  On the ring at the boundary
of the disc `D` has an inner part `P` and an outer part `T`, the tail, which is zero for the node
itself.  If the rest of the curve determines `P`, and the inner part `Q` of `β D`, as functions of a
time and of the tails, then the smoothed nodes are the solutions of an equation.  By the theorem of
implicit functions they are one curve.

## Main definitions

* `BareCurves.Series.nodeMap`: the equation.

## Main results

* `BareCurves.Series.exists_smoothings`: its solutions.
-/

open Filter Function Set Topology
open scoped ContDiff ENNReal lp

noncomputable section

namespace BareCurves.Series

/-- The first coefficient. -/
def constantTerm : Series →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 0

theorem constantTerm_apply (a : Series) : constantTerm a = a 0 :=
  rfl

theorem constantTerm_monomial (i : ℕ) : constantTerm (monomial i) = if i = 0 then 1 else 0 := by
  rw [constantTerm_apply, monomial]
  split_ifs with h
  · rw [h, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ (Ne.symm h)]

/-- The coefficients move to the left. -/
def shift : Series →L[ℝ] Series :=
  sum (fun i => if i = 0 then 0 else monomial (i - 1)) 1 fun i => by
    split_ifs
    · simp
    · rw [norm_monomial]

theorem norm_shift_le : ‖shift‖ ≤ 1 :=
  norm_sum_le zero_le_one _

theorem shift_monomial (i : ℕ) : shift (monomial i) = if i = 0 then 0 else monomial (i - 1) :=
  sum_monomial _ i

theorem mulInner_monomial (i j : ℕ) : mulInner (monomial i) (monomial j) = monomial (i + j) := by
  rw [mulInner, product_monomial, one_smul]

theorem shift_mulInner (a : Series) : shift (mulInner (monomial 1) a) = a := by
  have h : shift.comp (mulInner (monomial 1)) = ContinuousLinearMap.id ℝ Series :=
    ext_monomial fun i => by
      rw [ContinuousLinearMap.comp_apply, mulInner_monomial, shift_monomial,
        if_neg (by omega), Nat.add_sub_cancel_left, ContinuousLinearMap.id_apply]
  exact DFunLike.congr_fun h a

theorem mulInner_shift_add (a : Series) :
    mulInner (monomial 1) (shift a) + a 0 • monomial 0 = a := by
  have h : (mulInner (monomial 1)).comp shift + constantTerm.smulRight (monomial 0) =
      ContinuousLinearMap.id ℝ Series :=
    ext_monomial fun i => by
      rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        constantTerm_monomial, shift_monomial, ContinuousLinearMap.id_apply]
      split_ifs with h
      · rw [h, map_zero, zero_add, one_smul]
      · rw [mulInner_monomial, zero_smul, add_zero, Nat.add_sub_cancel' (by omega)]
  exact DFunLike.congr_fun h a

theorem mulInner_apply_zero (a b : Series) : mulInner a b 0 = a 0 * b 0 := by
  have h : (ContinuousLinearMap.compL ℝ Series Series ℝ constantTerm).comp mulInner =
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp constantTerm constantTerm :=
    ext_monomial fun i => ext_monomial fun j => by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, mulInner_monomial,
        constantTerm_monomial, ContinuousLinearMap.bilinearComp_apply,
        ContinuousLinearMap.mul_apply', add_eq_zero]
      split_ifs <;> simp_all
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

theorem mulInner_comm (a b : Series) : mulInner a b = mulInner b a := by
  have h : mulInner = mulInner.flip :=
    ext_monomial fun i => ext_monomial fun j => by
      rw [ContinuousLinearMap.flip_apply, mulInner_monomial, mulInner_monomial, add_comm]
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

theorem mulInner_assoc (a b c : Series) :
    mulInner (mulInner a b) c = mulInner a (mulInner b c) := by
  have h : (ContinuousLinearMap.compL ℝ Series Series (Series →L[ℝ] Series) mulInner).comp
        mulInner =
      ((ContinuousLinearMap.compL ℝ Series (Series →L[ℝ] Series) (Series →L[ℝ] Series)).flip
        mulInner).comp ((ContinuousLinearMap.compL ℝ Series Series Series).comp mulInner) :=
    ext_monomial fun i => ext_monomial fun j => ext_monomial fun k => by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, mulInner_monomial,
        ContinuousLinearMap.flip_apply, add_assoc]
  exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h a) b) c

theorem crossOuter_monomial_one (a : Series) : crossOuter ((2 : ℝ) • monomial 1) a = shift a := by
  have h : crossOuter ((2 : ℝ) • monomial 1) = shift := ext_monomial fun i => by
    rw [map_smul, smul_apply, crossOuter, product_monomial, shift_monomial]
    by_cases h : i = 0
    · simp [h]
    · rw [if_pos (by omega), if_neg h, smul_smul, pow_one, mul_inv_cancel₀ two_ne_zero, one_smul]
  rw [h]

/-- **The equation of a smoothed node** for the time `t`, the tail `T` of `D` and the function `β`:
the square of `D` has no tail, the inner part of `β D` is as it should be, and the last value, the
first coefficient of the tail, is the size of the smoothing. -/
def nodeMap (F : ℝ × Series × Series → Series × Series) (x : ℝ × Series × Series) :
    Series × Series × ℝ :=
  (crossOuter ((2 : ℝ) • (F (x.1, x.2.1, crossOuter x.2.2 x.2.1)).1) x.2.1 +
      mulOuter x.2.1 x.2.1,
    (F (x.1, x.2.1, crossOuter x.2.2 x.2.1)).2 -
        mulInner x.2.2 (F (x.1, x.2.1, crossOuter x.2.2 x.2.1)).1 - crossInner x.2.2 x.2.1,
    constantTerm x.2.1)

variable {F : ℝ × Series × Series → Series × Series}
  {F' : ℝ × Series × Series →L[ℝ] Series × Series} {t₀ : ℝ} {β : Series}

theorem exists_hasStrictFDerivAt_nodeMap (hF : HasStrictFDerivAt F F' (t₀, 0, 0)) :
    ∃ L : ℝ × Series × Series →L[ℝ] Series × Series × ℝ,
      HasStrictFDerivAt (nodeMap F) L (t₀, 0, β) ∧ ∀ τ θ b, L (τ, θ, b) =
        (crossOuter ((2 : ℝ) • (F (t₀, 0, 0)).1) θ,
          (F' (τ, θ, crossOuter β θ)).2 - (mulInner β (F' (τ, θ, crossOuter β θ)).1 +
            mulInner b (F (t₀, 0, 0)).1) - crossInner β θ, θ 0) := by
  set x₀ : ℝ × Series × Series := (t₀, 0, β) with hx₀
  have h1 : HasStrictFDerivAt (fun x : ℝ × Series × Series => x.1)
      (ContinuousLinearMap.fst ℝ ℝ (Series × Series)) x₀ := hasStrictFDerivAt_fst
  have h2 : HasStrictFDerivAt (fun x : ℝ × Series × Series => x.2.1)
      ((ContinuousLinearMap.fst ℝ Series Series).comp
        (ContinuousLinearMap.snd ℝ ℝ (Series × Series))) x₀ :=
    ((ContinuousLinearMap.fst ℝ Series Series).comp
      (ContinuousLinearMap.snd ℝ ℝ (Series × Series))).hasStrictFDerivAt
  have h3 : HasStrictFDerivAt (fun x : ℝ × Series × Series => x.2.2)
      ((ContinuousLinearMap.snd ℝ Series Series).comp
        (ContinuousLinearMap.snd ℝ ℝ (Series × Series))) x₀ :=
    ((ContinuousLinearMap.snd ℝ Series Series).comp
      (ContinuousLinearMap.snd ℝ ℝ (Series × Series))).hasStrictFDerivAt
  have hb (B : Series →L[ℝ] Series →L[ℝ] Series) {f g : ℝ × Series × Series → Series}
      {f' g' : ℝ × Series × Series →L[ℝ] Series} (hf : HasStrictFDerivAt f f' x₀)
      (hg : HasStrictFDerivAt g g' x₀) :=
    (B.hasStrictFDerivAt.comp x₀ hf).clm_apply hg
  have h4 := h1.prodMk (h2.prodMk (hb crossOuter h3 h2))
  have h5 : HasStrictFDerivAt F F' (x₀.1, x₀.2.1, crossOuter x₀.2.2 x₀.2.1) := by
    rwa [hx₀, map_zero]
  have h6 := h5.comp x₀ h4
  have h7 := hb crossOuter (h6.fst.const_smul (2 : ℝ)) h2
  have h8 := (h6.snd.sub (hb mulInner h3 h6.fst)).sub (hb crossInner h3 h2)
  refine ⟨_, (h7.add (hb mulOuter h2 h2)).prodMk
    (h8.prodMk (constantTerm.hasStrictFDerivAt.comp x₀ h2)), fun τ θ b => ?_⟩
  simp [hx₀, constantTerm_apply]

theorem contDiffAt_nodeMap {n : WithTop ℕ∞} {x₀ : ℝ × Series × Series}
    (hF : ContDiffAt ℝ n F (x₀.1, x₀.2.1, crossOuter x₀.2.2 x₀.2.1)) :
    ContDiffAt ℝ n (nodeMap F) x₀ := by
  have h1 : ContDiffAt ℝ n (fun x : ℝ × Series × Series => x.2.1) x₀ :=
    contDiffAt_fst.comp _ contDiffAt_snd
  have h2 : ContDiffAt ℝ n (fun x : ℝ × Series × Series => x.2.2) x₀ :=
    contDiffAt_snd.comp _ contDiffAt_snd
  have hb (B : Series →L[ℝ] Series →L[ℝ] Series) {f g : ℝ × Series × Series → Series}
      (hf : ContDiffAt ℝ n f x₀) (hg : ContDiffAt ℝ n g x₀) :
      ContDiffAt ℝ n (fun x => B (f x) (g x)) x₀ :=
    (B.contDiff.contDiffAt.comp _ hf).clm_apply hg
  have h3 : ContDiffAt ℝ n (fun x : ℝ × Series × Series =>
      F (x.1, x.2.1, crossOuter x.2.2 x.2.1)) x₀ :=
    ContDiffAt.comp x₀ hF (contDiffAt_fst.prodMk (h1.prodMk (hb crossOuter h2 h1)))
  have h4 := contDiffAt_fst.comp _ h3
  exact ((hb crossOuter (h4.const_smul (2 : ℝ)) h1).add (hb mulOuter h1 h1)).prodMk
    ((((contDiffAt_snd.comp _ h3).sub (hb mulInner h2 h4)).sub (hb crossInner h2 h1)).prodMk
      (constantTerm.contDiff.contDiffAt.comp _ h1))

theorem bijective_one_sub {A : Series →L[ℝ] Series} (hA : ‖A‖ < 1) :
    Function.Bijective fun a => a - A a :=
  ContinuousLinearMap.isUnit_iff_bijective.1 (isUnit_one_sub_of_norm_lt_one hA)

theorem norm_crossOuter_apply_le (a b : Series) : ‖crossOuter a b‖ ≤ ‖a‖ * ‖b‖ :=
  (crossOuter.le_of_opNorm₂_le_of_le (norm_product_le _) le_rfl le_rfl).trans_eq (by rw [one_mul])

theorem norm_mulInner_apply_le (a b : Series) : ‖mulInner a b‖ ≤ ‖a‖ * ‖b‖ :=
  (mulInner.le_of_opNorm₂_le_of_le (norm_product_le _) le_rfl le_rfl).trans_eq (by rw [one_mul])

/-- A tail is determined by the tail of its product with a function near `2 s` and by its first
coefficient. -/
theorem existsUnique_crossOuter_eq {P : Series} (hP : ‖P - monomial 1‖ ≤ 1 / 8) (g : Series)
    (r : ℝ) : ∃! θ : Series, crossOuter ((2 : ℝ) • P) θ = g ∧ θ 0 = r := by
  obtain ⟨Q, hQP, hQ⟩ : ∃ Q : Series, (2 : ℝ) • P = (2 : ℝ) • monomial 1 + Q ∧ ‖Q‖ ≤ 1 / 4 := by
    refine ⟨(2 : ℝ) • (P - monomial 1), by rw [← smul_add, add_sub_cancel], ?_⟩
    rw [norm_smul, Real.norm_two]
    linarith
  set A : Series →L[ℝ] Series := -((mulInner (monomial 1)).comp (crossOuter Q)) with hA
  have hA1 : ‖A‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 1 / 4)
      fun θ => ?_) (by norm_num : (1 / 4 : ℝ) < 1)
    rw [hA, neg_apply, norm_neg, ContinuousLinearMap.comp_apply]
    refine (norm_mulInner_apply_le _ _).trans ?_
    rw [norm_monomial, one_mul]
    exact (norm_crossOuter_apply_le _ _).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg θ))
  have hiff (θ : Series) : θ - A θ = mulInner (monomial 1) g + r • monomial 0 ↔
      crossOuter ((2 : ℝ) • P) θ = g ∧ θ 0 = r := by
    have h1 : θ - A θ = θ + mulInner (monomial 1) (crossOuter Q θ) := sub_neg_eq_add _ _
    rw [hQP, map_add, add_apply, crossOuter_monomial_one, h1]
    generalize crossOuter Q θ = x
    constructor
    · intro h
      have h2 := congrArg shift h
      have h3 := congrArg constantTerm h
      have h4 (a : Series) : constantTerm (mulInner (monomial 1) a) = 0 := by
        rw [constantTerm_apply, mulInner_apply_zero, ← constantTerm_apply (monomial 1),
          constantTerm_monomial, if_neg one_ne_zero, zero_mul]
      rw [map_add, map_add, map_smul, shift_mulInner, shift_mulInner, shift_monomial, if_pos rfl,
        smul_zero, add_zero] at h2
      rw [map_add, map_add, map_smul, h4, h4, constantTerm_monomial, if_pos rfl, smul_eq_mul,
        mul_one, add_zero, zero_add] at h3
      exact ⟨h2, h3⟩
    · rintro ⟨h, hr⟩
      rw [← h, map_add, ← hr]
      nth_rw 1 [← mulInner_shift_add θ]
      abel
  obtain ⟨θ, hθ⟩ := (bijective_one_sub hA1).2 (mulInner (monomial 1) g + r • monomial 0)
  exact ⟨θ, (hiff θ).1 hθ, fun θ' h => (bijective_one_sub hA1).1
    (((hiff θ').2 h).trans hθ.symm)⟩

/-- A power series without constant term is a multiple of a function near `s`. -/
theorem existsUnique_mulInner_eq {P : Series} (hP : ‖P - monomial 1‖ ≤ 1 / 8) (hP0 : P 0 = 0)
    {g : Series} (hg : g 0 = 0) : ∃! b : Series, mulInner b P = g := by
  set A : Series →L[ℝ] Series := mulInner (monomial 0 - shift P) with hA
  have h2 : ‖monomial 0 - shift P‖ ≤ 1 / 8 := by
    have h3 : monomial 0 = shift (monomial 1) := by
      rw [shift_monomial, if_neg one_ne_zero]
    rw [h3, ← map_sub, ← norm_neg, ← map_neg, neg_sub]
    exact (shift.le_of_opNorm_le norm_shift_le _).trans (by rwa [one_mul])
  have hA1 : ‖A‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 1 / 8)
      fun θ => ?_) (by norm_num : (1 / 8 : ℝ) < 1)
    exact (norm_mulInner_apply_le _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg θ))
  have h0 (b : Series) : mulInner (monomial 0) b = b := by
    have h : mulInner (monomial 0) = ContinuousLinearMap.id ℝ Series := ext_monomial fun i => by
      rw [mulInner_monomial, zero_add, ContinuousLinearMap.id_apply]
    rw [h, ContinuousLinearMap.id_apply]
  have hiff (b : Series) : b - A b = shift g ↔ mulInner b P = g := by
    have h1 : b - A b = mulInner (shift P) b := by
      rw [hA, map_sub, sub_apply, h0, sub_sub_cancel]
    have h3 : mulInner b P = mulInner (monomial 1) (mulInner (shift P) b) := by
      rw [← mulInner_assoc, mulInner_comm b]
      nth_rw 1 [← mulInner_shift_add P]
      rw [hP0, zero_smul, add_zero]
    rw [h1, h3]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h]
      nth_rw 2 [← mulInner_shift_add g]
      rw [hg, zero_smul, add_zero]
    · rw [← h, shift_mulInner]
  obtain ⟨b, hb⟩ := (bijective_one_sub hA1).2 (shift g)
  exact ⟨b, (hiff b).1 hb, fun b' h => (bijective_one_sub hA1).1 (((hiff b').2 h).trans hb.symm)⟩

/-- The local inverse of a smooth map is smooth. -/
theorem eventually_contDiffAt_localInverse {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {f' : V ≃L[ℝ] W} {a : V}
    (hf : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ f x) (hf' : HasStrictFDerivAt f (f' : V →L[ℝ] W) a) :
    ∀ᶠ y in 𝓝 (f a), ContDiffAt ℝ ∞ (hf'.localInverse f f' a) y := by
  set e := hf'.toOpenPartialHomeomorph f
  have ha : f a ∈ e.target := hf'.image_mem_toOpenPartialHomeomorph_target
  have h1 : Tendsto e.symm (𝓝 (f a)) (𝓝 a) := hf'.localInverse_tendsto
  have h2 : ContinuousAt (fderiv ℝ f) a :=
    (hf.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
  have h3 : ∀ᶠ x in 𝓝 a, fderiv ℝ f x ∈ Set.range ((↑) : (V ≃L[ℝ] W) → V →L[ℝ] W) :=
    h2 (by rw [hf'.hasFDerivAt.fderiv]; exact f'.nhds)
  filter_upwards [e.open_target.mem_nhds ha, h1.eventually (hf.and h3)] with y hy ⟨h4, g, hg⟩
  exact e.contDiffAt_symm hy (f₀' := g) (hg ▸ (h4.differentiableAt (by simp)).hasFDerivAt) h4

/-- **The smoothings of a node are one curve.**  If the time moves the two sheets apart at the node,
the solutions of the equation near the node itself are determined by the size `r`. -/
theorem exists_smoothings (hF : ∀ᶠ x in 𝓝 (t₀, 0, 0), ContDiffAt ℝ ∞ F x)
    (hP : ‖(F (t₀, 0, 0)).1 - monomial 1‖ ≤ 1 / 8) (hP0 : (F (t₀, 0, 0)).1 0 = 0)
    (hQ : (F (t₀, 0, 0)).2 = mulInner β (F (t₀, 0, 0)).1)
    (hk : (fderiv ℝ F (t₀, 0, 0) (1, 0, 0)).2 0 ≠ β 0 * (fderiv ℝ F (t₀, 0, 0) (1, 0, 0)).1 0) :
    ∃ γ : ℝ → ℝ × Series × Series, (∀ᶠ r in 𝓝 0, ContDiffAt ℝ ∞ γ r) ∧ γ 0 = (t₀, 0, β) ∧
      (∀ᶠ r in 𝓝 0, nodeMap F (γ r) = (0, 0, r)) ∧
      ∀ᶠ x in 𝓝 (t₀, 0, β), ∀ r, nodeMap F x = (0, 0, r) → x = γ r := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set F' := fderiv ℝ F (t₀, 0, 0)
  obtain ⟨L, hL, hL'⟩ := exists_hasStrictFDerivAt_nodeMap (β := β)
    (hF.self_of_nhds.hasStrictFDerivAt hn)
  set k : Series := (F' (1, 0, 0)).2 - mulInner β (F' (1, 0, 0)).1 with hkdef
  have hk0 : k 0 ≠ 0 := by
    have h : k 0 = (F' (1, 0, 0)).2 0 - β 0 * (F' (1, 0, 0)).1 0 := by
      rw [hkdef, ← mulInner_apply_zero]
      rfl
    rw [h]
    exact sub_ne_zero.2 hk
  have hadd (τ : ℝ) (θ b : Series) : F' (τ, θ, b) = τ • F' (1, 0, 0) + F' (0, θ, b) := by
    rw [← map_smul, ← map_add]
    simp
  have hbij : Function.Bijective L := by
    refine (Function.bijective_iff_existsUnique _).2 fun ⟨g, h, r⟩ => ?_
    obtain ⟨θ, ⟨hθ, hθr⟩, hθu⟩ := existsUnique_crossOuter_eq hP g r
    set R : Series := (F' (0, θ, crossOuter β θ)).2 - mulInner β (F' (0, θ, crossOuter β θ)).1 -
      crossInner β θ with hR
    have hL2 (τ : ℝ) (b : Series) :
        L (τ, θ, b) = (g, τ • k + R - mulInner b (F (t₀, 0, 0)).1, r) := by
      rw [hL', hadd, hθ, hθr, hR, hkdef]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul,
        smul_sub]
      abel
    set τ : ℝ := (h 0 - R 0) / k 0 with hτ
    have h0 : (τ • k + R - h) 0 = 0 := by
      change τ * k 0 + R 0 - h 0 = 0
      rw [hτ, div_mul_cancel₀ _ hk0]
      ring
    obtain ⟨b, hb, hbu⟩ := existsUnique_mulInner_eq hP hP0 h0
    refine ⟨(τ, θ, b), ?_, fun ⟨τ', θ', b'⟩ hx => ?_⟩
    · change L (τ, θ, b) = _
      rw [hL2, hb, sub_sub_cancel]
    · have hx' : L (τ', θ', b') = (g, h, r) := hx
      have h1 : θ' = θ := by
        rw [hL'] at hx'
        exact hθu θ' ⟨congrArg Prod.fst hx', congrArg (fun y => y.2.2) hx'⟩
      subst h1
      rw [hL2] at hx'
      have h2 : τ' • k + R - mulInner b' (F (t₀, 0, 0)).1 = h := congrArg (fun y => y.2.1) hx'
      have h3 : τ' = τ := by
        have h4 := congrArg constantTerm h2
        rw [map_sub, map_add, map_smul, constantTerm_apply, constantTerm_apply, constantTerm_apply,
          mulInner_apply_zero, hP0, mul_zero, sub_zero, smul_eq_mul, constantTerm_apply] at h4
        rw [hτ, ← h4, add_sub_cancel_right, mul_div_cancel_right₀ _ hk0]
      subst h3
      rw [hbu b' (by rw [← h2, sub_sub_cancel])]
  obtain ⟨e, rfl⟩ : ∃ e : (ℝ × Series × Series) ≃L[ℝ] (Series × Series × ℝ), L = e :=
    ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.2 hbij.1)
      (LinearMap.range_eq_top.2 hbij.2), ContinuousLinearMap.ext fun x => rfl⟩
  have h0 : nodeMap F (t₀, 0, β) = (0, 0, 0) := by
    simp [nodeMap, hQ, constantTerm_apply]
  have hc : ∀ᶠ x in 𝓝 (t₀, 0, β), ContDiffAt ℝ ∞ (nodeMap F) x := by
    have h1 : Continuous fun x : ℝ × Series × Series => (x.1, x.2.1, crossOuter x.2.2 x.2.1) := by
      fun_prop
    have h2 := h1.tendsto (t₀, 0, β)
    simp only [map_zero] at h2
    exact (h2.eventually hF).mono fun x hx => contDiffAt_nodeMap hx
  have h1 := eventually_contDiffAt_localInverse hc hL
  have h2 := hL.localInverse_apply_image
  rw [h0] at h1 h2
  have hr : ContDiff ℝ ∞ fun r : ℝ => ((0 : Series), (0 : Series), r) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  refine ⟨fun r => hL.localInverse _ _ _ (0, 0, r), ?_, h2, ?_, ?_⟩
  · exact (hr.continuous.tendsto 0 |>.eventually h1).mono fun r hr' => hr'.comp r hr.contDiffAt
  · have h := hL.eventually_right_inverse
    rw [h0] at h
    exact (hr.continuous.tendsto 0).eventually h
  · filter_upwards [hL.eventually_left_inverse] with x hx r h
    rw [← h]
    exact hx.symm

end BareCurves.Series
