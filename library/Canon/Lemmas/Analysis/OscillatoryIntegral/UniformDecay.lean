/-
Families of smooth functions that decay like the powers of a weight.
-/
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Families of decaying functions

A family of smooth functions decays along a weight if its derivatives, multiplied with any power of
the weight, have common polynomial bounds whose exponents depend on the order of the derivative
only.  The weights of products are the products of the weights.  So products of functions that
decay in different directions decay in all of them.

## Main definitions

* `OscillatoryIntegral.HasUniformDecay w a f`: the family `f` decays along `w`, with growth `a`.

## Main results

* `OscillatoryIntegral.HasUniformDecay.mul`
* `OscillatoryIntegral.HasUniformDecay.exists_bound`
* `OscillatoryIntegral.exists_bound_mul_translate`
-/

open Finset
open scoped SchwartzMap ContDiff

namespace OscillatoryIntegral

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {w w' : E → ℝ} {a a' : ℕ → ℕ} {f g : ι → E → ℂ}

/-- The derivatives of the smooth functions `f i` decay like all powers of the weight `w`, up to
the growth `(1 + ‖x‖) ^ a p` of the derivatives of order `p`, with bounds that do not depend on
`i`. -/
structure HasUniformDecay (w : E → ℝ) (a : ℕ → ℕ) (f : ι → E → ℂ) : Prop where
  contDiff (i : ι) : ContDiff ℝ ∞ (f i)
  bound (p r : ℕ) :
    ∃ C : ℝ, ∀ i x, w x ^ r * ‖iteratedFDeriv ℝ p (f i) x‖ ≤ C * (1 + ‖x‖) ^ a p

/-- A change of the indices. -/
theorem HasUniformDecay.reindex (hf : HasUniformDecay w a f) {κ : Type*} (σ : κ → ι) :
    HasUniformDecay w a fun k => f (σ k) :=
  ⟨fun k => hf.contDiff (σ k), fun p r => (hf.bound p r).imp fun _ hC k => hC (σ k)⟩

/-- The weight of a product is the product of the weights. -/
theorem HasUniformDecay.mul (hf : HasUniformDecay w a f) (hg : HasUniformDecay w' a' g)
    (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, 0 ≤ w' x) :
    HasUniformDecay (fun x => w x * w' x) (fun p => ∑ i ∈ range (p + 1), (a i + a' (p - i)))
      fun i x => f i x * g i x := by
  refine ⟨fun i => (hf.contDiff i).mul (hg.contDiff i), fun p r => ?_⟩
  choose C hC using fun i => hf.bound i r
  choose D hD using fun i => hg.bound i r
  refine ⟨∑ i ∈ range (p + 1), (p.choose i : ℝ) * (|C i| * |D (p - i)|), fun j x => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le (hf.contDiff j) (hg.contDiff j) x
    (mod_cast le_top)) (pow_nonneg (mul_nonneg (hw x) (hw' x)) r)).trans ?_
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun i hi => ?_
  have h1 : w x ^ r * ‖iteratedFDeriv ℝ i (f j) x‖ ≤ |C i| * (1 + ‖x‖) ^ a i :=
    (hC i j x).trans (by gcongr; exact le_abs_self _)
  have h2 : w' x ^ r * ‖iteratedFDeriv ℝ (p - i) (g j) x‖ ≤
      |D (p - i)| * (1 + ‖x‖) ^ a' (p - i) :=
    (hD (p - i) j x).trans (by gcongr; exact le_abs_self _)
  calc _ = (p.choose i : ℝ) * ((w x ^ r * ‖iteratedFDeriv ℝ i (f j) x‖) *
        (w' x ^ r * ‖iteratedFDeriv ℝ (p - i) (g j) x‖)) := by rw [mul_pow]; ring
    _ ≤ (p.choose i : ℝ) * ((|C i| * (1 + ‖x‖) ^ a i) *
        (|D (p - i)| * (1 + ‖x‖) ^ a' (p - i))) := by
      have := pow_nonneg (hw' x) r
      gcongr
    _ = (p.choose i : ℝ) * (|C i| * |D (p - i)|) * (1 + ‖x‖) ^ (a i + a' (p - i)) := by
      rw [pow_add]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg x]) ?_)
        (by positivity)
      exact single_le_sum (f := fun i => a i + a' (p - i)) (fun _ _ => Nat.zero_le _) hi

/-- A linear change of variables. -/
theorem HasUniformDecay.comp {w : F → ℝ} {f : ι → F → ℂ} (hf : HasUniformDecay w a f)
    (hw : ∀ x, 0 ≤ w x) (A : E →L[ℝ] F) :
    HasUniformDecay (fun x => w (A x)) a fun i x => f i (A x) := by
  refine ⟨fun i => (hf.contDiff i).comp A.contDiff, fun p r => ?_⟩
  obtain ⟨C, hC⟩ := hf.bound p r
  refine ⟨|C| * (1 + ‖A‖) ^ a p * ‖A‖ ^ p, fun i x => ?_⟩
  rw [show (fun x => f i (A x)) = f i ∘ A from rfl,
    A.iteratedFDeriv_comp_right (hf.contDiff i) x (mod_cast le_top)]
  refine (mul_le_mul_of_nonneg_left
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (pow_nonneg (hw _) r)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
  have h : (1 + ‖A x‖) ^ a p ≤ (1 + ‖A‖) ^ a p * (1 + ‖x‖) ^ a p := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    nlinarith [A.le_opNorm x, norm_nonneg x, norm_nonneg A]
  calc _ ≤ |C| * (1 + ‖A x‖) ^ a p * ‖A‖ ^ p := by
        refine mul_le_mul_of_nonneg_right ((hC i _).trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * ((1 + ‖A‖) ^ a p * (1 + ‖x‖) ^ a p) * ‖A‖ ^ p := by gcongr
    _ = _ := by ring

/-- Translations of the functions of a bounded family. -/
theorem HasUniformDecay.comp_add {f : ι → E → ℂ} (hf : HasUniformDecay w 0 f) {κ : Type*}
    {c : κ → E} (hw : ∀ k x, w (x + c k) = w x) :
    HasUniformDecay w 0 fun (i : ι × κ) x => f i.1 (x + c i.2) := by
  refine ⟨fun i => (hf.contDiff i.1).comp (contDiff_id.add contDiff_const), fun p r => ?_⟩
  obtain ⟨C, hC⟩ := hf.bound p r
  refine ⟨C, fun i x => ?_⟩
  rw [iteratedFDeriv_comp_add_right, ← hw i.2 x]
  simpa using hC i.1 (x + c i.2)

/-- A function of temperate growth, as a constant family. -/
theorem exists_hasUniformDecay_one {h : E → ℂ} (hh : h.HasTemperateGrowth) :
    ∃ a, HasUniformDecay (fun _ => 1) a fun _ : ι => h := by
  choose a C hC using hh.2
  exact ⟨a, fun _ => hh.1, fun p r => ⟨C p, fun _ x => by simpa using hC p x⟩⟩

/-- A Schwartz function of a linear variable decays in this variable. -/
theorem hasUniformDecay_schwartzMap (φ : 𝓢(F, ℂ)) (L : E →L[ℝ] F) :
    HasUniformDecay (fun x => 1 + ‖L x‖) 0 fun (_ : ι) x => φ (L x) := by
  refine ⟨fun _ => (φ.smooth ⊤).comp L.contDiff, fun p r =>
    ⟨2 ^ r * (Finset.Iic (r, p)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) φ * ‖L‖ ^ p,
      fun _ x => ?_⟩⟩
  rw [show (fun x => φ (L x)) = φ ∘ L from rfl,
    L.iteratedFDeriv_comp_right (φ.smooth ⊤) x (mod_cast le_top), Pi.zero_apply, pow_zero, mul_one]
  refine (mul_le_mul_of_nonneg_left
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (by positivity)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (r, p)) le_rfl le_rfl φ _) (by positivity)

/-- A Schwartz function of bounded linear variables, as a bounded family. -/
theorem hasUniformDecay_of_norm_le (φ : 𝓢(F, ℂ)) {L : ι → E →L[ℝ] F} {M : ℝ}
    (hL : ∀ i, ‖L i‖ ≤ M) : HasUniformDecay (fun _ => 1) 0 fun i x => φ (L i x) := by
  refine ⟨fun i => (φ.smooth ⊤).comp (L i).contDiff, fun p r =>
    ⟨SchwartzMap.seminorm ℝ 0 p φ * M ^ p, fun i x => ?_⟩⟩
  rw [show (fun x => φ (L i x)) = φ ∘ L i from rfl,
    (L i).iteratedFDeriv_comp_right (φ.smooth ⊤) x (mod_cast le_top), one_pow, one_mul,
    Pi.zero_apply, pow_zero, mul_one]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (φ.norm_iteratedFDeriv_le_seminorm ℝ p _)
    (pow_le_pow_left₀ (norm_nonneg _) (hL i) p) (by positivity) (apply_nonneg _ _)

/-- A product of Schwartz functions of linear variables decays in these variables. -/
theorem exists_hasUniformDecay_prod {κ : Type*} (s : Finset κ) (φ : κ → 𝓢(F, ℂ))
    (L : κ → E →L[ℝ] F) : ∃ a, HasUniformDecay (fun x => ∏ k ∈ s, (1 + ‖L k x‖)) a
      fun (_ : ι) x => ∏ k ∈ s, φ k (L k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exists_hasUniformDecay_one (Function.HasTemperateGrowth.const (1 : ℂ))
  | insert k s hk ih =>
    obtain ⟨a, ha⟩ := ih
    simp only [prod_insert hk]
    exact ⟨_, (hasUniformDecay_schwartzMap (φ k) (L k)).mul ha (fun x => by positivity)
      fun x => prod_nonneg fun k _ => by positivity⟩

/-- The norm of several variables is bounded by the product of their weights. -/
theorem one_add_norm_le_prod {κ : Type*} [Fintype κ] (u : κ → ℝ) :
    1 + ‖u‖ ≤ ∏ k, (1 + ‖u k‖) := by
  classical
  have h : ∀ s : Finset κ, 1 ≤ ∏ k ∈ s, (1 + ‖u k‖) := fun s =>
    prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun k _ => by simp
  rw [← le_sub_iff_add_le', pi_norm_le_iff_of_nonneg (sub_nonneg.2 (h _))]
  intro k
  rw [← mul_prod_erase _ _ (mem_univ k)]
  nlinarith [h (univ.erase k), norm_nonneg (u k)]

/-- A family that decays in all directions has common Schwartz bounds. -/
theorem HasUniformDecay.exists_bound (hf : HasUniformDecay w a f) (hw : ∀ x, 0 ≤ w x) {B : ℝ}
    (hB : ∀ x, 1 + ‖x‖ ≤ B * w x) (p r : ℕ) :
    ∃ C : ℝ, ∀ i x, (1 + ‖x‖) ^ r * ‖iteratedFDeriv ℝ p (f i) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.bound p (r + a p)
  refine ⟨|B| ^ (r + a p) * C, fun i x => ?_⟩
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (1 + ‖x‖) ^ a p)
  have h : (1 + ‖x‖) ^ (r + a p) ≤ |B| ^ (r + a p) * w x ^ (r + a p) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      ((hB x).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (hw x))) _
  calc _ = (1 + ‖x‖) ^ (r + a p) * ‖iteratedFDeriv ℝ p (f i) x‖ := by rw [pow_add]; ring
    _ ≤ |B| ^ (r + a p) * (w x ^ (r + a p) * ‖iteratedFDeriv ℝ p (f i) x‖) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ ≤ |B| ^ (r + a p) * (C * (1 + ‖x‖) ^ a p) :=
      mul_le_mul_of_nonneg_left (hC i x) (by positivity)
    _ = _ := by ring

/-- Two linear maps that see all directions bound the norm. -/
theorem exists_one_add_norm_le_mul {U W : Type*} [FiniteDimensional ℝ E] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] (S : E →L[ℝ] W) (L : E →L[ℝ] U)
    (h : ∀ q, S q = 0 → L q = 0 → q = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q, 1 + ‖q‖ ≤ B * ((1 + ‖S q‖) * (1 + ‖L q‖)) := by
  obtain ⟨B, -, hB⟩ := LinearMap.exists_antilipschitzWith (S.prod L).toLinearMap
    (LinearMap.ker_eq_bot'.2 fun q hq => h q (congrArg Prod.fst hq) (congrArg Prod.snd hq))
  refine ⟨1 + B, by positivity, fun q => ?_⟩
  have h5 : ‖q‖ ≤ B * ‖(S q, L q)‖ := by simpa [dist_eq_norm] using hB.le_mul_dist q 0
  have h6 : 1 + ‖(S q, L q)‖ ≤ (1 + ‖S q‖) * (1 + ‖L q‖) := by
    have hS := norm_nonneg (S q)
    have hL := norm_nonneg (L q)
    rw [Prod.norm_mk]
    rcases max_choice ‖S q‖ ‖L q‖ with h | h <;> rw [h] <;> nlinarith
  calc _ ≤ (1 + B) * (1 + ‖(S q, L q)‖) := by
        nlinarith [B.coe_nonneg, norm_nonneg (S q, L q)]
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)

/-- Let `F` decay in the directions that `S` sees, and the functions `ψ j` in those that `L` sees.
On a space on which `S` and `L` see all directions, the products of `F` with the translates of the
`ψ j` by vectors that `L` does not see have common Schwartz bounds. -/
theorem exists_bound_mul_translate {κ U W V : Type*} [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : V → ℂ} {w : V → ℝ}
    (hF : HasUniformDecay w a fun _ : Unit => F) (S : V →L[ℝ] W) (hw : ∀ v, 1 + ‖S v‖ ≤ w v)
    (L : V →L[ℝ] U) {ψ : ι → V → ℂ} (hψ : ∀ j, ContDiff ℝ ∞ (ψ j))
    (hb : ∀ k p : ℕ, ∃ C : ℝ, ∀ j v, ‖L v‖ ^ k * ‖iteratedFDeriv ℝ p (ψ j) v‖ ≤ C)
    {c : κ → V} (hc : ∀ n, L (c n) = 0) (A : E →L[ℝ] V)
    (hA : ∀ q, S (A q) = 0 → L (A q) = 0 → q = 0) (p r : ℕ) :
    ∃ C : ℝ, ∀ j n q,
      (1 + ‖q‖) ^ r * ‖iteratedFDeriv ℝ p (fun q => F (A q) * ψ j (A q + c n)) q‖ ≤ C := by
  have hψL : HasUniformDecay (fun v => 1 + ‖L v‖) 0 ψ := by
    refine ⟨hψ, fun p r => ?_⟩
    obtain ⟨C, hC⟩ := hb 0 p
    obtain ⟨D, hD⟩ := hb r p
    refine ⟨2 ^ (r - 1) * (C + D), fun j v => ?_⟩
    calc _ ≤ 2 ^ (r - 1) * (1 ^ r + ‖L v‖ ^ r) * ‖iteratedFDeriv ℝ p (ψ j) v‖ :=
          mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg _) r) (norm_nonneg _)
      _ = 2 ^ (r - 1) * (‖L v‖ ^ 0 * ‖iteratedFDeriv ℝ p (ψ j) v‖ +
          ‖L v‖ ^ r * ‖iteratedFDeriv ℝ p (ψ j) v‖) := by
        rw [one_pow, pow_zero]
        ring
      _ ≤ _ := by
        rw [Pi.zero_apply, pow_zero (1 + ‖v‖), mul_one]
        exact mul_le_mul_of_nonneg_left (add_le_add (hC j v) (hD j v)) (by positivity)
  have hw0 : ∀ v, 0 ≤ w v := fun v => by linarith [hw v, norm_nonneg (S v)]
  have h1 := (hF.comp hw0 A).reindex fun _ : ι × κ => ()
  have h2 := (hψL.comp_add (c := c) fun n v => by rw [map_add, hc, add_zero]).comp
    (fun v => by positivity) A
  have h3 := h1.mul h2 (fun q => hw0 _) fun q => by positivity
  obtain ⟨B, hB0, hB⟩ := exists_one_add_norm_le_mul (S.comp A) (L.comp A) hA
  have h4 : ∀ q, 1 + ‖q‖ ≤ B * (w (A q) * (1 + ‖L (A q)‖)) := fun q => (hB q).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw _) (by positivity)) hB0)
  obtain ⟨C, hC⟩ := h3.exists_bound (fun q => mul_nonneg (hw0 _) (by positivity)) h4 p r
  exact ⟨C, fun j n q => hC (j, n) q⟩

end OscillatoryIntegral
