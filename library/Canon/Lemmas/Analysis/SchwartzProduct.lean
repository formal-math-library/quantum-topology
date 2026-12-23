/-
Products of Schwartz functions of complementary variables, and Gaussians.
-/
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Products of Schwartz functions of complementary variables

A product of Schwartz functions of linear variables that jointly determine the point is a Schwartz
function; so is a product of Gaussians of the coordinates.

## Main results

* `SchwartzMap.exists_eq_mul_comp`
* `SchwartzMap.exists_eq_prod_gaussian`
-/

noncomputable section

open Filter Topology
open scoped SchwartzMap ContDiff

namespace SchwartzMap

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A product of Schwartz functions of jointly injective linear variables is a Schwartz
function. -/
theorem exists_eq_mul_comp (P : E →L[ℝ] F) (Q : E →L[ℝ] G)
    (hPQ : Function.Injective fun x => (P x, Q x)) (f : 𝓢(F, ℂ)) (g : 𝓢(G, ℂ)) :
    ∃ χ : 𝓢(E, ℂ), ∀ x, χ x = f (P x) * g (Q x) := by
  obtain ⟨K, -, hK⟩ := (P.prod Q).toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hPQ)
  have hf : ContDiff ℝ ∞ fun x => f (P x) := (f.smooth ⊤).comp P.contDiff
  have hg : ContDiff ℝ ∞ fun x => g (Q x) := (g.smooth ⊤).comp Q.contDiff
  refine ⟨⟨fun x => f (P x) * g (Q x), hf.mul hg, fun k n => ?_⟩, fun x => rfl⟩
  set S : ℕ → ℝ := fun i =>
    2 ^ k * (Finset.Iic (k, n)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f * ‖P‖ ^ i
  set T : ℕ → ℝ := fun i =>
    2 ^ k * (Finset.Iic (k, n)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g * ‖Q‖ ^ i
  refine ⟨(K : ℝ) ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (S i * T (n - i)),
    fun x => ?_⟩
  have hx : ‖x‖ ^ k ≤ (K : ℝ) ^ k * ((1 + ‖P x‖) ^ k * (1 + ‖Q x‖) ^ k) := by
    have h1 : ‖x‖ ≤ K * ‖(P x, Q x)‖ := by
      simpa [dist_eq_norm] using hK.le_mul_dist x 0
    rw [← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) (h1.trans (mul_le_mul_of_nonneg_left ?_ K.2)) k
    rw [Prod.norm_mk]
    refine max_le ?_ ?_ <;> nlinarith [norm_nonneg (P x), norm_nonneg (Q x)]
  refine (mul_le_mul hx (norm_iteratedFDeriv_mul_le hf hg x (mod_cast le_top))
    (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have e1 : (1 + ‖P x‖) ^ k * ‖iteratedFDeriv ℝ i (fun x => f (P x)) x‖ ≤ S i := by
    rw [show (fun x => f (P x)) = f ∘ P from rfl,
      P.iteratedFDeriv_comp_right (f.smooth ⊤) x (mod_cast le_top)]
    refine (mul_le_mul_of_nonneg_left
      (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (by positivity)).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (k, n)) le_rfl hi' f _) (by positivity)
  have e2 : (1 + ‖Q x‖) ^ k * ‖iteratedFDeriv ℝ (n - i) (fun x => g (Q x)) x‖ ≤ T (n - i) := by
    rw [show (fun x => g (Q x)) = g ∘ Q from rfl,
      Q.iteratedFDeriv_comp_right (g.smooth ⊤) x (i := n - i) (WithTop.coe_le_coe.2 le_top)]
    refine (mul_le_mul_of_nonneg_left
      (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (by positivity)).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (k, n)) le_rfl (Nat.sub_le n i) g _) (by positivity)
  calc _ = (n.choose i : ℝ) * (((1 + ‖P x‖) ^ k * ‖iteratedFDeriv ℝ i (fun x => f (P x)) x‖) *
        ((1 + ‖Q x‖) ^ k * ‖iteratedFDeriv ℝ (n - i) (fun x => g (Q x)) x‖)) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul e1 e2 (by positivity) ?_) (by positivity)
        exact le_trans (by positivity) e1

open Polynomial in
/-- The Gaussian is a Schwartz function. -/
theorem exists_eq_gaussian :
    ∃ f : 𝓢(ℝ, ℂ), ∀ x, f x = ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := by
  have hs : ContDiff ℝ ∞ fun x : ℝ => Real.exp (-(x ^ 2 / 2)) := by fun_prop
  refine ⟨⟨fun x => ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ), Complex.ofRealCLM.contDiff.comp hs,
    fun k n => ?_⟩, fun x => rfl⟩
  set p : ℝ[X] := X ^ k * (hermite n).map (Int.castRingHom ℝ)
  have hb : ∀ j : ℕ, ∃ C, ∀ x : ℝ, |x| ^ j * Real.exp (-(x ^ 2 / 2)) ≤ C := by
    intro j
    refine ⟨j.factorial * Real.exp (1 / 2), fun x => ?_⟩
    have h1 := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) j
    rw [div_le_iff₀ (by positivity)] at h1
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  choose C hC using hb
  refine ⟨∑ j ∈ Finset.range (p.natDegree + 1), |p.coeff j| * C j, fun x => ?_⟩
  have hd : ‖iteratedFDeriv ℝ n (fun x : ℝ => ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ)) x‖ =
      |aeval x (hermite n) * Real.exp (-(x ^ 2 / 2))| := by
    have e : ‖iteratedFDeriv ℝ n (fun x : ℝ => ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ)) x‖ =
        ‖iteratedFDeriv ℝ n (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) x‖ :=
      Complex.ofRealLI.norm_iteratedFDeriv_comp_left hs.contDiffAt (mod_cast le_top)
    rw [e, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
      deriv_gaussian_eq_hermite_mul_gaussian, Real.norm_eq_abs, mul_assoc, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul]
  rw [hd, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← abs_pow,
    ← abs_mul, show x ^ k * aeval x (hermite n) = p.eval x by simp [p, aeval_def, eval_map],
    Polynomial.eval_eq_sum_range]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC j x) (abs_nonneg _)

/-- A product of Gaussians of the coordinates is a Schwartz function. -/
theorem exists_eq_prod_gaussian (ι : Type) [Fintype ι] :
    ∃ f : 𝓢(ι → ℝ, ℂ), ∀ x, f x = ∏ i, ((Real.exp (-(x i ^ 2 / 2)) : ℝ) : ℂ) := by
  induction h : Fintype.card ι generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.1 h
    refine ⟨HasCompactSupport.toSchwartzMap (f := fun _ : ι → ℝ => (1 : ℂ))
      (HasCompactSupport.intro (isCompact_singleton (x := (0 : ι → ℝ))) fun x hx =>
        absurd (Subsingleton.elim x 0) hx) contDiff_const, fun x => by simp⟩
  | succ n ih =>
    classical
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨f, hf⟩ := ih {j // j ≠ i} (by simp [Fintype.card_subtype_compl, h])
    obtain ⟨g, hg⟩ := exists_eq_gaussian
    obtain ⟨χ, hχ⟩ := exists_eq_mul_comp (E := ι → ℝ) (F := ℝ) (G := {j // j ≠ i} → ℝ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)
      (ContinuousLinearMap.pi fun j : {j // j ≠ i} =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j.1)
      (fun x y hxy => funext fun j => by
        rcases eq_or_ne j i with rfl | hj
        · exact congrArg Prod.fst hxy
        · exact congrFun (congrArg Prod.snd hxy) ⟨j, hj⟩) g f
    refine ⟨χ, fun x => ?_⟩
    rw [hχ, hg, hf, Fintype.prod_eq_mul_prod_subtype_ne _ i]
    rfl

end SchwartzMap

end
