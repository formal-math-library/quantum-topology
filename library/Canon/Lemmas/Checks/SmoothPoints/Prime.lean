/-
Equations of an irreducible algebraic set whose derivative in a direction is not zero.
-/
import Canon.Lemmas.Checks.SmoothPoints.Differential
import Canon.Lemmas.Checks.SmoothPoints.MultipleRoot
import Canon.Lemmas.Checks.SmoothPoints.Separable
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Equations with a derivative that is not zero

Let the irreducible complex algebraic set of the prime ideal `P` be finite over an affine space.  If
the projection is one-to-one near the point `w` and has derivative zero in the direction `v`, then
some element of `P` has at `w` a derivative in the direction `v` that is not zero: the minimal
polynomial of a linear function that separates `w` from the other points of its fibre has a simple
root there.

## Main results

* `Checks.SmoothPoints.exists_mem_differential_ne_zero`.
-/

open MvPolynomial Topology Filter FurtherTheory

namespace Checks.SmoothPoints

variable {σ : Type*} [Fintype σ] {w v : σ → ℂ} {d : ℕ} {Y : Fin d → MvPolynomial σ ℂ}

/-- A polynomial in functions with derivative zero in a direction has derivative zero. -/
theorem differential_aeval (hY : ∀ i, differential w (Y i) v = 0) (c : MvPolynomial (Fin d) ℂ) :
    differential w (aeval Y c) v = 0 := by
  induction c using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C]
    exact DFunLike.congr_fun (differential_C w z) v
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, differential_mul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hp, hY, smul_zero, smul_zero, add_zero]

/-- The chain rule for a polynomial whose coefficients have derivative zero in a direction. -/
theorem differential_eval₂ (hY : ∀ i, differential w (Y i) v = 0)
    (m : Polynomial (MvPolynomial (Fin d) ℂ)) (H : MvPolynomial σ ℂ) :
    differential w
        (m.eval₂ (aeval Y : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom H) v =
      (m.map (eval fun i => eval w (Y i))).derivative.eval (eval w H) * differential w H v := by
  have hpow : ∀ n : ℕ, differential w (H ^ n) v =
      n * eval w H ^ (n - 1) * differential w H v := fun n => by
    induction n with
    | zero => simpa using DFunLike.congr_fun (differential_C w 1) v
    | succ n ih =>
      rw [pow_succ, differential_mul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, ih, map_pow]
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel, smul_eq_mul]
        push_cast
        ring
  induction m using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, map_add, LinearMap.add_apply, hp, hq, Polynomial.map_add,
      Polynomial.derivative_add, Polynomial.eval_add, add_mul]
  | monomial n c =>
    rw [Polynomial.eval₂_monomial, differential_mul, Polynomial.map_monomial,
      Polynomial.derivative_monomial, Polynomial.eval_monomial, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, hpow]
    have h := differential_aeval hY c
    change _ • differential w (aeval Y c) v + eval w (aeval Y c) • _ = _
    rw [h, eval_aeval, smul_eq_mul, smul_eq_mul]
    ring

variable {P : Ideal (MvPolynomial σ ℂ)} [P.IsPrime]
  {φ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⧸ P} (hinj : Function.Injective φ)
  (hint : φ.IsIntegral) (hY : ∀ i, Ideal.Quotient.mk P (Y i) = φ (X i))
  (hw : ∀ p ∈ P, eval w p = 0)

include hinj hint hY

/-- The fibres of the projection to the affine space are finite. -/
theorem finite_fibre (y : Fin d → ℂ) :
    {x : σ → ℂ | (∀ p ∈ P, eval x p = 0) ∧ (fun i => eval x (Y i)) = y}.Finite := by
  choose m hm hm0 hroot hlift using exists_monic_isRoot hinj hint hY
  refine (Set.Finite.pi fun j => ((m (X j)).map (eval y)).roots.toFinset.finite_toSet).subset
    fun x hx j _ => ?_
  have := hroot (X j) x hx.1
  rw [hx.2, eval_X] at this
  simpa [((hm (X j)).map _).ne_zero] using this

/-- Points of the set lie near `w` when their projection does and the value of a function that
separates `w` from the other points of its fibre. -/
theorem exists_forall_mem {H : MvPolynomial σ ℂ}
    (hH : ∀ x, (∀ p ∈ P, eval x p = 0) → (∀ i, eval x (Y i) = eval w (Y i)) →
      eval x H = eval w H → x = w) {U : Set (σ → ℂ)} (hU : U ∈ 𝓝 w) :
    ∃ ε > 0, ∀ x, (∀ p ∈ P, eval x p = 0) →
      dist (fun i => eval x (Y i)) (fun i => eval w (Y i)) < ε →
        dist (eval w H) (eval x H) < ε → x ∈ U := by
  choose m hm hm0 hroot hlift using exists_monic_isRoot hinj hint hY
  choose R hR using fun j => exists_eventually_norm_le (hm (X j)) fun i => eval w (Y i)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hR)
  by_contra! hcon
  have hpos : ∀ n : ℕ, (0 : ℝ) < min δ (1 / (n + 1)) := fun n => lt_min hδ (by positivity)
  choose x hxP hxY hxH hxU using fun n : ℕ => hcon _ (hpos n)
  have hxR : ∀ n j, ‖x n j‖ ≤ R j := fun n j => by
    refine hball (lt_of_lt_of_le (hxY n) (min_le_left _ _)) j _ ?_
    simpa using hroot (X j) (x n) (hxP n)
  obtain ⟨a, -, ψ, hψ, ha⟩ :=
    (isCompact_univ_pi fun j => isCompact_closedBall (0 : ℂ) (R j)).tendsto_subseq
    fun n j _ => mem_closedBall_zero_iff.2 (hxR n j)
  have h0 : Tendsto (fun n => 1 / ((ψ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop
  have hlim : ∀ p : MvPolynomial σ ℂ, Tendsto (fun n => eval (x (ψ n)) p) atTop (𝓝 (eval a p)) :=
    fun p => ((MvPolynomial.continuous_eval p).tendsto a).comp ha
  have haw : a = w := by
    refine hH a (fun p hp => ?_) (fun i => ?_) ?_
    · exact tendsto_nhds_unique (hlim p) (by simp [hxP _ p hp])
    · refine congrFun (tendsto_nhds_unique (tendsto_pi_nhds.2 fun i => hlim (Y i))
        (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
          (fun n => (hxY (ψ n)).le.trans (min_le_right _ _)) h0))) i
    · refine tendsto_nhds_unique (hlim H) (tendsto_iff_dist_tendsto_zero.2
        (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0))
      rw [dist_comm]
      exact (hxH (ψ n)).le.trans (min_le_right _ _)
  rw [← haw] at hU
  obtain ⟨n, hn⟩ := (ha.eventually hU).exists
  exact hxU _ hn

include hw

/-- **An equation with a derivative that is not zero**: the projection is one-to-one near `w` and
its derivative in the direction `v` is zero. -/
theorem exists_mem_differential_ne_zero (hv : v ≠ 0) (hYv : ∀ i, differential w (Y i) v = 0)
    {U : Set (σ → ℂ)} (hU : U ∈ 𝓝 w) (hUY : ∀ x ∈ U, ∀ x' ∈ U, (∀ p ∈ P, eval x p = 0) →
      (∀ p ∈ P, eval x' p = 0) → (∀ i, eval x (Y i) = eval x' (Y i)) → x = x') :
    ∃ f ∈ P, differential w f v ≠ 0 := by
  -- a linear form that separates `w` from the other points of its fibre
  let T := {x : σ → ℂ | ((∀ p ∈ P, eval x p = 0) ∧
    (fun i => eval x (Y i)) = fun i => eval w (Y i)) ∧ x ≠ w}
  have : Finite T := ((finite_fibre hinj hint hY _).subset fun x hx => hx.1).to_subtype
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ)
    (fun o : Option T => o.elim v fun x => x.1 - w) (by
      rintro (_ | x)
      · exact hv
      · exact sub_ne_zero.2 x.2.2)
  let H : MvPolynomial σ ℂ := linearForm l - C (l w)
  have hHx : ∀ x, eval x H = l (x - w) := fun x => by simp [H]
  have hHw : eval w H = 0 := by rw [hHx, sub_self, map_zero]
  have hHv : differential w H v = l v := by simp [H]
  obtain ⟨m, hm, ⟨c, hc, hsep⟩, hmP, hlift⟩ := exists_monic_separable hinj hint hY H
  refine ⟨_, hmP, ?_⟩
  rw [differential_eval₂ hYv, hHv]
  refine mul_ne_zero (fun hder => ?_) (hl none)
  have hroot : (m.map (eval fun i => eval w (Y i))).IsRoot (eval w H) := by
    have h := hw _ hmP
    rw [Polynomial.hom_eval₂] at h
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← h]
    congr 1
    exact MvPolynomial.ringHom_ext (fun z => by simp) fun i => by simp
  obtain ⟨ε, hε, hεU⟩ := exists_forall_mem hinj hint hY (w := w) (H := H) (fun x hx hxY hxH => by
    by_contra hxw
    refine hl (some ⟨x, ⟨hx, funext hxY⟩, hxw⟩) ?_
    change l (x - w) = 0
    rw [← hHx, hxH, hHw]) hU
  obtain ⟨y, t₁, t₂, hy, h₁, h₂, hne, hr₁, hr₂⟩ := exists_two_roots hm hc hsep hroot hder hε
  obtain ⟨x₁, hx₁, hxy₁, rfl⟩ := hlift y t₁ hr₁
  obtain ⟨x₂, hx₂, hxy₂, rfl⟩ := hlift y t₂ hr₂
  refine hne (congrArg (fun x => eval x H) (hUY x₁ (hεU x₁ hx₁ (hxy₁ ▸ hy) h₁) x₂
    (hεU x₂ hx₂ (hxy₂ ▸ hy) h₂) hx₁ hx₂ fun i => congrFun (hxy₁.trans hxy₂.symm) i))

end Checks.SmoothPoints
