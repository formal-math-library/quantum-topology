/-
A free periodic map of a circle is conjugate to a rotation, and an invariant circle that carries
the group of a space gives a loop running `p` times over a loop of the orbit space.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Other.Proofs.Manifold.FirstHomology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Invariant circles of free periodic maps

A self-map of the circle of prime period `p` without fixed points has an iterate conjugate to the
rotation by `2π / p`: the mean of the iterates of a real lift conjugates the lift to a translation.
So a circle of `X` invariant under such a map of `X` is traced by a loop running `p` times over a
loop of the orbit space.

## Main results

* `SmithConjecture.exists_iterate_conj_rotation`
* `SmithConjecture.exists_generating_loop`
-/

open Set Function Topology
open scoped Real

noncomputable section

namespace SmithConjecture

/-- A continuous real function which is nowhere a multiple of `2π` stays between two consecutive
multiples. -/
theorem exists_forall_mem_Ioo_two_pi {d : ℝ → ℝ} (hd : Continuous d)
    (h : ∀ t, ∀ n : ℤ, d t ≠ n * (2 * π)) :
    ∃ n : ℤ, ∀ t, d t ∈ Ioo ((n : ℝ) * (2 * π)) (((n : ℝ) + 1) * (2 * π)) := by
  set n := ⌊d 0 / (2 * π)⌋
  have h1 : (n : ℝ) * (2 * π) ≤ d 0 :=
    (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le _)
  have h2 : d 0 < ((n : ℝ) + 1) * (2 * π) :=
    (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one _)
  have hord := (isPreconnected_range hd).ordConnected
  refine ⟨n, fun t => ⟨?_, ?_⟩⟩
  · by_contra! ht
    obtain ⟨s, hs⟩ := hord.out (mem_range_self t) (mem_range_self 0) ⟨ht, h1⟩
    exact h s n hs
  · by_contra! ht
    obtain ⟨s, hs⟩ := hord.out (mem_range_self 0) (mem_range_self t) ⟨h2.le, ht⟩
    exact h s (n + 1) (by push_cast; exact hs)

/-- **Free periodic maps of the circle.** Some iterate of a fixed-point-free map of prime period
`p` is conjugate to the rotation by `2π / p`. -/
theorem exists_iterate_conj_rotation {p : ℕ} (hp : p.Prime) {f : Circle → Circle}
    (hf : Continuous f) (hper : f^[p] = id) (hfree : ∀ z, f z ≠ z) :
    ∃ (h : Circle ≃ₜ Circle) (k : ℕ),
      ∀ z, f^[k] (h z) = h (Circle.exp (2 * π / p) * z) := by
  have hτ := Real.two_pi_pos
  -- a lift moving every point forward by less than a turn
  obtain ⟨F₀, ⟨-, hF₀⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨f ∘ Circle.exp, hf.comp Circle.exp.continuous⟩ : C(ℝ, Circle)) 0
    (Complex.arg (f (Circle.exp 0))) (Circle.exp_arg _)
  have hF₀' : ∀ t, Circle.exp (F₀ t) = f (Circle.exp t) := fun t => congrFun hF₀ t
  obtain ⟨n₀, hn₀⟩ := exists_forall_mem_Ioo_two_pi (d := fun t => F₀ t - t) (by fun_prop)
    fun t n hn => hfree (Circle.exp t) ((hF₀' t).symm.trans
      (Circle.exp_eq_exp.2 ⟨n, by linarith [hn]⟩))
  let F : ℝ → ℝ := fun t => F₀ t - n₀ * (2 * π)
  have hFc : Continuous F := by fun_prop
  have hFe : ∀ t, Circle.exp (F t) = f (Circle.exp t) := fun t =>
    (Circle.exp_eq_exp.2 ⟨-n₀, by push_cast; ring⟩).trans (hF₀' t)
  have hlo : ∀ t, t < F t := fun t => by linarith [(hn₀ t).1]
  have hhi : ∀ t, F t < t + 2 * π := fun t => by linarith [(hn₀ t).2]
  have hFper : ∀ t, F (t + 2 * π) = F t + 2 * π := fun t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
      ((hFe (t + 2 * π)).trans ((congrArg f (Circle.exp_add_two_pi t)).trans (hFe t).symm))
    have hm0 : (0 : ℝ) < m := by nlinarith [hlo (t + 2 * π), hhi t]
    have hm2 : (m : ℝ) < 2 := by nlinarith [hhi (t + 2 * π), hlo t]
    obtain rfl : m = 1 := by
      norm_cast at hm0 hm2
      omega
    simpa using hm
  have hFiter : ∀ i t, Circle.exp (F^[i] t) = f^[i] (Circle.exp t) := fun i t =>
    (Semiconj.iterate_right (f := Circle.exp) hFe i) t
  -- the period translates by a whole number of turns, less than `p`
  obtain ⟨a, ha⟩ := exists_forall_mem_Ioo_two_pi (d := fun t => F^[p] t - t - π)
    (((hFc.iterate p).sub continuous_id).sub continuous_const) fun t n hn => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hFiter p t).trans (congrFun hper _))
      have : ((2 * (m - n) - 1 : ℤ) : ℝ) * π = 0 := by push_cast; linarith
      have := (mul_eq_zero.1 this).resolve_right Real.pi_ne_zero
      norm_cast at this
      omega
  have hshift : ∀ t, F^[p] t = t + ((a + 1 : ℤ) : ℝ) * (2 * π) := fun t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hFiter p t).trans (congrFun hper _))
    have h1 : (a : ℝ) < m := by nlinarith [(ha t).1, Real.pi_pos]
    have h2 : (m : ℝ) < a + 2 := by nlinarith [(ha t).2, Real.pi_pos]
    obtain rfl : m = a + 1 := by
      norm_cast at h1 h2
      omega
    exact hm
  have hiter : ∀ i, 0 < i → ∀ t, t < F^[i] t ∧ F^[i] t < t + i * (2 * π) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun t => ⟨by simpa using hlo t, by simpa using hhi t⟩
    | succ i _ ih =>
      intro t
      rw [iterate_succ_apply']
      have := hlo (F^[i] t)
      have := hhi (F^[i] t)
      exact ⟨by linarith [(ih t).1], by push_cast; linarith [(ih t).2]⟩
  obtain ⟨ha0, hap⟩ : 0 < a + 1 ∧ a + 1 < p := by
    have h1 := hiter p hp.pos 0
    rw [hshift, zero_add, zero_add] at h1
    exact ⟨by exact_mod_cast (pos_of_mul_pos_left h1.1 hτ.le),
      by exact_mod_cast lt_of_mul_lt_mul_right h1.2 hτ.le⟩
  have hmono : StrictMono F := by
    refine (hFc.strictMono_of_inj fun s t hst => ?_).resolve_right fun hanti => ?_
    · have hp1 : p - 1 + 1 = p := Nat.succ_pred_eq_of_pos hp.pos
      have := congrArg F^[p - 1] hst
      rw [← iterate_succ_apply, ← iterate_succ_apply, Nat.succ_eq_add_one, hp1, hshift,
        hshift] at this
      linarith
    · have := hanti (lt_add_of_pos_right 0 hτ)
      rw [hFper] at this
      linarith
  -- the mean of the iterates
  let Φ : ℝ → ℝ := fun t => (∑ i ∈ Finset.range p, F^[i] t) / p
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hΦc : Continuous Φ :=
    (continuous_finsetSum _ fun i _ => hFc.iterate i).div_const _
  have hΦmono : StrictMono Φ := fun s t hst => by
    refine div_lt_div_of_pos_right ?_ (Nat.cast_pos.2 hp.pos)
    exact Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hp.ne_zero)
      fun i _ => hmono.iterate i hst
  have hΦper : ∀ t, Φ (t + 2 * π) = Φ t + 2 * π := fun t => by
    have : ∀ i, F^[i] (t + 2 * π) = F^[i] t + 2 * π := fun i =>
      (show Function.Commute F (· + 2 * π) from hFper).iterate_left i t
    simp only [Φ, this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hΦF : ∀ t, Φ (F t) = Φ t + ((a + 1 : ℤ) : ℝ) * (2 * π) / p := fun t => by
    have h1 := Finset.sum_range_succ (fun i => F^[i] t) p
    rw [Finset.sum_range_succ', iterate_zero_apply, hshift] at h1
    simp only [Φ, iterate_succ_apply] at *
    rw [← add_div]
    congr 1
    linarith
  have hΦint : ∀ t, ∀ n : ℤ, Φ (t + n * (2 * π)) = Φ t + n * (2 * π) := fun t n => by
    have : Periodic (fun s => Φ s - s) (2 * π) := fun s => by
      show Φ (s + 2 * π) - (s + 2 * π) = Φ s - s
      rw [hΦper]; ring
    linarith [this.int_mul n t]
  -- the induced homeomorphism of the circle
  have hq : IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap Circle.exp.continuous
      Circle.exp_surjective
  let g : C(ℝ, Circle) := ⟨Circle.exp ∘ Φ, Circle.exp.continuous.comp hΦc⟩
  have hg : FactorsThrough g Circle.exp := fun s t hst => by
    obtain ⟨n, rfl⟩ := Circle.exp_eq_exp.1 hst
    exact Circle.exp_eq_exp.2 ⟨n, hΦint t n⟩
  let θ : C(Circle, Circle) := hq.lift g hg
  have hθ : ∀ t, θ (Circle.exp t) = Circle.exp (Φ t) := fun t =>
    congrArg (fun g : C(ℝ, Circle) => g t) (hq.lift_comp g hg)
  have hbij : Bijective θ := by
    refine ⟨fun z w hzw => ?_, fun z => ?_⟩
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      obtain ⟨t, rfl⟩ := Circle.exp_surjective w
      rw [hθ, hθ] at hzw
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hzw
      rw [← hΦint] at hn
      exact Circle.exp_eq_exp.2 ⟨n, hΦmono.injective hn⟩
    · obtain ⟨r, rfl⟩ := Circle.exp_surjective z
      set n := ⌊(r - Φ 0) / (2 * π)⌋
      have h1 := (le_div_iff₀ hτ).1 (Int.floor_le ((r - Φ 0) / (2 * π)))
      have h2 := (div_lt_iff₀ hτ).1 (Int.lt_floor_add_one ((r - Φ 0) / (2 * π)))
      obtain ⟨s, hs⟩ := intermediate_value_univ (0 + n * (2 * π))
        (0 + ((n + 1 : ℤ) : ℝ) * (2 * π)) hΦc
        (show r ∈ Icc _ _ from ⟨by rw [hΦint]; linarith, by rw [hΦint]; push_cast; linarith⟩)
      exact ⟨Circle.exp s, by rw [hθ, hs]⟩
  have hθf : ∀ i z, θ (f^[i] z) = Circle.exp (i * (((a + 1 : ℤ) : ℝ) * (2 * π) / p)) * θ z := by
    intro i z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [← hFiter, hθ, hθ, ← Circle.exp_add]
    congr 1
    induction i with
    | zero => simp
    | succ i ih => rw [iterate_succ_apply', hΦF, ih]; push_cast; ring
  -- the iterate
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = a + 1 := ⟨(a + 1).toNat, Int.toNat_of_nonneg ha0.le⟩
  obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((hp.coprime_iff_not_dvd.2 fun h => by
      have := Nat.le_of_dvd (by omega) h
      omega).symm : m.Coprime p) hp.one_lt
  have hexp : Circle.exp (k * (((a + 1 : ℤ) : ℝ) * (2 * π) / p)) = Circle.exp (2 * π / p) := by
    refine Circle.exp_eq_exp.2 ⟨(m * k / p : ℕ), ?_⟩
    have h1 : ((m * k / p : ℕ) : ℝ) * p + 1 = m * k := by
      exact_mod_cast (by rw [mul_comm, ← hk, Nat.div_add_mod] : m * k / p * p + 1 = m * k)
    rw [← hm, Int.cast_natCast, Int.cast_natCast]
    field_simp
    linarith
  let h := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective θ hbij) θ.continuous
  refine ⟨h.symm, k, fun z => h.injective ?_⟩
  rw [h.apply_symm_apply]
  show θ (f^[k] (h.symm z)) = _
  rw [hθf, hexp, show θ (h.symm z) = z from h.apply_symm_apply z]

variable {X : Type*} [TopologicalSpace X] {M : Type*} [TopologicalSpace M]

/-- **An invariant circle gives a loop over the orbit space.** If `f` is free of prime period `p`
on an embedded circle of `U` that carries the group of `U`, then the circle is traced by a loop
that normally generates the group and runs `p` times over a loop of the orbit space. -/
theorem exists_generating_loop [T2Space X] {p : ℕ} (hp : p.Prime) {f : X → X} (hf : Continuous f)
    (hper : f^[p] = id) (hfree : ∀ x, f x ≠ x) {q : C(X, M)} (hinv : ∀ x, q (f x) = q x)
    {U : Set X} (e : C(Circle, U)) (he : Injective e)
    (heR : MapsTo f (range fun z => (e z : X)) (range fun z => (e z : X)))
    (hgen : ∀ z, Subgroup.normalClosure
      ((FundamentalGroup.map e z).range : Set (FundamentalGroup U (e z))) = ⊤) :
    ∃ (w : C(Circle, U)) (c₀ : C(Circle, M)), range w = range e ∧
      range c₀ ⊆ range (fun z => q (e z)) ∧ (∀ z, q (w z) = c₀ (z ^ p)) ∧
      w (Circle.exp (2 * π / p)) ≠ w 1 ∧
      Subgroup.normalClosure {Canon.curveClass w} = ⊤ := by
  choose f' hf' using fun z => heR (mem_range_self z)
  have hemb : IsEmbedding fun z => (e z : X) :=
    IsEmbedding.subtypeVal.comp (e.continuous.isClosedEmbedding he).isEmbedding
  have hf'c : Continuous f' := hemb.continuous_iff.2 <|
    (funext hf' : (fun z => (e z : X)) ∘ f' = _) ▸ hf.comp hemb.continuous
  have hsemi : ∀ i z, (e (f'^[i] z) : X) = f^[i] (e z) := fun i z =>
    (Semiconj.iterate_right (f := fun z => (e z : X)) hf' i) z
  obtain ⟨h, k, hk⟩ := exists_iterate_conj_rotation hp hf'c
    (funext fun z => he (Subtype.ext ((hsemi p z).trans (congrFun hper _))))
    fun z hz => hfree (e z) ((hf' z).symm.trans (by rw [hz]))
  let w : C(Circle, U) := e.comp h
  have hwinv : ∀ (j : ℕ) z, q (w (Circle.exp (2 * π / p) ^ j * z)) = q (w z) := by
    intro j z
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      show q (e (h _) : X) = _
      rw [← hk, hsemi]
      refine ((show Semiconj (fun x => q x) f id from hinv).iterate_right k _).trans ?_
      rw [iterate_id]
      exact ih
  have hpow : ∀ t, Circle.exp t = (Circle.exp (t / p)) ^ p := fun t => by
    rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hp.ne_zero)]
  have hsurj : Surjective fun z : Circle => z ^ p := fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨_, (hpow t).symm⟩
  have hq : IsQuotientMap (⟨(· ^ p), continuous_pow p⟩ : C(Circle, Circle)) :=
    IsClosedMap.isQuotientMap (Continuous.isClosedMap (continuous_pow p)) (continuous_pow p) hsurj
  let v : C(Circle, M) := q.comp ⟨fun z => (w z : X), by fun_prop⟩
  have hv : FactorsThrough v fun z : Circle => z ^ p := fun z z' hzz' => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z'
    obtain ⟨n, hn⟩ : ∃ n : ℤ, p * s = p * t + n * (2 * π) := by
      rw [← Circle.exp_eq_exp, ← nsmul_eq_mul, ← nsmul_eq_mul, Circle.exp_nsmul, Circle.exp_nsmul]
      exact hzz'
    have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hp.ne_zero
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = n % p :=
      ⟨(n % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hp0)⟩
    have : Circle.exp s = Circle.exp (2 * π / p) ^ j * Circle.exp t := by
      rw [← Circle.exp_nsmul, ← Circle.exp_add, nsmul_eq_mul]
      refine Circle.exp_eq_exp.2 ⟨n / p, mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) ?_⟩
      have h2 : (p : ℝ) * (2 * π / p) = 2 * π :=
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hp.ne_zero)
      have h1 : ((j : ℝ) + p * ((n / p : ℤ) : ℝ)) = n := by
        exact_mod_cast (by rw [hj]; exact Int.emod_add_mul_ediv n p : (j : ℤ) + p * (n / p) = n)
      linear_combination hn + 2 * π * h1.symm - (j : ℝ) * h2
    show q (w (Circle.exp s)) = q (w (Circle.exp t))
    rw [this, hwinv]
  let c₀ : C(Circle, M) := hq.lift v hv
  have hc₀ : ∀ z, q (w z) = c₀ (z ^ p) := fun z =>
    (congrArg (fun g : C(Circle, M) => g z) (hq.lift_comp v hv)).symm
  refine ⟨w, c₀, h.surjective.range_comp e, ?_, hc₀, fun hw => ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := hsurj z
    exact ⟨h y, hc₀ y⟩
  · have h1 := h.injective (he hw)
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
    have h2 : ((1 : ℕ) : ℤ) = p * n := by
      rw [div_eq_iff (Nat.cast_ne_zero.2 hp.ne_zero)] at hn
      exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne'
        (show 2 * π * ((1 : ℕ) : ℝ) = 2 * π * ((p : ℝ) * n) by push_cast; linarith)
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.1 ⟨n, h2⟩)
  · have hclass : Canon.curveClass w = FundamentalGroup.map e (h 1)
        (FundamentalGroup.map ⟨h, h.continuous⟩ 1
          (FundamentalGroup.fromPath ⟦Canon.circlePath⟧)) :=
      FundamentalGroup.map_comp_apply _ _ _ _
    have hone : Circle.fundamentalGroupEquiv 1 (FundamentalGroup.fromPath ⟦Canon.circlePath⟧) =
        Multiplicative.ofAdd 1 :=
      (Circle.fundamentalGroupEquiv_apply_eq_iff Canon.circlePath
        ⟨fun t => 2 * π * t, by fun_prop⟩ (fun _ => rfl) 1).2 (by simp)
    have hzp : Subgroup.zpowers (FundamentalGroup.fromPath ⟦Canon.circlePath⟧ :
        FundamentalGroup Circle 1) = ⊤ := by
      refine eq_top_iff.2 fun g _ => ⟨(Circle.fundamentalGroupEquiv 1 g).toAdd,
        (Circle.fundamentalGroupEquiv 1).injective ?_⟩
      rw [map_zpow, hone, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    have hsur : Surjective (FundamentalGroup.map (⟨h, h.continuous⟩ : C(Circle, Circle)) 1) :=
      (FundamentalGroup.map_homeomorph_bijective h 1).2
    have hrange : (FundamentalGroup.map e (h 1)).range =
        Subgroup.zpowers (Canon.curveClass w) := by
      rw [hclass, ← MonoidHom.map_zpowers, ← MonoidHom.map_zpowers, hzp,
        Subgroup.map_top_of_surjective _ hsur, MonoidHom.range_eq_map]
    refine eq_top_iff.2 ((hgen (h 1)).symm.le.trans (Subgroup.normalClosure_le_normal ?_))
    rw [hrange]
    exact (Subgroup.zpowers_le.2 (Subgroup.subset_normalClosure rfl))

end SmithConjecture
