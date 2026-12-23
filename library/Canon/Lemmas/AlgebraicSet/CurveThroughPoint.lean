/-
A curve through a point along which countably many functions are not constant.
-/
import Canon.Lemmas.AlgebraicSet.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# A curve through a point avoiding countably many hypersurfaces

The complex zero set of a non-zero polynomial is nowhere dense, so countably many of them miss
a point.  By Noether normalisation, the line through that point and the image of a given point
lifts, by going down, to a curve through the given point of an irreducible affine algebraic set,
so that countably many given functions which are not constant on the set are not constant on
the curve either.  The irreducible set may be the closure of an analytic arc.

## Main results

* `MvPolynomial.exists_forall_eval_ne_zero`: countably many non-zero complex polynomials have a
  common non-zero.
* `Ideal.exists_isPrime_le_forall_notMem`: the prime of a curve through a point of a domain.
* `AlgebraicSet.exists_curve_mem_forall_nonconstant`: the curve.
* `AlgebraicSet.exists_curve_mem_forall_nonconstant_of_analytic`: the curve through the start of
  an analytic arc.
-/

open Metric Topology

/-- Countably many non-zero complex polynomials have a common non-zero. -/
theorem MvPolynomial.exists_forall_eval_ne_zero {σ ι : Type*} [Fintype σ] [Countable ι]
    (p : ι → MvPolynomial σ ℂ) (hp : ∀ i, p i ≠ 0) : ∃ x, ∀ i, eval x (p i) ≠ 0 := by
  have ho : ∀ i, IsOpen {x | eval x (p i) ≠ 0} := fun i =>
    isOpen_ne_fun (MvPolynomial.continuous_eval (p i)) continuous_const
  have hd : ∀ i, Dense {x | eval x (p i) ≠ 0} := fun i => by
    refine Metric.dense_iff.2 fun x r hr => by_contra fun h => hp i ?_
    refine funext_set (fun j => ball (x j) r) (fun j => ?_) fun y hy => ?_
    · exact infinite_of_mem_nhds (x j) (ball_mem_nhds _ hr)
    · rw [map_zero]
      refine by_contra fun hne => h ⟨y, ?_, hne⟩
      rw [ball_pi x hr]
      exact hy
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  exact ⟨x, fun i => Set.mem_iInter.1 hx i⟩

/-- In a finitely generated domain over `ℂ`, countably many non-zero elements of a maximal ideal
lie outside some prime of dimension one contained in that ideal. -/
theorem Ideal.exists_isPrime_le_forall_notMem {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    [Algebra.FiniteType ℂ R] (m : Ideal R) [m.IsMaximal] {ι : Type*} [Countable ι] [Nonempty ι]
    (g : ι → R) (hg : ∀ i, g i ≠ 0) (hgm : ∀ i, g i ∈ m) :
    ∃ Q : Ideal R, Q.IsPrime ∧ ¬Q.IsMaximal ∧ Q ≤ m ∧
      (∀ Q' : Ideal R, Q'.IsPrime → Q < Q' → Q'.IsMaximal) ∧ ∀ i, g i ∉ Q := by
  obtain ⟨d, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg ℂ R
  let _ : Algebra (MvPolynomial (Fin d) ℂ) R := φ.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin d) ℂ) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) R := ⟨hint⟩
  -- the point under `m`
  have := Ideal.IsMaximal.isPrime' m
  have := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := MvPolynomial (Fin d) ℂ) m
  obtain ⟨p, hp⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.1 this
  -- a non-zero element under each `g i`
  have hN : ∀ i, ∃ N : MvPolynomial (Fin d) ℂ, N ≠ 0 ∧ algebraMap _ R N ∈ Ideal.span {g i} :=
    fun i => by
    obtain ⟨N, hN, hN0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Ideal.IsIntegral.comap_ne_bot (MvPolynomial (Fin d) ℂ) (I := Ideal.span {g i})
        (mt Ideal.span_singleton_eq_bot.1 (hg i)))
    exact ⟨N, hN0, hN⟩
  choose N hN0 hNg using hN
  have hNp : ∀ i, MvPolynomial.eval p (N i) = 0 := fun i => by
    have : algebraMap _ R (N i) ∈ m := (Ideal.span_singleton_le_iff_mem _).2 (hgm i) (hNg i)
    rw [← Ideal.mem_comap, hp] at this
    exact this p rfl
  obtain ⟨q, hq⟩ := MvPolynomial.exists_forall_eval_ne_zero N hN0
  obtain ⟨j, hj⟩ : ∃ j, q j ≠ p j := by
    by_contra! h
    exact hq (Classical.arbitrary ι) (funext h ▸ hNp _)
  -- the line through the two points
  let ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval fun i => Polynomial.C (p i) + Polynomial.C (q i - p i) * Polynomial.X
  have hψ : ∀ t f, (ψ f).eval t = MvPolynomial.eval (fun i => p i + (q i - p i) * t) f := by
    intro t f
    induction f using MvPolynomial.induction_on with
    | C a => simp [ψ]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a i ha => simp [map_mul, ψ] at ha ⊢; simp [ha]
  have hsurj : Function.Surjective ψ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← Polynomial.adjoin_X, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff]
    refine ⟨MvPolynomial.C (q j - p j)⁻¹ * (MvPolynomial.X j - MvPolynomial.C (p j)), ?_⟩
    simp [ψ, ← mul_assoc]
    rw [← Polynomial.C_sub, ← Polynomial.C_mul, inv_mul_cancel₀ (sub_ne_zero.2 hj), map_one]
  set 𝔭 : Ideal (MvPolynomial (Fin d) ℂ) := RingHom.ker ψ with h𝔭
  have h𝔭prime : 𝔭.IsPrime := RingHom.ker_isPrime ψ
  have h𝔭m : 𝔭 ≤ m.comap (algebraMap _ R) := by
    rw [hp]
    intro f hf x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have := congrArg (Polynomial.eval 0) hf
    rw [hψ] at this
    simpa [MvPolynomial.aeval_eq_eval] using this
  have hN𝔭 : ∀ i, N i ∉ 𝔭 := fun i h => hq i <| by
    have := congrArg (Polynomial.eval 1) h
    rw [hψ] at this
    simpa using this
  have : m.LiesOver (m.comap (algebraMap (MvPolynomial (Fin d) ℂ) R)) := ⟨rfl⟩
  obtain ⟨Q, hQm, hQprime, hQ⟩ := Ideal.exists_ideal_le_liesOver_of_le
    (p := 𝔭) (q := m.comap (algebraMap (MvPolynomial (Fin d) ℂ) R)) m h𝔭m
  have hQ' : Q.comap (algebraMap (MvPolynomial (Fin d) ℂ) R) = 𝔭 := hQ.over.symm
  refine ⟨Q, hQprime, fun h => ?_, hQm, fun Q' hQ'' hlt => ?_, fun i h => hN𝔭 i ?_⟩
  · have hm := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := MvPolynomial (Fin d) ℂ) Q
    rw [hQ', h𝔭, Ideal.Quotient.maximal_ideal_iff_isField_quotient] at hm
    exact Polynomial.not_isField ℂ
      ((RingHom.quotientKerEquivOfSurjective hsurj).symm.toMulEquiv.isField hm)
  · refine Ideal.IsIntegral.isMaximal_of_isMaximal_comap (R := MvPolynomial (Fin d) ℂ) Q' ?_
    have hlt' := Ideal.IsIntegral.comap_lt_comap (R := MvPolynomial (Fin d) ℂ) hlt
    rw [hQ'] at hlt'
    have := Ideal.comap_isPrime (algebraMap (MvPolynomial (Fin d) ℂ) R) Q'
    set P' := Q'.comap (algebraMap (MvPolynomial (Fin d) ℂ) R) with hP'
    have hmap : (P'.map ψ).IsPrime := Ideal.map_isPrime_of_surjective hsurj hlt'.le
    have hcm : (P'.map ψ).comap ψ = P' := by
      rw [Ideal.comap_map_of_surjective ψ hsurj, sup_eq_left]
      exact hlt'.le
    have hne : P'.map ψ ≠ ⊥ := fun h => by
      rw [h] at hcm
      exact hlt'.ne hcm
    have := hmap.isMaximal hne
    rw [← hcm]
    exact Ideal.comap_isMaximal_of_surjective ψ hsurj
  · rw [← hQ', Ideal.mem_comap]
    exact (Ideal.span_singleton_le_iff_mem _).2 h (hNg i)

namespace AlgebraicSet

variable {V : Type*} (A : Subalgebra ℂ (V → ℂ)) [Algebra.FiniteType ℂ A]
  (hsurj : ∀ φ : A →ₐ[ℂ] ℂ, ∃ x : V, ∀ f : A, φ f = (f : V → ℂ) x)
  (hsep : ∀ x y : V, (∀ f : A, (f : V → ℂ) x = (f : V → ℂ) y) → x = y)
include hsurj hsep

/-- **A curve through a point with countably many non-constant functions.** If countably many
regular functions are non-constant on the irreducible set of a prime through `x₀`, some curve
through `x₀` has all of them non-constant. -/
theorem exists_curve_mem_forall_nonconstant (P : Ideal A) [P.IsPrime] (x₀ : V)
    (hx : P ≤ vanishingIdeal A {x₀}) {ι : Type*} [Countable ι] [Nonempty ι] (f : ι → A)
    (hf : ∀ i, f i - algebraMap ℂ A ((f i : V → ℂ) x₀) ∉ P) :
    ∃ C : Curve A, x₀ ∈ C.carrier ∧
      ∀ i c, algebraMap A C.functionField (f i) ≠ algebraMap ℂ C.functionField c := by
  have hmax := vanishingIdeal_singleton_isMaximal A x₀
  have hcm : ((vanishingIdeal A {x₀}).map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) =
      vanishingIdeal A {x₀} := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left]
    exact hx
  have : ((vanishingIdeal A {x₀}).map (Ideal.Quotient.mk P)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by rwa [Ideal.mk_ker])
  obtain ⟨Q, hQ, hQmax, hQm, hQd, hQg⟩ := Ideal.exists_isPrime_le_forall_notMem
    ((vanishingIdeal A {x₀}).map (Ideal.Quotient.mk P))
    (fun i => Ideal.Quotient.mk P (f i - algebraMap ℂ A ((f i : V → ℂ) x₀)))
    (fun i h => hf i (Ideal.Quotient.eq_zero_iff_mem.1 h))
    (fun i => Ideal.mem_map_of_mem _ (by rw [mem_vanishingIdeal_singleton]; simp))
  have hsurj' : Function.Surjective (Ideal.Quotient.mk P) := Ideal.Quotient.mk_surjective
  obtain ⟨C, hC, hCI⟩ := exists_curve_of_isPrime A hsurj hsep (Q.comap (Ideal.Quotient.mk P))
    (fun h => hQmax (by
      have := Ideal.map_eq_top_or_isMaximal_of_surjective _ hsurj' h
      rw [Ideal.map_comap_of_surjective _ hsurj'] at this
      exact this.resolve_left hQ.ne_top))
    (fun Q' hQ' hlt => by
      have hker : RingHom.ker (Ideal.Quotient.mk P) ≤ Q' :=
        (Ideal.ker_le_comap (K := Q) _).trans hlt.le
      have hp := Ideal.map_isPrime_of_surjective hsurj' hker
      have hlt' : Q < Q'.map (Ideal.Quotient.mk P) := by
        refine lt_of_le_of_ne ?_ fun h => hlt.ne ?_
        · rw [← Ideal.map_comap_of_surjective _ hsurj' Q]
          exact Ideal.map_mono hlt.le
        · rw [h, Ideal.comap_map_of_surjective _ hsurj', ← RingHom.ker_eq_comap_bot, sup_eq_left]
          exact hker
      have := hQd _ hp hlt'
      rw [← show (Q'.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = Q' by
        rw [Ideal.comap_map_of_surjective _ hsurj', ← RingHom.ker_eq_comap_bot, sup_eq_left]
        exact hker]
      exact Ideal.comap_isMaximal_of_surjective _ hsurj')
  have hxC : x₀ ∈ C.carrier := by
    rw [hC]
    intro g hg
    refine (mem_vanishingIdeal_singleton A).1 ?_
    rw [← hcm]
    exact hQm hg
  refine ⟨C, hxC, fun i c h => hQg i ?_⟩
  have hc := (Curve.algebraMap_functionField_eq_const_iff C (f i) c).1 h
  have hmem : f i - algebraMap ℂ A ((f i : V → ℂ) x₀) ∈ vanishingIdeal A C.carrier := fun x hx' => by
    simp [hc x hx', hc x₀ hxC]
  rw [hCI] at hmem
  exact hmem

/-- **A curve through the start of an analytic arc.** If countably many regular functions are
non-constant along an analytic arc, some curve through its start has all of them non-constant. -/
theorem exists_curve_mem_forall_nonconstant_of_analytic {r : ℝ} (hr : 0 < r) (γ : ℂ → V)
    (hγ : ∀ f : A, AnalyticOnNhd ℂ (fun z => (f : V → ℂ) (γ z)) (ball 0 r))
    {ι : Type*} [Countable ι] [Nonempty ι] (f : ι → A)
    (hf : ∀ i, ∃ z ∈ ball (0 : ℂ) r, (f i : V → ℂ) (γ z) ≠ (f i : V → ℂ) (γ 0)) :
    ∃ C : Curve A, γ 0 ∈ C.carrier ∧
      ∀ i c, algebraMap A C.functionField (f i) ≠ algebraMap ℂ C.functionField c := by
  have h0 : γ 0 ∈ γ '' ball 0 r := ⟨0, mem_ball_self hr, rfl⟩
  have : (vanishingIdeal A (γ '' ball 0 r)).IsPrime := by
    refine ⟨fun h => ?_, fun {g g'} hgg => ?_⟩
    · exact one_ne_zero (((Ideal.eq_top_iff_one _).1 h) (γ 0) h0)
    · rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (hγ g) (hγ g')
        (fun z hz => hgg (γ z) ⟨z, hz, rfl⟩) (convex_ball _ _).isPreconnected with h | h
      · exact Or.inl (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)
      · exact Or.inr (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)
  refine exists_curve_mem_forall_nonconstant A hsurj hsep _ (γ 0)
    (vanishingIdeal_anti A (Set.singleton_subset_iff.2 h0)) f fun i h => ?_
  obtain ⟨z, hz, hne⟩ := hf i
  exact hne (by simpa [sub_eq_zero] using h (γ z) ⟨z, hz, rfl⟩)

end AlgebraicSet
