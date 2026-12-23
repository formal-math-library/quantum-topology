/-
The Jacobian criterion for hypersurfaces.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Smooth.Basic

/-!
# The Jacobian criterion for hypersurfaces

A hypersurface in affine space over a ring is smooth exactly when its equation and the derivatives
of the equation generate the unit ideal: both say that the identity of its ring lifts to the first
order neighbourhood.

## Main results

* `SingularHypersurface.formallySmooth_iff`
* `SingularHypersurface.not_formallySmooth`
-/

namespace SingularHypersurface

open MvPolynomial

variable {σ k : Type*} [CommRing k]

/-- The first order part of Taylor's formula, for a displacement that is a multiple of `f`. -/
theorem aeval_add_mul (f : MvPolynomial σ k) (a : σ → MvPolynomial σ k) (g : MvPolynomial σ k) :
    aeval (fun i => X i + f * a i) g - (g + f * mkDerivation k a g) ∈ Ideal.span {f ^ 2} := by
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
    convert add_mem hp hq using 1
    simp only [map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hp
    refine Ideal.mem_span_singleton.2 ⟨c * (X i + f * a i) + mkDerivation k a p * a i, ?_⟩
    have hc' : aeval (fun i => X i + f * a i) p = f ^ 2 * c + (p + f * mkDerivation k a p) := by
      rw [← hc]; ring
    simp only [map_mul, aeval_X, Derivation.leibniz, mkDerivation_X, smul_eq_mul, hc']
    ring

/-- A derivation of the polynomials is a combination of the partial derivatives. -/
theorem mkDerivation_eq_sum [Fintype σ] (a : σ → MvPolynomial σ k) (f : MvPolynomial σ k) :
    mkDerivation k a f = ∑ i, a i * pderiv i f := by
  have hs (g : MvPolynomial σ k) : (∑ i, a i • pderiv i : Derivation k _ _) g =
      ∑ i, a i * pderiv i g :=
    (congrFun (map_sum Derivation.coeFnAddMonoidHom
      (fun i => a i • pderiv (R := k) i) Finset.univ) g).trans (Finset.sum_apply _ _ _)
  rw [← hs, show mkDerivation k a = ∑ i, a i • pderiv i from derivation_ext fun i => by
    classical
    simp [hs, pderiv_X, Pi.single_apply]]

/-- **The Jacobian criterion**: a hypersurface is formally smooth exactly when its equation and the
derivatives of the equation generate the unit ideal. -/
theorem formallySmooth_iff [Fintype σ] {f : MvPolynomial σ k}
    (hf : f ∈ nonZeroDivisors (MvPolynomial σ k)) :
    Algebra.FormallySmooth k (MvPolynomial σ k ⧸ Ideal.span {f}) ↔
      Ideal.span (insert f (Set.range fun i => pderiv i f)) = ⊤ := by
  let π : MvPolynomial σ k →ₐ[k] MvPolynomial σ k ⧸ Ideal.span {f} := Ideal.Quotient.mkₐ k _
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective _ _
  have hker : RingHom.ker π.toRingHom = Ideal.span {f} := Ideal.mk_ker
  rw [Algebra.FormallySmooth.iff_split_surjection π hπ]
  constructor
  · rintro ⟨s, hs⟩
    choose u hu using fun i => Ideal.Quotient.mk_surjective (s (π (X i)))
    have ha : ∀ i, ∃ a, u i = X i + f * a := fun i => by
      have h2 : π (u i) = π (X i) := by
        rw [← AlgHom.kerSquareLift_mk π (u i), hu]
        exact DFunLike.congr_fun hs (π (X i))
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h2)
      exact ⟨a, by rw [← ha]; ring⟩
    choose a ha using ha
    have hc : s.comp π = (Ideal.Quotient.mkₐ k _).comp (aeval fun i => X i + f * a i) :=
      algHom_ext fun i => by
        simp only [AlgHom.comp_apply, aeval_X, ← ha]
        exact (hu i).symm
    have hf0 : aeval (fun i => X i + f * a i) f ∈ Ideal.span {f ^ 2} := by
      have h3 := DFunLike.congr_fun hc f
      rw [AlgHom.comp_apply, show π f = 0 from Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.mem_span_singleton_self f), map_zero] at h3
      have h4 := Ideal.Quotient.eq_zero_iff_mem.1 h3.symm
      rwa [hker, Ideal.span_singleton_pow] at h4
    have hT := Ideal.sub_mem _ hf0 (aeval_add_mul f a f)
    rw [sub_sub_cancel] at hT
    obtain ⟨c, hT⟩ := Ideal.mem_span_singleton.1 hT
    have h5 : 1 + mkDerivation k a f - f * c = 0 := (mem_nonZeroDivisors_iff.1 hf).1 _ (by
      linear_combination hT)
    rw [mkDerivation_eq_sum] at h5
    rw [Ideal.eq_top_iff_one, show (1 : MvPolynomial σ k) = c * f - ∑ i, a i * pderiv i f by
      linear_combination h5]
    exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (.inl rfl)))
      (sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (.inr ⟨i, rfl⟩)))
  · intro h
    obtain ⟨c, z, hz, h1⟩ := Submodule.mem_span_insert.1
      (h ▸ Submodule.mem_top (x := (1 : MvPolynomial σ k)))
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hz
    let φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k ⧸ RingHom.ker π.toRingHom ^ 2 :=
      (Ideal.Quotient.mkₐ k _).comp (aeval fun i => X i + f * -a i)
    have hφ : φ f = 0 := by
      refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
      rw [hker, Ideal.span_singleton_pow]
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 (aeval_add_mul f (fun i => -a i) f)
      refine Ideal.mem_span_singleton.2 ⟨c + d, ?_⟩
      simp only [mkDerivation_eq_sum, neg_mul, Finset.sum_neg_distrib] at hd
      simp only [smul_eq_mul] at h1
      change aeval (fun i => X i + f * -a i) f = _
      linear_combination hd + f * h1
    refine ⟨Ideal.Quotient.liftₐ _ φ fun x hx => ?_,
      Ideal.Quotient.algHom_ext _ (algHom_ext fun i => ?_)⟩
    · obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.1 hx
      rw [map_mul, hφ, zero_mul]
    · change π (aeval (fun i => X i + f * -a i) (X i)) = π (X i)
      rw [aeval_X, map_add, map_mul, show π f = 0 from Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.mem_span_singleton_self f), zero_mul, add_zero]

/-- A hypersurface is not smooth if it has a point at which the equation and all its derivatives
vanish. -/
theorem not_formallySmooth [Fintype σ] {f : MvPolynomial σ k}
    (hf : f ∈ nonZeroDivisors (MvPolynomial σ k)) {K : Type*} [CommRing K] [Nontrivial K]
    [Algebra k K] (p : σ → K) (h0 : aeval p f = 0) (h1 : ∀ i, aeval p (pderiv i f) = 0) :
    ¬ Algebra.FormallySmooth k (MvPolynomial σ k ⧸ Ideal.span {f}) := by
  rw [formallySmooth_iff hf]
  intro h
  have : Ideal.span (insert f (Set.range fun i => pderiv i f)) ≤
      RingHom.ker (aeval (R := k) p) := by
    rw [Ideal.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact h0
    · exact h1 i
  exact one_ne_zero (α := K) ((map_one _).symm.trans (this (h ▸ Submodule.mem_top (x := 1))))

end SingularHypersurface
