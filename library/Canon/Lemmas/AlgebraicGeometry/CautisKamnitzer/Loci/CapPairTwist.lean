/-
Sections of degree minus two on the fibre of the chains in two correspondences of one cap.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapPairFibre

/-!
# Sections of degree minus two on the fibre of the chains in two correspondences of one cap

Let `a` and `b` be functions of the longer chains on both charts of the fibre that are `-t ^ 2` and
`-t` wherever the coordinate of the second chart is `t`.  Then every function on both charts is, in
one way, a function of the shorter chains times `b` plus the difference of a function on the second
chart times `a` and one on the first: this is the cohomology of `O(-2)` on a projective line.

## Main results

* `CautisKamnitzer.EqualPairs.twistedCharts`
-/

noncomputable section

open scoped TensorProduct

namespace CautisKamnitzer

open Chain Algebra.TensorProduct

variable {N n i : ℕ} {R₁ R₂ R R₀ R₀' R₀'' : Type} [CommRing R₁] [Algebra ℂ R₁] [CommRing R₂]
  [Algebra ℂ R₂] [CommRing R] [Algebra ℂ R] [CommRing R₀] [Algebra ℂ R₀] [CommRing R₀']
  [Algebra ℂ R₀'] [CommRing R₀''] [Algebra ℂ R₀''] {K₀ : Chain R₀ N (n + 2)}
  {K₁ : Chain R₀' N (n + 2)} {K : Chain R₀'' N (n + 2)} {M₁ : Chain R₁ N n} {M₂ : Chain R₂ N n}
  {U : Chain R N n} {T₁ T₂ : Finset (Frame N n)} {f₁ : R₁ →ₐ[ℂ] R} {f₂ : R₂ →ₐ[ℂ] R}
  {u v v' : ℕ → Fin 2} {g₀ : R₀ →ₐ[ℂ] R₀''} {g₁ : R₀' →ₐ[ℂ] R₀''}

/-- **The sections of degree minus two**: on both charts they are, in one way, multiples by
functions of the shorter chains of `b` and differences of sections on the charts. -/
theorem EqualPairs.twistedCharts (h : EqualPairs M₁ M₂ U T₁ T₂ f₁ f₂) (hN : n + 2 ≤ N)
    (hi : i ≤ n) (hu : stackFrame u (show n ≤ N by omega) ∈ T₁ ∪ T₂) (hv : IsPairInsertion i u v)
    (hv' : IsPairInsertion i u v') (hne : v' i ≠ v i)
    (hK₀ : K₀.IsUniversalFor {stackFrame v hN}) (hK₁ : K₁.IsUniversalFor {stackFrame v' hN})
    (hK : K.IsUniversalFor {stackFrame v hN, stackFrame v' hN}) (hg₀ : K₀.map g₀.toRingHom = K)
    (hg₁ : K₁.map g₁.toRingHom = K) {a b : R₀''}
    (hab : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (χ : R₀'' →ₐ[ℂ] A) (t : A),
      IsStepCoord v' (show i < N by omega) (K.map χ.toRingHom) t →
        χ a = -(t * t) ∧ χ b = -t) :
    (∀ y : R₀'' ⊗[ℂ] (R₁ ⊗[ℂ] R₂), ∃ (r : R₁ ⊗[ℂ] R₂) (p : R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂))
        (q : R₀' ⊗[ℂ] (R₁ ⊗[ℂ] R₂)), y - (includeRight r * (b ⊗ₜ[ℂ] 1) +
          (map g₁ (AlgHom.id ℂ (R₁ ⊗[ℂ] R₂)) q * (a ⊗ₜ[ℂ] 1) -
            map g₀ (AlgHom.id ℂ (R₁ ⊗[ℂ] R₂)) p)) ∈ capPairIdeal K M₁ M₂ i) ∧
      ∀ (r : R₁ ⊗[ℂ] R₂) (p : R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂)) (q : R₀' ⊗[ℂ] (R₁ ⊗[ℂ] R₂)),
        includeRight r * (b ⊗ₜ[ℂ] 1) + (map g₁ (AlgHom.id ℂ (R₁ ⊗[ℂ] R₂)) q * (a ⊗ₜ[ℂ] 1) -
            map g₀ (AlgHom.id ℂ (R₁ ⊗[ℂ] R₂)) p) ∈ capPairIdeal K M₁ M₂ i →
          (includeRight r ∈ capPairIdeal K₀ M₁ M₂ i ∧ includeRight r ∈ capPairIdeal K₁ M₁ M₂ i) ∧
            p ∈ capPairIdeal K₀ M₁ M₂ i ∧ q ∈ capPairIdeal K₁ M₁ M₂ i := by
  obtain ⟨ψ₀, ψ₁, ψ, ⟨s₀, k₀⟩, ⟨s₁, k₁⟩, k, f₀, f₁', c₀, c₁, x'⟩ :=
    h.exists_lineHoms hN hi hu hv hv' hne hK₀ hK₁ hK hg₀ hg₁
  have hψ (r : R₁ ⊗[ℂ] R₂) :
      ψ (includeRight r) = LaurentPolynomial.C (productMap f₁ f₂ r) := by
    have := f₀ (includeRight r)
    rw [c₀, Polynomial.toLaurent_C] at this
    rwa [show map g₀ (AlgHom.id ℂ (R₁ ⊗[ℂ] R₂)) (includeRight r) = includeRight r from
      (map_tmul g₀ (AlgHom.id ℂ (R₁ ⊗[ℂ] R₂)) 1 r).trans (by rw [map_one]; rfl)] at this
  obtain ⟨ha, hb⟩ := hab _ (ψ.comp includeLeft) _ x'
  replace ha : ψ (a ⊗ₜ[ℂ] 1) = -LaurentPolynomial.T (-2) := by
    rw [← LaurentPolynomial.T_add] at ha
    exact ha
  replace hb : ψ (b ⊗ₜ[ℂ] 1) = -LaurentPolynomial.T (-1) := hb
  have hval (r p q) : ψ (includeRight r * (b ⊗ₜ[ℂ] 1) +
      (map g₁ (AlgHom.id ℂ (R₁ ⊗[ℂ] R₂)) q * (a ⊗ₜ[ℂ] 1) -
        map g₀ (AlgHom.id ℂ (R₁ ⊗[ℂ] R₂)) p)) =
      -(LaurentPolynomial.C (productMap f₁ f₂ r) * LaurentPolynomial.T (-1)) -
        LaurentPolynomial.T (-2) * LaurentPolynomial.invert (Polynomial.toLaurent (ψ₁ q)) -
          Polynomial.toLaurent (ψ₀ p) := by
    rw [map_add, map_sub, map_mul, map_mul, hψ, f₀, f₁', ha, hb]
    ring
  refine ⟨fun y => ?_, fun r p q hrpq => ?_⟩
  · obtain ⟨r, hr⟩ := h.diag_surjective (-(ψ y).coeff (-1))
    obtain ⟨P, Q, hPQ⟩ := LaurentPolynomial.exists_twoChart_eq_of_coeff
      (ψ y - LaurentPolynomial.C ((ψ y).coeff (-1)) * LaurentPolynomial.T (-1)) (by
        rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
          ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_same, sub_self])
    obtain ⟨p, hp⟩ := s₀ (-P)
    obtain ⟨q, hq⟩ := s₁ Q
    refine ⟨r, p, q, (k _).1 ?_⟩
    rw [map_sub, hval, hr, hp, hq]
    simp only [map_neg]
    linear_combination -hPQ
  · have h' := (k _).2 hrpq
    rw [hval] at h'
    have hzero : Polynomial.toLaurent (ψ₀ p) - LaurentPolynomial.T (-1) *
        LaurentPolynomial.invert (Polynomial.toLaurent
          (-(Polynomial.C (productMap f₁ f₂ r) + Polynomial.X * ψ₁ q))) = 0 := by
      rw [map_neg, map_add, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X, map_neg,
        map_add, map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T]
      have hT : (LaurentPolynomial.T (-2) : LaurentPolynomial R) =
          LaurentPolynomial.T (-1) * LaurentPolynomial.T (-1) := by
        rw [← LaurentPolynomial.T_add]
        norm_num
      rw [hT] at h'
      linear_combination -h'
    obtain ⟨hp, hq⟩ :=
      (LaurentPolynomial.twoChart_eq_zero_iff_of_neg (m := -1) (by norm_num)).1 hzero
    have hr : productMap f₁ f₂ r = 0 := by
      simpa using congrArg (Polynomial.coeff · 0) hq
    have hq' : ψ₁ q = 0 := by
      rw [hr, map_zero, zero_add, neg_eq_zero] at hq
      exact Polynomial.ext fun m => by simpa using congrArg (Polynomial.coeff · (m + 1)) hq
    exact ⟨⟨(k₀ _).1 (by rw [c₀, hr, map_zero]), (k₁ _).1 (by rw [c₁, hr, map_zero])⟩,
      (k₀ _).1 hp, (k₁ _).1 hq'⟩

end CautisKamnitzer

end
