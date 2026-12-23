/-
Jets of a connected affine scheme are connected.
-/
import Canon.ClassicalLanglands.JetScheme
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Connectedness of the scheme of jets

Scaling the parameter `t` contracts the scheme of jets of `Spec H` onto `Spec H`: the coordinate
`x(h, n)` has weight `n`. An idempotent has weight zero, so an algebra of jets of positive order
has only the idempotents `0` and `1` when `H` has only these; in particular the jet groups of a
connected group, through which the arc group acts on the bounded parts of the affine
Grassmannian, are connected.

## Main results

* `AlgebraicGeometry.JetAlgebra.eq_zero_or_one_of_isIdempotentElem`: connectedness.
-/

noncomputable section

universe u

open MvPolynomial

namespace AlgebraicGeometry.JetAlgebra

variable {k H : Type u} [CommRing k] [CommRing H] [Algebra k H] {m : ℕ}

/-- A map out of an algebra of jets is given by a family satisfying the relations. -/
theorem exists_algHom {A : Type u} [CommRing A] [Algebra k A] (φ : H → ℕ → A)
    (hadd : ∀ a b n, n < m → φ (a + b) n = φ a n + φ b n)
    (hsmul : ∀ (c : k) a n, n < m → φ (c • a) n = c • φ a n)
    (hone : ∀ n, n < m → φ 1 n = if n = 0 then 1 else 0)
    (hmul : ∀ a b n, n < m →
      φ (a * b) n = ∑ q ∈ Finset.antidiagonal n, φ a q.1 * φ b q.2) :
    ∃ F : JetAlgebra k H m →ₐ[k] A, ∀ h n, n < m → F (coordinate h n) = φ h n := by
  have hX : ∀ h n, n < m →
      aeval (fun p : H × Fin m => φ p.1 p.2.1) (jetSymbol k H m h n) = φ h n := fun h n hn => by
    rw [jetSymbol, dif_pos hn, aeval_X]
  refine ⟨Ideal.Quotient.liftₐ _ (aeval fun p : H × Fin m => φ p.1 p.2.1) ?_, fun h n hn => ?_⟩
  · intro x hx
    refine Submodule.span_induction ?_ (map_zero _) (fun a b _ _ ha hb => by
      rw [map_add, ha, hb, add_zero]) (fun a b _ hb => by
      rw [smul_eq_mul, map_mul, hb, mul_zero]) hx
    rintro _ ⟨n, hn, ⟨a, b, rfl⟩ | ⟨c, a, rfl⟩ | rfl | ⟨a, b, rfl⟩⟩
    · rw [map_sub, map_add, hX _ _ hn, hX _ _ hn, hX _ _ hn, hadd a b n hn, sub_self]
    · rw [map_sub, map_mul, hX _ _ hn, hX _ _ hn, aeval_C, hsmul c a n hn, Algebra.smul_def,
        sub_self]
    · rw [map_sub, hX _ _ hn, hone n hn]
      split <;> simp
    · rw [map_sub, map_sum, hX _ _ hn, hmul a b n hn, sub_eq_zero]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      rw [map_mul, hX _ _ (by omega), hX _ _ (by omega)]
  · rw [coordinate, Ideal.Quotient.liftₐ_apply]
    exact hX h n hn

/-- Maps out of an algebra of jets agree if they agree on the coordinates. -/
theorem algHom_ext {A : Type u} [CommRing A] [Algebra k A]
    {F G : JetAlgebra k H m →ₐ[k] A}
    (h : ∀ a n, n < m → F (coordinate a n) = G (coordinate a n)) : F = G := by
  refine Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun p => ?_)
  have := h p.1 p.2.1 p.2.2
  rw [coordinate, jetSymbol, dif_pos p.2.2] at this
  exact this

/-- An idempotent polynomial is the constant of its value at zero. -/
theorem eq_C_of_isIdempotentElem {R : Type u} [CommRing R] {p : Polynomial R}
    (hp : IsIdempotentElem p) : p = Polynomial.C (p.coeff 0) := by
  have hc : IsIdempotentElem (Polynomial.C (p.coeff 0)) := by
    refine IsIdempotentElem.map ?_ Polynomial.C
    rw [IsIdempotentElem, ← Polynomial.mul_coeff_zero, hp.eq]
  have h3 : (p - Polynomial.C (p.coeff 0)) ^ 3 = p - Polynomial.C (p.coeff 0) := by
    have h1 := hp.eq
    have h2 := hc.eq
    linear_combination (p + 1 - 3 * Polynomial.C (p.coeff 0)) * h1 -
      (Polynomial.C (p.coeff 0) + 1 - 3 * p) * h2
  set q := p - Polynomial.C (p.coeff 0) with hq
  have hdvd : ∀ N, Polynomial.X ^ N ∣ q := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h0 : Polynomial.X ∣ q := Polynomial.X_dvd_iff.2 (by simp [hq])
      rw [← h3, pow_succ, show q ^ 3 = q * (q * q) by ring]
      exact mul_dvd_mul ih (dvd_mul_of_dvd_left h0 q)
  rw [← sub_eq_zero, ← hq]
  refine Polynomial.ext fun n => ?_
  obtain ⟨r, hr⟩ := hdvd (n + 1)
  rw [hr, Polynomial.coeff_X_pow_mul', if_neg (by omega), Polynomial.coeff_zero]

/-- If `H` has no idempotents besides `0` and `1`, neither has an algebra of jets of positive
order. -/
theorem eq_zero_or_one_of_isIdempotentElem (hm : 0 < m)
    (hH : ∀ e : H, IsIdempotentElem e → e = 0 ∨ e = 1) (e : JetAlgebra k H m)
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  -- scaling of the parameter
  obtain ⟨Φ, hΦ⟩ := exists_algHom (k := k) (H := H) (m := m)
    (A := Polynomial (JetAlgebra k H m))
    (fun a n => Polynomial.C (coordinate a n) * Polynomial.X ^ n)
    (fun a b n _ => by rw [coordinate_add, map_add, add_mul])
    (fun c a n _ => by rw [coordinate_smul, ← Polynomial.smul_C, smul_mul_assoc])
    (fun n hn => by rw [coordinate_one hn]; split <;> simp [*])
    (fun a b n hn => by
      rw [coordinate_mul a b hn, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      rw [map_mul, ← hq, pow_add]
      ring)
  -- restriction to the constant jets
  obtain ⟨ε, hε⟩ := exists_algHom (k := k) (H := H) (m := m) (A := H)
    (fun a n => if n = 0 then a else 0)
    (fun a b n _ => by split <;> simp)
    (fun c a n _ => by split <;> simp)
    (fun n _ => rfl)
    (fun a b n _ => by
      by_cases hn : n = 0
      · subst hn; simp
      · rw [if_neg hn]
        refine (Finset.sum_eq_zero fun q hq => ?_).symm
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        by_cases h1 : q.1 = 0
        · rw [if_neg (show q.2 ≠ 0 by omega), mul_zero]
        · rw [if_neg h1, zero_mul])
  let ι : H →ₐ[k] JetAlgebra k H m := AlgHom.ofLinearMap
    { toFun := fun h => coordinate h 0
      map_add' := fun a b => coordinate_add a b 0
      map_smul' := fun c a => coordinate_smul c a 0 }
    (by simp [coordinate_one hm]) (fun a b => by simp [coordinate_mul a b hm])
  have hzero : ((Polynomial.aeval (0 : JetAlgebra k H m)).restrictScalars k).comp Φ =
      ι.comp ε := algHom_ext fun a n hn => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hΦ a n hn, hε a n hn]
    by_cases hn0 : n = 0
    · subst hn0; simp [ι]
    · simp [hn0]
  have hone : ((Polynomial.aeval (1 : JetAlgebra k H m)).restrictScalars k).comp Φ =
      AlgHom.id k _ := algHom_ext fun a n hn => by
    rw [AlgHom.comp_apply, hΦ a n hn]
    simp
  have hc := eq_C_of_isIdempotentElem (he.map Φ)
  have h : e = ι (ε e) := by
    have h1 := AlgHom.congr_fun hone e
    have h0 := AlgHom.congr_fun hzero e
    rw [AlgHom.comp_apply, hc] at h1 h0
    simp only [AlgHom.restrictScalars_apply, Polynomial.aeval_C, AlgHom.id_apply,
      AlgHom.comp_apply] at h1 h0
    exact h1.symm.trans h0
  rcases hH _ (he.map ε) with h' | h'
  · exact Or.inl (by rw [h, h', map_zero])
  · exact Or.inr (by rw [h, h', map_one])

end AlgebraicGeometry.JetAlgebra
