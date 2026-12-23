/-
Uniqueness of the antiparticle, and the amplitudes of a label and of its antiparticle.
-/
import Canon.Lemmas.Anyon.Abelian

/-!
# Uniqueness of the antiparticle

For unitary F-symbols that satisfy the pentagon equation and the duality axiom, a label fuses
with the vacuum to itself only, also on the right, and a label `a` fuses to the vacuum with its
antiparticle only (Kitaev's Lemma E.3), so that the antiparticle of the antiparticle of `a` is
`a` and the vacuum is its own antiparticle (Corollary E.4).

The pentagon equation for `a, ā, a, ā` with total charge the vacuum, solved by the
orthonormality of the rows of the F-move of `ā, a, ā`, shows that the amplitudes of a label and
of its antiparticle have the same absolute value, and that they are complex conjugates when the
triangle equations hold: the two labels have the same quantum dimension, and the Frobenius–Schur
indicator of a label that is its own antiparticle is a sign.
-/

namespace Anyon

variable {M : Type*} [Fintype M] {N : M → M → M → Prop} [∀ a b c, Decidable (N a b c)]
  {F : M → M → M → M → M → M → ℂ} {one : M} {dual : M → M}

/-- The pentagon equation solved for a product of two F-symbols, by the orthonormality of the
rows of a third F-move: for the trees `((x y) z) w` with inner labels `p`, `q` and an inner
label `r₀` of `y z` that fuses with `w` to `s`. -/
theorem pentagon_row (hP : Pentagon N F) (hU : Unitary N F) {x y z w u p q s r₀ : M}
    (h1 : N x y p) (h2 : N p z q) (h3 : N q w u) (h4 : N x s u) (h5 : N y z r₀)
    (h6 : N r₀ w s) :
    (∑ t, if N y t s ∧ N z w t then
        star (F y z w s r₀ t) * (if N p t u then F x y t u p s * F p z w u q t else 0) else 0) =
      if N x r₀ q then F x r₀ w u q s * F x y z q p r₀ else 0 := by
  classical
  have hrow : ∀ r, N y z r → N r w s →
      (∑ t, if N y t s ∧ N z w t then F y z w s r t * star (F y z w s r₀ t) else 0) =
        if r = r₀ then 1 else 0 := by
    intro r hr1 hr2
    by_cases hr : r = r₀
    · rw [hr, if_pos rfl]
      exact hU.1 y z w s r₀ h5 h6
    · rw [if_neg hr]
      exact hU.2.1 y z w s r r₀ hr hr1 hr2 h5 h6
  calc (∑ t, if N y t s ∧ N z w t then
        star (F y z w s r₀ t) * (if N p t u then F x y t u p s * F p z w u q t else 0) else 0)
      = ∑ t, ∑ r, if N y z r ∧ N x r q ∧ N r w s then
          F x r w u q s * F x y z q p r *
            (if N y t s ∧ N z w t then F y z w s r t * star (F y z w s r₀ t) else 0)
          else 0 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : N y t s ∧ N z w t
        · rw [if_pos ht, hP x y z w u p q s t h1 h2 h3 h4 ht.1 ht.2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : N y z r ∧ N x r q ∧ N r w s
          · rw [if_pos hr, if_pos hr, if_pos ht]
            ring
          · rw [if_neg hr, if_neg hr, mul_zero]
        · rw [if_neg ht]
          simp only [if_neg ht, mul_zero, ite_self, Finset.sum_const_zero]
    _ = ∑ r, ∑ t, if N y z r ∧ N x r q ∧ N r w s then
          F x r w u q s * F x y z q p r *
            (if N y t s ∧ N z w t then F y z w s r t * star (F y z w s r₀ t) else 0)
          else 0 := Finset.sum_comm
    _ = ∑ r, if N y z r ∧ N x r q ∧ N r w s then
          F x r w u q s * F x y z q p r * (if r = r₀ then 1 else 0) else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : N y z r ∧ N x r q ∧ N r w s
        · simp only [if_pos hr]
          rw [← Finset.mul_sum, hrow r hr.1 hr.2.2]
        · simp only [if_neg hr, Finset.sum_const_zero]
    _ = if N x r₀ q then F x r₀ w u q s * F x y z q p r₀ else 0 := by
        rw [Finset.sum_eq_single r₀ (fun r _ hr => by rw [if_neg hr, mul_zero, ite_self])
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one]
        by_cases hx : N x r₀ q
        · rw [if_pos ⟨h5, hx, h6⟩, if_pos hx]
        · rw [if_neg fun hh => hx hh.2.1, if_neg hx]

/-- Kitaev's Lemma E.3: for unitary F-symbols satisfying the pentagon equation and the duality
axiom, a label `a` fuses to the vacuum with its antiparticle only. -/
theorem eq_dual_of_fusion_vacuum (hP : Pentagon N F) (hU : Unitary N F)
    (hD : Duality N F one dual) {a b : M} (h : N a b one) : b = dual a := by
  by_contra hne
  obtain ⟨hac, hca, ha1, h1a, hu⟩ := hD.2 a
  have h1b : N one b b := (hD.2 b).2.2.2.1
  have key := pentagon_row hP hU hac h1a h h hca h1b
  rw [if_pos ha1, Finset.sum_eq_zero] at key
  · have n := norm_eq_one_of_unitary_of_unique hU ha1 h h h1b fun f' _ hf => hD.1 _ _ hf
    refine hu ((mul_eq_zero.1 key.symm).resolve_left fun h0 => ?_)
    rw [h0, norm_zero] at n
    exact zero_ne_one n
  · intro t _
    by_cases ht : N (dual a) t b ∧ N a b t
    · rw [if_pos ht, if_neg fun h1t => hne
        (eq_of_fusion_vacuum_right hU hD (hD.1 t one h1t ▸ ht.1)), mul_zero]
    · rw [if_neg ht]

/-- Kitaev's Corollary E.4: the antiparticle of the antiparticle of a label is the label. -/
theorem dual_dual (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual) (a : M) :
    dual (dual a) = a :=
  (eq_dual_of_fusion_vacuum hP hU hD (hD.2 a).2.1).symm

/-- Kitaev's Lemma E.3, in the other order: a label `a` is fused to the vacuum by its
antiparticle only. -/
theorem eq_dual_of_fusion_vacuum_left (hP : Pentagon N F) (hU : Unitary N F)
    (hD : Duality N F one dual) {a b : M} (h : N b a one) : b = dual a := by
  rw [eq_dual_of_fusion_vacuum hP hU hD h, dual_dual hP hU hD]

/-- The pentagon equation for `a, ā, a, ā` with total charge the vacuum: the amplitude of a
label `a` and the complex conjugate of the amplitude of its antiparticle agree up to F-symbols
of trees with a vacuum leg. -/
theorem amplitude_dual_mul (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual)
    (a : M) :
    star (F (dual a) a (dual a) (dual a) one one) *
        (F a (dual a) one one one (dual a) * F one a (dual a) one a one) =
      F a one (dual a) one a (dual a) * F a (dual a) a a one one := by
  obtain ⟨hab, hba, ha1, h1a, -⟩ := hD.2 a
  obtain ⟨-, -, hb1, h1b, -⟩ := hD.2 (dual a)
  have h111 : N one one one := (hD.2 one).2.2.1
  have key := pentagon_row hP hU hab h1a hab hab hba h1b
  rw [if_pos ha1, Finset.sum_eq_single one, if_pos ⟨hb1, hab⟩, if_pos h111] at key
  · exact key
  · intro t _ ht
    rw [if_neg fun h => ht (hD.1 t one h).symm, mul_zero, ite_self]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- For unitary F-symbols satisfying the pentagon equation and the duality axiom, the amplitudes
of a label and of its antiparticle have the same absolute value. -/
theorem norm_amplitude_dual (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual)
    (a : M) :
    ‖F (dual a) a (dual a) (dual a) one one‖ = ‖F a (dual a) a a one one‖ := by
  obtain ⟨hab, -, ha1, h1a, -⟩ := hD.2 a
  obtain ⟨-, -, hb1, h1b, -⟩ := hD.2 (dual a)
  have h111 : N one one one := (hD.2 one).2.2.1
  have n1 : ‖F a (dual a) one one one (dual a)‖ = 1 :=
    norm_eq_one_of_unitary_of_unique hU hab h111 hab hb1 fun f' _ hf =>
      eq_of_fusion_vacuum_right hU hD hf
  have n2 : ‖F one a (dual a) one a one‖ = 1 :=
    norm_eq_one_of_unitary_of_unique hU h1a hab h111 hab fun f' hf _ => (hD.1 f' one hf).symm
  have n3 : ‖F a one (dual a) one a (dual a)‖ = 1 :=
    norm_eq_one_of_unitary_of_unique hU ha1 hab hab h1b fun f' _ hf => hD.1 _ _ hf
  have h := congrArg norm (amplitude_dual_mul hP hU hD a)
  rwa [norm_mul, norm_mul, norm_star, n1, n2, norm_mul, n3, mul_one, mul_one, one_mul] at h

/-- For unitary F-symbols satisfying the pentagon and triangle equations and the duality axiom,
the amplitudes of a label and of its antiparticle are complex conjugates. -/
theorem amplitude_dual (hP : Pentagon N F) (hU : Unitary N F) (hT : Triangle N F one)
    (hD : Duality N F one dual) (a : M) :
    F a (dual a) a a one one = star (F (dual a) a (dual a) (dual a) one one) := by
  obtain ⟨t1, t2, t3⟩ := hT a (dual a) one (hD.2 a).1
  have h := amplitude_dual_mul hP hU hD a
  rw [t1, t2, t3, mul_one, mul_one, one_mul] at h
  exact h.symm

/-- A label and its antiparticle have the same quantum dimension. -/
theorem quantumDim_dual (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual)
    (a : M) : quantumDim N F one dual (dual a) = quantumDim N F one dual a := by
  rw [quantumDim_eq hP hU hD, quantumDim_eq hP hU hD, dual_dual hP hU hD,
    norm_amplitude_dual hP hU hD]

/-- The Frobenius–Schur indicator of a label that is its own antiparticle is `1` or `-1`. -/
theorem frobeniusSchur_eq_one_or_neg_one (hP : Pentagon N F) (hU : Unitary N F)
    (hT : Triangle N F one) (hD : Duality N F one dual) {a : M} (ha : dual a = a) :
    frobeniusSchur N F one dual a = 1 ∨ frobeniusSchur N F one dual a = -1 := by
  have hreal := amplitude_dual hP hU hT hD a
  have h0 := (hD.2 a).2.2.2.2
  rw [ha] at hreal h0
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 hreal.symm
  rw [frobeniusSchur_eq hP hU hT hD ha, hr]
  have hr0 : r ≠ 0 := fun h => h0 (by rw [hr, h, Complex.ofReal_zero])
  have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0
  rcases lt_or_gt_of_ne hr0 with h | h
  · right
    rw [Complex.norm_real, Real.norm_of_nonpos h.le, Complex.ofReal_neg, div_neg, div_self hc]
  · left
    rw [Complex.norm_real, Real.norm_of_nonneg h.le, div_self hc]

end Anyon
