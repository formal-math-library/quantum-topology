/-
The pentagon and hexagon equations of `Canon.Anyon.Basic` and those of `Canon.Lemmas.FSymbol`.
-/
import Canon.Anyon.Basic
import Canon.Lemmas.FSymbol.Basic
import Canon.Lemmas.FSymbol.Hexagon

/-!
# Comparison with the equations for F-symbols extended by zero

`Canon.Lemmas.FSymbol` states the pentagon equation and the first hexagon equation for F- and
R-symbols that vanish outside the admissible labels, as equations between all labels without
conditions. For such symbols these are the pentagon equation and the first hexagon equation of
`Canon.Anyon.Basic`, which are only asked for admissible labels.
-/

namespace Anyon

variable {M : Type*} [Fintype M] {N : M → M → M → Prop} [∀ a b c, Decidable (N a b c)]
  {F : M → M → M → M → M → M → ℂ} {R : M → M → M → ℂ}

/-- For F-symbols that vanish outside the admissible labels, the pentagon equation is the
unconditional pentagon equation `FSymbol.Pentagon`. -/
theorem pentagon_iff_fSymbol_pentagon (hF : FSymbol.Supported N F) :
    Pentagon N F ↔ FSymbol.Pentagon F := by
  have kL : ∀ s t u w v x y q p : M, F x u w v y q * F s t q v x p ≠ 0 →
      (N s t x ∧ N x u y ∧ N y w v ∧ N s p v ∧ N t q p ∧ N u w q) ∧ N x q v := by
    intro s t u w v x y q p hne
    obtain ⟨a1, a2, a3, a4⟩ := hF _ _ _ _ _ _ (left_ne_zero_of_mul hne)
    obtain ⟨b1, -, b3, b4⟩ := hF _ _ _ _ _ _ (right_ne_zero_of_mul hne)
    exact ⟨⟨b1, a1, a2, b4, b3, a3⟩, a4⟩
  have kR : ∀ s t u w v x y q p r : M,
      F s t u y x r * F s r w v y p * F t u w p r q ≠ 0 →
      (N s t x ∧ N x u y ∧ N y w v ∧ N s p v ∧ N t q p ∧ N u w q) ∧
        (N t u r ∧ N s r y ∧ N r w p) := by
    intro s t u w v x y q p r hne
    obtain ⟨c1, c2, c3, c4⟩ := hF _ _ _ _ _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
    obtain ⟨-, d2, d3, d4⟩ := hF _ _ _ _ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hne))
    obtain ⟨-, -, e3, e4⟩ := hF _ _ _ _ _ _ (right_ne_zero_of_mul hne)
    exact ⟨⟨c1, c2, d2, d4, e4, e3⟩, c3, c4, d3⟩
  have hL : ∀ s t u w v x y q p : M,
      (if N x q v then F s t q v x p * F x u w v y q else 0) =
        F x u w v y q * F s t q v x p := by
    intro s t u w v x y q p
    split_ifs with h
    · ring
    · by_contra hne
      exact h (kL s t u w v x y q p (Ne.symm hne)).2
  have hR : ∀ s t u w v x y q p : M,
      (∑ r : M, if N t u r ∧ N s r y ∧ N r w p then
          F t u w p r q * F s r w v y p * F s t u y x r else 0) =
        ∑ r : M, F s t u y x r * F s r w v y p * F t u w p r q := by
    intro s t u w v x y q p
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h
    · ring
    · by_contra hne
      exact h (kR s t u w v x y q p r (Ne.symm hne)).2
  constructor
  · intro h s t u w v x y q p
    by_cases hadm : N s t x ∧ N x u y ∧ N y w v ∧ N s p v ∧ N t q p ∧ N u w q
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hadm
      rw [← hL, ← hR]
      exact h s t u w v x y p q h1 h2 h3 h4 h5 h6
    · have e1 : F x u w v y q * F s t q v x p = 0 := by
        by_contra hne
        exact hadm (kL s t u w v x y q p hne).1
      rw [e1]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      by_contra hne
      exact hadm (kR s t u w v x y q p r hne).1
  · intro h x y z w u p q s t h1 h2 h3 h4 h5 h6
    rw [hL x y z w u p q t s, hR x y z w u p q t s]
    exact h x y z w u p q t s

/-- For commutative fusion rules and F- and R-symbols that vanish outside the admissible labels,
the first hexagon equation is the unconditional equation `FSymbol.HexagonForward`. -/
theorem hexagon_fst_iff_fSymbol_hexagonForward (hN : ∀ a b c, N a b c → N b a c)
    (hF : FSymbol.Supported N F) (hR : ∀ a b c, R a b c ≠ 0 → N a b c) :
    (∀ x y z u p q : M, N x y p → N p z u → N z x q → N y q u →
      (if N y x p ∧ N x z q then R x z q * F y x z u p q * R x y p else 0) =
        ∑ r : M, if N y z r ∧ N x r u ∧ N r x u then
          F y z x u r q * R x r u * F x y z u p r else 0) ↔
      FSymbol.HexagonForward F R := by
  have kL : ∀ s t u v x z : M, R s t x * F t s u v x z * R s u z ≠ 0 →
      (N s t x ∧ N x u v ∧ N u s z ∧ N t z v) ∧ (N t s x ∧ N s u z) := by
    intro s t u v x z hne
    have a := hR _ _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
    obtain ⟨b1, b2, b3, b4⟩ := hF _ _ _ _ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hne))
    exact ⟨⟨a, b2, hN _ _ _ b3, b4⟩, b1, b3⟩
  have kR : ∀ s t u v x z y : M, F s t u v x y * R s y v * F t u s v y z ≠ 0 →
      (N s t x ∧ N x u v ∧ N u s z ∧ N t z v) ∧ (N t u y ∧ N s y v ∧ N y s v) := by
    intro s t u v x z y hne
    obtain ⟨c1, c2, c3, c4⟩ := hF _ _ _ _ _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
    obtain ⟨-, d2, d3, d4⟩ := hF _ _ _ _ _ _ (right_ne_zero_of_mul hne)
    exact ⟨⟨c1, c2, d3, d4⟩, c3, c4, d2⟩
  have hL : ∀ s t u v x z : M,
      (if N t s x ∧ N s u z then R s u z * F t s u v x z * R s t x else 0) =
        R s t x * F t s u v x z * R s u z := by
    intro s t u v x z
    split_ifs with h
    · ring
    · by_contra hne
      exact h (kL s t u v x z (Ne.symm hne)).2
  have hS : ∀ s t u v x z : M,
      (∑ r : M, if N t u r ∧ N s r v ∧ N r s v then
          F t u s v r z * R s r v * F s t u v x r else 0) =
        ∑ y : M, F s t u v x y * R s y v * F t u s v y z := by
    intro s t u v x z
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h
    · ring
    · by_contra hne
      exact h (kR s t u v x z r (Ne.symm hne)).2
  constructor
  · intro h s t u v x z
    by_cases hadm : N s t x ∧ N x u v ∧ N u s z ∧ N t z v
    · obtain ⟨h1, h2, h3, h4⟩ := hadm
      rw [← hL, ← hS]
      exact (h s t u v x z h1 h2 h3 h4).symm
    · have e1 : R s t x * F t s u v x z * R s u z = 0 := by
        by_contra hne
        exact hadm (kL s t u v x z hne).1
      rw [e1]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_contra hne
      exact hadm (kR s t u v x z y hne).1
  · intro h x y z u p q h1 h2 h3 h4
    rw [hL x y z u p q, hS x y z u p q]
    exact (h x y z u p q).symm

end Anyon
