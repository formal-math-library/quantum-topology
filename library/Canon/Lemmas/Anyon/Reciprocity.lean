/-
Raising and lowering of indices in the F-symbol form: the fusion rules of rotated vertices.
-/
import Canon.Lemmas.Anyon.VacuumExchange

/-!
# Rotated vertices and the zigzag identities

For unitary F-symbols that satisfy the pentagon equation and the duality axiom, a vertex
`a b → c` allowed by the fusion rules can be rotated: `ā c → b` and `c b̄ → a` are allowed as
well (Kitaev's raising and lowering of indices, §E.2.3). This is read off from the pentagon
equations of the trees `((a ā) a) b` and `a (b (b̄ b))`, in which a zigzag `a ā a` or `b b̄ b` is
pulled straight; the same equations relate the F-symbols that bend a leg of a vertex to the left
to those of the rotated vertex, up to the amplitude of the zigzag (the *zigzag identities*).
-/

namespace Anyon

variable {M : Type*} [Fintype M] {N : M → M → M → Prop} [∀ a b c, Decidable (N a b c)]
  {F : M → M → M → M → M → M → ℂ} {one : M} {dual : M → M}

/-- The pentagon equation solved for a product of two F-symbols, by the orthonormality of the
columns of a third F-move: for the trees `x (y (z w))` with inner labels `t`, `s` and an inner
label `r₀` of `y z` that fuses with `x` to `q` and with `w` to `s`. -/
theorem pentagon_col (hP : Pentagon N F) (hU : Unitary N F) {x y z w u q s t r₀ : M}
    (h3 : N q w u) (h4 : N x s u) (h5 : N y t s) (h6 : N z w t) (h7 : N y z r₀)
    (h8 : N x r₀ q) (h9 : N r₀ w s) :
    (∑ p, if N x y p ∧ N p z q then
        star (F x y z q p r₀) * (if N p t u then F x y t u p s * F p z w u q t else 0) else 0) =
      F y z w s r₀ t * F x r₀ w u q s := by
  classical
  have hcol : ∀ r, N y z r → N x r q →
      (∑ p, if N x y p ∧ N p z q then star (F x y z q p r₀) * F x y z q p r else 0) =
        if r = r₀ then 1 else 0 := by
    intro r hr1 hr2
    by_cases hr : r = r₀
    · rw [hr, if_pos rfl]
      exact hU.2.2.1 x y z q r₀ h8 h7
    · rw [if_neg hr]
      exact hU.2.2.2 x y z q r₀ r (Ne.symm hr) h8 h7 hr2 hr1
  calc (∑ p, if N x y p ∧ N p z q then
        star (F x y z q p r₀) * (if N p t u then F x y t u p s * F p z w u q t else 0) else 0)
      = ∑ p, ∑ r, if N y z r ∧ N x r q ∧ N r w s then
          F y z w s r t * F x r w u q s *
            (if N x y p ∧ N p z q then star (F x y z q p r₀) * F x y z q p r else 0)
          else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : N x y p ∧ N p z q
        · rw [if_pos hp, hP x y z w u p q s t hp.1 hp.2 h3 h4 h5 h6, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : N y z r ∧ N x r q ∧ N r w s
          · rw [if_pos hr, if_pos hr, if_pos hp]
            ring
          · rw [if_neg hr, if_neg hr, mul_zero]
        · rw [if_neg hp]
          simp only [if_neg hp, mul_zero, ite_self, Finset.sum_const_zero]
    _ = ∑ r, ∑ p, if N y z r ∧ N x r q ∧ N r w s then
          F y z w s r t * F x r w u q s *
            (if N x y p ∧ N p z q then star (F x y z q p r₀) * F x y z q p r else 0)
          else 0 := Finset.sum_comm
    _ = ∑ r, if N y z r ∧ N x r q ∧ N r w s then
          F y z w s r t * F x r w u q s * (if r = r₀ then 1 else 0) else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : N y z r ∧ N x r q ∧ N r w s
        · simp only [if_pos hr]
          rw [← Finset.mul_sum, hcol r hr.1 hr.2.1]
        · simp only [if_neg hr, Finset.sum_const_zero]
    _ = F y z w s r₀ t * F x r₀ w u q s := by
        rw [Finset.sum_eq_single r₀ (fun r _ hr => by rw [if_neg hr, mul_zero, ite_self])
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one, if_pos ⟨h7, h8, h9⟩]

/-- The pentagon equation of the trees `((a ā) a) b`, in which the zigzag `a ā a` is pulled
straight: a vertex `a b → c` can be rotated to `ā c → b`, and the F-symbols that bend the leg `a`
of the one and the leg `ā` of the other to the left multiply to the amplitude of `a`, up to
F-symbols of trees with a vacuum leg. -/
theorem fusion_dual_left_and_zigzag (hP : Pentagon N F) (hU : Unitary N F)
    (hD : Duality N F one dual) {a b c : M} (h : N a b c) :
    N (dual a) c b ∧
      star (F (dual a) a b b one c) * (F a (dual a) c c one b * F one a b c a c) =
        F a one b c a b * F a (dual a) a a one one := by
  obtain ⟨hab, hba, ha1, h1a, hu⟩ := hD.2 a
  have h1b : N one b b := (hD.2 b).2.2.2.1
  have h1c : N one c c := (hD.2 c).2.2.2.1
  have key := pentagon_row hP hU hab h1a h h hba h1b
  rw [if_pos ha1, Finset.sum_eq_single c] at key
  · have hn : ‖F a one b c a b‖ = 1 :=
      norm_eq_one_of_unitary_of_unique hU ha1 h h h1b fun f' _ hf => hD.1 _ _ hf
    have h0 : F a one b c a b * F a (dual a) a a one one ≠ 0 :=
      mul_ne_zero (fun h0 => by rw [h0, norm_zero] at hn; exact zero_ne_one hn) hu
    by_cases hc : N (dual a) c b
    · rw [if_pos ⟨hc, h⟩, if_pos h1c] at key
      exact ⟨hc, key⟩
    · rw [if_neg fun hh => hc hh.1] at key
      exact absurd key.symm h0
  · intro t _ ht
    rw [if_neg fun h1t => ht (hD.1 t c h1t).symm, mul_zero, ite_self]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A vertex `a b → c` allowed by the fusion rules can be rotated to the vertex `ā c → b`
(Kitaev's raising of the index `a`, §E.2.3). -/
theorem fusion_dual_left (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual)
    {a b c : M} (h : N a b c) : N (dual a) c b :=
  (fusion_dual_left_and_zigzag hP hU hD h).1

/-- The zigzag identity on the left: the F-symbols that bend the leg `a` of a vertex `a b → c`
and the leg `ā` of the rotated vertex `ā c → b` to the left multiply, one of them conjugated, to
the amplitude of `a`. -/
theorem zigzag_left (hP : Pentagon N F) (hU : Unitary N F) (hT : Triangle N F one)
    (hD : Duality N F one dual) {a b c : M} (h : N a b c) :
    star (F (dual a) a b b one c) * F a (dual a) c c one b = F a (dual a) a a one one := by
  have key := (fusion_dual_left_and_zigzag hP hU hD h).2
  rwa [(hT a b c h).1, (hT a b c h).2.1, mul_one, one_mul] at key

/-- The pentagon equation of the trees `a (b (b̄ b))`, in which the zigzag `b b̄ b` is pulled
straight: a vertex `a b → c` can be rotated to `c b̄ → a`, and the F-symbols that bend the leg `b`
of the one and the leg `b̄` of the other to the right multiply to the amplitude of `b`, up to
F-symbols of trees with a vacuum leg. -/
theorem fusion_dual_right_and_zigzag (hP : Pentagon N F) (hU : Unitary N F)
    (hD : Duality N F one dual) {a b c : M} (h : N a b c) :
    N c (dual b) a ∧
      star (F a b (dual b) a c one) * (F a b one c c b * F c (dual b) b c a one) =
        F b (dual b) b b one one * F a one b c a b := by
  obtain ⟨hab, hba, hb1, h1b, hu⟩ := hD.2 b
  have ha1 : N a one a := (hD.2 a).2.2.1
  have hc1 : N c one c := (hD.2 c).2.2.1
  have key := pentagon_col hP hU h h hb1 hba hab ha1 h1b
  rw [Finset.sum_eq_single c] at key
  · have hn : ‖F a one b c a b‖ = 1 :=
      norm_eq_one_of_unitary_of_unique hU ha1 h h h1b fun f' _ hf => hD.1 _ _ hf
    have h0 : F b (dual b) b b one one * F a one b c a b ≠ 0 :=
      mul_ne_zero hu fun h0 => by rw [h0, norm_zero] at hn; exact zero_ne_one hn
    by_cases hc : N c (dual b) a
    · rw [if_pos ⟨h, hc⟩, if_pos hc1] at key
      exact ⟨hc, key⟩
    · rw [if_neg fun hh => hc hh.2] at key
      exact absurd key.symm h0
  · intro p _ hp
    rw [if_neg fun hp1 => hp (eq_of_fusion_vacuum_right hU hD hp1).symm, mul_zero, ite_self]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A vertex `a b → c` allowed by the fusion rules can be rotated to the vertex `c b̄ → a`
(Kitaev's lowering of the index `b`, §E.2.3). -/
theorem fusion_dual_right (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual)
    {a b c : M} (h : N a b c) : N c (dual b) a :=
  (fusion_dual_right_and_zigzag hP hU hD h).1

/-- The zigzag identity on the right: the F-symbols that bend the leg `b` of a vertex `a b → c`
and the leg `b̄` of the rotated vertex `c b̄ → a` to the right multiply, one of them conjugated,
to the amplitude of `b`. -/
theorem zigzag_right (hP : Pentagon N F) (hU : Unitary N F) (hT : Triangle N F one)
    (hD : Duality N F one dual) {a b c : M} (h : N a b c) :
    star (F a b (dual b) a c one) * F c (dual b) b c a one = F b (dual b) b b one one := by
  have key := (fusion_dual_right_and_zigzag hP hU hD h).2
  rwa [(hT a b c h).1, (hT a b c h).2.2, mul_one, one_mul] at key

end Anyon
