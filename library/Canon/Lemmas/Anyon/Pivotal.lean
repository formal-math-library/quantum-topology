/-
Unitarity of the raising and lowering of indices, quantum dimensions and fusion rules, and the
pivotal identity, in the F-symbol form.
-/
import Canon.Lemmas.Anyon.Reciprocity

/-!
# Raising and lowering of indices is unitary

For unitary F-symbols that satisfy the pentagon equation and the duality axiom, the F-symbols
that bend a leg of a vertex `a b → c` have a prescribed absolute value,

`|F a b b̄ a c 1|² = |F ā a b b 1 c|² = d_c / (d_a d_b)`,

which is Kitaev's Theorem E.6 (the maps raising and lowering an index are unitary for the
renormalised inner product) for fusion spaces of dimension at most one. Summed over `c` this
gives the key identity `d_a d_b = ∑_c N_{ab}^c d_c` for the quantum dimensions (201). When the
triangle equations hold as well, the three rotations of a vertex compose to the identity (the
pivotal identity), here an identity between three F-symbols of trees with total charge the
vacuum and the amplitudes of the three labels.

The proof is the argument of the source, for fusion spaces of dimension at most one. The
pentagon equation of the trees `((ā a) b) b̄` with total charge the vacuum says that the products
`F ā a b b 1 c * F a b b̄ a c 1 * F ā c b̄ 1 b a` add up, over `c`, to a product of two F-symbols
of trees with a vacuum leg, a phase, which is `1` when the triangle equations hold; both families
`F ā a b b 1 c` and `F a b b̄ a c 1` are unit vectors, and the third factor is a phase, so that
the case of equality of the Cauchy–Schwarz inequality makes each product a non-negative real
multiple of that phase (in the source, a positive operator that is unitary has to be `1`). The
pentagon equation of the trees `((a b) c̄) a` then relates the absolute values at a vertex and at
its rotation by a third of a turn, and three rotations give back the vertex.
-/

namespace Anyon

variable {M : Type*} [Fintype M] {N : M → M → M → Prop} [∀ a b c, Decidable (N a b c)]
  {F : M → M → M → M → M → M → ℂ} {one : M} {dual : M → M}

omit [∀ a b c, Decidable (N a b c)] in
/-- Two families of complex numbers, over the labels with a property, whose squared absolute
values add up to `1` each and whose products add up to `1` are complex conjugates of each other
(the case of equality in the Cauchy–Schwarz inequality). -/
theorem eq_star_of_sum_mul_eq_one (P : M → Prop) [DecidablePred P] (z w : M → ℂ)
    (hz : (∑ i, if P i then z i * star (z i) else 0) = 1)
    (hw : (∑ i, if P i then star (w i) * w i else 0) = 1)
    (hzw : (∑ i, if P i then z i * w i else 0) = 1) {i : M} (hi : P i) : z i = star (w i) := by
  have hzw' : (∑ i, if P i then star (z i * w i) else 0) = 1 := by
    have h := congrArg star hzw
    rw [star_sum, star_one] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [apply_ite star, star_zero]
  have key : (∑ i, if P i then ((‖z i - star (w i)‖ ^ 2 : ℝ) : ℂ) else 0) = 0 := by
    have e : ∀ i, (if P i then ((‖z i - star (w i)‖ ^ 2 : ℝ) : ℂ) else 0) =
        (if P i then z i * star (z i) else 0) + (if P i then star (w i) * w i else 0) -
          (if P i then z i * w i else 0) - (if P i then star (z i * w i) else 0) := by
      intro i
      by_cases h : P i
      · simp only [if_pos h]
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
        simp only [Complex.star_def, map_sub, Complex.conj_conj, map_mul]
        ring
      · simp only [if_neg h, sub_zero, add_zero]
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, hz, hw, hzw, hzw']
    ring
  have key' : (∑ i, if P i then ‖z i - star (w i)‖ ^ 2 else 0 : ℝ) = 0 := by
    have : ((∑ i, if P i then ‖z i - star (w i)‖ ^ 2 else 0 : ℝ) : ℂ) = 0 := by
      rw [← key, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    exact_mod_cast this
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by split_ifs <;> positivity).1 key' i
    (Finset.mem_univ i)
  rw [if_pos hi] at h0
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0))

/-- The squared absolute values of the entries of a column of a unitary F-move add up to `1`. -/
theorem sum_norm_sq_col_of_unitary (hU : Unitary N F) {a b c u f : M} (h1 : N a f u)
    (h2 : N b c f) :
    (∑ e, if N a b e ∧ N e c u then ‖F a b c u e f‖ ^ 2 else 0) = 1 := by
  have h := hU.2.2.1 a b c u f h1 h2
  have key : ∀ e, (if N a b e ∧ N e c u then star (F a b c u e f) * F a b c u e f else 0) =
      ((if N a b e ∧ N e c u then ‖F a b c u e f‖ ^ 2 else 0 : ℝ) : ℂ) := by
    intro e
    split_ifs
    · rw [Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    · rw [Complex.ofReal_zero]
  rw [Finset.sum_congr rfl fun e _ => key e, ← Complex.ofReal_sum] at h
  exact_mod_cast h

/-- A complex number of absolute value `1` times its conjugate is `1`. -/
theorem star_mul_self_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, Complex.conj_mul', h]
  norm_num

/-- An F-symbol of trees with total charge the vacuum is a phase. -/
theorem norm_eq_one_of_total_vacuum (hP : Pentagon N F) (hU : Unitary N F)
    (hD : Duality N F one dual) {x y z e f : M} (h1 : N x y e) (h2 : N e z one)
    (h3 : N x f one) (h4 : N y z f) : ‖F x y z one e f‖ = 1 :=
  norm_eq_one_of_unitary_of_unique hU h1 h2 h3 h4 fun _ hf _ =>
    (eq_dual_of_fusion_vacuum hP hU hD hf).trans (eq_dual_of_fusion_vacuum hP hU hD h3).symm

/-- The pentagon equation of the trees `((ā a) b) b̄` with total charge the vacuum: over the
labels `c` to which `a` and `b` fuse, the products of the F-symbol that bends the leg `a` of the
vertex `a b → c` to the left, the one that bends its leg `b` to the right, and the F-symbol of
`ā, c, b̄` with total charge the vacuum add up to a product of two F-symbols of trees with a
vacuum leg. -/
theorem sum_vacuum_channel (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual)
    (a b : M) :
    (∑ c, if N a b c then
        F (dual a) a b b one c * (F a b (dual b) a c one * F (dual a) c (dual b) one b a)
      else 0) = F (dual a) a one one one a * F one b (dual b) one b one := by
  obtain ⟨-, hba, ha1, -, -⟩ := hD.2 a
  obtain ⟨hbb, -, -, h1b, -⟩ := hD.2 b
  have h111 : N one one one := (hD.2 one).2.2.1
  have key := hP (dual a) a b (dual b) one one b a one hba h1b hbb hba ha1 hbb
  rw [if_pos h111] at key
  rw [key]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : N a b c
  · rw [if_pos hc, if_pos ⟨hc, fusion_dual_left hP hU hD hc, fusion_dual_right hP hU hD hc⟩]
    ring
  · rw [if_neg hc, if_neg fun h => hc h.1]

/-- Unitarity of the raising and lowering of indices (Kitaev's Theorem E.6), before the
normalisation by the triangle equations: at a vertex `a b → c`, the F-symbol that bends the leg
`a` to the left is the complex conjugate of the product of the F-symbol that bends the leg `b` to
the right and the F-symbol of `ā, c, b̄` with total charge the vacuum, up to two F-symbols of
trees with a vacuum leg. -/
theorem vacuum_left_eq_mul_star (hP : Pentagon N F) (hU : Unitary N F)
    (hD : Duality N F one dual) {a b c : M} (h : N a b c) :
    F (dual a) a b b one c =
      F (dual a) a one one one a * F one b (dual b) one b one *
        star (F a b (dual b) a c one * F (dual a) c (dual b) one b a) := by
  obtain ⟨-, hba, ha1, -, -⟩ := hD.2 a
  obtain ⟨hbb, -, -, h1b, -⟩ := hD.2 b
  have h111 : N one one one := (hD.2 one).2.2.1
  have hn1 : ‖F (dual a) a one one one a‖ = 1 :=
    norm_eq_one_of_unitary_of_unique hU hba h111 hba ha1 fun f' _ hf =>
      eq_of_fusion_vacuum_right hU hD hf
  have hn2 : ‖F one b (dual b) one b one‖ = 1 :=
    norm_eq_one_of_unitary_of_unique hU h1b hbb h111 hbb fun f' hf _ => (hD.1 f' one hf).symm
  set l : ℂ := F (dual a) a one one one a * F one b (dual b) one b one with hl
  have hln : ‖l‖ = 1 := by rw [hl, norm_mul, hn1, hn2, mul_one]
  have hl0 : l ≠ 0 := fun h0 => by rw [h0, norm_zero] at hln; exact zero_ne_one hln
  have hz : (∑ c, if N a b c then
      l⁻¹ * F (dual a) a b b one c * star (l⁻¹ * F (dual a) a b b one c) else 0) = 1 := by
    rw [← hU.1 (dual a) a b b one hba h1b]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : N a b c
    · rw [if_pos hc, if_pos ⟨fusion_dual_left hP hU hD hc, hc⟩, star_mul', mul_mul_mul_comm,
        mul_comm l⁻¹, star_mul_self_of_norm_eq_one (by rw [norm_inv, hln, inv_one]), one_mul]
    · rw [if_neg hc, if_neg fun h => hc h.2]
  have hw : (∑ c, if N a b c then
      star (F a b (dual b) a c one * F (dual a) c (dual b) one b a) *
        (F a b (dual b) a c one * F (dual a) c (dual b) one b a) else 0) = 1 := by
    rw [← hU.2.2.1 a b (dual b) a one ha1 hbb]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : N a b c
    · rw [if_pos hc, if_pos ⟨hc, fusion_dual_right hP hU hD hc⟩, star_mul', mul_mul_mul_comm,
        star_mul_self_of_norm_eq_one (norm_eq_one_of_total_vacuum hP hU hD
          (fusion_dual_left hP hU hD hc) hbb hba (fusion_dual_right hP hU hD hc)), mul_one]
    · rw [if_neg hc, if_neg fun h => hc h.1]
  have hzw : (∑ c, if N a b c then
      l⁻¹ * F (dual a) a b b one c *
        (F a b (dual b) a c one * F (dual a) c (dual b) one b a) else 0) = 1 := by
    rw [← inv_mul_cancel₀ hl0, hl, ← sum_vacuum_channel hP hU hD a b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [mul_ite, mul_zero, mul_assoc]
  have key := eq_star_of_sum_mul_eq_one (fun c => N a b c)
    (fun c => l⁻¹ * F (dual a) a b b one c)
    (fun c => F a b (dual b) a c one * F (dual a) c (dual b) one b a) hz hw hzw h
  rw [← key, ← mul_assoc, mul_inv_cancel₀ hl0, one_mul]

/-- At a vertex `a b → c`, the F-symbol that bends the leg `a` to the left and the F-symbol that
bends the leg `b` to the right have the same absolute value. -/
theorem norm_vacuum_left_eq (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual)
    {a b c : M} (h : N a b c) :
    ‖F (dual a) a b b one c‖ = ‖F a b (dual b) a c one‖ := by
  obtain ⟨-, hba, ha1, -, -⟩ := hD.2 a
  obtain ⟨hbb, -, -, h1b, -⟩ := hD.2 b
  have h111 : N one one one := (hD.2 one).2.2.1
  have hn1 : ‖F (dual a) a one one one a‖ = 1 :=
    norm_eq_one_of_unitary_of_unique hU hba h111 hba ha1 fun f' _ hf =>
      eq_of_fusion_vacuum_right hU hD hf
  have hn2 : ‖F one b (dual b) one b one‖ = 1 :=
    norm_eq_one_of_unitary_of_unique hU h1b hbb h111 hbb fun f' hf _ => (hD.1 f' one hf).symm
  rw [vacuum_left_eq_mul_star hP hU hD h, norm_mul, norm_mul, norm_star, norm_mul, hn1, hn2,
    norm_eq_one_of_total_vacuum hP hU hD (fusion_dual_left hP hU hD h) hbb hba
      (fusion_dual_right hP hU hD h), mul_one, mul_one, one_mul]

/-- Unitarity of the raising and lowering of indices (Kitaev's Theorem E.6) for F-symbols that
satisfy the triangle equations: at a vertex `a b → c`, the F-symbol that bends the leg `a` to the
left is the complex conjugate of the product of the F-symbol that bends the leg `b` to the right
and the F-symbol of `ā, c, b̄` with total charge the vacuum. -/
theorem vacuum_left_eq_star (hP : Pentagon N F) (hU : Unitary N F) (hT : Triangle N F one)
    (hD : Duality N F one dual) {a b c : M} (h : N a b c) :
    F (dual a) a b b one c =
      star (F a b (dual b) a c one * F (dual a) c (dual b) one b a) := by
  rw [vacuum_left_eq_mul_star hP hU hD h, (hT (dual a) a one (hD.2 a).2.1).2.2,
    (hT b (dual b) one (hD.2 b).1).2.1, one_mul, one_mul]

/-- The pentagon equation of the trees `((a b) c̄) a` with total charge `a`, for a vertex
`a b → c`: the F-symbol that bends the leg `b` of the vertex to the right and the F-symbol that
bends the leg `c̄` of the rotated vertex `c̄ a → b̄` to the left multiply to the amplitude of `a`
times two F-symbols of trees with total charge the vacuum. -/
theorem vacuum_right_mul_vacuum_left (hP : Pentagon N F) (hU : Unitary N F)
    (hD : Duality N F one dual) {a b c : M} (h : N a b c) :
    F a b (dual b) a c one * F c (dual c) a a one (dual b) =
      F b (dual c) a one (dual a) (dual b) * F a (dual a) a a one one *
        F a b (dual c) one c (dual a) := by
  obtain ⟨haa, hda, ha1, h1a, -⟩ := hD.2 a
  have hcb : N c (dual b) a := fusion_dual_right hP hU hD h
  have hca : N (dual c) a (dual b) := fusion_dual_left hP hU hD hcb
  have hbc : N b (dual c) (dual a) :=
    fusion_dual_right hP hU hD (fusion_dual_left hP hU hD h)
  have key := hP a b (dual c) a a c one one (dual b) h (hD.2 c).1 h1a ha1 (hD.2 b).1 hca
  rw [if_pos hcb, Finset.sum_eq_single (dual a)
    (fun r _ hr => if_neg fun hh => hr (eq_dual_of_fusion_vacuum hP hU hD hh.2.1))
    (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨hbc, haa, hda⟩] at key
  exact key

/-- The absolute values of the F-symbols that bend the right leg of a vertex `a b → c` and of
the rotated vertex `c̄ a → b̄` to the right multiply to the absolute value of the amplitude of
`a`. -/
theorem norm_vacuum_right_mul_rotate (hP : Pentagon N F) (hU : Unitary N F)
    (hD : Duality N F one dual) {a b c : M} (h : N a b c) :
    ‖F a b (dual b) a c one‖ * ‖F (dual c) a (dual a) (dual c) (dual b) one‖ =
      ‖F a (dual a) a a one one‖ := by
  obtain ⟨haa, hda, -, -, -⟩ := hD.2 a
  have hcb : N c (dual b) a := fusion_dual_right hP hU hD h
  have hca : N (dual c) a (dual b) := fusion_dual_left hP hU hD hcb
  have hac : N (dual a) c b := fusion_dual_left hP hU hD h
  have hbc : N b (dual c) (dual a) := fusion_dual_right hP hU hD hac
  have hn1 : ‖F b (dual c) a one (dual a) (dual b)‖ = 1 :=
    norm_eq_one_of_total_vacuum hP hU hD hbc hda (hD.2 b).1 hca
  have hn2 : ‖F a b (dual c) one c (dual a)‖ = 1 :=
    norm_eq_one_of_total_vacuum hP hU hD h (hD.2 c).1 haa hbc
  have key := congrArg norm (vacuum_right_mul_vacuum_left hP hU hD h)
  have hrot := norm_vacuum_left_eq hP hU hD hca
  rw [dual_dual hP hU hD] at hrot
  rwa [norm_mul, norm_mul, norm_mul, hn1, hn2, one_mul, mul_one, hrot] at key

/-- Unitarity of the lowering of an index (Kitaev's Theorem E.6), in terms of the amplitudes:
at a vertex `a b → c`, the squared absolute value of the F-symbol that bends the leg `b` to the
right, times the absolute value of the amplitude of `c`, is the product of the absolute values
of the amplitudes of `a` and `b`. -/
theorem norm_sq_vacuum_right_mul (hP : Pentagon N F) (hU : Unitary N F)
    (hD : Duality N F one dual) {a b c : M} (h : N a b c) :
    ‖F a b (dual b) a c one‖ ^ 2 * ‖F c (dual c) c c one one‖ =
      ‖F a (dual a) a a one one‖ * ‖F b (dual b) b b one one‖ := by
  have hca : N (dual c) a (dual b) :=
    fusion_dual_left hP hU hD (fusion_dual_right hP hU hD h)
  have hbc : N b (dual c) (dual a) :=
    fusion_dual_right hP hU hD (fusion_dual_left hP hU hD h)
  have e1 := norm_vacuum_right_mul_rotate hP hU hD h
  have e2 := norm_vacuum_right_mul_rotate hP hU hD hca
  have e3 := norm_vacuum_right_mul_rotate hP hU hD hbc
  rw [dual_dual hP hU hD, dual_dual hP hU hD, norm_amplitude_dual hP hU hD] at e2
  rw [dual_dual hP hU hD, dual_dual hP hU hD] at e3
  have h0 : ‖F b (dual c) c b (dual a) one‖ ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at e3
    exact (hD.2 b).2.2.2.2 (norm_eq_zero.1 e3.symm)
  have h0' : ‖F (dual c) a (dual a) (dual c) (dual b) one‖ ≠ 0 := fun h0' => by
    rw [h0', mul_zero] at e1
    exact (hD.2 a).2.2.2.2 (norm_eq_zero.1 e1.symm)
  apply mul_left_cancel₀ (mul_ne_zero h0' h0)
  rw [← e1, ← e2, ← e3]
  ring

/-- Unitarity of the lowering of an index (Kitaev's Theorem E.6): at a vertex `a b → c`, the
F-symbol that bends the leg `b` to the right has squared absolute value `d_c / (d_a d_b)`. -/
theorem norm_sq_vacuum_right (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual)
    {a b c : M} (h : N a b c) :
    ‖F a b (dual b) a c one‖ ^ 2 =
      quantumDim N F one dual c / (quantumDim N F one dual a * quantumDim N F one dual b) := by
  have key := norm_sq_vacuum_right_mul hP hU hD h
  have hc : ‖F c (dual c) c c one one‖ ≠ 0 := norm_ne_zero_iff.2 (hD.2 c).2.2.2.2
  rw [quantumDim_eq hP hU hD, quantumDim_eq hP hU hD, quantumDim_eq hP hU hD, ← mul_inv,
    ← key, div_eq_mul_inv, inv_inv, mul_comm, mul_assoc, mul_inv_cancel₀ hc, mul_one]

/-- Unitarity of the raising of an index (Kitaev's Theorem E.6): at a vertex `a b → c`, the
F-symbol that bends the leg `a` to the left has squared absolute value `d_c / (d_a d_b)`. -/
theorem norm_sq_vacuum_left (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual)
    {a b c : M} (h : N a b c) :
    ‖F (dual a) a b b one c‖ ^ 2 =
      quantumDim N F one dual c / (quantumDim N F one dual a * quantumDim N F one dual b) := by
  rw [norm_vacuum_left_eq hP hU hD h, norm_sq_vacuum_right hP hU hD h]

/-- The key identity `d_a d_b = ∑_c N_{ab}^c d_c` (Kitaev's (201)) for unitary F-symbols that
satisfy the pentagon equation and the duality axiom: the product of the quantum dimensions of
two labels is the sum of the quantum dimensions of the labels to which they fuse. -/
theorem quantumDim_mul_eq_sum (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual)
    (a b : M) :
    quantumDim N F one dual a * quantumDim N F one dual b =
      ∑ c, if N a b c then quantumDim N F one dual c else 0 := by
  have h := sum_norm_sq_col_of_unitary hU (hD.2 a).2.2.1 (hD.2 b).1
  have e : ∀ c, (if N a b c ∧ N c (dual b) a then ‖F a b (dual b) a c one‖ ^ 2 else 0) =
      (if N a b c then quantumDim N F one dual c else 0) *
        (quantumDim N F one dual a * quantumDim N F one dual b)⁻¹ := by
    intro c
    by_cases hc : N a b c
    · rw [if_pos ⟨hc, fusion_dual_right hP hU hD hc⟩, if_pos hc, norm_sq_vacuum_right hP hU hD hc,
        div_eq_mul_inv]
    · rw [if_neg fun hh => hc hh.1, if_neg hc, zero_mul]
  rw [Finset.sum_congr rfl fun c _ => e c, ← Finset.sum_mul] at h
  have h0 : quantumDim N F one dual a * quantumDim N F one dual b ≠ 0 :=
    mul_ne_zero (zero_lt_one.trans_le (one_le_quantumDim hP hU hD a)).ne'
      (zero_lt_one.trans_le (one_le_quantumDim hP hU hD b)).ne'
  exact ((mul_inv_eq_one₀ h0).1 h).symm

/-- The key identity `d_a d_b = ∑_c N_{ab}^c d_c` (Kitaev's (201)) for `Anyon.quantumDim`, with
no hypothesis: where the F-symbols are not unitary or fail the pentagon equation or the duality
axiom, every quantum dimension is `0` by definition. -/
theorem quantumDim_mul_quantumDim (N : M → M → M → Prop) [∀ a b c, Decidable (N a b c)]
    (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M) (a b : M) :
    quantumDim N F one dual a * quantumDim N F one dual b =
      ∑ c, if N a b c then quantumDim N F one dual c else 0 := by
  by_cases hg : Pentagon N F ∧ Unitary N F ∧ Duality N F one dual
  · exact quantumDim_mul_eq_sum hg.1 hg.2.1 hg.2.2 a b
  · have hg' : ¬ (Pentagon N F ∧ Unitary N F ∧ Duality N F one dual ∧
        ∀ x s, N x one s → s = x) := fun h => hg ⟨h.1, h.2.1, h.2.2.1⟩
    simp only [quantumDim, if_neg hg', mul_zero, ite_self, Finset.sum_const_zero]

/-- The pivotal identity, in terms of absolute values: for a vertex `a b → c`, the three
F-symbols of trees with total charge the vacuum that rotate the vertex by a third of a turn each
multiply, with the amplitudes of `a` and `b`, to the amplitude of `c` times the squared absolute
value of the F-symbol that bends the leg `b` to the right. -/
theorem pivotal_mul (hP : Pentagon N F) (hU : Unitary N F) (hT : Triangle N F one)
    (hD : Duality N F one dual) {a b c : M} (h : N a b c) :
    F a b (dual c) one c (dual a) * F b (dual c) a one (dual a) (dual b) *
        F (dual c) a b one (dual b) c *
        (F a (dual a) a a one one * F b (dual b) b b one one) =
      (‖F a b (dual b) a c one‖ ^ 2 : ℝ) * F c (dual c) c c one one := by
  have hcb : N c (dual b) a := fusion_dual_right hP hU hD h
  have e1 := vacuum_right_mul_vacuum_left hP hU hD h
  have e2 := vacuum_left_eq_star hP hU hT hD hcb
  rw [dual_dual hP hU hD] at e2
  have e3 := zigzag_right hP hU hT hD h
  have e4 := zigzag_left hP hU hT hD hcb
  rw [e2, star_star] at e4
  rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
  linear_combination (-(F (dual c) a b one (dual b) c * F b (dual b) b b one one)) * e1 +
    (-(F (dual c) a b one (dual b) c * F a b (dual b) a c one *
      F c (dual c) a a one (dual b))) * e3 +
    (F a b (dual b) a c one * star (F a b (dual b) a c one)) * e4

/-- The **pivotal identity** for unitary F-symbols that satisfy the pentagon equation, the
triangle equations and the duality axiom (Kitaev's Theorem E.6: the diagram (199) of the
raisings and lowerings of indices commutes): for a vertex `a b → c`, the three F-symbols of
trees with total charge the vacuum that rotate the vertex by a third of a turn each multiply to
`κ_c / (κ_a κ_b)`, where `κ_x = d_x * F x x̄ x x 1 1` is the phase of the amplitude of `x`. -/
theorem pivotal (hP : Pentagon N F) (hU : Unitary N F) (hT : Triangle N F one)
    (hD : Duality N F one dual) {a b c : M} (h : N a b c) :
    F a b (dual c) one c (dual a) * F b (dual c) a one (dual a) (dual b) *
        F (dual c) a b one (dual b) c *
        ((quantumDim N F one dual a : ℂ) * F a (dual a) a a one one *
          ((quantumDim N F one dual b : ℂ) * F b (dual b) b b one one)) =
      (quantumDim N F one dual c : ℂ) * F c (dual c) c c one one := by
  have key := pivotal_mul hP hU hT hD h
  rw [norm_sq_vacuum_right hP hU hD h] at key
  have ha : (quantumDim N F one dual a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (one_le_quantumDim hP hU hD a)).ne'
  have hb : (quantumDim N F one dual b : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (one_le_quantumDim hP hU hD b)).ne'
  rw [Complex.ofReal_div, Complex.ofReal_mul] at key
  rw [show (quantumDim N F one dual c : ℂ) * F c (dual c) c c one one =
      (quantumDim N F one dual a : ℂ) * (quantumDim N F one dual b : ℂ) *
        ((quantumDim N F one dual c : ℂ) /
          ((quantumDim N F one dual a : ℂ) * (quantumDim N F one dual b : ℂ)) *
          F c (dual c) c c one one) by field_simp, ← key]
  ring

end Anyon
