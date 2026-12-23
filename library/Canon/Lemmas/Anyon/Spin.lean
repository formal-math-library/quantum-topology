/-
The topological spin of a braided fusion theory in the F- and R-symbol form: general properties.
-/
import Canon.Lemmas.Anyon.Pivotal

/-!
# Properties of the topological spin

For a braided fusion theory with duality in the F- and R-symbol form (unitary F-symbols that
satisfy the pentagon equation, the triangle equations and the duality axiom, and unitary
R-symbols that satisfy the hexagon equations with them), the topological spin
`θ_a = d_a⁻¹ ∑_c d_c R^{aa}_c` of a label `a` satisfies

`θ_a * R a ā 1 = d_a * F a ā a a 1 1`,

which is Kitaev's (214) for fusion spaces of dimension at most one. It follows that `|θ_a| = 1`
and `θ_ā = θ_a` (213), and that `R a a 1 = θ_a^* κ_a` for a label that is its own antiparticle,
where `κ_a` is the Frobenius–Schur indicator (215). Moving one particle around another is
characterised by the topological spins: `R b a c * R a b c = θ_c / (θ_a θ_b)` for every vertex
`a b → c` (216).

The first identity is the hexagon equation of `a, a, ā` with total charge `a`, solved by the
orthonormality of the columns of the F-move of `a, a, ā`; the squared absolute values
`d_c / d_a²` of the entries of the column of the vacuum are those of
`Anyon.norm_sq_vacuum_right`. For (216), the two hexagon equations with total charge the vacuum
express the double exchange on the channel `c` by the exchanges of `a`, `b`, `c` with their
antiparticles on the vacuum channel and the three F-symbols that rotate the vertex; the latter
multiply to a quotient of the phases of the amplitudes by the pivotal identity `Anyon.pivotal`.
-/

namespace Anyon

variable {M : Type*} [Fintype M] {N : M → M → M → Prop} [∀ a b c, Decidable (N a b c)]
  {F : M → M → M → M → M → M → ℂ} {R : M → M → M → ℂ} {one : M} {dual : M → M}

/-- A family of equations that express numbers `A p` through the entries of the rows `p` of a
unitary F-move, with coefficients `B r`, solved for a coefficient by the orthonormality of the
columns of the F-move. -/
theorem sum_star_mul_of_unitary (hU : Unitary N F) {x y z u r₀ : M} (h5 : N y z r₀)
    (h6 : N x r₀ u) (A B : M → ℂ)
    (hA : ∀ p, N x y p → N p z u →
      A p = ∑ r, if N y z r ∧ N x r u then B r * F x y z u p r else 0) :
    (∑ p, if N x y p ∧ N p z u then star (F x y z u p r₀) * A p else 0) = B r₀ := by
  classical
  have hcol : ∀ r, N y z r → N x r u →
      (∑ p, if N x y p ∧ N p z u then star (F x y z u p r₀) * F x y z u p r else 0) =
        if r = r₀ then 1 else 0 := by
    intro r hr1 hr2
    by_cases hr : r = r₀
    · rw [hr, if_pos rfl]
      exact hU.2.2.1 x y z u r₀ h6 h5
    · rw [if_neg hr]
      exact hU.2.2.2 x y z u r₀ r (Ne.symm hr) h6 h5 hr2 hr1
  calc (∑ p, if N x y p ∧ N p z u then star (F x y z u p r₀) * A p else 0)
      = ∑ p, ∑ r, if N y z r ∧ N x r u then
          B r * (if N x y p ∧ N p z u then star (F x y z u p r₀) * F x y z u p r else 0)
          else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : N x y p ∧ N p z u
        · rw [if_pos hp, hA p hp.1 hp.2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : N y z r ∧ N x r u
          · rw [if_pos hr, if_pos hr, if_pos hp]
            ring
          · rw [if_neg hr, if_neg hr, mul_zero]
        · rw [if_neg hp]
          simp only [if_neg hp, mul_zero, ite_self, Finset.sum_const_zero]
    _ = ∑ r, ∑ p, if N y z r ∧ N x r u then
          B r * (if N x y p ∧ N p z u then star (F x y z u p r₀) * F x y z u p r else 0)
          else 0 := Finset.sum_comm
    _ = ∑ r, if N y z r ∧ N x r u then B r * (if r = r₀ then 1 else 0) else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : N y z r ∧ N x r u
        · simp only [if_pos hr]
          rw [← Finset.mul_sum, hcol r hr.1 hr.2]
        · simp only [if_neg hr, Finset.sum_const_zero]
    _ = B r₀ := by
        rw [Finset.sum_eq_single r₀ (fun r _ hr => by rw [if_neg hr, mul_zero, ite_self])
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one, if_pos ⟨h5, h6⟩]

/-- For F-symbols that satisfy the triangle equations, the exchange of a label with the vacuum
on its right is trivial (Kitaev's (210)). -/
theorem exchange_vacuum_right (hT : Triangle N F one) (hH : Hexagon N F R)
    (h1 : ∀ x s, N one x s → s = x) {a : M} (ha : N a one a) (ha' : N one a a) :
    R a one a = 1 := by
  have h0 : R a one a ≠ 0 := (hH.1 a one a ha).2
  have key := hH.2.1 a one one a a a ha ha ha' ha'
  rw [Finset.sum_eq_single one
    (fun r _ hr => if_neg fun h => hr (h1 one r h.1))
    (fun h => absurd (Finset.mem_univ _) h)] at key
  have h11 : N one one one := by
    by_contra hc
    rw [if_neg fun h => hc h.1, (hT one a a ha').2.2, mul_one] at key
    exact mul_ne_zero h0 h0 key
  rw [if_pos ⟨h11, ha⟩, (hT one a a ha').2.2, (hT one a a ha').2.1, (hT a one a ha).1, mul_one,
    one_mul, mul_one] at key
  exact mul_right_cancel₀ h0 (key.trans (one_mul _).symm)

/-- For unitary F-symbols that satisfy the triangle equations, the exchange of a label with the
vacuum on its left is trivial (Kitaev's (210)). -/
theorem exchange_vacuum_left (hU : Unitary N F) (hT : Triangle N F one) (hH : Hexagon N F R)
    (h1 : ∀ x s, N one x s → s = x) {a : M} (ha : N a one a) (ha' : N one a a) :
    R one a a = 1 := by
  have h := exchange_vacuum_mul hU hH h1 ha ha'
  rwa [exchange_vacuum_right hT hH h1 ha ha', mul_one] at h

/-- Kitaev's (214) for fusion spaces of dimension at most one: the topological spin of a label
`a`, times the scalar of the exchange of `a` with its antiparticle on the vacuum channel, is the
phase `d_a * F a ā a a 1 1` of the amplitude of `a`. -/
theorem topologicalSpin_mul_exchange (hP : Pentagon N F) (hU : Unitary N F)
    (hT : Triangle N F one) (hD : Duality N F one dual)
    (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) (hH : Hexagon N F R) (a : M) :
    topologicalSpin N F one dual R a * R a (dual a) one =
      (quantumDim N F one dual a : ℂ) * F a (dual a) a a one one := by
  obtain ⟨haa, hda, ha1, h1a, -⟩ := hD.2 a
  have hd : (quantumDim N F one dual a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (one_le_quantumDim hP hU hD a)).ne'
  have key := sum_star_mul_of_unitary hU (x := a) (y := a) (z := dual a) (u := a) (r₀ := one)
    haa ha1 (fun p => R a (dual a) one * F a a (dual a) a p one * R a a p)
    (fun r => F a (dual a) a a r one * R a r a)
    (fun p hp1 hp2 => hH.2.1 a a (dual a) a p one hp1 hp2 hda ha1)
  have e : ∀ p, (if N a a p ∧ N p (dual a) a then
      star (F a a (dual a) a p one) * (R a (dual a) one * F a a (dual a) a p one * R a a p)
      else 0) =
      R a (dual a) one * (quantumDim N F one dual a : ℂ)⁻¹ *
        ((quantumDim N F one dual a : ℂ)⁻¹ *
          (if N a a p then (quantumDim N F one dual p : ℂ) * R a a p else 0)) := by
    intro p
    by_cases hp : N a a p
    · rw [if_pos ⟨hp, fusion_dual_right hP hU hD hp⟩, if_pos hp,
        show star (F a a (dual a) a p one) *
            (R a (dual a) one * F a a (dual a) a p one * R a a p) =
          R a (dual a) one * (star (F a a (dual a) a p one) * F a a (dual a) a p one) *
            R a a p by ring,
        Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        norm_sq_vacuum_right hP hU hD hp, Complex.ofReal_div, Complex.ofReal_mul]
      field_simp
    · rw [if_neg fun hh => hp hh.1, if_neg hp, mul_zero, mul_zero]
  rw [exchange_vacuum_right hT hH hD.1 ha1 h1a, mul_one, Finset.sum_congr rfl fun p _ => e p,
    ← Finset.mul_sum, ← Finset.mul_sum] at key
  rw [topologicalSpin, if_pos ⟨hP, hU, hT, hD, right_unit_of_exchange hD hR, hR, hH⟩, ← key]
  field_simp

/-- Kitaev's (214) for the clockwise exchange: the complex conjugate of the topological spin of
a label `a` is the phase `d_a * F a ā a a 1 1` of the amplitude of `a` times the scalar of the
exchange of the antiparticle of `a` with `a` on the vacuum channel. -/
theorem star_topologicalSpin (hP : Pentagon N F) (hU : Unitary N F)
    (hT : Triangle N F one) (hD : Duality N F one dual)
    (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) (hH : Hexagon N F R) (a : M) :
    star (topologicalSpin N F one dual R a) =
      (quantumDim N F one dual a : ℂ) * F a (dual a) a a one one * R (dual a) a one := by
  obtain ⟨haa, hda, ha1, h1a, -⟩ := hD.2 a
  have hd : (quantumDim N F one dual a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (one_le_quantumDim hP hU hD a)).ne'
  have hr : R (dual a) a one ≠ 0 := (hH.1 (dual a) a one hda).2
  have key := sum_star_mul_of_unitary hU (x := a) (y := a) (z := dual a) (u := a) (r₀ := one)
    haa ha1 (fun p => (R (dual a) a one)⁻¹ * F a a (dual a) a p one * (R a a p)⁻¹)
    (fun r => F a (dual a) a a r one * (R r a a)⁻¹)
    (fun p hp1 hp2 => hH.2.2 a a (dual a) a p one hp1 hp2 hda ha1)
  have e : ∀ p, (if N a a p ∧ N p (dual a) a then
      star (F a a (dual a) a p one) *
        ((R (dual a) a one)⁻¹ * F a a (dual a) a p one * (R a a p)⁻¹) else 0) =
      (R (dual a) a one)⁻¹ * (quantumDim N F one dual a : ℂ)⁻¹ *
        ((quantumDim N F one dual a : ℂ)⁻¹ *
          (if N a a p then (quantumDim N F one dual p : ℂ) * star (R a a p) else 0)) := by
    intro p
    by_cases hp : N a a p
    · rw [if_pos ⟨hp, fusion_dual_right hP hU hD hp⟩, if_pos hp,
        show star (F a a (dual a) a p one) *
            ((R (dual a) a one)⁻¹ * F a a (dual a) a p one * (R a a p)⁻¹) =
          (R (dual a) a one)⁻¹ * (star (F a a (dual a) a p one) * F a a (dual a) a p one) *
            (R a a p)⁻¹ by ring,
        inv_eq_of_mul_eq_one_left (star_mul_self_of_norm_eq_one (hR a a p hp).2),
        Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        norm_sq_vacuum_right hP hU hD hp, Complex.ofReal_div, Complex.ofReal_mul]
      field_simp
    · rw [if_neg fun hh => hp hh.1, if_neg hp, mul_zero, mul_zero]
  rw [exchange_vacuum_left hU hT hH hD.1 ha1 h1a, inv_one, mul_one,
    Finset.sum_congr rfl fun p _ => e p, ← Finset.mul_sum, ← Finset.mul_sum] at key
  have hs : star (topologicalSpin N F one dual R a) =
      (quantumDim N F one dual a : ℂ)⁻¹ *
        ∑ p, if N a a p then (quantumDim N F one dual p : ℂ) * star (R a a p) else 0 := by
    rw [topologicalSpin, if_pos ⟨hP, hU, hT, hD, right_unit_of_exchange hD hR, hR, hH⟩,
      star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [apply_ite (starRingEnd ℂ), map_mul, Complex.conj_ofReal, map_zero]
  rw [hs, ← key]
  field_simp

/-- The phase `d_a * F a ā a a 1 1` of the amplitude of a label `a` has absolute value `1`. -/
theorem norm_quantumDim_mul_amplitude (hP : Pentagon N F) (hU : Unitary N F)
    (hD : Duality N F one dual) (a : M) :
    ‖(quantumDim N F one dual a : ℂ) * F a (dual a) a a one one‖ = 1 := by
  rw [norm_mul, Complex.norm_real, quantumDim_eq hP hU hD, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (hD.2 a).2.2.2.2)]

/-- The topological spin of a label has absolute value `1` (Kitaev's (213)). -/
theorem norm_topologicalSpin (hP : Pentagon N F) (hU : Unitary N F)
    (hT : Triangle N F one) (hD : Duality N F one dual)
    (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) (hH : Hexagon N F R) (a : M) :
    ‖topologicalSpin N F one dual R a‖ = 1 := by
  have h := congrArg norm (topologicalSpin_mul_exchange hP hU hT hD hR hH a)
  rwa [norm_mul, (hR a (dual a) one (hD.2 a).1).2, mul_one,
    norm_quantumDim_mul_amplitude hP hU hD] at h

/-- A label whose topological spin is not `0`, the value where the data are not a braided
fusion theory with duality, has a topological spin of absolute value `1`. -/
theorem norm_topologicalSpin_of_ne_zero {a : M} (h : topologicalSpin N F one dual R a ≠ 0) :
    ‖topologicalSpin N F one dual R a‖ = 1 := by
  obtain ⟨hP, hU, hT, hD, -, hR, hH⟩ := guard_of_topologicalSpin_ne_zero h
  exact norm_topologicalSpin hP hU hT hD hR hH a

/-- A label and its antiparticle have the same topological spin (Kitaev's (213)). No hypothesis
is needed: where the data are not a braided fusion theory with duality, both spins are `0` by
definition. -/
theorem topologicalSpin_dual (N : M → M → M → Prop) [∀ a b c, Decidable (N a b c)]
    (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M) (R : M → M → M → ℂ) (a : M) :
    topologicalSpin N F one dual R (dual a) = topologicalSpin N F one dual R a := by
  by_cases hg : Pentagon N F ∧ Unitary N F ∧ Triangle N F one ∧ Duality N F one dual ∧
      (∀ x s, N x one s → s = x) ∧ (∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) ∧ Hexagon N F R
  · obtain ⟨hP, hU, hT, hD, -, hR, hH⟩ := hg
    have hda : N (dual a) a one := (hD.2 a).2.1
    have hr : R (dual a) a one ≠ 0 := (hH.1 (dual a) a one hda).2
    have h1 := topologicalSpin_mul_exchange hP hU hT hD hR hH (dual a)
    rw [dual_dual hP hU hD, quantumDim_dual hP hU hD] at h1
    have h2 := congrArg star (star_topologicalSpin hP hU hT hD hR hH a)
    rw [star_star, star_mul', star_mul', amplitude_dual hP hU hT hD a, star_star,
      show star ((quantumDim N F one dual a : ℝ) : ℂ) = (quantumDim N F one dual a : ℂ) from
        Complex.conj_ofReal _,
      ← inv_eq_of_mul_eq_one_left (star_mul_self_of_norm_eq_one (hR (dual a) a one hda).2),
      ← h1, mul_assoc, mul_inv_cancel₀ hr, mul_one] at h2
    exact h2.symm
  · rw [topologicalSpin, if_neg hg, topologicalSpin, if_neg hg]

/-- Kitaev's (215): for a label `a` that is its own antiparticle, the scalar of the exchange of
two particles `a` on the vacuum channel is `θ_a^* κ_a`, the complex conjugate of the topological
spin times the Frobenius–Schur indicator. -/
theorem exchange_self_vacuum (hP : Pentagon N F) (hU : Unitary N F)
    (hT : Triangle N F one) (hD : Duality N F one dual)
    (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) (hH : Hexagon N F R) {a : M}
    (ha : dual a = a) :
    R a a one = star (topologicalSpin N F one dual R a) * frobeniusSchur N F one dual a := by
  have h := topologicalSpin_mul_exchange hP hU hT hD hR hH a
  rw [ha] at h
  rw [frobeniusSchur, if_pos ⟨hP, hU, hT, hD, fun _ _ => eq_of_fusion_vacuum_right hU hD, ha⟩, ← h, ← mul_assoc,
    star_mul_self_of_norm_eq_one (norm_topologicalSpin hP hU hT hD hR hH a), one_mul]

/-- The hexagon equation of `a, b, c̄` with total charge the vacuum, for a vertex `a b → c`: the
exchange of `a` with `b` on the channel `c` and with `c̄` on the channel `b̄` compose to the
exchange of `a` with its antiparticle on the vacuum channel, up to F-symbols of trees with total
charge the vacuum. -/
theorem exchange_rotate (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual)
    (hH : Hexagon N F R) {a b c : M} (h : N a b c) :
    R a (dual c) (dual b) * F b a (dual c) one c (dual b) * R a b c =
      F b (dual c) a one (dual a) (dual b) * R a (dual a) one * F a b (dual c) one c (dual a) := by
  have hca : N (dual c) a (dual b) :=
    fusion_dual_left hP hU hD (fusion_dual_right hP hU hD h)
  have hbc : N b (dual c) (dual a) :=
    fusion_dual_right hP hU hD (fusion_dual_left hP hU hD h)
  have key := hH.2.1 a b (dual c) one c (dual b) h (hD.2 c).1 hca (hD.2 b).1
  rwa [Finset.sum_eq_single (dual a)
    (fun r _ hr => if_neg fun hh => hr (eq_dual_of_fusion_vacuum hP hU hD hh.2))
    (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨hbc, (hD.2 a).1⟩] at key

/-- The double exchange of two labels `a`, `b` on a channel `c`, times the exchange of `c` with
its antiparticle on the vacuum channel, is the product of the exchanges of `a` and of `b` with
their antiparticles on the vacuum channel and the three F-symbols of trees with total charge the
vacuum that rotate the vertex `a b → c` by a third of a turn each. -/
theorem exchange_mul_exchange_mul (hP : Pentagon N F) (hU : Unitary N F)
    (hD : Duality N F one dual) (hH : Hexagon N F R) {a b c : M} (h : N a b c) :
    R a b c * R b a c * R c (dual c) one =
      F a b (dual c) one c (dual a) * F b (dual c) a one (dual a) (dual b) *
        F (dual c) a b one (dual b) c * (R a (dual a) one * R b (dual b) one) := by
  have h' : N b a c := (hH.1 a b c h).1
  have hca : N (dual c) a (dual b) :=
    fusion_dual_left hP hU hD (fusion_dual_right hP hU hD h)
  have hbc : N b (dual c) (dual a) :=
    fusion_dual_right hP hU hD (fusion_dual_left hP hU hD h)
  have hac : N a (dual c) (dual b) :=
    fusion_dual_right hP hU hD (fusion_dual_left hP hU hD h')
  have h1 : R a (dual c) (dual b) ≠ 0 := (hH.1 _ _ _ hac).2
  have h2 : R b (dual c) (dual a) ≠ 0 := (hH.1 _ _ _ hbc).2
  have h3 : R c (dual c) one ≠ 0 := (hH.1 _ _ _ (hD.2 c).1).2
  have hn1 : ‖F b a (dual c) one c (dual b)‖ = 1 :=
    norm_eq_one_of_total_vacuum hP hU hD h' (hD.2 c).1 (hD.2 b).1 hac
  have hn2 : ‖F a b (dual c) one c (dual a)‖ = 1 :=
    norm_eq_one_of_total_vacuum hP hU hD h (hD.2 c).1 (hD.2 a).1 hbc
  have h4 : F b a (dual c) one c (dual b) ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hn1; exact zero_ne_one hn1
  have h5 : F a b (dual c) one c (dual a) ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hn2; exact zero_ne_one hn2
  have e1 := exchange_rotate hP hU hD hH h
  have e2 := exchange_rotate hP hU hD hH h'
  have e3 := hH.2.2 (dual c) a b one (dual b) (dual a) hca (hD.2 b).2.1 hbc (hD.2 a).1
  rw [Finset.sum_eq_single c
    (fun r _ hr => if_neg fun hh => hr (by
      rw [eq_dual_of_fusion_vacuum hP hU hD hh.2, dual_dual hP hU hD]))
    (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨h, (hD.2 c).2.1⟩] at e3
  have e3' : F a (dual c) b one (dual b) (dual a) * R c (dual c) one =
      F a b (dual c) one c (dual a) * F (dual c) a b one (dual b) c *
        (R a (dual c) (dual b) * R b (dual c) (dual a)) := by
    calc F a (dual c) b one (dual b) (dual a) * R c (dual c) one
        = (R b (dual c) (dual a))⁻¹ * F a (dual c) b one (dual b) (dual a) *
            (R a (dual c) (dual b))⁻¹ *
            (R a (dual c) (dual b) * R b (dual c) (dual a) * R c (dual c) one) := by
          field_simp
      _ = F a b (dual c) one c (dual a) * F (dual c) a b one (dual b) c *
            (R a (dual c) (dual b) * R b (dual c) (dual a)) := by
          rw [e3]
          field_simp
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h4) h5)
  linear_combination
    (R b (dual c) (dual a) * F a b (dual c) one c (dual a) * R b a c * R c (dual c) one) * e1 +
    (F b (dual c) a one (dual a) (dual b) * R a (dual a) one * F a b (dual c) one c (dual a) *
      R c (dual c) one) * e2 +
    (F b (dual c) a one (dual a) (dual b) * R a (dual a) one * F a b (dual c) one c (dual a) *
      R b (dual b) one * F b a (dual c) one c (dual b)) * e3'

/-- Kitaev's (216): the effect of moving one particle around another is characterised by the
topological spins. For a vertex `a b → c`, the double exchange of `a` and `b` on the channel `c`
is the scalar `θ_c / (θ_a θ_b)`. -/
theorem exchange_mul_exchange (hP : Pentagon N F) (hU : Unitary N F)
    (hT : Triangle N F one) (hD : Duality N F one dual)
    (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) (hH : Hexagon N F R) {a b c : M}
    (h : N a b c) :
    R b a c * R a b c =
      topologicalSpin N F one dual R c /
        (topologicalSpin N F one dual R a * topologicalSpin N F one dual R b) := by
  have hne : ∀ x, topologicalSpin N F one dual R x ≠ 0 := fun x h0 => by
    have hn := norm_topologicalSpin hP hU hT hD hR hH x
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hk : (quantumDim N F one dual c : ℂ) * F c (dual c) c c one one ≠ 0 := fun h0 => by
    have hn := norm_quantumDim_mul_amplitude hP hU hD c
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have e := exchange_mul_exchange_mul hP hU hD hH h
  have ta := topologicalSpin_mul_exchange hP hU hT hD hR hH a
  have tb := topologicalSpin_mul_exchange hP hU hT hD hR hH b
  have tc := topologicalSpin_mul_exchange hP hU hT hD hR hH c
  have pv := pivotal hP hU hT hD h
  rw [eq_div_iff (mul_ne_zero (hne a) (hne b))]
  apply mul_right_cancel₀ hk
  linear_combination
    (-(R a b c * R b a c * topologicalSpin N F one dual R a *
      topologicalSpin N F one dual R b)) * tc +
    (topologicalSpin N F one dual R a * topologicalSpin N F one dual R b *
      topologicalSpin N F one dual R c) * e +
    (topologicalSpin N F one dual R c * (F a b (dual c) one c (dual a) *
      F b (dual c) a one (dual a) (dual b) * F (dual c) a b one (dual b) c) *
      topologicalSpin N F one dual R b * R b (dual b) one) * ta +
    (topologicalSpin N F one dual R c * (F a b (dual c) one c (dual a) *
      F b (dual c) a one (dual a) (dual b) * F (dual c) a b one (dual b) c) *
      ((quantumDim N F one dual a : ℂ) * F a (dual a) a a one one)) * tb +
    topologicalSpin N F one dual R c * pv

end Anyon
