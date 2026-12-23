import Canon.AlgebraicGeometry.GromovWitten.Localization.Sanity
import Canon.Lemmas.GromovWitten.VirtualClass.ConifoldClass
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldInvariant
import Canon.Lemmas.StatementNotions.GromovWitten.DoubleCovers
import Canon.Lemmas.StatementNotions.GromovWitten.OneEdge
import Canon.StatementNotions.VirtualClass.Sanity

/-!
# The invariants of the resolved conifold: values

The number does not depend on the torus. With a good choice only the covers with one ramified line
contribute, which gives the formula of Faber and Pandharipande. In genus zero the invariants are
the numbers of Aspinwall and Morrison. In every genus the number is the integral for the weights
of Faber and Pandharipande, of any size, and in degree one an integral over the curves at the two
fixed points. The other tests in every genus suppose that the Hodge integrals are the numbers that
the recursions of Witten, Kontsevich and Mumford give, which is free up to genus one.
-/

noncomputable section

open Finset GromovWitten MvPolynomial FurtherNotions
open scoped Nat

namespace StatementNotions.GromovWitten.MultipleCoverSanity

/-! ### The torus does not matter -/

/-- **Every torus gives the same number** that fixes the volume form of the threefold and acts with
weight `t ≠ 0` on the line. -/
theorem conifoldInvariant_eq_integral {g : ℕ} (H : HasHodgeNumbers g) {d : ℕ} (hd : 0 < d)
    {t a b : ℂ} (ht : t ≠ 0) (h : t + a + b = 0) :
    conifoldInvariant g d = virtualIntegral t g d a b := by
  rw [conifoldInvariant_eq H hd, virtualIntegral_eq_conifoldSum ht g hd, conifoldSum_eq H hd ht h,
    eq_ratCast]

/-- Up to genus one nothing is supposed. -/
theorem conifoldInvariant_eq_integral_of_le_one {g : ℕ} (hg : g ≤ 1) {d : ℕ} (hd : 0 < d)
    {t a b : ℂ} (ht : t ≠ 0) (h : t + a + b = 0) :
    conifoldInvariant g d = virtualIntegral t g d a b :=
  conifoldInvariant_eq_integral (hasHodgeNumbers_one.mono hg) hd ht h

/-- **In every genus** nothing is supposed if the torus acts at each of the two fixed points with
the weight zero on one of the two summands. -/
theorem conifoldInvariant_eq_integral_of_zero_weight (g : ℕ) {d : ℕ} (hd : 0 < d) {t : ℂ}
    (ht : t ≠ 0) : conifoldInvariant g d = virtualIntegral t g d 0 (-t) ∧
      conifoldInvariant g d = virtualIntegral t g d (-t) 0 := by
  have h {s : ℂ} (hs : s ≠ 0) : conifoldInvariant g d = virtualIntegral s g d 0 (-s) := by
    rw [ratCast_conifoldInvariant_eq_virtualIntegral,
      ← VirtualClassSanity.integral_smul hs 1 g hd 0 (-1), mul_one, mul_zero, mul_neg_one]
  refine ⟨h ht, (h (neg_ne_zero.2 ht)).trans ?_⟩
  rw [← VirtualClassSanity.integral_exchange (-t) g hd, neg_neg, zero_add, add_neg_cancel]

/-- **The definition of Fang and Zong** for their torus, which acts on the two summands with the
weights `p v` and `q v` at one of the fixed points: the integral over the stable maps that it fixes.
-/
theorem conifoldInvariant_eq_fixedIntegral {g : ℕ} (H : HasHodgeNumbers g) {d : ℕ} (hd : 0 < d)
    {p q v : ℂ} (h : (p + q) * v ≠ 0) :
    conifoldInvariant g d =
      resolvedConifold.fixedIntegral ![p * v, q * v, 0] g (conifoldClass d) ![] ![] := by
  rw [conifoldInvariant_eq_integral H hd (neg_ne_zero.2 h) (a := p * v) (b := q * v) (by ring)]
  refine (VirtualClassSanity.integral_fangZong h g d).2.trans ?_
  congr 1 <;> exact Subsingleton.elim _ _

/-- **The equivariant invariant of the threefold is a constant**, and it is that number. -/
theorem gwInvariant_eq_iff {g : ℕ} (H : HasHodgeNumbers g) {d : ℕ} (hd : 0 < d) (q : ℚ) :
    resolvedConifold.gwInvariant g (conifoldClass d) = q ↔ conifoldInvariant g d = q := by
  rw [← ratCast_conifoldInvariant H hd]
  exact Rat.cast_inj

/-! ### Values -/

/-- A rational curve covered `d` times counts `1 / d ^ 3`. -/
theorem conifoldInvariant_genus_zero {d : ℕ} (hd : 0 < d) :
    conifoldInvariant 0 d = 1 / (d : ℚ) ^ 3 := by
  rw [conifoldInvariant_eq (hasHodgeNumbers_one.mono zero_le_one) hd,
    GopakumarVafa.conifoldNumber_zero]

/-- Elliptic curves cover the zero section with count `1 / (12 d)`. -/
theorem conifoldInvariant_genus_one {d : ℕ} (hd : 0 < d) :
    conifoldInvariant 1 d = 1 / (12 * (d : ℚ)) := by
  rw [conifoldInvariant_eq hasHodgeNumbers_one hd, GopakumarVafa.conifoldNumber_of_pos one_ne_zero]
  norm_num [bernoulli_two, zpow_neg]
  ring

/-- In genus two the count is `d / 240`. -/
theorem conifoldInvariant_genus_two (H : HasHodgeNumbers 2) {d : ℕ} (hd : 0 < d) :
    conifoldInvariant 2 d = (d : ℚ) / 240 := by
  rw [conifoldInvariant_eq H hd, GopakumarVafa.conifoldNumber_of_pos two_ne_zero,
    bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  norm_num [Nat.factorial]
  ring

/-- From genus two on, the count is `d ^ (2 g - 3) / (2 g - 3)!` times the absolute value of the
Euler characteristic `B_{2g} / (2 g (2 g - 2))` of the moduli space of curves. -/
theorem conifoldInvariant_of_two_le {g d : ℕ} (H : HasHodgeNumbers g) (hg : 2 ≤ g) (hd : 0 < d) :
    conifoldInvariant g d = |bernoulli (2 * g)| * (d : ℚ) ^ (2 * g - 3) / (2 * g * (2 * g - 2)!) ∧
      conifoldInvariant g d = |bernoulli (2 * g) / (2 * g * (2 * g - 2))| *
        ((d : ℚ) ^ (2 * g - 3) / (2 * g - 3)!) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hg
  have h : conifoldInvariant (2 + n) d = |bernoulli (2 * (2 + n))| * (d : ℚ) ^ (2 * (2 + n) - 3) /
      (2 * (2 + n : ℕ) * (2 * (2 + n) - 2)!) := by
    rw [conifoldInvariant_eq H hd, GopakumarVafa.conifoldNumber_of_pos (by omega),
      ← zpow_natCast, Nat.cast_sub (by omega)]
    push_cast
    rfl
  have h' : (2 * (2 + n : ℕ) * (2 * (2 + n : ℕ) - 2) : ℚ) = 2 * (2 + n) * (2 * n + 2) := by
    push_cast
    ring
  refine ⟨h, h.trans ?_⟩
  rw [show 2 * (2 + n) - 2 = 2 * n + 1 + 1 by omega, show 2 * (2 + n) - 3 = 2 * n + 1 by omega,
    Nat.factorial_succ, h', abs_div,
    abs_of_pos (a := (2 * (2 + n) * (2 * n + 2) : ℚ)) (by positivity)]
  push_cast
  field_simp
  ring

/-! ### The formula of Faber and Pandharipande -/

/-- **The formula of Faber and Pandharipande**: `N_{g,d} = d ^ (2 g - 3) ∑ b_h b_k`, the sum over
the genera `h + k = g` of the curves at the two fixed points. -/
theorem conifoldInvariant_eq_sum {g : ℕ} (H : HasHodgeNumbers g) {d : ℕ} (hd : 0 < d) :
    conifoldInvariant g d = (d : ℚ) ^ (2 * (g : ℤ) - 3) *
      ∑ p ∈ antidiagonal g, topLambdaIntegral p.1 * topLambdaIntegral p.2 :=
  GromovWitten.conifoldInvariant_eq_sum H hd

/-! ### The virtual class -/

attribute [local instance] StableMappingClass.Recon.nonzeroSeqAction VirtualClass.scalarAction in
/-- **The number is an integral over the virtual class** of the space of all stable maps `f` of
genus `g` and degree `d > 0` to the line.  There is exactly one virtual class `c`, and `r` is the
virtual dimension `2 g - 2 + 2 d`.  The spaces `H¹(C, f^*(O(-1) ⊕ O(-1)))` form a bundle of rank
`r`.  It has Chern classes `k`, and the integral of its Euler class `k r` is the number. -/
theorem conifoldInvariant_eq_virtualClass {g d r : ℕ} (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) :
    (∃! c : FixedMaps.MapCohomology g d →ₗ[ℂ] _, FixedMaps.IsVirtualClass hd c) ∧
      (∃ k, IsChernClasses (FixedMaps.conifoldObstruction g hd ![0, -1]) r k) ∧
        ∀ c k, FixedMaps.IsVirtualClass hd c →
          IsChernClasses (FixedMaps.conifoldObstruction g hd ![0, -1]) r k →
          c (k r) = LaurentPolynomial.C (conifoldInvariant g d : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := FixedMaps.virtualIntegral_eq_integral hd hr ![0, -1]
  refine ⟨h1, h2, fun c k hc hk => (h3 c k hc hk).trans (congrArg _ ?_)⟩
  rw [ratCast_conifoldInvariant_eq_virtualIntegral]
  simp

attribute [local instance] StableMappingClass.Recon.nonzeroSeqAction VirtualClass.scalarAction in
/-- **In ordinary homology** the cap product of the virtual class with this Euler class is a class
`c₀` of dimension zero on the space of all stable maps, and the number is its degree. -/
theorem conifoldInvariant_eq_degree {g d r : ℕ} (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) {c k}
    (hc : FixedMaps.IsVirtualClass (g := g) hd c)
    (hk : IsChernClasses (FixedMaps.conifoldObstruction g hd ![0, -1]) r k) :
    ∃ c₀ : ComplexCohomology (FixedMaps.StableMap.SmallModuli g 0 d) →ₗ[ℂ] ℂ,
      (∀ x, c₀ (FixedMaps.ordinaryRestriction g d x) = (c (x * k r)).coeff 0) ∧
        c₀ 1 = conifoldInvariant g d := by
  obtain ⟨c₀, h, h1⟩ := FixedMaps.exists_conifoldClass hr hc hk
  refine ⟨c₀, h, h1.trans ?_⟩
  rw [ratCast_conifoldInvariant_eq_virtualIntegral]
  simp

/-! ### Integrals over spaces of stable maps -/

/-- **In genus one and degree one** the stable maps form the space `M̄_{1,1} × ℙ¹`, and the
invariant is the integral of the Euler class of `R¹π_* f^* (O(-1) ⊕ O(-1))` over it. -/
theorem conifoldInvariant_ellipticMaps : (conifoldInvariant 1 1 : ℂ) =
    FurtherTheory.DeligneMumford.productIntegral ![1, 0] ![1, 4] (EllipticMaps.chernClass ^ 2).1 :=
  conifoldInvariant_eq_productIntegral

/-- **In genus zero and degree two** the stable maps are the double covers of the line.  Their space
has the coordinates `ℙ¹ × ℙ¹`, the branch points, which have two numberings, and each of them has
two automorphisms. -/
theorem conifoldInvariant_doubleCovers : (conifoldInvariant 0 2 : ℂ) =
    FurtherTheory.DeligneMumford.productIntegral ![0, 0] ![4, 4]
      (DoubleCovers.chernClass ^ 2).1 / 4 :=
  conifoldInvariant_eq_doubleCovers

/-! ### The default value -/

/-- In degree `0`, which is not meant, the value is the default `0`. -/
theorem conifoldInvariant_degree_zero (g : ℕ) : conifoldInvariant g 0 = 0 :=
  Rat.cast_injective (α := ℂ) <| by
    rw [ratCast_conifoldInvariant_eq_virtualIntegral,
      VirtualClassSanity.integral_constant_of_weight_zero, Rat.cast_zero]

end StatementNotions.GromovWitten.MultipleCoverSanity

end
