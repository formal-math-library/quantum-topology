/-
Tests of Kashaev's invariant of a link as the common scalar of the operators of its braids.
-/
import Canon.Kashaev.LinkInvariant
import Canon.Kashaev.OfLink.Sanity

/-!
# Tests of `Kashaev.linkInvariant`

* Well defined: for `N ≥ 1` exactly one number is the scalar of the operators of all braid words
  that present a link (`existsUnique_scalar`), so the default value of the definition is used
  for `N = 0` only; and the scalar can be read off from any one word
  (`eq_linkInvariant_of_smul_oneTangle_eq`).
* The source's form: for a braid word that presents `L` the operator `T(w)` is `⟨L⟩_N` times the
  identity, and the operator left on one strand is `(-s)^e ⟨L⟩_N` times the identity
  (`smul_oneTangle_eq_linkInvariant_smul`, `oneTangle_eq_linkInvariant_smul`).
* The same number as `Kashaev.ofLink`, the invariant taken from the traces of the operators
  (`linkInvariant_eq_ofLink`).
* An invariant of the link up to isotopy in the 3-sphere (`linkInvariant_eq_of_isotopic`), and
  the mirror image has the complex conjugate invariant (`linkInvariant_mirror`).
* Murakami and Murakami's theorem: the invariant is the value of the coloured Jones polynomial
  at `q = exp (2πi/N)` (`linkInvariant_eq_eval₂_coloredJones`).
* Values: `1` on the unknot; `-3` on both trefoils for `N = 2` and the non-real conjugate
  numbers `1 + 6q`, `-5 - 6q` for `N = 3`, so that the invariant tells the trefoil from the
  unknot and from its mirror image; `5` and `13` on the figure-eight knot for `N = 2, 3`, and
  Kashaev's sum for every `N`; `-2i` on a Hopf link for `N = 2`; `0` on two unlinked circles for
  `N ≥ 2`.
* Outside the source's range: for `N = 1` every link has the invariant `1`; for `N = 0` the
  value is the default `0`.
-/

namespace Kashaev

namespace LinkInvariantSanity

open scoped Manifold

open Complex LaurentPolynomial Braid Braid.ClosedBraid YangBaxter OfLinkSanity

variable {k : ℕ}

/-- The number `-s` is not zero. -/
theorem neg_s_ne_zero (N : ℕ) : -s N ≠ 0 :=
  neg_ne_zero.2 (exp_ne_zero _)

/-- Property. For `N ≥ 1` a number `c` is the scalar of the operators `T(w)` of all braid words
`w` that present the link `L` exactly when it is the number `Kashaev.ofLink L N`, which is
taken from the traces of these operators. -/
theorem forall_smul_oneTangle_eq_iff_ofLink_eq {N : ℕ} (hN : N ≠ 0)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)) (c : ℂ) :
    (∀ (m : ℕ) (w : List (Fin (m - 1) × Bool))
        (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)),
        IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀ → L₀.toSphere.IsotopicB L →
          (-s N) ^ (-wordExponent w) • oneTangle (rMatrix N) (rMatrix N)⁻¹ (mu N) m w =
            c • (1 : Matrix (Fin N) (Fin N) ℂ)) ↔ ofLink L N = c := by
  have key : ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool))
      (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)),
      IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀ → L₀.toSphere.IsotopicB L →
        (-s N) ^ (-wordExponent w) • oneTangle (rMatrix N) (rMatrix N)⁻¹ (mu N) m w =
          ofLink L N • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    intro m w L₀ h hL
    rw [oneTangle_eq_ofLink_smul hN w h hL, smul_smul, ← mul_assoc,
      ← zpow_add₀ (neg_s_ne_zero N), neg_add_cancel, zpow_zero, one_mul]
  constructor
  · intro hc
    obtain ⟨m, w, L₀, hw, hL, -⟩ := exists_isClosure_ofLink_eq L N
    have h1 := (key m w L₀ hw hL).symm.trans (hc m w L₀ hw hL)
    have : NeZero N := ⟨hN⟩
    have h2 := congrFun (congrFun h1 0) 0
    simpa using h2
  · rintro rfl m w L₀ hw hL
    exact key m w L₀ hw hL

/-- Property. Well defined: for `N ≥ 1` there is exactly one complex number `c` such that the
operator `T(w)` of every braid word `w` that presents the link `L` is `c` times the identity. -/
theorem existsUnique_scalar {N : ℕ} (hN : N ≠ 0)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)) :
    ∃! c : ℂ, ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool))
      (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)),
      IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀ → L₀.toSphere.IsotopicB L →
        (-s N) ^ (-wordExponent w) • oneTangle (rMatrix N) (rMatrix N)⁻¹ (mu N) m w =
          c • (1 : Matrix (Fin N) (Fin N) ℂ) :=
  ⟨ofLink L N, (forall_smul_oneTangle_eq_iff_ofLink_eq hN L _).2 rfl, fun _ hc =>
    ((forall_smul_oneTangle_eq_iff_ofLink_eq hN L _).1 hc).symm⟩

/-- Property. For `N ≥ 1` the scalar `Kashaev.linkInvariant L N` of the operators is the number
`Kashaev.ofLink L N` that is taken from their traces: the two definitions of Kashaev's invariant
of a link agree. -/
theorem linkInvariant_eq_ofLink {N : ℕ} (hN : N ≠ 0)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)) :
    linkInvariant L N = ofLink L N := by
  have h := existsUnique_scalar hN L
  rw [linkInvariant, dif_pos h]
  exact ((forall_smul_oneTangle_eq_iff_ofLink_eq hN L _).1 h.choose_spec.1).symm

/-- Property. The source's form of the invariant: for `N ≥ 1` and every braid word `w` that
presents `L`, the operator `T(w) = (-s)^{-e} Tr_{2, …, m} (b(w) (1 ⊗ μ_K ⊗ ⋯ ⊗ μ_K))` is
`⟨L⟩_N` times the identity, where `e` is the exponent sum of the word. -/
theorem smul_oneTangle_eq_linkInvariant_smul {N : ℕ} (hN : N ≠ 0)
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)} {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) (h : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (hL : L₀.toSphere.IsotopicB L) :
    (-s N) ^ (-wordExponent w) • oneTangle (rMatrix N) (rMatrix N)⁻¹ (mu N) m w =
      linkInvariant L N • (1 : Matrix (Fin N) (Fin N) ℂ) :=
  (forall_smul_oneTangle_eq_iff_ofLink_eq hN L _).2 (linkInvariant_eq_ofLink hN L).symm m w L₀ h hL

/-- Property. For `N ≥ 1` and every braid word `w` that presents `L`, the operator on `ℂ^N`
that is left when all strands of the word but the first are closed through `μ_K` is
`(-s)^e ⟨L⟩_N` times the identity, where `e` is the exponent sum of the word. -/
theorem oneTangle_eq_linkInvariant_smul {N : ℕ} (hN : N ≠ 0)
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)} {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) (h : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (hL : L₀.toSphere.IsotopicB L) :
    oneTangle (rMatrix N) (rMatrix N)⁻¹ (mu N) m w =
      ((-s N) ^ wordExponent w * linkInvariant L N) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [linkInvariant_eq_ofLink hN L]
  exact oneTangle_eq_ofLink_smul hN w h hL

/-- Property. One braid is enough: for `N ≥ 1`, if the operator `T(w)` of one braid word `w`
that presents `L` is `c` times the identity, then `c` is Kashaev's invariant of `L`. -/
theorem eq_linkInvariant_of_smul_oneTangle_eq {N : ℕ} (hN : N ≠ 0)
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)} {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) (h : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (hL : L₀.toSphere.IsotopicB L) {c : ℂ}
    (hc : (-s N) ^ (-wordExponent w) • oneTangle (rMatrix N) (rMatrix N)⁻¹ (mu N) m w =
      c • (1 : Matrix (Fin N) (Fin N) ℂ)) :
    c = linkInvariant L N := by
  have h1 := hc.symm.trans (smul_oneTangle_eq_linkInvariant_smul hN w h hL)
  have : NeZero N := ⟨hN⟩
  have h2 := congrFun (congrFun h1 0) 0
  simpa using h2

/-- Value. For `N = 1`, outside the range `N ≥ 2` of the source, every link has the invariant
`1`. -/
theorem linkInvariant_one
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)) :
    linkInvariant L 1 = 1 := by
  rw [linkInvariant_eq_ofLink one_ne_zero, ofLink_one]

/-- The default. For `N = 0`, outside the range `N ≥ 2` of the source, the operators act on the
zero space, every number is their scalar, and the value is the default `0`. -/
theorem linkInvariant_zero
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)) :
    linkInvariant L 0 = 0 := by
  rw [linkInvariant, dif_neg]
  rintro ⟨c, -, hc⟩
  have h0 := hc 0 fun _ _ _ _ _ => Subsingleton.elim _ _
  have h1 := hc 1 fun _ _ _ _ _ => Subsingleton.elim _ _
  exact zero_ne_one (h0.trans h1.symm)

/-- Property. Links that are isotopic in the 3-sphere have the same Kashaev invariant. -/
theorem linkInvariant_eq_of_isotopic
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    (h : L.IsotopicB L') (N : ℕ) : linkInvariant L N = linkInvariant L' N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [linkInvariant_zero, linkInvariant_zero]
  · rw [linkInvariant_eq_ofLink hN.ne', linkInvariant_eq_ofLink hN.ne',
      ofLink_eq_of_isotopic h]

/-- Property. The mirror image of a link of `ℝ³` has, in the 3-sphere, the complex conjugate
Kashaev invariant. -/
theorem linkInvariant_mirror (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)) (N : ℕ) :
    linkInvariant L₀.mirror.toSphere N = starRingEnd ℂ (linkInvariant L₀.toSphere N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [linkInvariant_zero, linkInvariant_zero, map_zero]
  · rw [linkInvariant_eq_ofLink hN.ne', linkInvariant_eq_ofLink hN.ne', ofLink_mirror]

/-- Property (Murakami and Murakami, Theorem 4.9). For `N ≥ 1`, Kashaev's invariant of a link is
the value of the coloured Jones polynomial of the link for the colour `N` at
`T = exp (2πi/(4N))`, that is at `q = T⁴ = exp (2πi/N)`. -/
theorem linkInvariant_eq_eval₂_coloredJones {N : ℕ} (hN : N ≠ 0)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)) :
    linkInvariant L N =
      eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (exp (2 * Real.pi * I / N / 4)) (exp_ne_zero _))
        (ColoredJones.ofLink L N) := by
  rw [linkInvariant_eq_ofLink hN, ofLink_eq_eval₂_coloredJones hN L]

/-- Value. The unknot has Kashaev invariant `1` for every `N ≥ 1`. -/
theorem linkInvariant_unknot {N : ℕ} (hN : N ≠ 0) :
    linkInvariant Knot.unknot.toSphere N = 1 := by
  rw [linkInvariant_eq_ofLink hN, ofLink_unknot hN]

/-- Value. For `N = 2` both trefoils have the invariant `-3`: the value of the Jones polynomial
at `-1`. -/
theorem linkInvariant_trefoil_two :
    linkInvariant Knot.rightTrefoil.toSphere 2 = -3 ∧
      linkInvariant Knot.leftTrefoil.toSphere 2 = -3 := by
  rw [linkInvariant_eq_ofLink two_ne_zero, linkInvariant_eq_ofLink two_ne_zero]
  exact ⟨ofLink_rightTrefoil_two, ofLink_leftTrefoil_two⟩

/-- Value. For `N = 3` the right-handed trefoil has the invariant `1 + 6q` and the left-handed
trefoil the invariant `-5 - 6q`, where `q = exp (2πi/3)` is the square of `s = exp (πi/3)`. -/
theorem linkInvariant_trefoil_three :
    linkInvariant Knot.rightTrefoil.toSphere 3 = 1 + 6 * s 3 ^ 2 ∧
      linkInvariant Knot.leftTrefoil.toSphere 3 = -5 - 6 * s 3 ^ 2 := by
  rw [linkInvariant_eq_ofLink three_ne_zero, linkInvariant_eq_ofLink three_ne_zero]
  exact ⟨ofLink_rightTrefoil_three, ofLink_leftTrefoil_three⟩

/-- Non-example. Kashaev's invariant tells the right-handed trefoil from the unknot for `N = 2`
and from the left-handed trefoil for `N = 3`: it is no constant, and it sees the orientation of
space. -/
theorem linkInvariant_rightTrefoil_ne :
    linkInvariant Knot.rightTrefoil.toSphere 2 ≠ linkInvariant Knot.unknot.toSphere 2 ∧
      linkInvariant Knot.rightTrefoil.toSphere 3 ≠ linkInvariant Knot.leftTrefoil.toSphere 3 := by
  rw [linkInvariant_eq_ofLink two_ne_zero, linkInvariant_eq_ofLink two_ne_zero,
    linkInvariant_eq_ofLink three_ne_zero, linkInvariant_eq_ofLink three_ne_zero]
  exact ofLink_rightTrefoil_ne

/-- Value. The figure-eight knot has the invariant `5` for `N = 2` and `13` for `N = 3`. -/
theorem linkInvariant_figureEight_two_three :
    linkInvariant Knot.figureEight.toSphere 2 = 5 ∧
      linkInvariant Knot.figureEight.toSphere 3 = 13 := by
  rw [linkInvariant_eq_ofLink two_ne_zero, linkInvariant_eq_ofLink three_ne_zero]
  exact ofLink_figureEight_two_three

/-- Value. The figure-eight knot has, for every `N ≥ 1`, Kashaev's sum
`∑_{k < N} ∏_{i = 1}^{k} |1 - q^i|²` with `q = exp (2πi/N)`. -/
theorem linkInvariant_figureEight {N : ℕ} (hN : N ≠ 0) :
    linkInvariant Knot.figureEight.toSphere N =
      ∑ k ∈ Finset.range N, ∏ i ∈ Finset.range k,
        ((normSq (1 - exp (2 * Real.pi * I / N) ^ (i + 1)) : ℝ) : ℂ) := by
  rw [linkInvariant_eq_ofLink hN, ofLink_figureEight hN]

/-- Example. A Hopf link, the closed braid of the word `σ₀²` on two strands, has the invariant
`-2i` for `N = 2`. -/
theorem linkInvariant_hopf_two (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)
    (h : IsClosedBraid ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) L₀) :
    linkInvariant L₀.toSphere 2 = -2 * I := by
  rw [linkInvariant_eq_ofLink two_ne_zero, ofLink_hopf_two.2 L₀ h]

/-- Example. Two unlinked circles, the closed braid of the empty word on two strands, have the
invariant `0` for every `N ≥ 2`: Kashaev's invariant vanishes on a split link. -/
theorem linkInvariant_unlink {N : ℕ} (hN : 2 ≤ N)
    (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)
    (h : IsClosedBraid ([] : List (Fin (2 - 1) × Bool)) L₀) :
    linkInvariant L₀.toSphere N = 0 := by
  rw [linkInvariant_eq_ofLink (by omega), (ofLink_unlink hN).2 L₀ h]

end LinkInvariantSanity

end Kashaev
