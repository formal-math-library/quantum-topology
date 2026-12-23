/-
Tests for oriented skein triples of links of the 3-sphere.
-/
import Canon.Diagram.LinkSkein.Sanity
import Canon.Homfly.Polynomial
import Canon.Knot.OrientedSkeinTriple
import Canon.Lemmas.Homfly.SkeinTripleValues
import Canon.Lemmas.Knot.OrientedSkeinTriple
import Canon.Lemmas.SkeinInduction.KinkBall
import Mathlib.Tactic.LinearCombination

/-!
# Tests for oriented skein triples of links of the 3-sphere

A skein triple in standard position is an oriented skein triple, and the parametrizations of the
three links do not matter: their components may be renumbered and reparametrized in their own
directions.  The curl gives the first example, two unknots and the trivial link with two
components.  The HOMFLY polynomial satisfies its skein relation `l⁻¹ P(L₊) - l P(L₋) = m P(L₀)`
on every oriented skein triple; with it one sees that some crossing change changes the link, that
the two crossings of a triple cannot be exchanged in general, and that three unknots, or two
unknots and the Hopf link, do not form an oriented skein triple.  The links `L₊` and `L₋` of a
triple never have the same image.  An oriented skein triple is a skein triple of links through
diagrams (`Diagram.IsLinkSkeinTriple`); hence the smoothing of a knot has two components, and the
linking number of `L₊` is that of `L₋` or one more, and one more in some triple.

In the statements `l` is `C (T 1)`, its inverse is `C (T (-1))`, and `m` is `T 1`.
-/

namespace Knot.OrientedSkeinTripleSanity

open scoped Manifold

open Knot LaurentPolynomial Homfly

/-! ### Standard position, and the parametrizations of the three links -/

/-- A skein triple in standard position, for the standard orientation of the 3-sphere, is an
oriented skein triple. -/
theorem isOrientedSkeinTriple_of_isSkeinTriple {n m : ℕ}
    {Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0) :
    IsOrientedSkeinTriple Kp Km K0 :=
  ⟨Kp, Km, Link.IsReparametrization.refl Kp, Link.IsReparametrization.refl Km, h⟩

/-- The three links of an oriented skein triple enter as oriented links: each may be replaced by
the same oriented link with another parametrization. -/
theorem isOrientedSkeinTriple_congr {n m : ℕ}
    {Kp Km Kp' Km' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K0 K0' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsOrientedSkeinTriple Kp Km K0) (hp : Kp.IsReparametrization Kp')
    (hm : Km.IsReparametrization Km') (h0 : K0.IsReparametrization K0') :
    IsOrientedSkeinTriple Kp' Km' K0' :=
  h.congr hp hm h0

/-- The numbering of the components does not matter: the components of each of the three links
may be renumbered, each link in its own way. -/
theorem isOrientedSkeinTriple_reindex {n m : ℕ}
    {Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsOrientedSkeinTriple Kp Km K0) (σ τ : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin m)) :
    IsOrientedSkeinTriple (Kp.reindex σ) (Km.reindex τ) (K0.reindex ρ) :=
  h.congr (Link.isReparametrization_reindex Kp σ) (Link.isReparametrization_reindex Km τ)
    (Link.isReparametrization_reindex K0 ρ)

/-- The links of an oriented skein triple are not empty. -/
theorem isOrientedSkeinTriple_pos {n m : ℕ}
    {Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsOrientedSkeinTriple Kp Km K0) : 0 < n ∧ 0 < m := by
  obtain ⟨Kp', Km', -, -, hT⟩ := h
  have hm := hT.pos
  obtain ⟨φ, -, ⟨i, -⟩, -⟩ := hT
  exact ⟨i.pos, hm⟩

/-! ### The curl -/

/-- **The curl.**  For every `n` there is an oriented skein triple `(L₊, L₋, L₀)` in which `L₊`
and `L₋` are isotopic to the trivial link with `n + 1` components and `L₀` is isotopic to the
trivial link with `n + 2` components: a curl in one component, with a positive or a negative
crossing, and its smoothing, which splits a circle off.  For `n = 0` these are two unknots and
the trivial link with two components. -/
theorem exists_isOrientedSkeinTriple_unlink (n : ℕ) :
    ∃ (Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 2)),
      IsOrientedSkeinTriple Kp Km K0 ∧ Kp.IsotopicB (unlink (n + 1)).toSphere ∧
        Km.IsotopicB (unlink (n + 1)).toSphere ∧ K0.IsotopicB (unlink (n + 2)).toSphere := by
  obtain ⟨Kp, Km, K0, hT, hp, hm, h0⟩ := exists_isSkeinTriple_unlink_ball n
  exact ⟨Kp.toSphere, Km.toSphere, K0.toSphere, isOrientedSkeinTriple_of_isSkeinTriple hT.toSphere,
    Link.isotopic_toSphere_iff.2 hp, Link.isotopic_toSphere_iff.2 hm,
    Link.isotopic_toSphere_iff.2 h0⟩

/-! ### The skein relation of the HOMFLY polynomial -/

/-- **The skein relation of the HOMFLY polynomial** holds on every oriented skein triple:
`l⁻¹ P(L₊) - l P(L₋) = m P(L₀)`. -/
theorem polynomial_skein {n m : ℕ}
    {Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    {K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ}
    (h : IsOrientedSkeinTriple Kp Km K0) :
    C (T (-1)) * polynomial Kp - C (T 1) * polynomial Km = T 1 * polynomial K0 := by
  obtain ⟨Kp', Km', hp, hm, hT⟩ := h
  rw [polynomial_eq_of_equivalent hp.equivalent, polynomial_eq_of_equivalent hm.equivalent]
  exact polynomial_skein_ball hT

/-- **A crossing change that changes the link.**  There is an oriented skein triple whose links
`L₊` and `L₋` have different HOMFLY polynomials, so that they are not equivalent. -/
theorem exists_isOrientedSkeinTriple_polynomial_ne :
    ∃ (n m : ℕ) (Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)),
      IsOrientedSkeinTriple Kp Km K0 ∧ polynomial Kp ≠ polynomial Km ∧ ¬ Kp.Equivalent Km := by
  obtain ⟨n, m, Kp, Km, K0, hT, hne⟩ := exists_isSkeinTriple_polynomial_ne
  exact ⟨n, m, Kp, Km, K0, isOrientedSkeinTriple_of_isSkeinTriple hT, hne,
    fun h => hne (polynomial_eq_of_equivalent h)⟩

/-! ### Skein triples through diagrams -/

/-- An oriented skein triple is a skein triple of links through diagrams
(`Diagram.IsLinkSkeinTriple`): the three links have diagrams that are the same outside one
crossing, which is positive in the diagram of `L₊`, changed in that of `L₋` and smoothed along
the orientation in that of `L₀`. -/
theorem isLinkSkeinTriple_of_isOrientedSkeinTriple {n m : ℕ}
    {Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsOrientedSkeinTriple Kp Km K0) : Diagram.IsLinkSkeinTriple Kp Km K0 := by
  obtain ⟨Kp', Km', hp, hm, hT⟩ := h
  exact Diagram.LinkSkeinSanity.isLinkSkeinTriple_of_equivalent hT.isLinkSkeinTriple
    hp.equivalent.symm hm.equivalent.symm (Link.Equivalent.refl K0)

/-- In an oriented skein triple of knots the smoothing has two components. -/
theorem eq_two_of_isOrientedSkeinTriple_knot {m : ℕ}
    {Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsOrientedSkeinTriple Kp Km K0) : m = 2 :=
  Diagram.LinkSkeinSanity.eq_two_of_isLinkSkeinTriple_knot
    (isLinkSkeinTriple_of_isOrientedSkeinTriple h)

/-- **Linking numbers.**  In an oriented skein triple of links of `ℝ³`, seen in the 3-sphere, the
total linking number of `L₊` is that of `L₋` or one more: the crossing is positive in `L₊`, and
it counts in the linking number when its two strands lie on different components. -/
theorem totalLinkingNumber_sub_of_isOrientedSkeinTriple {n m : ℕ}
    {Lp Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsOrientedSkeinTriple Lp.toSphere Lm.toSphere K0) :
    Lp.totalLinkingNumber - Lm.totalLinkingNumber = 0 ∨
      Lp.totalLinkingNumber - Lm.totalLinkingNumber = 1 :=
  Diagram.LinkSkeinSanity.totalLinkingNumber_sub_of_isLinkSkeinTriple
    (isLinkSkeinTriple_of_isOrientedSkeinTriple h)

/-- **A crossing between two components.**  There is an oriented skein triple of links of `ℝ³`,
seen in the 3-sphere, in which the total linking number of `L₊` is one more than that of `L₋`:
a crossing whose two strands lie on different components, positive in `L₊`.  Otherwise every
crossing change would keep the total linking number, which is `0` on the trivial links and `-1`
on the Hopf link `Knot.hopfLink`. -/
theorem exists_isOrientedSkeinTriple_totalLinkingNumber :
    ∃ (n m : ℕ) (Lp Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1))
      (K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)),
      IsOrientedSkeinTriple Lp.toSphere Lm.toSphere K0 ∧
        Lp.totalLinkingNumber = Lm.totalLinkingNumber + 1 := by
  by_contra hcon
  have hall : ∀ (n m : ℕ) (Lp Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1))
      (L0 : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp Lm L0 →
        Lp.totalLinkingNumber = Lm.totalLinkingNumber := fun n m Lp Lm L0 hT => by
    have hO := isOrientedSkeinTriple_of_isSkeinTriple hT.toSphere
    rcases totalLinkingNumber_sub_of_isOrientedSkeinTriple hO with h | h
    · exact sub_eq_zero.1 h
    · exact absurd ⟨n, m, Lp, Lm, L0.toSphere, hO, eq_add_of_sub_eq' h⟩ hcon
  have key := skein_induction_ball (Q := fun _ L => L.totalLinkingNumber = 0)
    (fun n L L' hL => by rw [hL.totalLinkingNumber_eq])
    (fun n => by simp [Link.totalLinkingNumber, Link.linkingNumber_unlink])
    (fun n m Lp Lm L0 hT _ => by rw [hall n m Lp Lm L0 hT])
  have h1 := key 1 hopfLink
  rw [Diagram.LinkSkeinSanity.totalLinkingNumber_hopfLink] at h1
  exact absurd h1 (by decide)

/-! ### What is not an oriented skein triple -/

/-- The Hopf link `Knot.hopfLink`, whose linking number is `-1`, and the trivial link with two
components are not the links `L₊` and `L₋` of an oriented skein triple, whatever the third link:
a crossing change from `L₋` to `L₊` does not lower the linking number. -/
theorem not_isOrientedSkeinTriple_hopfLink_unlink {m : ℕ}
    (K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ¬ IsOrientedSkeinTriple hopfLink.toSphere (unlink 2).toSphere K0 := fun h =>
  Diagram.LinkSkeinSanity.not_isLinkSkeinTriple_hopfLink_unlink K0
    (isLinkSkeinTriple_of_isOrientedSkeinTriple h)

/-- The two crossings cannot be exchanged: if `(L₊, L₋, L₀)` is an oriented skein triple and
`L₊`, `L₋` have different HOMFLY polynomials, then `(L₋, L₊, L₀)` is not an oriented skein
triple. -/
theorem not_isOrientedSkeinTriple_swap {n m : ℕ}
    {Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    {K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ}
    (h : IsOrientedSkeinTriple Kp Km K0) (hne : polynomial Kp ≠ polynomial Km) :
    ¬ IsOrientedSkeinTriple Km Kp K0 := by
  intro h'
  have h1 := polynomial_skein h
  have h2 := polynomial_skein h'
  have h3 : (C (T (-1)) + C (T 1)) * (polynomial Kp - polynomial Km) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · have h5 := congrArg laurentEval h4
    simp only [map_add, map_zero, laurentEval_C_T] at h5
    norm_num at h5
  · exact hne (sub_eq_zero.1 h4)

/-- The relation is not symmetric in `L₊` and `L₋`: there is an oriented skein triple
`(L₊, L₋, L₀)` for which `(L₋, L₊, L₀)` is not an oriented skein triple. -/
theorem exists_isOrientedSkeinTriple_not_swap :
    ∃ (n m : ℕ) (Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)),
      IsOrientedSkeinTriple Kp Km K0 ∧ ¬ IsOrientedSkeinTriple Km Kp K0 := by
  obtain ⟨n, m, Kp, Km, K0, hT, hne, -⟩ := exists_isOrientedSkeinTriple_polynomial_ne
  exact ⟨n, m, Kp, Km, K0, hT, not_isOrientedSkeinTriple_swap hT hne⟩

/-- The links `L₊` and `L₋` of an oriented skein triple have different images: a crossing change
moves the link. -/
theorem isOrientedSkeinTriple_carrier_ne {n m : ℕ}
    {Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsOrientedSkeinTriple Kp Km K0) : Kp.carrier ≠ Km.carrier := by
  obtain ⟨Kp', Km', hp, hm, hT⟩ := h
  rw [← hp.carrier_eq, ← hm.carrier_eq]
  exact hT.carrier_ne

/-- A link, the same oriented link with another parametrization, and any third link never form
an oriented skein triple; in particular `(L, L, L₀)` is not one. -/
theorem not_isOrientedSkeinTriple_of_isReparametrization {n m : ℕ}
    {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (h : K.IsReparametrization K') : ¬ IsOrientedSkeinTriple K K' K0 :=
  fun hT => isOrientedSkeinTriple_carrier_ne hT h.carrier_eq.symm

/-- Three unknots do not form an oriented skein triple: the smoothing of a crossing between two
arcs of a knot has two components. -/
theorem not_isOrientedSkeinTriple_unknot :
    ¬ IsOrientedSkeinTriple unknot.toSphere unknot.toSphere unknot.toSphere := by
  intro h
  have h1 := polynomial_skein h
  rw [polynomial_unknot] at h1
  have h2 := congrArg laurentEval h1
  simp only [map_sub, map_mul, map_one, laurentEval_C_T, laurentEval_T] at h2
  norm_num at h2

/-- Two unknots and the Hopf link do not form an oriented skein triple: the smoothing of the
crossing of a curl is a trivial link. -/
theorem not_isOrientedSkeinTriple_unknot_hopfLink :
    ¬ IsOrientedSkeinTriple unknot.toSphere unknot.toSphere hopfLink.toSphere := by
  intro h
  have h1 := polynomial_skein h
  rw [polynomial_unknot] at h1
  have h2 : (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) * polynomial (unlink 2).toSphere =
      C (T (-1)) - C (T 1) := by
    rw [polynomial_unlink_two]
    have hz : (T (-1) : LaurentPolynomial (LaurentPolynomial ℤ)) * T 1 = 1 := by
      rw [← T_add, neg_add_cancel, T_zero]
    rw [map_sub]
    linear_combination (C (T (-1)) - C (T 1)) * hz
  have h3 : (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) * polynomial hopfLink.toSphere =
      T 1 * polynomial (unlink 2).toSphere := by
    rw [h2, ← h1]
    ring
  exact polynomial_hopfLink_ne_unlink_two ((isUnit_T 1).isRegular.left h3)

end Knot.OrientedSkeinTripleSanity
