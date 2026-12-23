/-
Tests of the Jones polynomial of a link.
-/
import Canon.Knot.JonesPolynomial
import Canon.Knot.FigureEight
import Canon.Diagram.Presents.Sanity
import Canon.Lemmas.LinkPoly.JonesBridge
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.JonesUnique

/-!
# Tests of the Jones polynomial of a link

* The diagram used in the definition does not matter: the Jones polynomial of a link is the Jones
  polynomial of every oriented diagram of the link, and for a diagram with writhe `w` and Kauffman
  bracket `⟨D⟩` it is `(-A ^ 2 - A ^ (-2))⁻¹ (-A ^ 3) ^ (-w) ⟨D⟩` with `t ^ (1 / 2) = A ^ (-2)`.
* It is an invariant of oriented links: of isotopy in `ℝ³`, of isotopy in the 3-sphere, of the
  numbering of the components and of the reversal of all components; the mirror image has the
  polynomial with `t` and `t⁻¹` exchanged.
* The skein relation `t⁻¹ V(L₊) - t V(L₋) = (t ^ (1 / 2) - t ^ (-1 / 2)) V(L₀)` for links with
  diagrams that form a skein triple, the value `1` on the unknot, and the uniqueness of an
  invariant with these two properties.
* Values: the trivial links, the two trefoils, the figure-eight knot, the Hopf link and its
  mirror image; the skein relation for the unknot, the left-handed trefoil and the Hopf link.
* What it tells apart: the trefoils from each other and from the unknot, the figure-eight knot
  from the unknot, and the Hopf link from its mirror image and from the trivial link.
-/

namespace Knot

namespace Link

namespace JonesPolynomialSanity

open scoped Manifold

open Diagram LaurentPolynomial

/-! ### The diagram does not matter -/

/-- The Jones polynomial of a link is the Jones polynomial of each of its oriented diagrams: the
diagram chosen in the definition does not matter. -/
theorem jonesPolynomial_eq_jones {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D : PD)
    (o : D.Orientation) (h : D.IsDiagramOf o L) : L.jonesPolynomial = LinkPoly.jones D o :=
  LinkPoly.jones_eq_of_isDiagramOf (PD.exists_isDiagramOf_link L).choose_spec.choose_spec h

/-- A diagram of a link with at least one component has a crossing or a component without
crossings. -/
theorem pos_of_isDiagramOf {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) (D : PD)
    (o : D.Orientation) (h : D.IsDiagramOf o L) : 0 < D.numCrossings ∨ 0 < D.loops := by
  by_contra hc
  have h0 : D.numCrossings = 0 := by omega
  have hl : D.loops = 0 := by omega
  have : IsEmpty D.Dart := by
    unfold PD.Dart PD.Crossing
    rw [h0]
    infer_instance
  have hk := h.numComponents_eq
  unfold PD.numComponentsB at hk
  rw [LinkPoly.KauffmanBracketSanity.numCycles_of_isEmpty, hl] at hk
  omega

/-- The formula for the Jones polynomial.  Let `D` be an oriented diagram of a link `L` with at
least one component, `w` its writhe and `⟨D⟩` its Kauffman bracket, a Laurent polynomial in `A`.
With `A ^ (-2)` substituted for the variable `t ^ (1 / 2)`, the Jones polynomial of `L` times
`-A ^ 2 - A ^ (-2)` is `(-A ^ 3) ^ (-w) * ⟨D⟩`. -/
theorem delta_mul_jonesPolynomial {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1))
    (D : PD) (o : D.Orientation) (h : D.IsDiagramOf o L) :
    (-T 2 - T (-2)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit L.jonesPolynomial =
      (-1) ^ (D.writhe o).natAbs * T (-3 * D.writhe o) * LinkPoly.kauffmanBracket D := by
  rw [jonesPolynomial_eq_jones L D o h]
  exact LinkPoly.JonesSanity.delta_mul_jones D o (pos_of_isDiagramOf L D o h)

/-! ### Invariance -/

/-- Isotopic links have the same Jones polynomial. -/
theorem jonesPolynomial_eq_of_isotopic {n : ℕ} (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (h : L.IsotopicB L') : L.jonesPolynomial = L'.jonesPolynomial := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link L
  rw [jonesPolynomial_eq_jones L D o hD, jonesPolynomial_eq_jones L' D o (hD.of_isotopic h)]

/-- The Jones polynomial does not depend on the numbering of the components: links that are
equivalent as oriented links with unnumbered components have the same Jones polynomial. -/
theorem jonesPolynomial_eq_of_equivalent {n : ℕ}
    (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : L.Equivalent L') :
    L.jonesPolynomial = L'.jonesPolynomial := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link L
  rw [jonesPolynomial_eq_jones L D o hD,
    jonesPolynomial_eq_jones L' D o ((hD.reindex σ).of_isotopic hσ)]

/-- The Jones polynomial of links in `ℝ³` is an invariant of links in the 3-sphere: two links
whose images in the sphere are isotopic there have the same Jones polynomial. -/
theorem jonesPolynomial_eq_of_isotopic_toSphere {n : ℕ}
    (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : L.toSphere.IsotopicB L'.toSphere) :
    L.jonesPolynomial = L'.jonesPolynomial :=
  jonesPolynomial_eq_of_isotopic L L' (Knot.Link.isotopic_toSphere_iff.1 h)

/-- Reversing all components of a link does not change its Jones polynomial. -/
theorem jonesPolynomial_reverse {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.reverse.jonesPolynomial = L.jonesPolynomial := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link L
  obtain ⟨o', ho', hD'⟩ := (PD.PresentsSanity.isDiagramOf_mirror_reverse_reindex D o L hD).2.1
  rw [jonesPolynomial_eq_jones L D o hD, jonesPolynomial_eq_jones L.reverse D o' hD']
  exact LinkPoly.JonesSanity.jones_reverse D o o' ho'

/-- The mirror image of a link has the Jones polynomial with `t` and `t⁻¹` exchanged. -/
theorem jonesPolynomial_mirror {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.mirror.jonesPolynomial = invert L.jonesPolynomial := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link L
  obtain ⟨o', ho', hD'⟩ := (PD.PresentsSanity.isDiagramOf_mirror_reverse_reindex D o L hD).1
  rw [jonesPolynomial_eq_jones L D o hD, jonesPolynomial_eq_jones L.mirror D.mirror o' hD']
  exact LinkPoly.JonesSanity.jones_mirror D o o' fun d => congrFun ho' d

/-! ### The skein relation and uniqueness -/

/-- The Jones polynomial of the unknot is `1`. -/
theorem jonesPolynomial_unknot : unknot.jonesPolynomial = 1 := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link unknot
  rw [jonesPolynomial_eq_jones unknot D o hD]
  exact LinkPoly.jones_eq_one_of_isDiagramOf_unknot hD

/-- The skein relation: if the links `L₊`, `L₋`, `L₀` have oriented diagrams that are the same
outside one crossing, which is positive in the first, negative in the second and smoothed along
the orientation in the third, then
`t⁻¹ V(L₊) - t V(L₋) = (t ^ (1 / 2) - t ^ (-1 / 2)) V(L₀)`. -/
theorem jonesPolynomial_skein {n m : ℕ} (P M Z : Σ D : PD, D.Orientation)
    (hT : PD.IsSkeinTriple P M Z) (Lp Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (L0 : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (hP : P.1.IsDiagramOf P.2 Lp)
    (hM : M.1.IsDiagramOf M.2 Lm) (hZ : Z.1.IsDiagramOf Z.2 L0) :
    T (-2) * Lp.jonesPolynomial - T 2 * Lm.jonesPolynomial =
      (T 1 - T (-1)) * L0.jonesPolynomial := by
  rw [jonesPolynomial_eq_jones Lp P.1 P.2 hP, jonesPolynomial_eq_jones Lm M.1 M.2 hM,
    jonesPolynomial_eq_jones L0 Z.1 Z.2 hZ]
  exact LinkPoly.jones_skein hT

/-- Uniqueness: an isotopy invariant `f` of oriented links with at least one component, with
values Laurent polynomials, that satisfies the skein relation of the Jones polynomial and is `1`
on the unknot is the Jones polynomial. -/
theorem jonesPolynomial_unique
    (f : (n : ℕ) → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1) → ℤ[T;T⁻¹])
    (hf : ∀ (n : ℕ) (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)),
      L.IsotopicB L' → f n L = f n L')
    (hs : ∀ P M Z : Σ D : PD, D.Orientation, PD.IsSkeinTriple P M Z →
      ∀ (n m : ℕ) (Lp Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1))
        (L0 : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)),
        P.1.IsDiagramOf P.2 Lp → M.1.IsDiagramOf M.2 Lm → Z.1.IsDiagramOf Z.2 L0 →
        T (-2) * f n Lp - T 2 * f n Lm = (T 1 - T (-1)) * f m L0)
    (h1 : f 0 unknot = 1) (n : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) :
    f n L = L.jonesPolynomial := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link L
  rw [jonesPolynomial_eq_jones L D o hD]
  exact LinkPoly.jones_unique f hf hs h1 n L D o hD

/-! ### Values -/

/-- The trivial link with `k + 1` components has Jones polynomial
`(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ k`. -/
theorem jonesPolynomial_unlink (k : ℕ) :
    (unlink (k + 1)).jonesPolynomial = (-T 1 - T (-1)) ^ k := by
  have o : (Example.unlink (k + 1)).Orientation := Example.unlinkOrientation (k + 1) fun _ => true
  rw [jonesPolynomial_eq_jones (unlink (k + 1)) (Example.unlink (k + 1)) o
    ((PD.PresentsSanity.isDiagramOf_unlink_iff (k + 1) o _).2 (IsotopicB.refl _))]
  exact LinkPoly.JonesSanity.jones_unlink k o

/-- The left-handed trefoil has Jones polynomial `-t⁻⁴ + t⁻³ + t⁻¹`. -/
theorem jonesPolynomial_leftTrefoil : leftTrefoil.jonesPolynomial = -T (-8) + T (-6) + T (-2) := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link leftTrefoil
  rw [jonesPolynomial_eq_jones leftTrefoil D o hD]
  exact (PD.PresentsSanity.jones_of_isDiagramOf_trefoil D o).1 hD

/-- The right-handed trefoil has Jones polynomial `t + t³ - t⁴`. -/
theorem jonesPolynomial_rightTrefoil : rightTrefoil.jonesPolynomial = T 2 + T 6 - T 8 := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link rightTrefoil
  rw [jonesPolynomial_eq_jones rightTrefoil D o hD]
  exact (PD.PresentsSanity.jones_of_isDiagramOf_trefoil D o).2 hD

/-- The figure-eight knot has Jones polynomial `t⁻² - t⁻¹ + 1 - t + t²`. -/
theorem jonesPolynomial_figureEight :
    figureEight.jonesPolynomial = T (-4) - T (-2) + 1 - T 2 + T 4 := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link figureEight
  rw [jonesPolynomial_eq_jones figureEight D o hD]
  exact (PD.PresentsSanity.isDiagramOf_figureEight.2.1 D o hD).1

/-- The Hopf link `Knot.hopfLink`, whose components have linking number `-1`, has Jones
polynomial `-t^(-5/2) - t^(-1/2)`; its mirror image has `-t^(5/2) - t^(1/2)`. -/
theorem jonesPolynomial_hopfLink :
    hopfLink.jonesPolynomial = -T (-5) - T (-1) ∧
      hopfLink.mirror.jonesPolynomial = -T 5 - T 1 := by
  have h : hopfLink.jonesPolynomial = -T (-5) - T (-1) := by
    obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link hopfLink
    rw [jonesPolynomial_eq_jones hopfLink D o hD]
    exact (PD.PresentsSanity.isDiagramOf_hopfLink.2.2 D o hD).2
  refine ⟨h, ?_⟩
  rw [jonesPolynomial_mirror, h]
  simp only [map_sub, map_neg, invert_T]
  rfl

/-- The values on the unknot, the left-handed trefoil and the Hopf link satisfy the skein
relation `t⁻¹ V(unknot) - t V(left trefoil) = (t ^ (1 / 2) - t ^ (-1 / 2)) V(Hopf link)`: a
crossing of the standard diagram of the left-handed trefoil is negative, changing it gives a
diagram of the unknot and smoothing it a diagram of the Hopf link with linking number `-1`. -/
theorem jonesPolynomial_skein_leftTrefoil :
    T (-2) * unknot.jonesPolynomial - T 2 * leftTrefoil.jonesPolynomial =
      (T 1 - T (-1)) * hopfLink.jonesPolynomial := by
  rw [jonesPolynomial_unknot, jonesPolynomial_leftTrefoil, jonesPolynomial_hopfLink.1]
  simp only [mul_add, mul_sub, sub_mul, mul_neg, mul_one, ← T_add]
  norm_num
  abel

/-! ### What the Jones polynomial tells apart -/

/-- The two trefoils have different Jones polynomials, neither equal to `1`: the trefoils are not
isotopic to each other nor to the unknot.  The right-handed trefoil is the mirror image of the
left-handed one, and its Jones polynomial is that of the left-handed one with `t` and `t⁻¹`
exchanged. -/
theorem jonesPolynomial_trefoil_ne :
    leftTrefoil.jonesPolynomial ≠ rightTrefoil.jonesPolynomial ∧
      leftTrefoil.jonesPolynomial ≠ 1 ∧ rightTrefoil.jonesPolynomial ≠ 1 ∧
      rightTrefoil.jonesPolynomial = invert leftTrefoil.jonesPolynomial ∧
      ¬ leftTrefoil.IsotopicB rightTrefoil ∧ ¬ leftTrefoil.IsotopicB unknot ∧
      ¬ rightTrefoil.IsotopicB unknot := by
  have hlr : leftTrefoil.jonesPolynomial ≠ rightTrefoil.jonesPolynomial := by
    intro h
    have h2 := congrArg (eval₂ (Int.castRingHom (ZMod 101)) LinkPoly.KauffmanBracketSanity.two) h
    rw [jonesPolynomial_leftTrefoil, jonesPolynomial_rightTrefoil] at h2
    simp only [map_add, map_sub, map_neg, eval₂_T] at h2
    revert h2
    decide
  have hl : leftTrefoil.jonesPolynomial ≠ 1 := by
    intro h
    have h2 := congrArg (eval₂ (Int.castRingHom (ZMod 101)) LinkPoly.KauffmanBracketSanity.two) h
    rw [jonesPolynomial_leftTrefoil] at h2
    simp only [map_add, map_neg, map_one, eval₂_T] at h2
    revert h2
    decide
  have hr : rightTrefoil.jonesPolynomial ≠ 1 := by
    intro h
    have h2 := congrArg (eval₂ (Int.castRingHom (ZMod 101)) LinkPoly.KauffmanBracketSanity.two) h
    rw [jonesPolynomial_rightTrefoil] at h2
    simp only [map_add, map_sub, map_one, eval₂_T] at h2
    revert h2
    decide
  refine ⟨hlr, hl, hr, jonesPolynomial_mirror leftTrefoil,
    fun h => hlr (jonesPolynomial_eq_of_isotopic _ _ h), fun h => hl ?_, fun h => hr ?_⟩
  · rw [jonesPolynomial_eq_of_isotopic _ _ h, jonesPolynomial_unknot]
  · rw [jonesPolynomial_eq_of_isotopic _ _ h, jonesPolynomial_unknot]

/-- The Jones polynomial of the figure-eight knot is not `1`, so the knot is not isotopic to the
unknot; it is unchanged when `t` and `t⁻¹` are exchanged, as the polynomial of a knot isotopic to
its mirror image must be, and differs from those of the two trefoils. -/
theorem jonesPolynomial_figureEight_ne :
    figureEight.jonesPolynomial ≠ 1 ∧ ¬ figureEight.IsotopicB unknot ∧
      invert figureEight.jonesPolynomial = figureEight.jonesPolynomial ∧
      figureEight.jonesPolynomial ≠ leftTrefoil.jonesPolynomial ∧
      figureEight.jonesPolynomial ≠ rightTrefoil.jonesPolynomial := by
  have h1 : figureEight.jonesPolynomial ≠ 1 := by
    intro h
    have h2 := congrArg (eval₂ (Int.castRingHom (ZMod 101)) LinkPoly.KauffmanBracketSanity.two) h
    rw [jonesPolynomial_figureEight] at h2
    simp only [map_add, map_sub, map_one, eval₂_T] at h2
    revert h2
    decide
  refine ⟨h1, fun h => h1 ?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [jonesPolynomial_eq_of_isotopic _ _ h, jonesPolynomial_unknot]
  · rw [jonesPolynomial_figureEight]
    simp only [map_add, map_sub, map_one, invert_T]
    norm_num
    abel
  · have h2 := congrArg (eval₂ (Int.castRingHom (ZMod 101)) LinkPoly.KauffmanBracketSanity.two) h
    rw [jonesPolynomial_figureEight, jonesPolynomial_leftTrefoil] at h2
    simp only [map_add, map_sub, map_neg, map_one, eval₂_T] at h2
    revert h2
    decide
  · have h2 := congrArg (eval₂ (Int.castRingHom (ZMod 101)) LinkPoly.KauffmanBracketSanity.two) h
    rw [jonesPolynomial_figureEight, jonesPolynomial_rightTrefoil] at h2
    simp only [map_add, map_sub, map_one, eval₂_T] at h2
    revert h2
    decide

/-- The Jones polynomial tells the Hopf link from the trivial link with two components and from
its mirror image: the Hopf link is not isotopic to either. -/
theorem jonesPolynomial_hopfLink_ne :
    hopfLink.jonesPolynomial ≠ (unlink 2).jonesPolynomial ∧
      hopfLink.jonesPolynomial ≠ hopfLink.mirror.jonesPolynomial ∧
      ¬ hopfLink.IsotopicB (unlink 2) ∧ ¬ hopfLink.IsotopicB hopfLink.mirror := by
  have hu : hopfLink.jonesPolynomial ≠ (unlink 2).jonesPolynomial := by
    intro h
    have h2 := congrArg (eval₂ (Int.castRingHom (ZMod 101)) LinkPoly.KauffmanBracketSanity.two) h
    rw [jonesPolynomial_hopfLink.1, jonesPolynomial_unlink 1] at h2
    simp only [pow_one, map_sub, map_neg, eval₂_T] at h2
    revert h2
    decide
  have hm : hopfLink.jonesPolynomial ≠ hopfLink.mirror.jonesPolynomial := by
    intro h
    have h2 := congrArg (eval₂ (Int.castRingHom (ZMod 101)) LinkPoly.KauffmanBracketSanity.two) h
    rw [jonesPolynomial_hopfLink.1, jonesPolynomial_hopfLink.2] at h2
    simp only [map_sub, map_neg, eval₂_T] at h2
    revert h2
    decide
  exact ⟨hu, hm, fun h => hu (jonesPolynomial_eq_of_isotopic _ _ h),
    fun h => hm (jonesPolynomial_eq_of_isotopic _ _ h)⟩

end JonesPolynomialSanity

end Link

end Knot
