/-
Tests of the Alexander–Conway polynomial of a link and of the Conway coefficients of a knot.
-/
import Canon.Knot.ConwayPolynomial
import Canon.Knot.FigureEight
import Canon.Diagram.Presents.Sanity
import Canon.LinkPoly.Conway.Sanity
import Canon.Lemmas.MelvinMorton.ConwayDiagram
import Canon.Lemmas.SkeinInduction.Unique

/-!
# Tests of the Alexander–Conway polynomial of a link

* The diagram used in the definition does not matter: the polynomial of a link is the Conway
  polynomial of every oriented diagram of the link.
* It is an invariant of oriented links: of isotopy in `ℝ³`, of isotopy in the 3-sphere, of the
  numbering of the components and of the reversal of all components.
* Conway's relations: the value `1` on the unknot and `∇(L₊) - ∇(L₋) = z ∇(L₀)` for links with
  diagrams that form a skein triple; an isotopy invariant with these two properties is `∇`.
* Values: `0` on the trivial links with two or more components, `1 + z ^ 2` on the two trefoils,
  `1 - z ^ 2` on the figure-eight knot, `-z` on the Hopf link with linking number `-1` and `z` on
  its mirror image; the skein relation for the unknot, the left-handed trefoil and the Hopf link.
* The Conway coefficients of a knot: they are the coefficients of the polynomial and invariants
  of the knot, `c_0 = 1`, the odd ones vanish, and `c_2` is `0` for the unknot, `1` for the
  trefoils and `-1` for the figure-eight knot, which it tells from the unknot and the trefoils.
-/

namespace Knot

namespace Link

namespace ConwayPolynomialSanity

open scoped Manifold

open Diagram Polynomial

/-! ### The diagram does not matter -/

/-- The Alexander–Conway polynomial of a link is the Conway polynomial of each of its oriented
diagrams: the diagram chosen in the definition does not matter. -/
theorem conwayPolynomial_eq_conway {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (D : PD) (o : D.Orientation) (h : D.IsDiagramOf o L) :
    L.conwayPolynomial = LinkPoly.conway D o :=
  LinkPoly.conway_eq_of_isDiagramOf (PD.exists_isDiagramOf_link L).choose_spec.choose_spec h

/-! ### Invariance -/

/-- Isotopic links have the same Alexander–Conway polynomial. -/
theorem conwayPolynomial_eq_of_isotopic {n : ℕ}
    (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : L.IsotopicB L') :
    L.conwayPolynomial = L'.conwayPolynomial := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link L
  rw [conwayPolynomial_eq_conway L D o hD, conwayPolynomial_eq_conway L' D o (hD.of_isotopic h)]

/-- The polynomial does not depend on the numbering of the components: links that are equivalent
as oriented links with unnumbered components have the same Alexander–Conway polynomial. -/
theorem conwayPolynomial_eq_of_equivalent {n : ℕ}
    (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : L.Equivalent L') :
    L.conwayPolynomial = L'.conwayPolynomial := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link L
  rw [conwayPolynomial_eq_conway L D o hD,
    conwayPolynomial_eq_conway L' D o ((hD.reindex σ).of_isotopic hσ)]

/-- The polynomial of links in `ℝ³` is an invariant of links in the 3-sphere: two links whose
images in the sphere are isotopic there have the same Alexander–Conway polynomial. -/
theorem conwayPolynomial_eq_of_isotopic_toSphere {n : ℕ}
    (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : L.toSphere.IsotopicB L'.toSphere) :
    L.conwayPolynomial = L'.conwayPolynomial :=
  conwayPolynomial_eq_of_isotopic L L' (Knot.Link.isotopic_toSphere_iff.1 h)

/-! ### Conway's relations -/

/-- The Alexander–Conway polynomial of the unknot is `1`. -/
theorem conwayPolynomial_unknot : unknot.conwayPolynomial = 1 := by
  have o : (Example.unlink 1).Orientation := Example.unlinkOrientation 1 fun _ => true
  rw [conwayPolynomial_eq_conway unknot (Example.unlink 1) o
    (PD.PresentsSanity.isDiagramOf_unknot o)]
  exact LinkPoly.ConwaySanity.conway_unknot o

/-- Conway's skein relation: if the links `L₊`, `L₋`, `L₀` have oriented diagrams that are the
same outside one crossing, which is positive in the first, negative in the second and smoothed
along the orientation in the third, then `∇(L₊) - ∇(L₋) = z ∇(L₀)`. -/
theorem conwayPolynomial_skein {n m : ℕ} (P M Z : Σ D : PD, D.Orientation)
    (hT : PD.IsSkeinTriple P M Z) (Lp Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (L0 : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (hP : P.1.IsDiagramOf P.2 Lp)
    (hM : M.1.IsDiagramOf M.2 Lm) (hZ : Z.1.IsDiagramOf Z.2 L0) :
    Lp.conwayPolynomial - Lm.conwayPolynomial = X * L0.conwayPolynomial := by
  rw [conwayPolynomial_eq_conway Lp P.1 P.2 hP, conwayPolynomial_eq_conway Lm M.1 M.2 hM,
    conwayPolynomial_eq_conway L0 Z.1 Z.2 hZ]
  exact LinkPoly.ConwaySanity.conway_skein P M Z hP.isPlanar hT

/-- The two relations determine the polynomial: an isotopy invariant `f` of oriented links with
at least one component, with values in the polynomials over `ℤ`, that is `1` on the unknot and
satisfies `f(L₊) - f(L₋) = z f(L₀)` is the Alexander–Conway polynomial. -/
theorem conwayPolynomial_unique
    (f : (n : ℕ) → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1) → Polynomial ℤ)
    (hf : ∀ (n : ℕ) (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)),
      L.IsotopicB L' → f n L = f n L')
    (hs : ∀ P M Z : Σ D : PD, D.Orientation, PD.IsSkeinTriple P M Z →
      ∀ (n m : ℕ) (Lp Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1))
        (L0 : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)),
        P.1.IsDiagramOf P.2 Lp → M.1.IsDiagramOf M.2 Lm → Z.1.IsDiagramOf Z.2 L0 →
        f n Lp - f n Lm = X * f m L0)
    (h1 : f 0 unknot = 1) (n : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) :
    f n L = L.conwayPolynomial :=
  Knot.skein_unique (R := Polynomial ℤ) (a := 1) (a' := 1) (z := X) isUnit_one isUnit_one
    isRegular_X.left (F := f) (G := fun _ L => L.conwayPolynomial) hf
    (fun _ L L' h => conwayPolynomial_eq_of_isotopic L L' h)
    (fun n m Lp Lm L0 P M Z hT hP hM hZ => by
      rw [one_mul, one_mul]
      exact hs P M Z hT n m Lp Lm L0 hP hM hZ)
    (fun n m Lp Lm L0 P M Z hT hP hM hZ => by
      rw [one_mul, one_mul]
      exact conwayPolynomial_skein P M Z hT Lp Lm L0 hP hM hZ)
    (by rw [h1, conwayPolynomial_unknot]) n L

/-! ### Values -/

/-- The trivial link with two or more components has Alexander–Conway polynomial `0`. -/
theorem conwayPolynomial_unlink (k : ℕ) (hk : 2 ≤ k) : (unlink k).conwayPolynomial = 0 := by
  have o : (Example.unlink k).Orientation := Example.unlinkOrientation k fun _ => true
  rw [conwayPolynomial_eq_conway (unlink k) (Example.unlink k) o
    ((PD.PresentsSanity.isDiagramOf_unlink_iff k o _).2 (IsotopicB.refl _))]
  exact LinkPoly.ConwaySanity.conway_unlink k hk o

/-- Both trefoils have Alexander–Conway polynomial `1 + z ^ 2`. -/
theorem conwayPolynomial_trefoil :
    leftTrefoil.conwayPolynomial = 1 + X ^ 2 ∧ rightTrefoil.conwayPolynomial = 1 + X ^ 2 := by
  constructor
  · rw [conwayPolynomial_eq_conway leftTrefoil _ _ PD.PresentsSanity.isDiagramOf_leftTrefoil]
    exact LinkPoly.ConwaySanity.conway_knots.1.2
  · rw [conwayPolynomial_eq_conway rightTrefoil _ _ PD.PresentsSanity.isDiagramOf_rightTrefoil.1]
    exact LinkPoly.ConwaySanity.conway_knots.2.1.2

/-- The figure-eight knot has Alexander–Conway polynomial `1 - z ^ 2`. -/
theorem conwayPolynomial_figureEight : figureEight.conwayPolynomial = 1 - X ^ 2 := by
  rw [conwayPolynomial_eq_conway figureEight _ _ PD.PresentsSanity.isDiagramOf_figureEight.1]
  exact LinkPoly.ConwaySanity.conway_knots.2.2.2.2.1

/-- The Hopf link `Knot.hopfLink`, whose components have linking number `-1`, has
Alexander–Conway polynomial `-z`; its mirror image, the Hopf link with two positive crossings,
has `z`. -/
theorem conwayPolynomial_hopfLink :
    hopfLink.conwayPolynomial = -X ∧ hopfLink.mirror.conwayPolynomial = X := by
  have hH := PD.PresentsSanity.isDiagramOf_hopfLink.1
  constructor
  · rw [conwayPolynomial_eq_conway hopfLink _ _ hH]
    exact LinkPoly.ConwaySanity.conway_hopf.2.1.2
  · rw [conwayPolynomial_eq_conway hopfLink.mirror _ _ hH.mirror,
      LinkPoly.ConwaySanity.conway_eq_sum_of_coeff _ _ [0, 1, 0] (by decide)]
    change ∑ k ∈ Finset.range 3, monomial k (([0, 1, 0] : List ℤ).getD k 0) = X
    simp [Finset.sum_range_succ, monomial_one_one_eq_X]

/-- The values on the unknot, the left-handed trefoil and the Hopf link satisfy the skein
relation `∇(unknot) - ∇(left trefoil) = z ∇(Hopf link)`: a crossing of the standard diagram of
the left-handed trefoil is negative, changing it gives a diagram of the unknot and smoothing it a
diagram of the Hopf link with linking number `-1`. -/
theorem conwayPolynomial_skein_leftTrefoil :
    unknot.conwayPolynomial - leftTrefoil.conwayPolynomial = X * hopfLink.conwayPolynomial := by
  rw [conwayPolynomial_unknot, conwayPolynomial_trefoil.1, conwayPolynomial_hopfLink.1]
  ring

/-- The Alexander–Conway polynomial tells the trefoils and the figure-eight knot from the unknot
and from each other, and the Hopf link from the trivial link with two components and from its
mirror image. -/
theorem conwayPolynomial_ne :
    leftTrefoil.conwayPolynomial ≠ unknot.conwayPolynomial ∧
      figureEight.conwayPolynomial ≠ unknot.conwayPolynomial ∧
      figureEight.conwayPolynomial ≠ leftTrefoil.conwayPolynomial ∧
      hopfLink.conwayPolynomial ≠ (unlink 2).conwayPolynomial ∧
      hopfLink.conwayPolynomial ≠ hopfLink.mirror.conwayPolynomial ∧
      ¬ hopfLink.IsotopicB hopfLink.mirror := by
  have h2 : ∀ p q : Polynomial ℤ, p.coeff 2 ≠ q.coeff 2 → p ≠ q := fun p q h e => h (by rw [e])
  have h1 : ∀ p q : Polynomial ℤ, p.coeff 1 ≠ q.coeff 1 → p ≠ q := fun p q h e => h (by rw [e])
  have hm : hopfLink.conwayPolynomial ≠ hopfLink.mirror.conwayPolynomial := by
    rw [conwayPolynomial_hopfLink.1, conwayPolynomial_hopfLink.2]
    exact h1 _ _ (by simp)
  refine ⟨?_, ?_, ?_, ?_, hm, fun h => hm (conwayPolynomial_eq_of_isotopic _ _ h)⟩
  · rw [conwayPolynomial_unknot, conwayPolynomial_trefoil.1]
    exact h2 _ _ (by simp [coeff_one])
  · rw [conwayPolynomial_unknot, conwayPolynomial_figureEight]
    exact h2 _ _ (by simp [coeff_one])
  · rw [conwayPolynomial_figureEight, conwayPolynomial_trefoil.1]
    exact h2 _ _ (by simp [coeff_one])
  · rw [conwayPolynomial_hopfLink.1, conwayPolynomial_unlink 2 le_rfl]
    exact h1 _ _ (by simp)

/-! ### The Conway coefficients of a knot -/

/-- The Conway polynomial of a knot is the sum of the terms `c_n(K) z ^ n`. -/
theorem conwayPolynomial_eq_sum_conwayCoefficient (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.conwayPolynomial =
      ∑ n ∈ Finset.range (K.conwayPolynomial.natDegree + 1), C (K.conwayCoefficient n) * X ^ n :=
  K.conwayPolynomial.as_sum_range_C_mul_X_pow

/-- The Conway coefficient `c_n` of a knot is the coefficient of `z ^ n` in the Conway polynomial
of any oriented diagram of the knot. -/
theorem conwayCoefficient_eq_coeff_conway (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : PD)
    (o : D.Orientation) (h : D.IsDiagramOf o K) (n : ℕ) :
    K.conwayCoefficient n = (LinkPoly.conway D o).coeff n := by
  rw [conwayCoefficient, conwayPolynomial_eq_conway K D o h]

/-- Each Conway coefficient is an invariant of oriented knots. -/
theorem conwayCoefficient_eq_of_isotopic (K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : K.IsotopicB K') (n : ℕ) : K.conwayCoefficient n = K'.conwayCoefficient n := by
  rw [conwayCoefficient, conwayCoefficient, conwayPolynomial_eq_of_isotopic K K' h]

/-- For every knot `c_0 = 1`, and the Conway coefficients with odd index vanish. -/
theorem conwayCoefficient_zero_odd (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.conwayCoefficient 0 = 1 ∧ ∀ n, Odd n → K.conwayCoefficient n = 0 := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link K
  have h := LinkPoly.ConwaySanity.conway_knot D o hD.numComponents_eq
  exact ⟨by rw [conwayCoefficient_eq_coeff_conway K D o hD]; exact h.1,
    fun n hn => by rw [conwayCoefficient_eq_coeff_conway K D o hD]; exact h.2 n hn⟩

/-- The Conway coefficients of the unknot: `c_0 = 1` and `c_n = 0` for `n > 0`. -/
theorem conwayCoefficient_unknot (n : ℕ) : unknot.conwayCoefficient n = if n = 0 then 1 else 0 := by
  rw [conwayCoefficient, conwayPolynomial_unknot, coeff_one]

/-- The coefficient `c_2` is `1` for the two trefoils and `-1` for the figure-eight knot, and all
the coefficients `c_n` with `n > 2` of these knots vanish.  So `c_2` tells the trefoils and the
figure-eight knot from the unknot, and the figure-eight knot from the trefoils. -/
theorem conwayCoefficient_two :
    leftTrefoil.conwayCoefficient 2 = 1 ∧ rightTrefoil.conwayCoefficient 2 = 1 ∧
      figureEight.conwayCoefficient 2 = -1 ∧ unknot.conwayCoefficient 2 = 0 ∧
      (∀ n, 2 < n → leftTrefoil.conwayCoefficient n = 0 ∧ figureEight.conwayCoefficient n = 0) ∧
      ¬ leftTrefoil.IsotopicB unknot ∧ ¬ figureEight.IsotopicB unknot ∧
      ¬ figureEight.IsotopicB leftTrefoil := by
  have hl : leftTrefoil.conwayCoefficient 2 = 1 := by
    rw [conwayCoefficient, conwayPolynomial_trefoil.1]
    simp [coeff_one]
  have hr : rightTrefoil.conwayCoefficient 2 = 1 := by
    rw [conwayCoefficient, conwayPolynomial_trefoil.2]
    simp [coeff_one]
  have h8 : figureEight.conwayCoefficient 2 = -1 := by
    rw [conwayCoefficient, conwayPolynomial_figureEight]
    simp [coeff_one]
  have hu : unknot.conwayCoefficient 2 = 0 := by
    rw [conwayCoefficient_unknot]
    rfl
  refine ⟨hl, hr, h8, hu, fun n hn => ⟨?_, ?_⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [conwayCoefficient, conwayPolynomial_trefoil.1]
    simp [coeff_one, coeff_X_pow]
    omega
  · rw [conwayCoefficient, conwayPolynomial_figureEight]
    simp [coeff_one, coeff_X_pow]
    omega
  · rw [conwayCoefficient_eq_of_isotopic _ _ h 2, hu] at hl
    exact absurd hl (by decide)
  · rw [conwayCoefficient_eq_of_isotopic _ _ h 2, hu] at h8
    exact absurd h8 (by decide)
  · rw [conwayCoefficient_eq_of_isotopic _ _ h 2, hl] at h8
    exact absurd h8 (by decide)

end ConwayPolynomialSanity

end Link

end Knot
