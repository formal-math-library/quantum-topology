/-
The second coefficient of the Conway polynomial, from Khovanov homology.
-/
import Canon.Khovanov.Detection.Proofs.DegreeTwo
import Canon.Khovanov.EulerCharacteristic.Proofs
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.Knot.GenusOneFibred.Proofs.Classification
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.Knot.TwistKnotJones

/-!
# The second Conway coefficient from Khovanov homology

Khovanov homology over a field determines the Jones polynomial, whose degree-two term at
`t = e ^ h` is the `z ^ 2` coefficient of the Conway polynomial up to a factor.  That coefficient
is `1` for the trefoils and `-1` for the figure-eight knot, and it vanishes for the unknot.

## Main results

* `KhovanovB.jones_eq_of_homology`: equal Khovanov homologies give equal Jones polynomials.
* `KhovanovB.conway_coeff_two_eq`: the coefficient from the Jones polynomial.
* `KhovanovB.genus_ne_zero_of_conway_coeff_two`: a knot with nonzero coefficient is knotted.
-/

open scoped Manifold
open Metric LaurentPolynomial

namespace KhovanovB

open Diagram

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}

/-- Substituting `-T` for `T` twice gives back a Laurent polynomial. -/
theorem injective_eval₂_neg_T :
    Function.Injective (fun f : ℤ[T;T⁻¹] =>
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit) f) := by
  set φ := eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit)
  refine Function.LeftInverse.injective (g := φ) (RingHom.congr_fun (f := φ.comp φ)
    (g := RingHom.id _) ?_)
  refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial ℤ))
    (Polynomial.ringHom_ext (fun a => by simp) ?_)
  simp [φ, eval₂_T]

/-- Khovanov homologies over a field that agree in every bidegree give equal Jones polynomials. -/
theorem jones_eq_of_homology {F : Type} [Field F] (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (hc : 0 < D.numComponentsB) (hc' : 0 < D'.numComponentsB)
    (h : ∀ i j : ℤ, Nonempty (homology F D o i j ≃ₗ[F] homology F D' o' i j)) :
    LinkPoly.jones D o = LinkPoly.jones D' o' := by
  have e : gradedEulerChar F D o = gradedEulerChar F D' o' :=
    finsum_congr fun p => by rw [(h p.1 p.2).some.finrank_eq]
  rw [(((gradedEulerChar_eq_jones_of_isPlanar F D hD o).2.2.1 hc).1),
    (((gradedEulerChar_eq_jones_of_isPlanar F D' hD' o').2.2.1 hc').1)] at e
  refine injective_eval₂_neg_T (mul_left_cancel₀ (fun h0 => ?_) e)
  have := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 1) h0
  rw [T, T, AddMonoidAlgebra.coeff_add] at this
  simp at this

/-- The expansion of the Jones polynomial of a diagram of a knot in the sphere determines the
`z ^ 2` Conway coefficient. -/
theorem conway_coeff_two_eq (hD : D.IsDiagramOfSphere o K) :
    PowerSeries.coeff 2 (expExpansion (1 / 2) (LinkPoly.jones D o)) =
      -3 * ((LinkPoly.conway D o).coeff 2 : ℚ) := by
  obtain ⟨L, -, hL⟩ := hD
  exact FurtherProofs.TrefoilDetection.coeff_two_expExpansion_jones hL

/-- The expansion of the Jones polynomial of the trefoils in degree two. -/
theorem coeff_two_expExpansion_jones_trefoil
    (hT : D.IsDiagramOfSphere o Knot.rightTrefoil.toSphere ∨
      D.IsDiagramOfSphere o Knot.leftTrefoil.toSphere) :
    PowerSeries.coeff 2 (expExpansion (1 / 2) (LinkPoly.jones D o)) = -3 := by
  rcases hT with hR | hL
  · rw [hR.jones_eq (PD.isDiagramOf_trefoilCode_leftTrefoil.mirror).toSphere
      (Knot.Link.IsotopicB.refl _), LinkPoly.jones_mirror _ _ _ rfl, PD.jones_trefoilCode]
    simp only [map_add, map_neg, invert_T, expExpansion_T_eq_expUnit,
      PowerSeries.coeff_coe_expUnit]
    norm_num [Nat.factorial]
  · rw [hL.jones_eq (PD.isDiagramOf_trefoilCode_leftTrefoil).toSphere
      (Knot.Link.IsotopicB.refl _), PD.jones_trefoilCode]
    simp only [map_add, map_neg, expExpansion_T_eq_expUnit, PowerSeries.coeff_coe_expUnit]
    norm_num [Nat.factorial]

/-- The figure-eight knot has the opposite term. -/
theorem coeff_two_expExpansion_jones_figureEight
    (hD : D.IsDiagramOfSphere o Knot.figureEight.toSphere) :
    PowerSeries.coeff 2 (expExpansion (1 / 2) (LinkPoly.jones D o)) = 3 := by
  rw [Knot.TwistKnotJones.jones_of_twoBridge_two_two
    (Knot.isDiagramOfSphere_twoBridge_figureEightCurve Knot.figureEight
      fun t => by simp [Knot.figureEight]) hD]
  simp only [map_add, map_sub, map_one, expExpansion_T_eq_expUnit, PowerSeries.coeff_coe_expUnit,
    PowerSeries.coeff_one]
  norm_num [Nat.factorial]

/-- A knot of the sphere with nonzero `z ^ 2` coefficient has positive genus. -/
theorem genus_ne_zero_of_conway_coeff_two (hD : D.IsDiagramOfSphere o K)
    (ha : (LinkPoly.conway D o).coeff 2 ≠ 0) : Knot.genus K ≠ 0 := by
  intro h0
  obtain ⟨F, hF⟩ := Knot.exists_isSeifertSurface_sphere K
  have hU : K.IsotopicB Knot.unknot.toSphere := by
    rcases Knot.GenusOneFibred.isotopicB_of_coarseEquivalent Knot.unknot_isotopic_reverse
      (Knot.coarseEquivalent_unknot_toSphere_of_genus_eq_zero hF h0) with h | h
    · exact h
    · rwa [Knot.mirror_unknot_eq] at h
  obtain ⟨P, q, hP, hc, hl⟩ := FurtherProofs.TrefoilDetection.exists_isDiagramOf_unknot
  have h := conway_coeff_two_eq hD
  rw [hD.jones_eq hP.toSphere hU, LinkPoly.jones_of_crossingless_of_loops_eq_one P q hc hl, map_one,
    PowerSeries.coeff_one, if_neg two_ne_zero] at h
  exact ha (by exact_mod_cast (mul_eq_zero.1 h.symm).resolve_left (by norm_num))

end KhovanovB
