/-
Tests for the extremal elements of the semiring of universally positive Laurent polynomials.
-/
import Canon.FockGoncharov.ExtremalElements
import Canon.FockGoncharov.PositiveSpace.Sanity

/-!
# Tests for the extremal elements of a positive space

* The set is `FockGoncharov.extremal`; its elements are universally positive Laurent
  polynomials, zero is not one of them, and a sum of two non-zero universally positive Laurent
  polynomials is not extremal.
* On the one-dimensional torus the extremal elements are exactly the powers of the coordinate:
  `1` is extremal, while `0`, `-1`, `1 + 1` and `x + x⁻¹` are not. On a torus of any dimension
  they are exactly the Laurent monomials.
* On the `X`-space of a ribbon graph the product of all the coordinates is extremal, and there,
  as on the `A`-space, every universally positive Laurent polynomial is a sum of extremal
  elements.
* Positivity in one coordinate system does not suffice: on the `A`-space of the sphere with
  three holes `2 A₀ / A₁` is extremal, and its half `A₀ / A₁`, a Laurent monomial in the chart
  of the graph, is not even universally positive.
-/

namespace FockGoncharov.ExtremalElementsSanity

open PositiveSpaceSanity TrivalentRibbonGraph RibbonGraphSanity FlipSanity AtlasSanity

section General

variable {ι E K : Type*} [Field K]

/-- Property. The set of the extremal elements is `FockGoncharov.extremal T`. -/
theorem extremalElements_eq_extremal (T : ι → E → K) : extremalElements T = extremal T := by
  ext F
  constructor
  · rintro ⟨hF, h0, hdec⟩
    refine ⟨hF, h0, fun g hg h hh e => ?_⟩
    by_contra hne
    rw [not_or] at hne
    exact hdec ⟨g, hg, h, hh, hne.1, hne.2, e⟩
  · rintro ⟨hF, h0, hdec⟩
    refine ⟨hF, h0, ?_⟩
    rintro ⟨g, hg, h, hh, hg0, hh0, e⟩
    rcases hdec g hg h hh e with h1 | h1
    · exact hg0 h1
    · exact hh0 h1

/-- Property. An extremal element is a universally positive Laurent polynomial. -/
theorem extremalElements_subset_goodPositive (T : ι → E → K) :
    extremalElements T ⊆ goodPositive T :=
  fun _ h => h.1

/-- Property. Zero is not extremal, although it is not a sum of two non-zero universally
positive Laurent polynomials on a positive space. -/
theorem zero_notMem_extremalElements (T : ι → E → K) : (0 : K) ∉ extremalElements T :=
  fun h => h.2.1 rfl

/-- Property. A sum of two non-zero universally positive Laurent polynomials is not extremal. -/
theorem add_notMem_extremalElements (T : ι → E → K) {G H : K} (hG : G ∈ goodPositive T)
    (hH : H ∈ goodPositive T) (hG0 : G ≠ 0) (hH0 : H ≠ 0) : G + H ∉ extremalElements T :=
  fun h => h.2.2 ⟨G, hG, H, hH, hG0, hH0, rfl⟩

end General

section Line

/-- Example. On the one-dimensional torus, with its single chart, the constant `1` is
extremal. -/
theorem one_mem_extremalElements_coord :
    (1 : FractionRing (MvPolynomial Unit ℤ)) ∈
      extremalElements fun _ : Unit => (coord : Unit → FractionRing (MvPolynomial Unit ℤ)) := by
  rw [extremalElements_eq_extremal]
  have h := zpow_mem_extremal_line 0
  rwa [zpow_zero] at h

/-- Non-example. On the one-dimensional torus zero is not extremal, although it is not a sum of
two non-zero universally positive Laurent polynomials. -/
theorem zero_notMem_extremalElements_coord :
    (0 : FractionRing (MvPolynomial Unit ℤ)) ∉
      extremalElements fun _ : Unit => (coord : Unit → FractionRing (MvPolynomial Unit ℤ)) :=
  zero_notMem_extremalElements _

/-- Non-example. On the one-dimensional torus the constant `-1` is not extremal, although it is
not a sum of two non-zero universally positive Laurent polynomials: it is not universally
positive itself. -/
theorem neg_one_notMem_extremalElements_coord :
    (-1 : FractionRing (MvPolynomial Unit ℤ)) ∉
      extremalElements fun _ : Unit => (coord : Unit → FractionRing (MvPolynomial Unit ℤ)) :=
  fun h => neg_one_notMem_goodPositive_line.2 (extremalElements_subset_goodPositive _ h)

/-- Value. On the one-dimensional torus the extremal elements are exactly the powers of the
coordinate, with positive and negative exponents. -/
theorem extremalElements_coord_unit :
    extremalElements (fun _ : Unit => (coord : Unit → FractionRing (MvPolynomial Unit ℤ))) =
      Set.range fun n : ℤ => (coord () : FractionRing (MvPolynomial Unit ℤ)) ^ n := by
  rw [extremalElements_eq_extremal]
  exact extremal_line

/-- Non-example. On the one-dimensional torus `x + x⁻¹` is a universally positive Laurent
polynomial that is not extremal. -/
theorem coord_add_inv_notMem_extremalElements :
    (coord () + (coord ())⁻¹ : FractionRing (MvPolynomial Unit ℤ)) ∉
      extremalElements fun _ : Unit => (coord : Unit → FractionRing (MvPolynomial Unit ℤ)) := by
  rw [extremalElements_eq_extremal]
  exact add_inv_notMem_extremal_line

/-- Non-example. On the one-dimensional torus the constant `1 + 1` is not extremal. -/
theorem one_add_one_notMem_extremalElements_coord :
    (1 + 1 : FractionRing (MvPolynomial Unit ℤ)) ∉
      extremalElements fun _ : Unit => (coord : Unit → FractionRing (MvPolynomial Unit ℤ)) :=
  add_notMem_extremalElements _ (one_mem _) (one_mem _) one_ne_zero one_ne_zero

end Line

section Torus

variable {E : Type*} [Fintype E]

/-- Value. On the torus with the single chart of the variables, the extremal elements are
exactly the Laurent monomials in the coordinates, and different exponents give different
extremal elements. -/
theorem bijOn_monomial_extremalElements :
    Set.BijOn (fun m : E → ℤ => ∏ e, (coord e : FractionRing (MvPolynomial E ℤ)) ^ m e)
      Set.univ
      (extremalElements fun _ : Unit => (coord : E → FractionRing (MvPolynomial E ℤ))) := by
  rw [extremalElements_eq_extremal]
  exact bijOn_monomial_extremal

end Torus

section RibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- Example. On the `X`-space of a ribbon graph, a positive space with one chart for each
sequence of flips, the product of all the coordinates is extremal. -/
theorem prod_coord_mem_extremalElements_xAtlas :
    ∏ e, coord e ∈ extremalElements (xAtlas Γ) := by
  rw [extremalElements_eq_extremal]
  exact prod_coord_mem_extremal_xAtlas Γ

/-- Property. On the `X`-space of a ribbon graph every universally positive Laurent polynomial
is a sum of extremal elements. -/
theorem goodPositive_xAtlas_subset_closure_extremalElements :
    (goodPositive (xAtlas Γ) : Set (FractionRing (MvPolynomial E ℤ))) ⊆
      AddSubmonoid.closure (extremalElements (xAtlas Γ)) := by
  rw [extremalElements_eq_extremal]
  exact goodPositive_xAtlas_subset_closure_extremal Γ

/-- Property. On the `A`-space of a ribbon graph every universally positive Laurent polynomial
is a sum of extremal elements. -/
theorem goodPositive_extendedChart_subset_closure_extremalElements :
    (goodPositive (extendedChart Γ) : Set (FractionRing (MvPolynomial E ℤ))) ⊆
      AddSubmonoid.closure (extremalElements (extendedChart Γ)) := by
  rw [extremalElements_eq_extremal]
  exact goodPositive_extendedChart_subset_closure_extremal Γ

end RibbonGraph

/-- Example. Positivity in one coordinate system does not suffice: on the `A`-space of the
sphere with three holes the function `2 A₀ / A₁` is extremal, while its half `A₀ / A₁`, a
Laurent monomial in the chart of the graph, is not a universally positive Laurent polynomial,
and so not extremal. -/
theorem pants_twist_mem_extremalElements :
    2 * coord 0 / coord 1 ∈ extremalElements (extendedChart pants) ∧
      (coord 0 / coord 1 : FractionRing (MvPolynomial (Fin 3) ℤ)) ∉
        extremalElements (extendedChart pants) := by
  rw [extremalElements_eq_extremal]
  exact ⟨pants_twist_mem_extremal.1, fun h => pants_twist_mem_extremal.2 h.1⟩

end FockGoncharov.ExtremalElementsSanity
