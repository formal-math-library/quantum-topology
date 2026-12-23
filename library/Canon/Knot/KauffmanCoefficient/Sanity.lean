/-
Tests of the coefficients of the Kauffman polynomial of a link.
-/
import Canon.Knot.KauffmanCoefficient
import Canon.Knot.KauffmanPolynomial.Sanity
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.LinkPoly.DubrovnikTwist
import Canon.Lemmas.LinkPoly.DubrovnikUnique
import Canon.Lemmas.LinkPoly.KauffmanTrefoil
import Mathlib.Analysis.Complex.Basic

/-!
# Tests of the coefficients `p_{k,l}` of the Kauffman polynomial

* Neither the diagram nor the function `Λ` used in the definition matters: the Dubrovnik
  polynomial of a link with at least one component is `a ^ (-w(D)) * Λ(D)` for every oriented
  diagram `D` of the link and every function `Λ` with the properties of the Dubrovnik form of
  Kauffman's invariant of regular isotopy.
* The coefficient `p_{k,l}` is `(∑ c_m m ^ k) / k!`, where `∑ c_m a ^ m` is the coefficient of
  `z ^ l` of the Dubrovnik polynomial.
* The coefficients are invariants of oriented links: of isotopy in `ℝ³`, of isotopy in the
  3-sphere, of the numbering of the components and of the reversal of all components.
* The relation between four links that differ at one crossing of their diagrams.
* Values: the unknot, the two trefoils, the figure-eight knot, the Hopf link and the trivial
  link with two components, for all `k` and `l`.
* At `h = 0` the series is `1`: `p_{0,0} = 1` and `p_{0,l} = 0` for `l > 0`.
* For a knot the Dubrovnik polynomial is the Kauffman polynomial at `(-i a, i z)`, so that
  `p_{k,l}` is also the coefficient of `h ^ k z ^ l` in the Kauffman polynomial at
  `(-i e ^ h, i z)`.
* What the coefficients tell apart: the trefoils from each other and from the unknot, and the
  figure-eight knot from the unknot.
-/

namespace Knot

namespace Link

namespace KauffmanCoefficientSanity

open scoped Manifold

open Diagram LaurentPolynomial LinkPoly KauffmanPolynomialSanity

/-! ### The series at `a = e ^ h` -/

/-- The coefficient of `h ^ k` in the series that a Laurent polynomial `∑ c_m a ^ m` in `a`
becomes at `a = e ^ h` is `(∑ c_m m ^ k) / k!`. -/
theorem coeff_eval₂_exp (p : ℤ[T;T⁻¹]) (k : ℕ) :
    PowerSeries.coeff k
        (eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.isUnit_exp ℚ).unit p) =
      (p.coeff.sum fun m c => (c : ℚ) * (m : ℚ) ^ k) / k.factorial := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index', add_div]
    · intro m; simp
    · intro m c c'; push_cast; ring
  | C_mul_T m c =>
    rw [eval₂_C_mul_T, eq_intCast, ← zsmul_eq_mul, map_zsmul, coeff_exp_zpow,
      ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp),
      zsmul_eq_mul, mul_div_assoc]

/-- The coefficient `p_{k,l}` of a link is `(∑ c_m m ^ k) / k!`, where `∑ c_m a ^ m` is the
coefficient of `z ^ l` of the Dubrovnik polynomial of the link: the coefficient of
`h ^ k z ^ l` of the series obtained from the polynomial by writing `e ^ (m h)` for `a ^ m`. -/
theorem kauffmanCoefficient_eq_sum {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (k l : ℕ) :
    L.kauffmanCoefficient k l =
      ((L.dubrovnikPolynomial.coeff (l : ℤ)).coeff.sum fun m c => (c : ℚ) * (m : ℚ) ^ k) /
        k.factorial :=
  coeff_eval₂_exp _ k

/-! ### Neither the diagram nor the function `Λ` matters -/

/-- For two oriented diagrams `D`, `D'` of one link with at least one component and two
functions `Λ`, `Λ'` with the properties of the Dubrovnik form of Kauffman's invariant of regular
isotopy, `a ^ (-w(D)) * Λ(D) = a ^ (-w(D')) * Λ'(D')`: the two functions agree on link diagrams,
and the power of `a` makes up for the curls that the moves between the two diagrams add or
remove. -/
theorem zpow_mul_eq_of_isDiagramOf {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hn : n ≠ 0) (Λ Λ' : PD → ℤ[T;T⁻¹][T;T⁻¹]) (hΛ : IsDubrovnik kauffmanA (T 1) Λ)
    (hΛ' : IsDubrovnik kauffmanA (T 1) Λ') (D D' : PD) (o : D.Orientation)
    (o' : D'.Orientation) (h : D.IsDiagramOf o L) (h' : D'.IsDiagramOf o' L) :
    ((kauffmanA ^ (-D.writhe o) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) * Λ D =
      ((kauffmanA ^ (-D'.writhe o') : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) * Λ' D' := by
  rw [hΛ.eq_of_isPlanar isLeftRegular_z hΛ' D h.isPlanar (pos_of_isDiagramOf L hn D o h)]
  have key := eq_of_planarChain_of_regular (a := kauffmanA)
    (F := fun X => ((kauffmanA ^ (-X.1.writhe X.2) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) *
      Λ' X.1) hΛ'.planarForm.1 hΛ'.planarForm.2.2.2.1 hΛ'.planarForm.2.2.2.2.1
    (fun _ _ _ => rfl) (h.planarChain h')
  exact key

/-- The Dubrovnik polynomial of a link `L` with at least one component is `a ^ (-w(D)) * Λ(D)`
for every oriented diagram `D` of `L`, with writhe `w(D)`, and for every function `Λ` on
diagrams with the properties of the Dubrovnik form of Kauffman's invariant of regular isotopy:
the diagram and the function chosen in the definition do not matter. -/
theorem dubrovnikPolynomial_eq {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : n ≠ 0)
    (Λ : PD → ℤ[T;T⁻¹][T;T⁻¹]) (hΛ : IsDubrovnik kauffmanA (T 1) Λ) (D : PD)
    (o : D.Orientation) (h : D.IsDiagramOf o L) :
    L.dubrovnikPolynomial =
      ((kauffmanA ^ (-D.writhe o) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) * Λ D := by
  unfold dubrovnikPolynomial
  rw [if_neg hn]
  exact zpow_mul_eq_of_isDiagramOf L hn _ Λ exists_isDubrovnik_kauffmanA.choose_spec hΛ _ D
    _ o (PD.exists_isDiagramOf_link L).choose_spec.choose_spec h

/-- The Dubrovnik polynomial of a link with at least one component is the value, on every
oriented diagram of the link, of every function on oriented diagrams with the properties of the
Dubrovnik form of the Kauffman polynomial of diagrams in the variables `a` and `z`. -/
theorem dubrovnikPolynomial_eq_of_isDubrovnikF {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : n ≠ 0)
    (F : (Σ D : PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹]) (hF : IsDubrovnikF kauffmanA (T 1) F)
    (D : PD) (o : D.Orientation) (h : D.IsDiagramOf o L) : L.dubrovnikPolynomial = F ⟨D, o⟩ := by
  obtain ⟨Λ, hΛ, hF⟩ := hF.planarForm
  rw [hF D o h.isPlanar]
  exact dubrovnikPolynomial_eq L hn Λ hΛ D o h

/-- The empty link has the Dubrovnik polynomial `1`. -/
theorem dubrovnikPolynomial_of_isEmpty (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    L.dubrovnikPolynomial = 1 :=
  if_pos rfl

/-- The coefficient `p_{k,l}` of a link `L` with at least one component is the coefficient of
`h ^ k` in the series that the coefficient of `z ^ l` of `a ^ (-w(D)) * Λ(D)` becomes at
`a = e ^ h`, for every oriented diagram `D` of `L` and every function `Λ` with the properties of
the Dubrovnik form of Kauffman's invariant of regular isotopy. -/
theorem kauffmanCoefficient_eq {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : n ≠ 0)
    (Λ : PD → ℤ[T;T⁻¹][T;T⁻¹]) (hΛ : IsDubrovnik kauffmanA (T 1) Λ) (D : PD)
    (o : D.Orientation) (h : D.IsDiagramOf o L) (k l : ℕ) :
    L.kauffmanCoefficient k l =
      PowerSeries.coeff k (eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.isUnit_exp ℚ).unit
        ((((kauffmanA ^ (-D.writhe o) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) * Λ D).coeff
          (l : ℤ))) := by
  unfold kauffmanCoefficient
  rw [dubrovnikPolynomial_eq L hn Λ hΛ D o h]

/-! ### Invariance -/

/-- Two links with a common oriented diagram have the same Dubrovnik polynomial. -/
theorem dubrovnikPolynomial_eq_of_isDiagramOf {n : ℕ}
    (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D : PD) (o : D.Orientation)
    (h : D.IsDiagramOf o L) (h' : D.IsDiagramOf o L') :
    L.dubrovnikPolynomial = L'.dubrovnikPolynomial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [dubrovnikPolynomial_of_isEmpty, dubrovnikPolynomial_of_isEmpty]
  · obtain ⟨Λ, hΛ⟩ := exists_isDubrovnik_kauffmanA
    rw [dubrovnikPolynomial_eq L hn.ne' Λ hΛ D o h, dubrovnikPolynomial_eq L' hn.ne' Λ hΛ D o h']

/-- Isotopic links have the same Dubrovnik polynomial. -/
theorem dubrovnikPolynomial_eq_of_isotopic {n : ℕ}
    (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : L.IsotopicB L') :
    L.dubrovnikPolynomial = L'.dubrovnikPolynomial := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link L
  exact dubrovnikPolynomial_eq_of_isDiagramOf L L' D o hD (hD.of_isotopic h)

/-- The coefficients `p_{k,l}` are invariants of isotopy. -/
theorem kauffmanCoefficient_eq_of_isotopic {n : ℕ}
    (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : L.IsotopicB L') (k l : ℕ) :
    L.kauffmanCoefficient k l = L'.kauffmanCoefficient k l := by
  unfold kauffmanCoefficient
  rw [dubrovnikPolynomial_eq_of_isotopic L L' h]

/-- The coefficients `p_{k,l}` do not depend on the numbering of the components: links that are
equivalent as oriented links with unnumbered components have the same coefficients. -/
theorem kauffmanCoefficient_eq_of_equivalent {n : ℕ}
    (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : L.Equivalent L') (k l : ℕ) :
    L.kauffmanCoefficient k l = L'.kauffmanCoefficient k l := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link L
  unfold kauffmanCoefficient
  rw [dubrovnikPolynomial_eq_of_isDiagramOf L L' D o hD ((hD.reindex σ).of_isotopic hσ)]

/-- The coefficients `p_{k,l}` of links in `ℝ³` are invariants of links in the 3-sphere: two
links whose images in the sphere are isotopic there have the same coefficients. -/
theorem kauffmanCoefficient_eq_of_isotopic_toSphere {n : ℕ}
    (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : L.toSphere.IsotopicB L'.toSphere)
    (k l : ℕ) : L.kauffmanCoefficient k l = L'.kauffmanCoefficient k l :=
  kauffmanCoefficient_eq_of_isotopic L L' (Knot.Link.isotopic_toSphere_iff.1 h) k l

/-- Reversing all components of a link does not change its Dubrovnik polynomial: the writhe of a
diagram does not change when every strand is reversed. -/
theorem dubrovnikPolynomial_reverse {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.reverse.dubrovnikPolynomial = L.dubrovnikPolynomial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [dubrovnikPolynomial_of_isEmpty, dubrovnikPolynomial_of_isEmpty]
  · obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link L
    obtain ⟨o', ho', hD'⟩ := (PD.PresentsSanity.isDiagramOf_mirror_reverse_reindex D o L hD).2.1
    obtain ⟨Λ, hΛ⟩ := exists_isDubrovnik_kauffmanA
    rw [dubrovnikPolynomial_eq L hn.ne' Λ hΛ D o hD,
      dubrovnikPolynomial_eq L.reverse hn.ne' Λ hΛ D o' hD', D.writhe_eq_of_out_eq_not ho']

/-- The coefficients `p_{k,l}` of a knot do not depend on its direction: reversing all
components of a link does not change them. -/
theorem kauffmanCoefficient_reverse {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (k l : ℕ) : L.reverse.kauffmanCoefficient k l = L.kauffmanCoefficient k l := by
  unfold kauffmanCoefficient
  rw [dubrovnikPolynomial_reverse]

/-! ### The relation at a crossing -/

/-- The relation of the Dubrovnik form, for links: let four links with at least one component
have oriented diagrams `D₊`, `D₋`, `D₀`, `D∞` which, without their directions, are the same
outside one crossing, where the first two have the two crossings and the last two the two
smoothings.  Then
`a ^ w(D₊) DK(L₊) - a ^ w(D₋) DK(L₋) = z (a ^ w(D₀) DK(L₀) - a ^ w(D∞) DK(L∞))`. -/
theorem dubrovnikPolynomial_relation {n₁ n₂ n₃ n₄ : ℕ} (Dp Dm D0 Di : PD)
    (hq : PD.IsKauffmanQuadruple Dp Dm D0 Di) (op : Dp.Orientation) (om : Dm.Orientation)
    (o0 : D0.Orientation) (oi : Di.Orientation)
    (Lp : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n₁ + 1))
    (Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n₂ + 1))
    (L0 : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n₃ + 1))
    (Li : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n₄ + 1)) (hp : Dp.IsDiagramOf op Lp)
    (hm : Dm.IsDiagramOf om Lm) (h0 : D0.IsDiagramOf o0 L0) (hi : Di.IsDiagramOf oi Li) :
    C (T (Dp.writhe op)) * Lp.dubrovnikPolynomial - C (T (Dm.writhe om)) * Lm.dubrovnikPolynomial =
      T 1 * (C (T (D0.writhe o0)) * L0.dubrovnikPolynomial -
        C (T (Di.writhe oi)) * Li.dubrovnikPolynomial) := by
  obtain ⟨Λ, hΛ⟩ := exists_isDubrovnik_kauffmanA
  have key : ∀ (n : ℕ) (D : PD) (o : D.Orientation)
      (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)), D.IsDiagramOf o L →
      C (T (D.writhe o)) * L.dubrovnikPolynomial = Λ D := by
    intro n D o L h
    rw [dubrovnikPolynomial_eq L n.succ_ne_zero Λ hΛ D o h, coe_kauffmanA_zpow, ← mul_assoc,
      ← map_mul, ← T_add, add_neg_cancel, T_zero, map_one, one_mul]
  rw [key _ Dp op Lp hp, key _ Dm om Lm hm, key _ D0 o0 L0 h0, key _ Di oi Li hi]
  exact hΛ.planarForm.2.2.2.2.2 Dp Dm D0 Di hp.isPlanar hm.isPlanar h0.isPlanar hi.isPlanar hq

/-! ### Values of the Dubrovnik polynomial -/

/-- There is a function on oriented diagrams with the properties of the Dubrovnik form of the
Kauffman polynomial of diagrams in the variables `a` and `z`. -/
theorem exists_isDubrovnikF_kauffmanA :
    ∃ F : (Σ D : PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹], IsDubrovnikF kauffmanA (T 1) F := by
  obtain ⟨Λ, hΛ⟩ := exists_isDubrovnik_kauffmanA
  exact ⟨fun X => ((kauffmanA ^ (-X.1.writhe X.2) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) *
    Λ X.1, IsDubrovnikF.of_planarForm ⟨Λ, hΛ, fun _ _ _ => rfl⟩⟩

/-- The Dubrovnik polynomial of the unknot is `1`. -/
theorem dubrovnikPolynomial_unknot : unknot.dubrovnikPolynomial = 1 := by
  obtain ⟨F, hF⟩ := exists_isDubrovnikF_kauffmanA
  have o : (Example.unlink 1).Orientation := Example.unlinkOrientation 1 fun _ => true
  rw [dubrovnikPolynomial_eq_of_isDubrovnikF unknot one_ne_zero F hF (Example.unlink 1) o
    (PD.PresentsSanity.isDiagramOf_unknot o)]
  exact KauffmanSanity.dubrovnikF_unknot hF o

/-- The trivial link with `k + 1` components has Dubrovnik polynomial
`((a - a⁻¹) z⁻¹ + 1) ^ k`, the power of the factor of a disjoint circle. -/
theorem dubrovnikPolynomial_unlink (k : ℕ) :
    (trivialLink (k + 1)).dubrovnikPolynomial = ((C (T 1) - C (T (-1))) * T (-1) + 1) ^ k := by
  obtain ⟨Λ, hΛ⟩ := exists_isDubrovnik_kauffmanA
  have o : (Example.unlink (k + 1)).Orientation :=
    Example.unlinkOrientation (k + 1) fun _ => true
  have hw : (Example.unlink (k + 1)).writhe o = 0 := rfl
  rw [dubrovnikPolynomial_eq (trivialLink (k + 1)) k.succ_ne_zero Λ hΛ (Example.unlink (k + 1)) o
    ((PD.PresentsSanity.isDiagramOf_unlink_iff (k + 1) o _).2 (trivialLink_isotopic_unlink _)),
    hw, neg_zero, zpow_zero, Units.val_one, one_mul]
  have hz : (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) * T (-1) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  have h1 := KauffmanSanity.dubrovnik_unlink hΛ k
  rw [coe_kauffmanA.1, coe_kauffmanA.2] at h1
  refine (isLeftRegular_z.pow k) ?_
  change T 1 ^ k * Λ (Example.unlink (k + 1)) =
    T 1 ^ k * ((C (T 1) - C (T (-1))) * T (-1) + 1) ^ k
  rw [h1, ← mul_pow]
  congr 1
  linear_combination (-(C (T 1) - C (T (-1)))) * hz

/-- The Dubrovnik form of Kauffman's invariant of regular isotopy of the standard diagram of the
Hopf link is `(a - a⁻¹) (z + z⁻¹) + 1`. -/
theorem dubrovnik_hopf (Λ : PD → ℤ[T;T⁻¹][T;T⁻¹]) (hΛ : IsDubrovnik kauffmanA (T 1) Λ) :
    Λ Example.hopf = (C (T 1) - C (T (-1))) * (T 1 + T (-1)) + 1 := by
  have hz : (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) * T (-1) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  have h1 := KauffmanSanity.dubrovnik_hopf hΛ
  have h2 := KauffmanSanity.dubrovnik_unlink_two hΛ
  rw [coe_kauffmanA.1, coe_kauffmanA.2] at h1 h2
  refine isLeftRegular_z ?_
  change T 1 * Λ Example.hopf = _
  linear_combination T 1 * h1 + h2 - (C (T 1) - C (T (-1))) * hz

/-- The Hopf link `Knot.hopfLink`, whose components have linking number `-1`, has Dubrovnik
polynomial `a ^ 2 * ((a - a⁻¹) (z + z⁻¹) + 1)`: its standard diagram has writhe `-2`. -/
theorem dubrovnikPolynomial_hopfLink :
    hopfLink.dubrovnikPolynomial = C (T 2) * ((C (T 1) - C (T (-1))) * (T 1 + T (-1)) + 1) := by
  obtain ⟨Λ, hΛ⟩ := exists_isDubrovnik_kauffmanA
  have hw : Example.hopf.writhe Example.hopfOrientationNeg = -2 := by decide
  rw [dubrovnikPolynomial_eq hopfLink two_ne_zero Λ hΛ Example.hopf Example.hopfOrientationNeg
    PD.PresentsSanity.isDiagramOf_hopfLink.1, hw, coe_kauffmanA_zpow, dubrovnik_hopf Λ hΛ]
  rfl

/-- The left-handed trefoil has Dubrovnik polynomial
`(2 a ^ 2 - a ^ 4) + (a ^ 5 - a ^ 3) z + (a ^ 2 - a ^ 4) z ^ 2`. -/
theorem dubrovnikPolynomial_leftTrefoil :
    leftTrefoil.dubrovnikPolynomial =
      (2 * (C (T 2) : ℤ[T;T⁻¹][T;T⁻¹]) - C (T 4)) + (C (T 5) - C (T 3)) * T 1 +
        (C (T 2) - C (T 4)) * T 2 := by
  obtain ⟨F, hF⟩ := exists_isDubrovnikF_kauffmanA
  rw [dubrovnikPolynomial_eq_of_isDubrovnikF leftTrefoil one_ne_zero F hF Example.trefoilLeft
    Example.trefoilLeftOrientation PD.PresentsSanity.isDiagramOf_leftTrefoil,
    KauffmanSanity.dubrovnikF_trefoilLeft hF, coe_kauffmanA.1]
  simp only [← map_pow, T_pow]
  norm_num
  ring

/-- The right-handed trefoil has the Dubrovnik polynomial of the left-handed one with `a⁻¹` in
place of `a` and `-z` in place of `z`:
`(2 a⁻² - a⁻⁴) + (a⁻³ - a⁻⁵) z + (a⁻² - a⁻⁴) z ^ 2`. -/
theorem dubrovnikPolynomial_rightTrefoil :
    rightTrefoil.dubrovnikPolynomial =
      (2 * (C (T (-2)) : ℤ[T;T⁻¹][T;T⁻¹]) - C (T (-4))) + (C (T (-3)) - C (T (-5))) * T 1 +
        (C (T (-2)) - C (T (-4))) * T 2 := by
  obtain ⟨Λ, hΛ⟩ := exists_isDubrovnik_kauffmanA
  rw [dubrovnikPolynomial_eq rightTrefoil one_ne_zero Λ hΛ Example.trefoilRight
    Example.trefoilRightOrientation PD.PresentsSanity.isDiagramOf_rightTrefoil.1,
    KauffmanBracketSanity.writhe_trefoilRight, KauffmanSanity.dubrovnik_trefoilRight hΛ,
    coe_kauffmanA_zpow, coe_kauffmanA.1, coe_kauffmanA.2]
  have h1 : (C (T (-3)) : ℤ[T;T⁻¹][T;T⁻¹]) * C (T 1) = C (T (-2)) := by
    rw [← map_mul, ← T_add]; rfl
  have h2 : (C (T (-3)) : ℤ[T;T⁻¹][T;T⁻¹]) * C (T (-1)) = C (T (-4)) := by
    rw [← map_mul, ← T_add]; rfl
  have h3 : (C (T (-3)) : ℤ[T;T⁻¹][T;T⁻¹]) * C (T (-1)) ^ 2 = C (T (-5)) := by
    rw [← map_pow, T_pow, ← map_mul, ← T_add]; rfl
  have h4 : (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) ^ 2 = T 2 := by rw [T_pow]; rfl
  linear_combination (T 1 ^ 2 + 2) * h1 - (T 1 ^ 2 + 1) * h2 - T 1 * h3 +
    (C (T (-2)) - C (T (-4))) * h4

/-- The figure-eight knot has Dubrovnik polynomial
`(a⁻² - 1 + a ^ 2) + (a⁻¹ - a) z + (a⁻² - 2 + a ^ 2) z ^ 2 + (a⁻¹ - a) z ^ 3`. -/
theorem dubrovnikPolynomial_figureEight :
    figureEight.dubrovnikPolynomial =
      ((C (T (-2)) : ℤ[T;T⁻¹][T;T⁻¹]) - 1 + C (T 2)) + (C (T (-1)) - C (T 1)) * T 1 +
        (C (T (-2)) - 2 + C (T 2)) * T 2 + (C (T (-1)) - C (T 1)) * T 3 := by
  obtain ⟨F, hF⟩ := exists_isDubrovnikF_kauffmanA
  rw [dubrovnikPolynomial_eq_of_isDubrovnikF figureEight one_ne_zero F hF Example.figureEight
    Example.figureEightOrientation PD.PresentsSanity.isDiagramOf_figureEight.1,
    KauffmanSanity.dubrovnikF_figureEight hF, coe_kauffmanA.1, coe_kauffmanA.2]
  simp only [← map_pow, T_pow]
  norm_num

/-! ### Values of the coefficients -/

/-- If the Dubrovnik polynomial of a link is `c z⁻¹ + c₀ + c₁ z + c₂ z ^ 2 + c₃ z ^ 3` with
Laurent polynomials `c`, `c₀`, …, `c₃` in `a`, then `p_{k,l}` is the coefficient of `h ^ k` in
the series `c_l (e ^ h)` for `l ≤ 3`, and `0` for larger `l`; the coefficient `c` of `z⁻¹` is not
read. -/
theorem kauffmanCoefficient_of_eq {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (c c₀ c₁ c₂ c₃ : ℤ[T;T⁻¹])
    (h : L.dubrovnikPolynomial =
      C c * T (-1) + C c₀ * T 0 + C c₁ * T 1 + C c₂ * T 2 + C c₃ * T 3) (k : ℕ) :
    L.kauffmanCoefficient k 0 = PowerSeries.coeff k
        (eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.isUnit_exp ℚ).unit c₀) ∧
      L.kauffmanCoefficient k 1 = PowerSeries.coeff k
        (eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.isUnit_exp ℚ).unit c₁) ∧
      L.kauffmanCoefficient k 2 = PowerSeries.coeff k
        (eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.isUnit_exp ℚ).unit c₂) ∧
      L.kauffmanCoefficient k 3 = PowerSeries.coeff k
        (eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.isUnit_exp ℚ).unit c₃) ∧
      ∀ l : ℕ, 4 ≤ l → L.kauffmanCoefficient k l = 0 := by
  unfold kauffmanCoefficient
  rw [h]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul_T]
  refine ⟨?_, ?_, ?_, ?_, fun l hl => ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have hm : ¬ ((-1 : ℤ) = (l : ℤ)) := by omega
    have h0 : ¬ ((0 : ℤ) = (l : ℤ)) := by omega
    have h1 : ¬ ((1 : ℤ) = (l : ℤ)) := by omega
    have h2 : ¬ ((2 : ℤ) = (l : ℤ)) := by omega
    have h3 : ¬ ((3 : ℤ) = (l : ℤ)) := by omega
    rw [if_neg hm, if_neg h0, if_neg h1, if_neg h2, if_neg h3]
    simp

/-- A link whose Dubrovnik polynomial is `1` has `p_{0,0} = 1`, and its other coefficients are
`0`: its series is `1`. -/
theorem kauffmanCoefficient_of_dubrovnikPolynomial_eq_one {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hL : L.dubrovnikPolynomial = 1) (k l : ℕ) :
    L.kauffmanCoefficient k l = if k = 0 ∧ l = 0 then 1 else 0 := by
  have h := kauffmanCoefficient_of_eq L 0 1 0 0 0 (by rw [hL]; simp) k
  simp only [map_one, map_zero, PowerSeries.coeff_one] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  rcases Nat.lt_or_ge l 4 with hl | hl
  · interval_cases l
    · rw [h0]; simp
    · rw [h1]; simp
    · rw [h2]; simp
    · rw [h3]; simp
  · rw [h4 l hl, if_neg (by omega)]

/-- The unknot has `p_{0,0} = 1`, and its other coefficients are `0`: its series is `1`. -/
theorem kauffmanCoefficient_unknot (k l : ℕ) :
    unknot.kauffmanCoefficient k l = if k = 0 ∧ l = 0 then 1 else 0 :=
  kauffmanCoefficient_of_dubrovnikPolynomial_eq_one unknot dubrovnikPolynomial_unknot k l

/-- The empty link, which the source does not consider and which has the polynomial `1` here,
has `p_{0,0} = 1`, and its other coefficients are `0`. -/
theorem kauffmanCoefficient_of_isEmpty (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0)
    (k l : ℕ) : L.kauffmanCoefficient k l = if k = 0 ∧ l = 0 then 1 else 0 :=
  kauffmanCoefficient_of_dubrovnikPolynomial_eq_one L (dubrovnikPolynomial_of_isEmpty L) k l

/-- The coefficients of the left-handed trefoil, whose series is
`(2 e ^ (2 h) - e ^ (4 h)) + (e ^ (5 h) - e ^ (3 h)) z + (e ^ (2 h) - e ^ (4 h)) z ^ 2`:
`p_{k,0} = (2 * 2 ^ k - 4 ^ k) / k!`, `p_{k,1} = (5 ^ k - 3 ^ k) / k!`,
`p_{k,2} = (2 ^ k - 4 ^ k) / k!`, and `p_{k,l} = 0` for `l ≥ 3`. -/
theorem kauffmanCoefficient_leftTrefoil (k : ℕ) :
    leftTrefoil.kauffmanCoefficient k 0 = (2 * 2 ^ k - 4 ^ k) / k.factorial ∧
      leftTrefoil.kauffmanCoefficient k 1 = (5 ^ k - 3 ^ k) / k.factorial ∧
      leftTrefoil.kauffmanCoefficient k 2 = (2 ^ k - 4 ^ k) / k.factorial ∧
      ∀ l : ℕ, 3 ≤ l → leftTrefoil.kauffmanCoefficient k l = 0 := by
  have h := kauffmanCoefficient_of_eq leftTrefoil 0 (2 * T 2 - T 4) (T 5 - T 3) (T 2 - T 4) 0
    (by
      rw [dubrovnikPolynomial_leftTrefoil]
      simp only [T_zero, mul_one, map_zero, zero_mul, zero_add, add_zero, map_sub, map_mul,
        map_ofNat]) k
  simp only [two_mul, map_sub, map_add, map_zero, eval₂_T, coeff_exp_zpow] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, fun l hl => ?_⟩
  · rw [h0]; push_cast; ring
  · rw [h1]; push_cast; ring
  · rw [h2]; push_cast; ring
  · rcases Nat.lt_or_ge l 4 with hl' | hl'
    · obtain rfl : l = 3 := by omega
      exact h3
    · exact h4 l hl'

/-- The coefficients of the right-handed trefoil, whose series is
`(2 e ^ (-2 h) - e ^ (-4 h)) + (e ^ (-3 h) - e ^ (-5 h)) z + (e ^ (-2 h) - e ^ (-4 h)) z ^ 2`:
`p_{k,0} = (2 * (-2) ^ k - (-4) ^ k) / k!`, `p_{k,1} = ((-3) ^ k - (-5) ^ k) / k!`,
`p_{k,2} = ((-2) ^ k - (-4) ^ k) / k!`, and `p_{k,l} = 0` for `l ≥ 3`. -/
theorem kauffmanCoefficient_rightTrefoil (k : ℕ) :
    rightTrefoil.kauffmanCoefficient k 0 = (2 * (-2) ^ k - (-4) ^ k) / k.factorial ∧
      rightTrefoil.kauffmanCoefficient k 1 = ((-3) ^ k - (-5) ^ k) / k.factorial ∧
      rightTrefoil.kauffmanCoefficient k 2 = ((-2) ^ k - (-4) ^ k) / k.factorial ∧
      ∀ l : ℕ, 3 ≤ l → rightTrefoil.kauffmanCoefficient k l = 0 := by
  have h := kauffmanCoefficient_of_eq rightTrefoil 0 (2 * T (-2) - T (-4)) (T (-3) - T (-5))
    (T (-2) - T (-4)) 0
    (by
      rw [dubrovnikPolynomial_rightTrefoil]
      simp only [T_zero, mul_one, map_zero, zero_mul, zero_add, add_zero, map_sub, map_mul,
        map_ofNat]) k
  simp only [two_mul, map_sub, map_add, map_zero, eval₂_T, coeff_exp_zpow] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, fun l hl => ?_⟩
  · rw [h0]; push_cast; ring
  · rw [h1]; push_cast; ring
  · rw [h2]; push_cast; ring
  · rcases Nat.lt_or_ge l 4 with hl' | hl'
    · obtain rfl : l = 3 := by omega
      exact h3
    · exact h4 l hl'

/-- The two trefoils are mirror images of each other, and their coefficients differ by signs:
`p_{k,l}` of the right-handed trefoil is `(-1) ^ (k + l)` times that of the left-handed one. -/
theorem kauffmanCoefficient_rightTrefoil_eq (k l : ℕ) :
    rightTrefoil.kauffmanCoefficient k l =
      (-1) ^ (k + l) * leftTrefoil.kauffmanCoefficient k l := by
  obtain ⟨r0, r1, r2, r3⟩ := kauffmanCoefficient_rightTrefoil k
  obtain ⟨l0, l1, l2, l3⟩ := kauffmanCoefficient_leftTrefoil k
  have e : ∀ x : ℚ, (-x) ^ k = (-1) ^ k * x ^ k := fun x => neg_pow x k
  rcases Nat.lt_or_ge l 3 with hl | hl
  · interval_cases l
    · rw [r0, l0, e 2, e 4, add_zero]; ring
    · rw [r1, l1, e 3, e 5, pow_succ]; ring
    · rw [r2, l2, e 2, e 4, pow_add]; ring
  · rw [r3 l hl, l3 l hl, mul_zero]

/-- The coefficients of the figure-eight knot, whose series is
`(e ^ (-2 h) - 1 + e ^ (2 h)) + (e ^ (-h) - e ^ h) z + (e ^ (-2 h) - 2 + e ^ (2 h)) z ^ 2 +
(e ^ (-h) - e ^ h) z ^ 3`: here `0 ^ k` is `1` for `k = 0` and `0` otherwise. -/
theorem kauffmanCoefficient_figureEight (k : ℕ) :
    figureEight.kauffmanCoefficient k 0 = ((-2) ^ k - 0 ^ k + 2 ^ k) / k.factorial ∧
      figureEight.kauffmanCoefficient k 1 = ((-1) ^ k - 1) / k.factorial ∧
      figureEight.kauffmanCoefficient k 2 = ((-2) ^ k - 2 * 0 ^ k + 2 ^ k) / k.factorial ∧
      figureEight.kauffmanCoefficient k 3 = ((-1) ^ k - 1) / k.factorial ∧
      ∀ l : ℕ, 4 ≤ l → figureEight.kauffmanCoefficient k l = 0 := by
  have h := kauffmanCoefficient_of_eq figureEight 0 (T (-2) - T 0 + T 2) (T (-1) - T 1)
    (T (-2) - (T 0 + T 0) + T 2) (T (-1) - T 1)
    (by
      rw [dubrovnikPolynomial_figureEight]
      simp only [T_zero, mul_one, map_zero, zero_mul, zero_add, map_sub, map_add, map_one]
      ring) k
  simp only [map_sub, map_add, eval₂_T, coeff_exp_zpow] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_, h4⟩
  · rw [h0]; push_cast; ring
  · rw [h1]; push_cast; ring
  · rw [h2]; push_cast; ring
  · rw [h3]; push_cast; ring

/-- The figure-eight knot is its own mirror image, and its coefficients `p_{k,l}` with `k + l`
odd are `0`. -/
theorem kauffmanCoefficient_figureEight_of_odd (k l : ℕ) (h : Odd (k + l)) :
    figureEight.kauffmanCoefficient k l = 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := kauffmanCoefficient_figureEight k
  rcases Nat.lt_or_ge l 4 with hl | hl
  · interval_cases l
    · have hk : Odd k := h
      rw [h0, hk.neg_pow, zero_pow (by rintro rfl; simp at hk)]
      simp
    · have hk : Even k := by
        rcases Nat.even_or_odd k with hk | hk
        · exact hk
        · exact absurd h (by rw [Nat.not_odd_iff_even]; exact hk.add_one)
      rw [h1, hk.neg_pow, one_pow, sub_self, zero_div]
    · have hk : Odd k := by
        rcases Nat.even_or_odd k with hk | hk
        · exact absurd h (by rw [Nat.not_odd_iff_even]; exact hk.add (by decide))
        · exact hk
      rw [h2, hk.neg_pow, zero_pow (by rintro rfl; simp at hk)]
      simp
    · have hk : Even k := by
        rcases Nat.even_or_odd k with hk | hk
        · exact hk
        · exact absurd h (by rw [Nat.not_odd_iff_even]; exact hk.add_odd (by decide))
      rw [h3, hk.neg_pow, one_pow, sub_self, zero_div]
  · exact h4 l hl

/-- The coefficients of the Hopf link `Knot.hopfLink`, whose Dubrovnik polynomial
`(a ^ 3 - a) z⁻¹ + a ^ 2 + (a ^ 3 - a) z` has a term with `z⁻¹`: `p_{k,0} = 2 ^ k / k!`,
`p_{k,1} = (3 ^ k - 1) / k!`, and `p_{k,l} = 0` for `l ≥ 2`. -/
theorem kauffmanCoefficient_hopfLink (k : ℕ) :
    hopfLink.kauffmanCoefficient k 0 = 2 ^ k / k.factorial ∧
      hopfLink.kauffmanCoefficient k 1 = (3 ^ k - 1) / k.factorial ∧
      ∀ l : ℕ, 2 ≤ l → hopfLink.kauffmanCoefficient k l = 0 := by
  have h := kauffmanCoefficient_of_eq hopfLink (T 3 - T 1) (T 2) (T 3 - T 1) 0 0
    (by
      rw [dubrovnikPolynomial_hopfLink]
      have h1 : (C (T 2) : ℤ[T;T⁻¹][T;T⁻¹]) * C (T 1) = C (T 3) := by
        rw [← map_mul, ← T_add]; rfl
      have h2 : (C (T 2) : ℤ[T;T⁻¹][T;T⁻¹]) * C (T (-1)) = C (T 1) := by
        rw [← map_mul, ← T_add]; rfl
      simp only [T_zero, mul_one, map_zero, zero_mul, add_zero, map_sub]
      linear_combination (T 1 + T (-1)) * h1 - (T 1 + T (-1)) * h2) k
  simp only [map_sub, map_zero, eval₂_T, coeff_exp_zpow] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, fun l hl => ?_⟩
  · rw [h0]; push_cast; ring
  · rw [h1]; push_cast; ring
  · rcases Nat.lt_or_ge l 4 with hl' | hl'
    · interval_cases l
      · exact h2
      · exact h3
    · exact h4 l hl'

/-- The coefficients do not read the negative powers of `z`, which occur for links of several
components: the trivial link with two components, whose Dubrovnik polynomial is
`(a - a⁻¹) z⁻¹ + 1`, has the coefficients of the unknot. -/
theorem kauffmanCoefficient_trivialLink_two (k l : ℕ) :
    (trivialLink 2).kauffmanCoefficient k l = unknot.kauffmanCoefficient k l := by
  have h := kauffmanCoefficient_of_eq (trivialLink 2) (T 1 - T (-1)) 1 0 0 0
    (by
      rw [dubrovnikPolynomial_unlink 1]
      simp only [pow_one, T_zero, mul_one, map_zero, zero_mul, add_zero, map_sub, map_one]) k
  simp only [map_one, map_zero, PowerSeries.coeff_one] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  rw [kauffmanCoefficient_unknot]
  rcases Nat.lt_or_ge l 4 with hl | hl
  · interval_cases l
    · rw [h0]; simp
    · rw [h1]; simp
    · rw [h2]; simp
    · rw [h3]; simp
  · rw [h4 l hl, if_neg (by omega)]

/-- The first coefficients of the left-handed trefoil: `p_{0,0} = 1`, `p_{1,0} = 0`,
`p_{2,0} = -4`, `p_{1,1} = 2`, `p_{2,1} = 8`, `p_{1,2} = -2` and `p_{2,2} = -6`. -/
theorem kauffmanCoefficient_leftTrefoil_low :
    leftTrefoil.kauffmanCoefficient 0 0 = 1 ∧ leftTrefoil.kauffmanCoefficient 1 0 = 0 ∧
      leftTrefoil.kauffmanCoefficient 2 0 = -4 ∧ leftTrefoil.kauffmanCoefficient 1 1 = 2 ∧
      leftTrefoil.kauffmanCoefficient 2 1 = 8 ∧ leftTrefoil.kauffmanCoefficient 1 2 = -2 ∧
      leftTrefoil.kauffmanCoefficient 2 2 = -6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(kauffmanCoefficient_leftTrefoil 0).1]; norm_num [Nat.factorial]
  · rw [(kauffmanCoefficient_leftTrefoil 1).1]; norm_num [Nat.factorial]
  · rw [(kauffmanCoefficient_leftTrefoil 2).1]; norm_num [Nat.factorial]
  · rw [(kauffmanCoefficient_leftTrefoil 1).2.1]; norm_num [Nat.factorial]
  · rw [(kauffmanCoefficient_leftTrefoil 2).2.1]; norm_num [Nat.factorial]
  · rw [(kauffmanCoefficient_leftTrefoil 1).2.2.1]; norm_num [Nat.factorial]
  · rw [(kauffmanCoefficient_leftTrefoil 2).2.2.1]; norm_num [Nat.factorial]


/-! ### The value at `h = 0` -/

/-- The constant function `1` has the properties of the Dubrovnik form of Kauffman's invariant
of regular isotopy with the parameter `a = 1`, for every `z`. -/
theorem isDubrovnik_one_const {R : Type*} [CommRing R] (z : R) :
    IsDubrovnik (1 : Rˣ) z fun _ => (1 : R) :=
  IsDubrovnik.of_planarForm ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => by simp,
    fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ _ => by simp⟩

/-- At `a = 1` the Dubrovnik polynomial of every link is `1`: the Laurent polynomial in `z`
whose coefficients are the sums of the coefficients of those of `DK(L)` is `1`. -/
theorem mapRingHom_dubrovnikPolynomial {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    AddMonoidAlgebra.mapRingHom ℤ (eval₂ (RingHom.id ℤ) 1) L.dubrovnikPolynomial = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [dubrovnikPolynomial_of_isEmpty, map_one]
  · obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link L
    obtain ⟨Λ, hΛ⟩ := exists_isDubrovnik_kauffmanA
    have hC : ∀ c : ℤ[T;T⁻¹], AddMonoidAlgebra.mapRingHom ℤ (eval₂ (RingHom.id ℤ) 1)
        (C c : ℤ[T;T⁻¹][T;T⁻¹]) = C (eval₂ (RingHom.id ℤ) 1 c) := fun c =>
      AddMonoidAlgebra.mapRingHom_single _ _ _
    have hT : ∀ m : ℤ, AddMonoidAlgebra.mapRingHom ℤ (eval₂ (RingHom.id ℤ) 1)
        (T m : ℤ[T;T⁻¹][T;T⁻¹]) = T m := fun m => by
      change AddMonoidAlgebra.mapRingHom ℤ _ (AddMonoidAlgebra.single m 1) = _
      rw [AddMonoidAlgebra.mapRingHom_single, map_one]
      rfl
    have ha : Units.map (AddMonoidAlgebra.mapRingHom ℤ (eval₂ (RingHom.id ℤ) 1) :
        ℤ[T;T⁻¹][T;T⁻¹] →* ℤ[T;T⁻¹]) kauffmanA = 1 := by
      apply Units.ext
      change AddMonoidAlgebra.mapRingHom ℤ (eval₂ (RingHom.id ℤ) 1) (C (T 1)) = 1
      rw [hC, eval₂_T, one_zpow, Units.val_one, map_one]
    have h1 := KauffmanSanity.isDubrovnik_map
      (AddMonoidAlgebra.mapRingHom ℤ (eval₂ (RingHom.id ℤ) 1)) hΛ
    rw [ha, hT] at h1
    have h2 := h1.eq_of_isPlanar (isUnit_T 1).isRegular.left (isDubrovnik_one_const _) D
      hD.isPlanar (pos_of_isDiagramOf L hn.ne' D o hD)
    rw [dubrovnikPolynomial_eq L hn.ne' Λ hΛ D o hD, map_mul, coe_kauffmanA_zpow, hC, eval₂_T,
      one_zpow, Units.val_one, map_one, one_mul]
    exact h2

/-- The coefficients with `k = 0`, the values at `h = 0`: `p_{0,0} = 1` and `p_{0,l} = 0` for
`l > 0`, for every link.  At `a = 1` the Dubrovnik polynomial is `1`. -/
theorem kauffmanCoefficient_zero {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (l : ℕ) :
    L.kauffmanCoefficient 0 l = if l = 0 then 1 else 0 := by
  have hs : ∀ p : ℤ[T;T⁻¹], PowerSeries.coeff 0
      (eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.isUnit_exp ℚ).unit p) =
        ((eval₂ (RingHom.id ℤ) 1 p : ℤ) : ℚ) := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Int.cast_add]
    | C_mul_T m c =>
      rw [eval₂_C_mul_T, eval₂_C_mul_T, eq_intCast, ← zsmul_eq_mul, map_zsmul, coeff_exp_zpow]
      simp
  have h1 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff (l : ℤ)) (mapRingHom_dubrovnikPolynomial L)
  beta_reduce at h1
  rw [AddMonoidAlgebra.coeff_mapRingHom] at h1
  unfold kauffmanCoefficient
  rw [hs, h1, ← map_one C, C_apply]
  simp

/-! ### The Dubrovnik form and the Kauffman polynomial of a knot -/

/-- The value of a Laurent polynomial in `a` and `z` with integer coefficients at a unit `a` and
a unit `z` of a commutative ring sends the variable `a` to `a`, as a unit, and the variable `z`
to `z`. -/
theorem eval₂_eval₂_variables {R : Type*} [CommRing R] (a z : Rˣ) :
    Units.map (eval₂ (eval₂ (Int.castRingHom R) a) z : ℤ[T;T⁻¹][T;T⁻¹] →* R) kauffmanA = a ∧
      eval₂ (eval₂ (Int.castRingHom R) a) z (T 1) = z := by
  constructor
  · apply Units.ext
    change eval₂ (eval₂ (Int.castRingHom R) a) z (C (T 1)) = a
    rw [eval₂_C, eval₂_T, zpow_one]
  · rw [eval₂_T, zpow_one]

/-- **The Dubrovnik form is the Kauffman polynomial at `(-i a, i z)`, for knots.**  Let `a`, `z`
and `i` be units of a commutative ring with `i * i = -1`.  For every knot `K` the value
`DK(K)(a, z)` of its Dubrovnik polynomial is the value `F(K)(-i a, i z)` of its Kauffman
polynomial. -/
theorem eval₂_dubrovnikPolynomial_eq {R : Type*} [CommRing R] (a z i : Rˣ)
    (hi : (i : R) * i = -1) (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    eval₂ (eval₂ (Int.castRingHom R) a) z K.dubrovnikPolynomial =
      eval₂ (eval₂ (Int.castRingHom R) (-(i * a))) (i * z) K.kauffmanPolynomial := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link K
  obtain ⟨Λ, hΛ⟩ := exists_isDubrovnik_kauffmanA
  obtain ⟨Λ', hΛ'⟩ := exists_isKauffmanLambda_kauffmanA
  have h1 := KauffmanSanity.isDubrovnik_map (eval₂ (eval₂ (Int.castRingHom R) a) z) hΛ
  rw [(eval₂_eval₂_variables a z).1, (eval₂_eval₂_variables a z).2] at h1
  have h2 := KauffmanSanity.isKauffmanLambda_map
    (eval₂ (eval₂ (Int.castRingHom R) (-(i * a))) (i * z)) hΛ'
  rw [(eval₂_eval₂_variables (-(i * a)) (i * z)).1,
    (eval₂_eval₂_variables (-(i * a)) (i * z)).2] at h2
  have hF : IsDubrovnikF a (z : R) fun X : Σ D : PD, D.Orientation =>
      ((a ^ (-X.1.writhe X.2) : Rˣ) : R) *
        eval₂ (eval₂ (Int.castRingHom R) a) z (Λ X.1) :=
    IsDubrovnikF.of_planarForm ⟨_, h1, fun _ _ _ => rfl⟩
  have hF' : IsKauffmanF (-(i * a)) ((i * z : Rˣ) : R) fun X : Σ D : PD, D.Orientation =>
      (((-(i * a)) ^ (-X.1.writhe X.2) : Rˣ) : R) *
        eval₂ (eval₂ (Int.castRingHom R) (-(i * a))) (i * z) (Λ' X.1) :=
    IsKauffmanF.of_planarForm ⟨_, h2, fun _ _ _ => rfl⟩
  obtain ⟨G, hG, hGF⟩ := hF.exists_isKauffmanF_twist (-i)
    (by rw [Units.val_neg, neg_mul_neg, hi])
  have e1 : -i * a = -(i * a) := neg_mul i a
  have e2 : -(((-i : Rˣ) : R) * z) = ((i * z : Rˣ) : R) := by
    rw [Units.val_neg, neg_mul, neg_neg, Units.val_mul]
  rw [e1, e2] at hG
  have h3 := hG.eq_of_isPlanar (i * z).isUnit.isRegular.left hF' D o hD.isPlanar
    (pos_of_isDiagramOf K one_ne_zero D o hD)
  rw [hGF D o hD.isPlanar hD.numComponents_eq] at h3
  rw [dubrovnikPolynomial_eq K one_ne_zero Λ hΛ D o hD,
    kauffmanPolynomial_eq K one_ne_zero Λ' hΛ' D o hD, map_mul, map_mul, coe_kauffmanA_zpow,
    eval₂_C, eval₂_C, eval₂_T, eval₂_T]
  exact h3

/-- The series that a Laurent polynomial in `a` with integer coefficients becomes at `a = e ^ h`
has the same coefficients over the complex numbers as over the rational numbers. -/
theorem coeff_eval₂_exp_complex (c : ℤ[T;T⁻¹]) (k : ℕ) :
    PowerSeries.coeff k
        (eval₂ (Int.castRingHom (PowerSeries ℂ)) (PowerSeries.isUnit_exp ℂ).unit c) =
      ((PowerSeries.coeff k
        (eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.isUnit_exp ℚ).unit c) : ℚ) : ℂ) := by
  induction c using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, Rat.cast_add]
  | C_mul_T m c =>
    rw [eval₂_C_mul_T, eval₂_C_mul_T, eq_intCast, eq_intCast, ← zsmul_eq_mul, ← zsmul_eq_mul,
      map_zsmul, map_zsmul, coe_exp_zpow, coe_exp_zpow, PowerSeries.coeff_rescale,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
    simp

/-- The value of a Laurent polynomial in `a` and `z` at the constant `u` and at `v z`, for units
`u`, `v` of a commutative ring `S`, as a Laurent polynomial in `z` over `S`: its coefficient of
`z ^ l` is `v ^ l` times the value at `u` of the coefficient of `z ^ l`. -/
theorem coeff_eval₂_eval₂ {S : Type*} [CommRing S] (u v : Sˣ) (p : ℤ[T;T⁻¹][T;T⁻¹]) (l : ℤ) :
    (eval₂ (eval₂ (Int.castRingHom S[T;T⁻¹]) (Units.map (C : S →+* S[T;T⁻¹]).toMonoidHom u))
        (Units.map (C : S →+* S[T;T⁻¹]).toMonoidHom v * (isUnit_T 1).unit) p).coeff l =
      ((v ^ l : Sˣ) : S) * eval₂ (Int.castRingHom S) u (p.coeff l) := by
  have hC : ∀ c : ℤ[T;T⁻¹], eval₂ (Int.castRingHom S[T;T⁻¹])
      (Units.map (C : S →+* S[T;T⁻¹]).toMonoidHom u) c = C (eval₂ (Int.castRingHom S) u c) := by
    intro c
    induction c using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | C_mul_T m c =>
      rw [eval₂_C_mul_T, eval₂_C_mul_T, ← map_zpow, Units.coe_map, map_mul, eq_intCast,
        eq_intCast, map_intCast]
      rfl
  have hT : ∀ m : ℤ, (((isUnit_T 1).unit ^ m : (S[T;T⁻¹])ˣ) : S[T;T⁻¹]) = T m := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add, zpow_one, Units.val_mul, ih, T_add]; rfl
    | pred i ih =>
      rw [zpow_sub, zpow_one, Units.val_mul, ih, T_sub]
      congr 1
      exact Units.inv_eq_of_mul_eq_one_right (by
        show (T 1 : S[T;T⁻¹]) * T (-1) = 1
        rw [← T_add, add_neg_cancel, T_zero])
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hp, hq, map_add, mul_add]
  | C_mul_T m c =>
    rw [eval₂_C_mul_T, hC, mul_zpow, Units.val_mul, hT, ← map_zpow, Units.coe_map, ← mul_assoc]
    change (C (eval₂ (Int.castRingHom S) u c) * C ((v ^ m : Sˣ) : S) * T m).coeff l = _
    rw [← map_mul, ← single_eq_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [h, mul_comm]
    · rw [map_zero, mul_zero]

/-- **The coefficients `p_{k,l}` from the Kauffman polynomial.**  For a knot `K` the coefficient
`p_{k,l}(K)` is the coefficient of `h ^ k z ^ l` in `F(K)(-i e ^ h, i z)`, where `F(K)` is the
Kauffman polynomial of `K` and `i` is the imaginary unit: it is `i ^ l` times the coefficient of
`h ^ k` in the series, with complex coefficients, that the coefficient of `z ^ l` of `F(K)`
becomes at `a = -i e ^ h`. -/
theorem kauffmanCoefficient_eq_coeff_kauffmanPolynomial
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (k l : ℕ) (i : (PowerSeries ℂ)ˣ)
    (hi : (i : PowerSeries ℂ) = PowerSeries.C Complex.I) :
    ((K.kauffmanCoefficient k l : ℚ) : ℂ) = Complex.I ^ l * PowerSeries.coeff k
      (eval₂ (Int.castRingHom (PowerSeries ℂ)) (-(i * (PowerSeries.isUnit_exp ℂ).unit))
        (K.kauffmanPolynomial.coeff (l : ℤ))) := by
  obtain ⟨j, hj⟩ : ∃ j : ((PowerSeries ℂ)[T;T⁻¹])ˣ,
      j = Units.map (C : PowerSeries ℂ →+* (PowerSeries ℂ)[T;T⁻¹]).toMonoidHom i := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ((PowerSeries ℂ)[T;T⁻¹])ˣ,
      e = Units.map (C : PowerSeries ℂ →+* (PowerSeries ℂ)[T;T⁻¹]).toMonoidHom
        (PowerSeries.isUnit_exp ℂ).unit := ⟨_, rfl⟩
  have hjj : (j : (PowerSeries ℂ)[T;T⁻¹]) * j = -1 := by
    rw [hj, Units.coe_map]
    change C (i : PowerSeries ℂ) * C (i : PowerSeries ℂ) = -1
    rw [← map_mul, hi, ← map_mul, Complex.I_mul_I, map_neg, map_neg, map_one, map_one]
  have key := eval₂_dubrovnikPolynomial_eq e
    (Units.map (C : PowerSeries ℂ →+* (PowerSeries ℂ)[T;T⁻¹]).toMonoidHom 1 * (isUnit_T 1).unit)
    j hjj K
  have e1 : -(j * e) = Units.map (C : PowerSeries ℂ →+* (PowerSeries ℂ)[T;T⁻¹]).toMonoidHom
      (-(i * (PowerSeries.isUnit_exp ℂ).unit)) := by
    rw [hj, he]
    apply Units.ext
    simp
  have e2 : j * (Units.map (C : PowerSeries ℂ →+* (PowerSeries ℂ)[T;T⁻¹]).toMonoidHom 1 *
      (isUnit_T 1).unit) =
        Units.map (C : PowerSeries ℂ →+* (PowerSeries ℂ)[T;T⁻¹]).toMonoidHom i *
          (isUnit_T 1).unit := by
    rw [hj, map_one, one_mul]
  rw [e1, e2, he] at key
  have key2 := congrArg (fun p : (PowerSeries ℂ)[T;T⁻¹] => PowerSeries.coeff k (p.coeff (l : ℤ)))
    key
  beta_reduce at key2
  rw [coeff_eval₂_eval₂, coeff_eval₂_eval₂, one_zpow, Units.val_one, one_mul,
    coeff_eval₂_exp_complex, zpow_natCast, Units.val_pow_eq_pow_val, hi, ← map_pow,
    PowerSeries.coeff_C_mul] at key2
  exact key2

/-! ### What the coefficients tell apart -/

/-- The coefficients tell the trefoils from the unknot and from each other, and the figure-eight
knot from the unknot: `p_{1,1}` is `2` for both trefoils and `0` for the unknot, `p_{1,2}` is
`-2` for the left-handed and `2` for the right-handed trefoil, and `p_{2,0}` is `4` for the
figure-eight knot and `0` for the unknot.  So these knots are not isotopic. -/
theorem kauffmanCoefficient_ne :
    leftTrefoil.kauffmanCoefficient 1 1 ≠ unknot.kauffmanCoefficient 1 1 ∧
      rightTrefoil.kauffmanCoefficient 1 1 ≠ unknot.kauffmanCoefficient 1 1 ∧
      leftTrefoil.kauffmanCoefficient 1 2 ≠ rightTrefoil.kauffmanCoefficient 1 2 ∧
      figureEight.kauffmanCoefficient 2 0 ≠ unknot.kauffmanCoefficient 2 0 ∧
      ¬ leftTrefoil.IsotopicB unknot ∧ ¬ rightTrefoil.IsotopicB unknot ∧
      ¬ leftTrefoil.IsotopicB rightTrefoil ∧ ¬ figureEight.IsotopicB unknot := by
  have h : leftTrefoil.kauffmanCoefficient 1 1 ≠ unknot.kauffmanCoefficient 1 1 ∧
      rightTrefoil.kauffmanCoefficient 1 1 ≠ unknot.kauffmanCoefficient 1 1 ∧
      leftTrefoil.kauffmanCoefficient 1 2 ≠ rightTrefoil.kauffmanCoefficient 1 2 ∧
      figureEight.kauffmanCoefficient 2 0 ≠ unknot.kauffmanCoefficient 2 0 := by
    rw [(kauffmanCoefficient_leftTrefoil 1).2.1, (kauffmanCoefficient_rightTrefoil 1).2.1,
      (kauffmanCoefficient_leftTrefoil 1).2.2.1, (kauffmanCoefficient_rightTrefoil 1).2.2.1,
      (kauffmanCoefficient_figureEight 2).1, kauffmanCoefficient_unknot,
      kauffmanCoefficient_unknot]
    norm_num [Nat.factorial]
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, h4, fun hi => h1 (kauffmanCoefficient_eq_of_isotopic _ _ hi 1 1),
    fun hi => h2 (kauffmanCoefficient_eq_of_isotopic _ _ hi 1 1),
    fun hi => h3 (kauffmanCoefficient_eq_of_isotopic _ _ hi 1 2),
    fun hi => h4 (kauffmanCoefficient_eq_of_isotopic _ _ hi 2 0)⟩

end KauffmanCoefficientSanity

end Link

end Knot
