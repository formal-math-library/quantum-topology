/-
Tests of the Kauffman polynomial of a link.
-/
import Canon.Knot.KauffmanPolynomial
import Canon.Knot.FigureEight
import Canon.Diagram.Presents.Sanity
import Canon.LinkPoly.Kauffman.Sanity
import Canon.Lemmas.Checks.LinkPoly.Kauffman
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.LinkPoly.KauffmanChain
import Canon.Lemmas.LinkPoly.KauffmanUnique
import Canon.Lemmas.Reidemeister.Assembly

/-!
# Tests of the Kauffman polynomial of a link

* Neither the diagram nor the function `Λ` used in the definition matters: the Kauffman
  polynomial of a link with at least one component is `a ^ (-w(D)) * Λ(D)` for every oriented
  diagram `D` of the link and every function `Λ` with the properties of Kauffman's invariant of
  regular isotopy, and it is the value on `D` of every function with the properties of the
  Kauffman polynomial of diagrams (`LinkPoly.IsKauffmanF`).
* It is an invariant of oriented links: of isotopy in `ℝ³`, of isotopy in the 3-sphere, of the
  numbering of the components and of the reversal of all components.
* The relation between four links that differ at one crossing of their diagrams.
* Values: the unknot, the trivial links, the Hopf link and its mirror image, the two trefoils
  and the figure-eight knot.
* What it tells apart: the trefoils from each other and from the unknot, the figure-eight knot
  from the unknot, and the Hopf link from its mirror image and from the trivial link.
-/

namespace Knot

namespace Link

namespace KauffmanPolynomialSanity

open scoped Manifold

open Diagram LaurentPolynomial LinkPoly

/-! ### The variables -/

/-- The unit `a` is the constant Laurent polynomial `C (T 1)`, and its inverse is
`C (T (-1))`. -/
theorem coe_kauffmanA :
    ((kauffmanA : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) = C (T 1) ∧
      ((kauffmanA⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) = C (T (-1)) :=
  ⟨rfl, rfl⟩

/-- The powers of `a`: `a ^ k` is the constant `C (T k)`. -/
theorem coe_kauffmanA_zpow (k : ℤ) :
    ((kauffmanA ^ k : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) = C (T k) := by
  have h : kauffmanA = Units.map (C : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹][T;T⁻¹]).toMonoidHom (isUnit_T 1).unit :=
    Units.ext rfl
  have h2 : ∀ k : ℤ, ((((isUnit_T 1).unit ^ k : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹])) = T k := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add, zpow_one, Units.val_mul, ih, T_add]; rfl
    | pred i ih =>
      rw [zpow_sub, zpow_one, Units.val_mul, ih, T_sub]
      congr 1
      exact Units.inv_eq_of_mul_eq_one_right (by
        show (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1
        rw [← T_add, add_neg_cancel, T_zero])
  rw [h, ← map_zpow, Units.coe_map]
  exact congrArg C (h2 k)

/-- The variable `z` is not a zero divisor. -/
theorem isLeftRegular_z : IsLeftRegular (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) :=
  (isUnit_T 1).isRegular.left

/-! ### Neither the diagram nor the function `Λ` matters -/

/-- A diagram of a link with at least one component has a crossing or a component without
crossings. -/
theorem pos_of_isDiagramOf {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : n ≠ 0)
    (D : PD) (o : D.Orientation) (h : D.IsDiagramOf o L) : 0 < D.numCrossings + D.loops := by
  by_contra hc
  have hk := h.numComponents_eq
  rw [(PD.numComponents_eq_zero_iff D).2 ⟨by omega, by omega⟩] at hk
  exact hn hk.symm

/-- For two oriented diagrams `D`, `D'` of one link with at least one component and two
functions `Λ`, `Λ'` with the properties of Kauffman's invariant of regular isotopy,
`a ^ (-w(D)) * Λ(D) = a ^ (-w(D')) * Λ'(D')`: the two functions agree on link diagrams, and the
power of `a` makes up for the curls that the moves between the two diagrams add or remove. -/
theorem zpow_mul_eq_of_isDiagramOf {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hn : n ≠ 0) (Λ Λ' : PD → ℤ[T;T⁻¹][T;T⁻¹]) (hΛ : IsKauffmanLambda kauffmanA (T 1) Λ)
    (hΛ' : IsKauffmanLambda kauffmanA (T 1) Λ') (D D' : PD) (o : D.Orientation)
    (o' : D'.Orientation) (h : D.IsDiagramOf o L) (h' : D'.IsDiagramOf o' L) :
    ((kauffmanA ^ (-D.writhe o) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) * Λ D =
      ((kauffmanA ^ (-D'.writhe o') : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) * Λ' D' := by
  rw [hΛ.eq_of_isPlanar isLeftRegular_z hΛ' D h.isPlanar (pos_of_isDiagramOf L hn D o h)]
  have key := eq_of_planarChain_of_regular (a := kauffmanA)
    (F := fun X => ((kauffmanA ^ (-X.1.writhe X.2) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) *
      Λ' X.1) hΛ'.planarForm.1 hΛ'.planarForm.2.2.1 hΛ'.planarForm.2.2.2.1 (fun _ _ _ => rfl)
    (h.planarChain h')
  exact key

/-- The Kauffman polynomial of a link `L` with at least one component is `a ^ (-w(D)) * Λ(D)`
for every oriented diagram `D` of `L`, with writhe `w(D)`, and for every function `Λ` on
diagrams with the properties of Kauffman's invariant of regular isotopy: the diagram and the
function chosen in the definition do not matter. -/
theorem kauffmanPolynomial_eq {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : n ≠ 0)
    (Λ : PD → ℤ[T;T⁻¹][T;T⁻¹]) (hΛ : IsKauffmanLambda kauffmanA (T 1) Λ) (D : PD)
    (o : D.Orientation) (h : D.IsDiagramOf o L) :
    L.kauffmanPolynomial =
      ((kauffmanA ^ (-D.writhe o) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) * Λ D := by
  unfold kauffmanPolynomial
  rw [if_neg hn]
  exact zpow_mul_eq_of_isDiagramOf L hn _ Λ exists_isKauffmanLambda_kauffmanA.choose_spec hΛ _ D
    _ o (PD.exists_isDiagramOf_link L).choose_spec.choose_spec h

/-- The Kauffman polynomial of a link with at least one component is the value, on every
oriented diagram of the link, of every function on oriented diagrams with the properties of the
Kauffman polynomial of diagrams in the variables `a` and `z`. -/
theorem kauffmanPolynomial_eq_of_isKauffmanF {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : n ≠ 0)
    (F : (Σ D : PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹]) (hF : IsKauffmanF kauffmanA (T 1) F)
    (D : PD) (o : D.Orientation) (h : D.IsDiagramOf o L) : L.kauffmanPolynomial = F ⟨D, o⟩ := by
  obtain ⟨Λ, hΛ, hF⟩ := hF.planarForm
  rw [hF D o h.isPlanar]
  exact kauffmanPolynomial_eq L hn Λ hΛ D o h

/-- The empty link has the value `1`. -/
theorem kauffmanPolynomial_of_isEmpty (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    L.kauffmanPolynomial = 1 :=
  if_pos rfl

/-! ### Invariance -/

/-- Two links with a common oriented diagram have the same Kauffman polynomial. -/
theorem kauffmanPolynomial_eq_of_isDiagramOf {n : ℕ}
    (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D : PD) (o : D.Orientation)
    (h : D.IsDiagramOf o L) (h' : D.IsDiagramOf o L') :
    L.kauffmanPolynomial = L'.kauffmanPolynomial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [kauffmanPolynomial_of_isEmpty, kauffmanPolynomial_of_isEmpty]
  · obtain ⟨Λ, hΛ⟩ := exists_isKauffmanLambda_kauffmanA
    rw [kauffmanPolynomial_eq L hn.ne' Λ hΛ D o h, kauffmanPolynomial_eq L' hn.ne' Λ hΛ D o h']

/-- Isotopic links have the same Kauffman polynomial. -/
theorem kauffmanPolynomial_eq_of_isotopic {n : ℕ}
    (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : L.IsotopicB L') :
    L.kauffmanPolynomial = L'.kauffmanPolynomial := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link L
  exact kauffmanPolynomial_eq_of_isDiagramOf L L' D o hD (hD.of_isotopic h)

/-- The Kauffman polynomial does not depend on the numbering of the components: links that are
equivalent as oriented links with unnumbered components have the same Kauffman polynomial. -/
theorem kauffmanPolynomial_eq_of_equivalent {n : ℕ}
    (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : L.Equivalent L') :
    L.kauffmanPolynomial = L'.kauffmanPolynomial := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link L
  exact kauffmanPolynomial_eq_of_isDiagramOf L L' D o hD ((hD.reindex σ).of_isotopic hσ)

/-- The Kauffman polynomial of links in `ℝ³` is an invariant of links in the 3-sphere: two links
whose images in the sphere are isotopic there have the same Kauffman polynomial. -/
theorem kauffmanPolynomial_eq_of_isotopic_toSphere {n : ℕ}
    (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : L.toSphere.IsotopicB L'.toSphere) :
    L.kauffmanPolynomial = L'.kauffmanPolynomial :=
  kauffmanPolynomial_eq_of_isotopic L L' (Knot.Link.isotopic_toSphere_iff.1 h)

/-- Reversing all components of a link does not change its Kauffman polynomial: the writhe of a
diagram does not change when every strand is reversed. -/
theorem kauffmanPolynomial_reverse {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.reverse.kauffmanPolynomial = L.kauffmanPolynomial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [kauffmanPolynomial_of_isEmpty, kauffmanPolynomial_of_isEmpty]
  · obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link L
    obtain ⟨o', ho', hD'⟩ := (PD.PresentsSanity.isDiagramOf_mirror_reverse_reindex D o L hD).2.1
    obtain ⟨Λ, hΛ⟩ := exists_isKauffmanLambda_kauffmanA
    rw [kauffmanPolynomial_eq L hn.ne' Λ hΛ D o hD,
      kauffmanPolynomial_eq L.reverse hn.ne' Λ hΛ D o' hD', D.writhe_eq_of_out_eq_not ho']

/-! ### The relation at a crossing -/

/-- The relation of Kauffman's invariant, for links: let four links with at least one component
have oriented diagrams `D₊`, `D₋`, `D₀`, `D∞` which, without their directions, are the same
outside one crossing, where the first two have the two crossings and the last two the two
smoothings.  Then
`a ^ w(D₊) F(L₊) + a ^ w(D₋) F(L₋) = z (a ^ w(D₀) F(L₀) + a ^ w(D∞) F(L∞))`. -/
theorem kauffmanPolynomial_relation {n₁ n₂ n₃ n₄ : ℕ} (Dp Dm D0 Di : PD)
    (hq : PD.IsKauffmanQuadruple Dp Dm D0 Di) (op : Dp.Orientation) (om : Dm.Orientation)
    (o0 : D0.Orientation) (oi : Di.Orientation)
    (Lp : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n₁ + 1))
    (Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n₂ + 1))
    (L0 : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n₃ + 1))
    (Li : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n₄ + 1)) (hp : Dp.IsDiagramOf op Lp)
    (hm : Dm.IsDiagramOf om Lm) (h0 : D0.IsDiagramOf o0 L0) (hi : Di.IsDiagramOf oi Li) :
    C (T (Dp.writhe op)) * Lp.kauffmanPolynomial + C (T (Dm.writhe om)) * Lm.kauffmanPolynomial =
      T 1 * (C (T (D0.writhe o0)) * L0.kauffmanPolynomial +
        C (T (Di.writhe oi)) * Li.kauffmanPolynomial) := by
  obtain ⟨Λ, hΛ⟩ := exists_isKauffmanLambda_kauffmanA
  have key : ∀ (n : ℕ) (D : PD) (o : D.Orientation)
      (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)), D.IsDiagramOf o L →
      C (T (D.writhe o)) * L.kauffmanPolynomial = Λ D := by
    intro n D o L h
    rw [kauffmanPolynomial_eq L n.succ_ne_zero Λ hΛ D o h, coe_kauffmanA_zpow, ← mul_assoc,
      ← map_mul, ← T_add, add_neg_cancel, T_zero, map_one, one_mul]
  rw [key _ Dp op Lp hp, key _ Dm om Lm hm, key _ D0 o0 L0 h0, key _ Di oi Li hi]
  exact hΛ.planarForm.2.2.2.2 Dp Dm D0 Di hp.isPlanar hm.isPlanar h0.isPlanar hi.isPlanar hq

/-! ### Values -/

/-- There is a function on oriented diagrams with the properties of the Kauffman polynomial of
diagrams in the variables `a` and `z`. -/
theorem exists_isKauffmanF_kauffmanA :
    ∃ F : (Σ D : PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹], IsKauffmanF kauffmanA (T 1) F := by
  obtain ⟨Λ, hΛ⟩ := exists_isKauffmanLambda_kauffmanA
  exact ⟨fun X => ((kauffmanA ^ (-X.1.writhe X.2) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) *
    Λ X.1, IsKauffmanF.of_planarForm ⟨Λ, hΛ, fun _ _ _ => rfl⟩⟩

/-- The Kauffman polynomial of the unknot is `1`. -/
theorem kauffmanPolynomial_unknot : unknot.kauffmanPolynomial = 1 := by
  obtain ⟨F, hF⟩ := exists_isKauffmanF_kauffmanA
  have o : (Example.unlink 1).Orientation := Example.unlinkOrientation 1 fun _ => true
  rw [kauffmanPolynomial_eq_of_isKauffmanF unknot one_ne_zero F hF (Example.unlink 1) o
    (PD.PresentsSanity.isDiagramOf_unknot o)]
  exact KauffmanSanity.kauffmanF_unknot hF o

/-- The trivial link with `k + 1` components has Kauffman polynomial
`((a + a⁻¹) z⁻¹ - 1) ^ k`. -/
theorem kauffmanPolynomial_unlink (k : ℕ) :
    (trivialLink (k + 1)).kauffmanPolynomial = ((C (T 1) + C (T (-1))) * T (-1) - 1) ^ k := by
  obtain ⟨Λ, hΛ⟩ := exists_isKauffmanLambda_kauffmanA
  have o : (Example.unlink (k + 1)).Orientation :=
    Example.unlinkOrientation (k + 1) fun _ => true
  have hw : (Example.unlink (k + 1)).writhe o = 0 := rfl
  rw [kauffmanPolynomial_eq (trivialLink (k + 1)) k.succ_ne_zero Λ hΛ (Example.unlink (k + 1)) o
    ((PD.PresentsSanity.isDiagramOf_unlink_iff (k + 1) o _).2 (trivialLink_isotopic_unlink _)),
    hw, neg_zero, zpow_zero, Units.val_one, one_mul]
  have hz : (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) * T (-1) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  induction k with
  | zero => exact hΛ.2.1 _ rfl rfl
  | succ k ih =>
    have o' : (Example.unlink (k + 1)).Orientation :=
      Example.unlinkOrientation (k + 1) fun _ => true
    have h1 := hΛ.mul_unlink_succ k
    rw [coe_kauffmanA.1, coe_kauffmanA.2] at h1
    refine isLeftRegular_z ?_
    change T 1 * Λ (KauffmanWitness.unlink (k + 2)) = _
    rw [h1]
    change _ * Λ (Example.unlink (k + 1)) = _
    rw [ih o' rfl, pow_succ]
    linear_combination
      -(((C (T 1) + C (T (-1))) * T (-1) - 1) ^ k * (C (T 1) + C (T (-1)))) * hz

/-- Kauffman's invariant of regular isotopy of the standard diagram of the Hopf link is
`(a + a⁻¹) (z - z⁻¹) + 1`. -/
theorem lambda_hopf (Λ : PD → ℤ[T;T⁻¹][T;T⁻¹]) (hΛ : IsKauffmanLambda kauffmanA (T 1) Λ) :
    Λ Example.hopf = (C (T 1) + C (T (-1))) * (T 1 - T (-1)) + 1 := by
  have hz : (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) * T (-1) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  have h1 := KauffmanSanity.lambda_hopf hΛ
  have h2 := KauffmanSanity.lambda_unlink_two hΛ
  rw [coe_kauffmanA.1, coe_kauffmanA.2] at h1 h2
  refine isLeftRegular_z ?_
  change T 1 * Λ Example.hopf = _
  linear_combination T 1 * h1 - h2 + (C (T 1) + C (T (-1))) * hz

/-- The Hopf link `Knot.hopfLink`, whose components have linking number `-1`, has Kauffman
polynomial `a ^ 2 * ((a + a⁻¹) (z - z⁻¹) + 1)`: its standard diagram has writhe `-2`. -/
theorem kauffmanPolynomial_hopfLink :
    hopfLink.kauffmanPolynomial = C (T 2) * ((C (T 1) + C (T (-1))) * (T 1 - T (-1)) + 1) := by
  obtain ⟨Λ, hΛ⟩ := exists_isKauffmanLambda_kauffmanA
  have hw : Example.hopf.writhe Example.hopfOrientationNeg = -2 := by decide
  rw [kauffmanPolynomial_eq hopfLink two_ne_zero Λ hΛ Example.hopf Example.hopfOrientationNeg
    PD.PresentsSanity.isDiagramOf_hopfLink.1, hw, coe_kauffmanA_zpow, lambda_hopf Λ hΛ]
  rfl

/-- The mirror image of the Hopf link, whose components have linking number `1`, has Kauffman
polynomial `a⁻² * ((a + a⁻¹) (z - z⁻¹) + 1)`: the mirror image of the standard diagram is the
same diagram when the directions are forgotten, and has writhe `2`.  So the polynomial depends
on the directions of the components of a link through the writhe. -/
theorem kauffmanPolynomial_mirror_hopfLink :
    hopfLink.mirror.kauffmanPolynomial =
      C (T (-2)) * ((C (T 1) + C (T (-1))) * (T 1 - T (-1)) + 1) := by
  obtain ⟨Λ, hΛ⟩ := exists_isKauffmanLambda_kauffmanA
  have hH := PD.PresentsSanity.isDiagramOf_hopfLink.1
  obtain ⟨o', ho', hD'⟩ := (PD.PresentsSanity.isDiagramOf_mirror_reverse_reindex Example.hopf
    Example.hopfOrientationNeg hopfLink hH).1
  have hiso : Example.hopf.mirror.Iso Example.hopf := by decide
  have hw : Example.hopf.writhe Example.hopfOrientationNeg = -2 := by decide
  rw [kauffmanPolynomial_eq hopfLink.mirror two_ne_zero Λ hΛ Example.hopf.mirror o' hD',
    PD.mirror_writhe _ _ _ ho', hw,
    hΛ.planarForm.1 _ _ (PD.isPlanar _) (PD.isPlanar _) (Or.inl hiso), coe_kauffmanA_zpow,
    lambda_hopf Λ hΛ]
  rfl

/-- The left-handed trefoil has Kauffman polynomial
`(-2 a ^ 2 - a ^ 4) + (a ^ 3 + a ^ 5) z + (a ^ 2 + a ^ 4) z ^ 2`. -/
theorem kauffmanPolynomial_leftTrefoil :
    leftTrefoil.kauffmanPolynomial =
      (-2 * (C (T 2) : ℤ[T;T⁻¹][T;T⁻¹]) - C (T 4)) + (C (T 3) + C (T 5)) * T 1 +
        (C (T 2) + C (T 4)) * T 2 := by
  obtain ⟨Λ, hΛ⟩ := exists_isKauffmanLambda_kauffmanA
  rw [kauffmanPolynomial_eq leftTrefoil one_ne_zero Λ hΛ Example.trefoilLeft
    Example.trefoilLeftOrientation PD.PresentsSanity.isDiagramOf_leftTrefoil,
    KauffmanBracketSanity.writhe_trefoilLeft, neg_neg (3 : ℤ),
    KauffmanSanity.lambda_trefoilLeft hΛ, coe_kauffmanA_zpow, coe_kauffmanA.1, coe_kauffmanA.2]
  have h1 : (C (T 3) : ℤ[T;T⁻¹][T;T⁻¹]) * C (T 1) = C (T 4) := by
    rw [show (4 : ℤ) = 3 + 1 from rfl, T_add, map_mul]
  have h2 : (C (T 3) : ℤ[T;T⁻¹][T;T⁻¹]) * C (T (-1)) = C (T 2) := by
    rw [show (2 : ℤ) = 3 + -1 from rfl, T_add, map_mul]
  have h3 : (C (T 4) : ℤ[T;T⁻¹][T;T⁻¹]) * C (T 1) = C (T 5) := by
    rw [show (5 : ℤ) = 4 + 1 from rfl, T_add, map_mul]
  have h4 : (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) ^ 2 = T 2 := by rw [T_pow]; rfl
  linear_combination (T 1 ^ 2 - 2) * h2 + (T 1 ^ 2 - 1 + T 1 * C (T 1)) * h1 + T 1 * h3 +
    (C (T 2) + C (T 4)) * h4

/-- The right-handed trefoil has the Kauffman polynomial of the left-handed one with `a⁻¹` in
place of `a`: `(-2 a⁻² - a⁻⁴) + (a⁻³ + a⁻⁵) z + (a⁻² + a⁻⁴) z ^ 2`. -/
theorem kauffmanPolynomial_rightTrefoil :
    rightTrefoil.kauffmanPolynomial =
      (-2 * (C (T (-2)) : ℤ[T;T⁻¹][T;T⁻¹]) - C (T (-4))) + (C (T (-3)) + C (T (-5))) * T 1 +
        (C (T (-2)) + C (T (-4))) * T 2 := by
  obtain ⟨Λ, hΛ⟩ := exists_isKauffmanLambda_kauffmanA
  rw [kauffmanPolynomial_eq rightTrefoil one_ne_zero Λ hΛ Example.trefoilRight
    Example.trefoilRightOrientation PD.PresentsSanity.isDiagramOf_rightTrefoil.1,
    KauffmanBracketSanity.writhe_trefoilRight, KauffmanSanity.lambda_trefoilRight hΛ,
    coe_kauffmanA_zpow, coe_kauffmanA.1, coe_kauffmanA.2]
  have h1 : (C (T (-3)) : ℤ[T;T⁻¹][T;T⁻¹]) * C (T 1) = C (T (-2)) := by
    rw [← map_mul, ← T_add]; rfl
  have h2 : (C (T (-3)) : ℤ[T;T⁻¹][T;T⁻¹]) * C (T (-1)) = C (T (-4)) := by
    rw [← map_mul, ← T_add]; rfl
  have h3 : (C (T (-3)) : ℤ[T;T⁻¹][T;T⁻¹]) * C (T (-1)) ^ 2 = C (T (-5)) := by
    rw [← map_pow, T_pow, ← map_mul, ← T_add]; rfl
  have h4 : (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) ^ 2 = T 2 := by rw [T_pow]; rfl
  linear_combination (T 1 ^ 2 - 2) * h1 + (T 1 ^ 2 - 1) * h2 + T 1 * h3 +
    (C (T (-2)) + C (T (-4))) * h4

/-- The figure-eight knot has Kauffman polynomial
`(-a⁻² - 1 - a ^ 2) + (-a⁻¹ - a) z + (a⁻² + 2 + a ^ 2) z ^ 2 + (a⁻¹ + a) z ^ 3`, the entry
of the knot `4₁` in the tables. -/
theorem kauffmanPolynomial_figureEight :
    figureEight.kauffmanPolynomial =
      (-(C (T (-2)) : ℤ[T;T⁻¹][T;T⁻¹]) - 1 - C (T 2)) +
        (-(C (T (-1)) : ℤ[T;T⁻¹][T;T⁻¹]) - C (T 1)) * T 1 +
        (C (T (-2)) + 2 + C (T 2)) * T 2 + (C (T (-1)) + C (T 1)) * T 3 := by
  obtain ⟨F, hF⟩ := exists_isKauffmanF_kauffmanA
  have h8 := Checks.LinkPoly.kauffmanF_figureEight (h := hF) Example.figureEightOrientation
  change F ⟨Example.figureEight, Example.figureEightOrientation⟩ = _ at h8
  rw [kauffmanPolynomial_eq_of_isKauffmanF figureEight one_ne_zero F hF Example.figureEight
    Example.figureEightOrientation PD.PresentsSanity.isDiagramOf_figureEight.1, h8,
    coe_kauffmanA.1, coe_kauffmanA.2]
  simp only [← map_pow, T_pow]
  norm_num

/-! ### What the Kauffman polynomial tells apart -/

/-- The value of a Laurent polynomial in `a` and `z` at `a = 2`, `z = 4` in the integers modulo
`101`. -/
noncomputable def evalMod : ℤ[T;T⁻¹][T;T⁻¹] →+* ZMod 101 :=
  eval₂ (eval₂ (Int.castRingHom (ZMod 101)) KauffmanBracketSanity.two)
    (KauffmanBracketSanity.two ^ 2)

/-- The two trefoils have different Kauffman polynomials, neither equal to `1`: the trefoils are
not isotopic to each other nor to the unknot. -/
theorem kauffmanPolynomial_trefoil_ne :
    leftTrefoil.kauffmanPolynomial ≠ rightTrefoil.kauffmanPolynomial ∧
      leftTrefoil.kauffmanPolynomial ≠ 1 ∧ rightTrefoil.kauffmanPolynomial ≠ 1 ∧
      ¬ leftTrefoil.IsotopicB rightTrefoil ∧ ¬ leftTrefoil.IsotopicB unknot ∧
      ¬ rightTrefoil.IsotopicB unknot := by
  have hlr : leftTrefoil.kauffmanPolynomial ≠ rightTrefoil.kauffmanPolynomial := by
    intro h
    have h2 := congrArg evalMod h
    rw [kauffmanPolynomial_leftTrefoil, kauffmanPolynomial_rightTrefoil] at h2
    simp only [evalMod, map_add, map_sub, map_neg, map_mul, map_ofNat, eval₂_T, eval₂_C] at h2
    revert h2
    decide
  have hl : leftTrefoil.kauffmanPolynomial ≠ 1 := by
    intro h
    have h2 := congrArg evalMod h
    rw [kauffmanPolynomial_leftTrefoil] at h2
    simp only [evalMod, map_add, map_sub, map_neg, map_mul, map_ofNat, map_one, eval₂_T,
      eval₂_C] at h2
    revert h2
    decide
  have hr : rightTrefoil.kauffmanPolynomial ≠ 1 := by
    intro h
    have h2 := congrArg evalMod h
    rw [kauffmanPolynomial_rightTrefoil] at h2
    simp only [evalMod, map_add, map_sub, map_neg, map_mul, map_ofNat, map_one, eval₂_T,
      eval₂_C] at h2
    revert h2
    decide
  refine ⟨hlr, hl, hr, fun h => hlr (kauffmanPolynomial_eq_of_isotopic _ _ h), fun h => hl ?_,
    fun h => hr ?_⟩
  · rw [kauffmanPolynomial_eq_of_isotopic _ _ h, kauffmanPolynomial_unknot]
  · rw [kauffmanPolynomial_eq_of_isotopic _ _ h, kauffmanPolynomial_unknot]

/-- The Kauffman polynomial of the figure-eight knot is not `1`, so the knot is not isotopic to
the unknot, and differs from those of the two trefoils. -/
theorem kauffmanPolynomial_figureEight_ne :
    figureEight.kauffmanPolynomial ≠ 1 ∧ ¬ figureEight.IsotopicB unknot ∧
      figureEight.kauffmanPolynomial ≠ leftTrefoil.kauffmanPolynomial ∧
      figureEight.kauffmanPolynomial ≠ rightTrefoil.kauffmanPolynomial := by
  have h1 : figureEight.kauffmanPolynomial ≠ 1 := by
    intro h
    have h2 := congrArg evalMod h
    rw [kauffmanPolynomial_figureEight] at h2
    simp only [evalMod, map_add, map_sub, map_neg, map_mul, map_ofNat, map_one, eval₂_T,
      eval₂_C] at h2
    revert h2
    decide
  refine ⟨h1, fun h => h1 ?_, fun h => ?_, fun h => ?_⟩
  · rw [kauffmanPolynomial_eq_of_isotopic _ _ h, kauffmanPolynomial_unknot]
  · have h2 := congrArg evalMod h
    rw [kauffmanPolynomial_figureEight, kauffmanPolynomial_leftTrefoil] at h2
    simp only [evalMod, map_add, map_sub, map_neg, map_mul, map_ofNat, map_one, eval₂_T,
      eval₂_C] at h2
    revert h2
    decide
  · have h2 := congrArg evalMod h
    rw [kauffmanPolynomial_figureEight, kauffmanPolynomial_rightTrefoil] at h2
    simp only [evalMod, map_add, map_sub, map_neg, map_mul, map_ofNat, map_one, eval₂_T,
      eval₂_C] at h2
    revert h2
    decide

/-- The Kauffman polynomial tells the Hopf link from the trivial link with two components and
from its mirror image: the Hopf link is not isotopic to either. -/
theorem kauffmanPolynomial_hopfLink_ne :
    hopfLink.kauffmanPolynomial ≠ (trivialLink 2).kauffmanPolynomial ∧
      hopfLink.kauffmanPolynomial ≠ hopfLink.mirror.kauffmanPolynomial ∧
      ¬ hopfLink.IsotopicB (trivialLink 2) ∧ ¬ hopfLink.IsotopicB hopfLink.mirror := by
  have hu : hopfLink.kauffmanPolynomial ≠ (trivialLink 2).kauffmanPolynomial := by
    intro h
    have h2 := congrArg evalMod h
    rw [kauffmanPolynomial_hopfLink, kauffmanPolynomial_unlink 1] at h2
    simp only [evalMod, pow_one, map_add, map_sub, map_mul, map_one, eval₂_T, eval₂_C] at h2
    revert h2
    decide
  have hm : hopfLink.kauffmanPolynomial ≠ hopfLink.mirror.kauffmanPolynomial := by
    intro h
    have h2 := congrArg evalMod h
    rw [kauffmanPolynomial_hopfLink, kauffmanPolynomial_mirror_hopfLink] at h2
    simp only [evalMod, map_add, map_sub, map_mul, map_one, eval₂_T, eval₂_C] at h2
    revert h2
    decide
  exact ⟨hu, hm, fun h => hu (kauffmanPolynomial_eq_of_isotopic _ _ h),
    fun h => hm (kauffmanPolynomial_eq_of_isotopic _ _ h)⟩

end KauffmanPolynomialSanity

end Link

end Knot
