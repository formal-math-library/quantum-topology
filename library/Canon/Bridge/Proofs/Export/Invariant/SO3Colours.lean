/-
The Kirby colours of the SO(3) invariant at every primitive root of order twice an odd level.
-/
import Canon.Bridge.Proofs.WRT.SO3Value

/-!
# The SO(3) colours at a primitive `2r`-th root of unity

At a primitive `2r`-th root of unity `a`, `r = 2 M + 1`, the brackets with the colours below
`M`, with all colours and with the even colours of a framed link agree, up to `2 ^ n` for all
colours.  So the coloured sums of the codes of this library and the brackets of even colours of
the other development agree at every such root, not only at `exp (π i / r)`.

## Main results

* `Export.SO3Colours.bracketEval_kirbyBracket_half`
* `Export.SO3Colours.exists_colouredSum_eq_evenKirbyBracket`
* `Export.SO3Colours.colouredStabilizer_eq_evenKirbyBracket_curl`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Canon Canon.LinkDiagram

namespace Export.SO3Colours

variable {r : ℕ} {a : ℂˣ}

/-- At a primitive `2r`-th root of unity, `r` odd, the bracket with the colours below `(r - 1) / 2`
of a diagram of a framed link is the bracket with the even colours. -/
theorem bracketEval_kirbyBracket_half {D : LinkDiagram} {F : SpatialFramedLink}
    (hD : D.RepresentsFramed F) (hr : Odd r) (h3 : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) :
    bracketEval a (D.kirbyBracket ((r - 1) / 2)) = bracketEval a (D.evenKirbyBracket r) := by
  obtain ⟨M, rfl⟩ := hr
  rw [hD.bracketEval_kirbyBracket_eq, hD.bracketEval_evenKirbyBracket_eq,
    show (2 * M + 1 - 1) / 2 = M by omega,
    ← Skein.SpaceBracket.threadValue_kirbyPolynomial_eq_even (by omega) ha F.toFramedLink]
  congr 1
  funext c
  rw [Skein.Slide.kirbyPolynomial, Nat.add_sub_cancel, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_
  rw [Skein.Slide.kirbyWeight_eq_circleWeight, unknotColourValue,
    ProductToSum.circleWeight, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map,
    Polynomial.Chebyshev.map_S]
  congr 1
  simp [circleValue, bracketEval, LaurentPolynomial.eval₂_T]

variable {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A framed code of a link of the sphere has, for the colours below `(r - 1) / 2` and for all
colours, the even bracket of a diagram of a framed link of period one with the same link and
framings, up to `2 ^ n` for all colours, and the same indices of inertia. -/
theorem exists_colouredSum_eq_evenKirbyBracket (hr : Odd r) (h3 : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) {P : Diagram.PD} {o : P.Orientation}
    {f : P.Component → ℤ} (hP : P.IsFramedDiagramOfSphere o f L) :
    ∃ (F : SpatialFramedLink) (e : Fin n ≃ Fin F.numComponents) (D : LinkDiagram),
      L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e).toSphere ∧ D.RepresentsFramed F ∧
      D.numComponents = n ∧ Fintype.card P.Component = n ∧
      WRT.colouredSum a (Finset.range ((r - 1) / 2)) P o f =
        bracketEval a (D.evenKirbyBracket r) ∧
      WRT.colouredSum a (Finset.range (r - 1)) P o f =
        2 ^ n * bracketEval a (D.evenKirbyBracket r) ∧
      ((WRT.framedLinkingMatrix P o f).map (Int.cast : ℤ → ℝ)).posInertia = D.positiveIndex ∧
      ((WRT.framedLinkingMatrix P o f).map (Int.cast : ℤ → ℝ)).negInertia = D.negativeIndex := by
  obtain ⟨F, e, D, hiso, hfr, hD, hsum, hp, hq⟩ := WRT.exists_colouredSum_and_inertia_eq hP
  have hF : F.numComponents = n := by simpa using (Fintype.card_congr e).symm
  have hn : D.numComponents = n := by rw [hD.represents.numComponents_eq]; exact hF
  have hcard : Fintype.card P.Component = n := by
    obtain ⟨-, -, -, -, e', -⟩ := hP
    simpa using Fintype.card_congr e'
  exact ⟨F, e, D, Knot.IntFramedLink.isotopicB_of_toLink hiso hfr, hD, hn, hcard,
    (hsum a _).trans (bracketEval_kirbyBracket_half hD hr h3 ha),
    (hsum a _).trans (by rw [hD.bracketEval_kirbyBracket_eq_two_pow hr h3 ha, hF]), hp, hq⟩

/-- The unknots with framing `1` and `-1` have for the colours below `(r - 1) / 2` the even
brackets of the two curls, and twice these for all colours. -/
theorem colouredStabilizer_eq_evenKirbyBracket_curl (hr : Odd r) (h3 : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) :
    (WRT.colouredStabilizer a (Finset.range ((r - 1) / 2)) 1 =
        bracketEval a (curl.evenKirbyBracket r) ∧
      WRT.colouredStabilizer a (Finset.range ((r - 1) / 2)) (-1) =
        bracketEval a (curl.mirror.evenKirbyBracket r)) ∧
      WRT.colouredStabilizer a (Finset.range (r - 1)) 1 =
          2 * bracketEval a (curl.evenKirbyBracket r) ∧
        WRT.colouredStabilizer a (Finset.range (r - 1)) (-1) =
          2 * bracketEval a (curl.mirror.evenKirbyBracket r) := by
  have hneg := KnotExample.curlMirror_isProjectionOf_curlKnot
  have hproj := hneg.mirror
  rw [LinkDiagram.mirror_mirror] at hproj
  obtain ⟨K, hK⟩ : ∃ K : Canon.Link, curl.IsProjectionOf K ∧ K.numComponents = 1 := ⟨_, hproj, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : Canon.Link, curl.mirror.IsProjectionOf K' ∧ K'.numComponents = 1 :=
    ⟨_, hneg, rfl⟩
  have hR : curl.RepresentsFramed (K.blackboard hK.1.1.immersed) :=
    ⟨K, hK.1, SpatialFramedLink.isIsotopic_refl _⟩
  have hR' : curl.mirror.RepresentsFramed (K'.blackboard hK'.1.1.immersed) :=
    ⟨K', hK'.1, SpatialFramedLink.isIsotopic_refl _⟩
  simp only [(WRT.colouredStabilizer_eq_kirbyBracket_curl a _).1,
    (WRT.colouredStabilizer_eq_kirbyBracket_curl a _).2]
  refine ⟨⟨bracketEval_kirbyBracket_half hR hr h3 ha, bracketEval_kirbyBracket_half hR' hr h3 ha⟩,
    ?_, ?_⟩
  · rw [hR.bracketEval_kirbyBracket_eq_two_pow hr h3 ha,
      show (K.blackboard hK.1.1.immersed).numComponents = 1 from hK.2, pow_one]
  · rw [hR'.bracketEval_kirbyBracket_eq_two_pow hr h3 ha,
      show (K'.blackboard hK'.1.1.immersed).numComponents = 1 from hK'.2, pow_one]

end Export.SO3Colours

end
