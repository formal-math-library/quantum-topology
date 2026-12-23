/-
The Euler characteristic of the link homology is the HOMFLY-PT polynomial, for every diagram.
-/
import Canon.Lemmas.Checks.KhovanovRozansky.LinkParity
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.KhovanovRozansky.Rasmussen.EulerHomfly
import Canon.Lemmas.LinkPoly.HomflyPolynomialLaws
import Canon.Lemmas.LinkPoly.KauffmanChain

/-!
# The Euler characteristic of the link homology

For every oriented link diagram with a component and every `n` the graded Euler characteristic of
the link homology is the value of the HOMFLY-PT polynomial at `a = q⁻ⁿ` and `z = q - q⁻¹`, times
`[n]` and a sign that depends on the number of components only.  For the closure diagram of a braid
word this is known; Vogel's moves join every diagram to such a diagram, and neither side changes
under Reidemeister moves.
-/

open Diagram Diagram.PD KhovanovRozansky LaurentPolynomial

namespace Checks.KhovanovRozansky

/-- The HOMFLY-PT polynomial is the same for two diagrams that are joined by relabellings and
oriented Reidemeister moves through diagrams of the plane. -/
theorem homflyPT_eq_of_planarChain {X Y : Σ D : PD, D.Orientation} (h : PlanarChain X Y) :
    LinkPoly.homflyPT X.1 X.2 = LinkPoly.homflyPT Y.1 Y.2 :=
   (LinkPoly.isHomflyPT_homflyPT (a := Units.map (C : LaurentPolynomial ℤ →+*
    LaurentPolynomial (LaurentPolynomial ℤ)).toMonoidHom (isUnit_T 1).unit) rfl).eq_of_planarChain h

/-- **The Euler characteristic.**  Let `D` be an oriented link diagram with `c ≥ 1` components, and
let `χ` be the Laurent series in `q` whose coefficient of `q^j` is the alternating sum over the
cohomological degrees `i` of the dimensions of the spaces `Hₙ^{i,j}` of `D`.  Then
`(q - q⁻¹) χ = (-1)^(c+1) (qⁿ - q⁻ⁿ) P(q⁻ⁿ, q - q⁻¹)`, where `P(a, z)` is the HOMFLY-PT polynomial
of `D`. -/
theorem exists_eulerCharacteristic_linkHomology (n : ℕ) (D : PD) (o : D.Orientation)
    (hD : 0 < D.numComponentsB) :
    ∃ (u v : (LaurentSeries ℤ)ˣ) (χ : LaurentSeries ℤ),
      (u : LaurentSeries ℤ) = HahnSeries.single 1 1 - HahnSeries.single (-1) 1 ∧
      (v : LaurentSeries ℤ) = HahnSeries.single (-(n : ℤ)) 1 ∧
      (∀ j : ℤ, χ.coeff j = ∑ᶠ i : ℤ,
        (i.negOnePow : ℤ) * (Module.finrank ℚ (linkHomology n D o i j) : ℤ)) ∧
      (u : LaurentSeries ℤ) * χ = (-1) ^ (D.numComponentsB + 1) *
        ((HahnSeries.single (n : ℤ) 1 - HahnSeries.single (-(n : ℤ)) 1) *
          eval₂ (eval₂ HahnSeries.C v) u (LinkPoly.homflyPT D o)) := by
  obtain ⟨m, w, hm, hw, hchain⟩ := exists_planarChain_closureDiagram D o
  obtain ⟨u, v, χ, hu, hv, hχ, h⟩ :=
    Rasmussen.exists_eulerCharacteristic_linkHomology_closureDiagram n w
      (hm ▸ D.one_le_numCircles hD (D.seifertResolution o))
  refine ⟨u, v, χ, hu, hv, fun j => (hχ j).trans (finsum_congr fun i => ?_), h.trans ?_⟩
  · obtain ⟨φ⟩ := nonempty_linkHomology_linearEquiv_of_eqvGen n o (Braid.closureOrientation w)
      (hchain.eqvGen_isCodeMove (linkOrientation D o).toRaw
        (linkOrientation _ (Braid.closureOrientation w)).toRaw (fun _ => rfl) fun _ => rfl) i j
    rw [φ.finrank_eq]
  · rw [← homflyPT_eq_of_planarChain hchain]
    congr 1
    refine neg_one_pow_congr ?_
    rw [← ZMod.natCast_eq_zero_iff_even, ← ZMod.natCast_eq_zero_iff_even]
    push_cast
    rw [hw, hm, natCast_numSeifertCircles D o, add_left_comm, CharTwo.add_self_eq_zero, add_zero]

end Checks.KhovanovRozansky
