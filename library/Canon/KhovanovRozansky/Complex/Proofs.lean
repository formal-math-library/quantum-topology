/-
Invariance of the Khovanov–Rozansky complex of a tangle diagram: proof.
-/
import Canon.KhovanovRozansky.Complex.Statements
import Canon.Lemmas.StandardForms.KhovanovRozansky.Shifted

/-!
# Proof of the invariance of the complex of factorizations of a tangle diagram

Two oriented diagrams of one tangle are joined by Reidemeister moves, read on their codes.  The
complex of a marked diagram is the complex of a wiring, a list of crossings, arcs and circles on
the marks; it does not depend on the marks, and a part of a wiring may be replaced by a part
with an equivalent complex.  So each move is a statement about a wiring with a few variables:
one crossing with a curl, two crossings between two strands with the same direction or with
opposite directions, and the two sides of the braid relation for three strands.  Only the curl
changes the `ℤ/2`-grading, by one shift, and only the curl changes the parity of the number of
crossings.  So the complexes of diagrams with `c` and `c'` crossings differ by `c + c'` shifts, and
two shifts cancel.
-/

open MatrixFactorization CategoryTheory

namespace KhovanovRozansky

/-- **Invariance of the Khovanov–Rozansky complex**, proved.

Route: the source reduces the theorem to two diagrams related by a single Reidemeister move and
checks the moves in its Section 8; a change of marks is its Proposition 35. Here a diagram is
read through its oriented code, and two codes of diagrams of tangles isotopic with fixed end
points are joined by relabellings, additions of a curl, additions of a bigon with one strand in
front and flips of a triangle with one strand in front
(`TangleB.PD.Presents.eqvGen_isCodeMove`; the source takes Reidemeister's theorem for tangle
diagrams for granted; the codes along the chain are wirings `TangleB.RawPD`, for which it is not
shown that they can be drawn in the strip). The complex of a marked diagram is the complex of a
wiring on the marks, restricted to the end points; it is equivalent to the complex of the wiring
on the darts of the code, whatever the marks (Proposition 35, which the source derives from its
Proposition 22:
`KhovanovRozansky.WiringCalculus.complexEquiv_strict_dartComplex`, by the contraction of arcs
`KhovanovRozansky.complexEquiv_wiringComplex_contract`), and a part of a wiring may be replaced
by one with an equivalent complex over the interface (`KhovanovRozansky.wiringLocality`). So the
moves come down to wirings with a few numbered variables
(`KhovanovRozansky.DartMoves.of_local`), and a chain of moves is followed in
`KhovanovRozansky.DartMoves.complexEquiv_of_eqvGen`. Departure: each curl shifts the
`ℤ/2`-grading once, a shift that the source's proof for type I leaves out, so the complexes of
diagrams with `c` and `c'` crossings agree up to `c + c'` shifts
(`StandardForms.KhovanovRozansky.complexEquiv_strict_shiftIter`); two shifts cancel
(`KhovanovRozansky.complexEquiv_shiftIter_of_even`). Type I (the decomposition that the source
takes from Proposition 29): `KhovanovRozansky.complexEquiv_wiringComplex_curl_core`, by explicit
splittings of `χ₀` and `χ₁`. Types IIa and III: `KhovanovRozansky.wiringBigonParallel`,
`KhovanovRozansky.wiringBraidMixed`. Departure: the source's direct sum decompositions II and
IV (Propositions 30 and 33) and its Lemmas 24 to 27 are not used; the complex of crossings
attached to strands with the same direction is modelled, vertex by vertex and edge by edge, by
the cube of a word in the complexes of Rouquier (`KhovanovRozansky.TowerModel.complexEquiv`),
and the braid relation and the invertibility of these complexes
(`Soergel.nonempty_familyHtpy_braid`, `Soergel.nonempty_familyHtpy_cancel`) are carried over;
the triangles whose sides are directed around them are reduced to the braid relation and to
type IIb (`KhovanovRozansky.Triangle.complexEquiv_codes_flipped`). Type IIb:
`KhovanovRozansky.wiringBigonAntiparallel`. Departure: the source's isomorphisms (33) to (36),
the splitting of idempotents and the Krull–Schmidt property are not used; the complex of the
two crossings is brought to a normal form with one inner variable
(`KhovanovRozansky.complexEquiv_wiringComplex_bigon_normal`), the variable is excluded through
a monic entry, which leaves a square of four factorizations of finite rank over the polynomial
ring of the end points, and one cancellation of isomorphic summands
(`KhovanovRozansky.BigonData.nonempty_iso_single`) reduces the square to the factorization of
the two arcs (`KhovanovRozansky.nonempty_bigonEnd_iso`). -/
theorem nonempty_complex_iso_of_presents_proved {k l a b : ℕ} (n : ℕ) (L : TangleB k l)
    (D D' : TangleB.PD a b) (o : D.Orientation) (o' : D'.Orientation)
    (m : Marking D) (m' : Marking D')
    (hD : ∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D.Presents o T)
    (hD' : ∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D'.Presents o' T) :
    ∃ h : ∀ p : Fin a ⊕ Fin b,
        o'.out (Sum.inr p : (Fin D'.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)) =
          o.out (Sum.inr p : (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)),
      let K := HomotopyCategory.quotient (hmfAll (Fin a ⊕ Fin b) n (potential n D o))
        (ComplexShape.up ℤ)
      let C := K.obj
        (complex n D o m
          (fun p => o.out (Sum.inr p : (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)))
          fun _ => rfl)
      let C' := K.obj
        (complex n D' o' m'
          (fun p => o.out (Sum.inr p : (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)))
          h)
      (Even (D.numCrossings + D'.numCrossings) → Nonempty (C ≅ C')) ∧
        (Odd (D.numCrossings + D'.numCrossings) →
          Nonempty (C ≅ (StandardForms.KhovanovRozansky.parityShift (Fin a ⊕ Fin b) n
            (potential n D o)).obj C')) := by
  have h := StandardForms.KhovanovRozansky.out_inr_eq_of_presents L o o' hD hD'
  have e := StandardForms.KhovanovRozansky.complexEquiv_strict_shiftIter n L o o' m m' hD hD'
    (fun p => o.out (Sum.inr p)) (fun _ => rfl) h
  refine ⟨h, fun heven => ?_, fun hodd => ?_⟩
  · exact e.trans (complexEquiv_shiftIter_of_even _ (k := 0) (by simpa using heven))
  · obtain ⟨φ⟩ := e.trans (complexEquiv_shiftIter_of_even _ (k := 1) hodd.add_one)
    exact ⟨φ ≪≫ (HomotopyCategory.quotient _ _).mapIso
      (HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
        fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm) ≪≫
      ((StandardForms.KhovanovRozansky.hmfAllShift (Fin a ⊕ Fin b) n
        (potential n D o)).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).symm.app
          (complex n D' o' m' (fun p => o.out (Sum.inr p)) h)⟩

end KhovanovRozansky
