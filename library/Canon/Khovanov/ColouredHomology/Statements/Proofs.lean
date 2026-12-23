/-
Proof: coloured Khovanov homology is an invariant of framed links and tangles that categorifies
the coloured Jones polynomial.
-/
import Canon.Khovanov.ColouredHomology.Statements.Statements
import Canon.Lemmas.BarNatan.JonesWenzl.BarComplex
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.Invariance
import Canon.Lemmas.BarNatan.JonesWenzl.Uniqueness
import Canon.Lemmas.Khovanov.ColouredTangle.Proofs.FramedInvariance

/-!
# Coloured Khovanov homology from categorified Jones–Wenzl projectors: proof

For a tangle the moves are checked in small disks, where projectors absorb the boxes between
crossings of cables and a curl moves the quantum degree.  For a link, in a fixed bidegree a
projector is a high stack of cabled curls, and such stacks turn the diagram into cables of the
framed link with negative twists, whose Khovanov homology is invariant.
-/

open CategoryTheory BarNatan

namespace Diagram

namespace PD

/-- **Coloured Khovanov homology from categorified Jones–Wenzl projectors.**

Route: projectors are the source's main theorem (`BarNatan.exists_isCategorifiedProjector_cochain`)
and are unique by absorption (`BarNatan.IsContractibleUnderTurnbacks.nonempty_homotopyEquiv`), which
needs no bound on the shifts, and the coloured complexes of links have the chosen projector in their
boxes (`Diagram.PD.colouredHomology_up`). Those of tangles are read in the other direction, in which
they are dual to the complexes of the mirror images
(`BarNatan.OrientedTangleDiagram.nonempty_homotopyEquiv_projectorComplex_of_eqvGen`). The latter
compose over planar arc diagrams, boxes on one band merging by idempotence
(`BarNatan.ArcDiagram.IsBoxedForm.nonempty_homotopyEquiv_cutBands`,
`BarNatan.OrientedTangleDiagram.compositesCompose`), so the moves are checked in small disks, the
second and third as in the source: for its isotopy lemma caps inside bands slide through crossings
of cables (`BarNatan.LetterMoves.killedBands_cableUnit_mul`), so projectors on bands absorb the
boxes between crossings, and Bar-Natan's moves of single crossings (`BarNatan.letterMoves`) give
those of cables (`BarNatan.OrientedTangleDiagram.nonempty_homotopyEquiv_bigon`,
`BarNatan.OrientedTangleDiagram.nonempty_homotopyEquiv_triangle`). The source stops at these two
moves, as the first one changes the framing. Diagrams of one framed tangle may still be joined
through curls that cancel in the writhe, so here a curl is shown to be a strand moved in the quantum
degree (`StatementNotions.ColouredTangle.mk_boxedBracket_kink`): with the strands of one cable traced
a crossing of cables becomes a full twist, which a projector absorbs
(`StatementNotions.ColouredTangle.partialTrace_cableUnit_mul`). Departure for links from the
source's proof, which slides projectors over and under strands by its projector isotopy lemma and
idempotence and then uses Bar-Natan's moves in the cabled category: here a projector in a box is
compared with stacks of cabled curls. A cabled curl is the identity and turnbacks and slides caps
through itself (`BarNatan.exists_curlComplex_unit`, `BarNatan.nonempty_cap_curlComplex`), and a
projector absorbs turnbacks, the source's idea for the isotopy lemma
(`BarNatan.IsCategorifiedProjector.nonempty_stack_curlPow`), so in a fixed bidegree projectors are
high stacks of curls (`Diagram.PD.exists_homologyIso_curlPow`,
`Diagram.PD.exists_homologyIso_stable`). A curl in a box is a curl in the diagram
(`Diagram.PD.exists_curl_insertion`), so this is Khovanov homology of a cable of the link with
negative twists (`Diagram.PD.nonempty_colouredHomology_curlPow_zero_linearEquiv`); the cables of
isotopic framed links differ by Reidemeister moves (`Diagram.PD.planarChain_cable_of_isotopic`) and
invariance under these is `KhovanovB.nonempty_homologyEquiv_of_planarChain`. The Euler
characteristic, stated in the source without proof, is the limit of the Jones polynomials of these
cables (`KhovanovB.finsum_negOnePow_finrank_homology_eq_unnormalizedJones`,
`Diagram.PD.exists_coeff_unnormalizedJones_cable_eq`) and is the evaluation by
`Diagram.PD.kauffmanLins_eq_of_eventually_eulerChar_curlPow`. -/
theorem coloured_khovanov_homology_proved :
    (∀ n : ℕ, 0 < n →
      IsCategorifiedProjector (Or.inl rfl)
          (categorifiedProjector ℚ (c := ComplexShape.up ℤ) (Or.inl rfl) n) ∧
        ∀ (C : CochainComplex (CategoryTheory.Mat_ (ShiftedDotted ℚ (n + n))) ℤ)
          (hC : ∀ p : ℤ, 0 < p → CategoryTheory.Limits.IsZero (C.X p)) (x : (C.X 0).ι),
          ((C.X 0).X x).shift = 0 → IsIdentityTangle ((C.X 0).X x) →
          (∀ y : Σ p, (C.X p).ι, y ≠ ⟨0, x⟩ → IsTurnbackTangle ((C.X y.1).X y.2)) →
          IsContractibleUnderTurnbacks (Or.inl rfl) C ⟨0, hC⟩ →
            Nonempty (HomotopyEquiv C
              (categorifiedProjector ℚ (c := ComplexShape.up ℤ) (Or.inl rfl) n))) ∧
    (∀ m : ℕ, 0 < m → ∀ (s : List Bool) (T T' : OrientedTangleDiagram s),
      Relation.EqvGen (fun U U' => U.Iso U' ∨ OrientedTangleDiagram.RMove U U') T T' →
        (T.numPositive : ℤ) - T.numNegative = T'.numPositive - T'.numNegative →
        Nonempty (HomotopyEquiv (T.colouredTangleComplex ℚ m) (T'.colouredTangleComplex ℚ m))) ∧
    ∀ (k : ℕ) (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k) (n : Fin k → ℕ)
      (hn : ∀ i, 0 < n i) (P : PD) (o : P.Orientation) (e : P.Component ≃ Fin k)
      (cut : P.CutPoints o),
      P.IsBlackboardDiagramOf o L e →
        (∀ (L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k) (P' : PD) (o' : P'.Orientation)
            (e' : P'.Component ≃ Fin k) (cut' : P'.CutPoints o'),
            L.IsotopicB L' → P'.IsBlackboardDiagramOf o' L' e' → ∀ i j,
              Nonempty
                (colouredHomology ℚ e n hn cut (c := ComplexShape.up ℤ) (Or.inl rfl) i j ≃ₗ[ℚ]
                  colouredHomology ℚ e' n hn cut' (c := ComplexShape.up ℤ) (Or.inl rfl) i j)) ∧
        (∀ i j, Module.Finite ℚ
          (colouredHomology ℚ e n hn cut (c := ComplexShape.up ℤ) (Or.inl rfl) i j)) ∧
        (∀ j, {i | Nontrivial
          (colouredHomology ℚ e n hn cut (c := ComplexShape.up ℤ) (Or.inl rfl) i j)}.Finite) ∧
        BddAbove {j | ∃ i, Nontrivial
          (colouredHomology ℚ e n hn cut (c := ComplexShape.up ℤ) (Or.inl rfl) i j)} ∧
        ∃ p : LaurentPolynomial ℤ,
          (p.coeff.sum fun j a => (a : RatFunc ℚ) * RatFunc.X ^ j) = kauffmanLins e n hn cut ∧
            ∀ j, p.coeff j = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank ℚ
              (colouredHomology ℚ e n hn cut (c := ComplexShape.up ℤ) (Or.inl rfl) i j) := by
  let P₁ : ∀ n, CochainComplex (Mat_ (ShiftedDotted ℚ (n + n))) ℤ :=
    fun n => categorifiedProjector ℚ (c := ComplexShape.up ℤ) (Or.inl rfl) n
  have hP₁ : ∀ n, IsCategorifiedProjector (Or.inl rfl) (P₁ n) := fun n =>
    isCategorifiedProjector_categorifiedProjector ℚ _ n
  refine ⟨fun n _ => ⟨hP₁ n, fun C hC x hs hx hy h =>
      h.nonempty_homotopyEquiv hC (hP₁ n).isZero_of_pos (hP₁ n).isContractibleUnderTurnbacks
        ⟨⟨0, x⟩, rfl, hs, hx, hy⟩ (hP₁ n).exists_identity⟩,
    fun _ _ _ _ _ =>
      OrientedTangleDiagram.nonempty_homotopyEquiv_colouredTangleComplex_of_eqvGen, ?_⟩
  intro k L n hn P o e cut hP
  -- in each bidegree it is the homology with these projectors in the boxes
  have key : ∀ {P : PD} {o : P.Orientation} (e : P.Component ≃ Fin k) (cut : P.CutPoints o)
      (i j : ℤ), colouredHomology ℚ e n hn cut (c := ComplexShape.up ℤ) (Or.inl rfl) i j ≃ₗ[ℚ]
        boxedHomology e n hn cut (fun l => P₁ (n l)) (fun l => (hP₁ (n l)).boundedAbove) i j :=
    fun e cut i j => (eqToIso (colouredHomology_up e n hn cut _ i j)).toLinearEquiv
  refine ⟨fun L' P' o' e' cut' hL hP' i j => ?_, fun i j => ?_, fun j => ?_, ?_, ?_⟩
  · obtain ⟨g⟩ := nonempty_colouredHomology_linearEquiv (hn := hn) hP cut _
      (fun l => hP₁ (n l)) cut' _ (fun l => hP₁ (n l)) hL hP' i j
    exact ⟨key e cut i j ≪≫ₗ g ≪≫ₗ (key e' cut' i j).symm⟩
  · have := finite_colouredHomology (hn := hn) hP cut _ (fun l => hP₁ (n l)) i j
    exact Module.Finite.equiv (key e cut i j).symm
  · refine (finite_nontrivial_colouredHomology (e := e) (hn := hn) cut _
      (fun l => hP₁ (n l)) j).subset fun i (hi : Nontrivial _) => ?_
    exact (key e cut i j).symm.toEquiv.nontrivial
  · refine (bddAbove_nontrivial_colouredHomology (e := e) (hn := hn) cut _
      fun l => hP₁ (n l)).mono ?_
    rintro j ⟨i, hi⟩
    exact ⟨i, (key e cut i j).symm.toEquiv.nontrivial⟩
  · obtain ⟨p, hp, hq⟩ := exists_eulerChar_colouredHomology_projector (hn := hn) hP cut _
      fun l => hP₁ (n l)
    exact ⟨p, hp, fun j => (hq j).trans (finsum_congr fun i => by
      rw [(key e cut i j).finrank_eq])⟩

end PD

end Diagram
