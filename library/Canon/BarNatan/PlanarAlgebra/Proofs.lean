/-
The proof that the formal complexes of cobordisms form a planar algebra and that the Khovanov
bracket is a morphism of planar algebras.
-/
import Canon.BarNatan.PlanarAlgebra.Statements
import Canon.BarNatan.Bracket.Proofs
import Canon.Lemmas.BarNatan.PlanarAlgebraLaws
import Canon.Lemmas.BarNatan.TangleAlgebra

/-!
# `Kob` is a planar algebra and the Khovanov bracket is a morphism of planar algebras: proof

The planar algebras of formal complexes and of formal complexes modulo homotopy are
`BarNatan.komPlanarAlgebra` and `BarNatan.komHPlanarAlgebra`, which act through the wiring
diagrams of the planar arc diagrams; the oriented planar algebra of tangles is
`BarNatan.OrientedTangle.planarAlgebra`, and the morphism is given by the Khovanov bracket, which
is well defined on tangles by the invariance theorem.
-/

open CategoryTheory

namespace BarNatan

/-- **`Kob` is a planar algebra and the Khovanov bracket is a morphism of planar algebras.**

Route: the abbreviated proof of the source's Theorem 2.  Parts 1 and 2: the operation
`BarNatan.PlanarArcDiagram.complexOp` of a planar arc diagram is `BarNatan.ArcDiagram.complexOp`
of its wiring diagram, the source's Equation (3), that is `BarNatan.complexOperation` of the
functors `BarNatan.ArcDiagram.coblOp`; that these respect isomorphism and homotopy equivalence, as
tensor products of complexes do, is `BarNatan.complexOperationIso` and
`BarNatan.nonempty_homotopyEquiv_complexOperation`; the unit and associativity laws are
`BarNatan.ArcDiagram.nonempty_complexOperation_coblOp_radial` and
`BarNatan.ArcDiagram.nonempty_complexOperation_coblOp_subst`, which rest on the unit and
associativity of planar composition on cobordisms, `BarNatan.ArcDiagram.exists_radial_map_iso` and
`BarNatan.ArcDiagram.exists_subst_map_iso`; the two planar algebras are
`BarNatan.komPlanarAlgebra` and `BarNatan.komHPlanarAlgebra`: their operations depend only on
the wiring diagram of a planar arc diagram, and operations of the planar wiring diagrams that
satisfy the two laws give a planar algebra (`BarNatan.WiringAlgebra.toPlanarAlgebraB`), because
the wiring diagram of the result of placing diagrams into the holes of a diagram is the composite
of the wiring diagrams (`BarNatan.PlanarArcDiagram.IsSubst.toArcDiagram_eq`).  Part 3: the
oriented planar algebra of tangles is `BarNatan.OrientedTangle.planarAlgebra`
(`BarNatan.OrientedTangle.isPlanarAlgebra_planarAlgebra`): its operation places diagrams of the
tangles into the holes of a record of the planar arc diagram, the tangle obtained does not depend
on the choices (`BarNatan.OrientedTangle.mk_eq_of_isActOriented`), the radial diagrams act as
identities (`BarNatan.OrientedPlanarArcCode.IsActOriented.radial`) and the operations are
associative (`BarNatan.OrientedPlanarArcCode.IsActOriented.assoc`).  The bracket regarded within
`Kob` is the complex `BarNatan.bracket` of the lemmas (`BarNatan.toKob_obj_khovanovBracket`), and
it is well defined on tangles by the invariance theorem, the source's Theorem 1,
`BarNatan.nonempty_bracket_iso_of_rMove_proved`, which gives the map `Φ`
(`BarNatan.exists_bracket_class`); the bracket of a composite diagram is the operation applied
to the brackets of the pieces by
`BarNatan.ArcDiagram.nonempty_bracket_wireActOriented_coblOp_iso`, and
`BarNatan.isMorphism_bracket` concludes for the planar algebra of part 2 regarded as an oriented
one, `BarNatan.PlanarAlgebraB.toOriented` (`BarNatan.PlanarAlgebraB.isOrientedForm_toOriented`),
which acts through the wiring diagram of an oriented planar arc diagram.  Departures: the source
checks part 3 for single crossings in the holes and deduces the general case from associativity,
whereas here the cube of a composite diagram is compared directly with the cubes of arbitrary
diagrams in the holes (`BarNatan.complexOperationCubeIso`); the laws of a planar algebra hold for
complexes up to isomorphism, so the planar algebra of part 1 is formed on isomorphism classes of
complexes. -/
theorem exists_planarAlgebra_kob_proved :
    (∃ A : PlanarAlgebraB fun k => Quotient (isIsomorphicSetoid (Kom (Mat_ (Cob3l k)))),
      ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
        (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))),
        A.op D (fun i => Quotient.mk _ (Ω i)) = Quotient.mk _ (D.complexOp Ω)) ∧
    (∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
      (Ω Ω' : ∀ i, Kom (Mat_ (Cob3l (ks i)))),
        (∀ i, Nonempty (Iso (C := KomH (Mat_ (Cob3l (ks i)))) ⟨Ω i⟩ ⟨Ω' i⟩)) →
        Nonempty (Iso (C := KomH (Mat_ (Cob3l k))) ⟨D.complexOp Ω⟩ ⟨D.complexOp Ω'⟩)) ∧
    ∃ B : PlanarAlgebraB fun k => Quotient (isIsomorphicSetoid (KomH (Mat_ (Cob3l k)))),
      (∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
        (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))),
        B.op D (fun i => Quotient.mk _ ⟨Ω i⟩) = Quotient.mk _ ⟨D.complexOp Ω⟩) ∧
      ∃ Φ : ∀ s, OrientedTangle s →
          Quotient (isIsomorphicSetoid (KomH (Mat_ (Cob3l s.length)))),
        (∀ (s : List Bool) (T : OrientedTangleDiagram s)
          (lo : LinearOrder (Fin T.numCrossings))
          (so : LinearOrder (Fin T.numCrossings → Bool)),
          Φ s (Quot.mk _ T) =
            Quotient.mk _ ⟨(toKob s.length).obj (khovanovBracket T lo so)⟩) ∧
        ∃ (C : OrientedPlanarAlgebra OrientedTangle)
          (B' : OrientedPlanarAlgebra fun s =>
            Quotient (isIsomorphicSetoid (KomH (Mat_ (Cob3l s.length))))),
          OrientedTangle.IsPlanarAlgebra C ∧ B.IsOrientedForm B' ∧ C.IsMorphism B' Φ := by
  have hinv : ∀ (s : List Bool) (T T' : OrientedTangleDiagram s),
      (Quot.mk _ T : OrientedTangle s) = Quot.mk _ T' →
      ∀ (lo : LinearOrder (Fin T.numCrossings)) (so : LinearOrder (Fin T.numCrossings → Bool))
        (lo' : LinearOrder (Fin T'.numCrossings))
        (so' : LinearOrder (Fin T'.numCrossings → Bool)),
        Nonempty ((⟨bracket T lo so⟩ : KomH (Mat_ (Cob3l s.length))) ≅
          ⟨bracket T' lo' so'⟩) := by
    intro s T T' h lo so lo' so'
    have h3 := (nonempty_bracket_iso_of_rMove_proved T).2.2.2 T' _ h rfl lo so lo' so'
    rwa [toKob_obj_khovanovBracket T, toKob_obj_khovanovBracket T'] at h3
  obtain ⟨Φ, hΦ⟩ := exists_bracket_class hinv
  refine ⟨⟨komPlanarAlgebra, komPlanarAlgebra_op⟩,
    fun D Ω Ω' h => D.toArcDiagram.nonempty_komH_iso_complexOperation_coblOp D.planar Ω Ω' h,
    komHPlanarAlgebra, komHPlanarAlgebra_op, Φ, fun s T lo so => ?_,
    OrientedTangle.planarAlgebra, komHPlanarAlgebra.toOriented,
    OrientedTangle.isPlanarAlgebra_planarAlgebra, komHPlanarAlgebra.isOrientedForm_toOriented,
    isMorphism_bracket _ OrientedTangle.isPlanarAlgebra_planarAlgebra Φ hΦ⟩
  rw [toKob_obj_khovanovBracket T]
  exact hΦ s T lo so

end BarNatan
