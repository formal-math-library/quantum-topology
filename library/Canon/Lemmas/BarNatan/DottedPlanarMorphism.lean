/-
The Khovanov complex over dotted cobordisms as a morphism of planar algebras.
-/
import Canon.Lemmas.BarNatan.DottedBracketOperation
import Canon.Lemmas.BarNatan.DottedPlanarAlgebra
import Canon.Lemmas.BarNatan.TangleAlgebra
import Canon.Lemmas.BarNatan.WireAct

/-!
# The Khovanov complex over dotted cobordisms is a morphism of planar algebras

The Khovanov complex over dotted cobordisms of a composite tangle diagram is the operation of
the arc diagram applied to the Khovanov complexes of the pieces.  So, once the class modulo
homotopy of the Khovanov complex over dotted cobordisms is known to be an invariant of the
tangle, the map that sends an oriented tangle to this class is a morphism from the oriented
planar algebra of tangles to the planar algebra of the formal complexes of dotted cobordisms
modulo homotopy, regarded as an oriented planar algebra (Bar-Natan, *Khovanov's homology for
tangles and cobordisms*, Theorem 2 part 3 and Theorem 3, for the category `Cob³•/l` of
Section 11.2).  The invariance enters as a hypothesis, in two forms: for diagrams of the same
tangle, and for diagrams with isomorphic codes.

## Main results

* `BarNatan.exists_dottedKhovanovComplex_class`: the map from tangles to the classes of
  complexes modulo homotopy, given the invariance.
* `BarNatan.isMorphism_dottedKhovanovComplex`: this map is a morphism of oriented planar
  algebras.
* `BarNatan.exists_planarAlgebra_dottedKhovanovComplex`: the planar algebra of the classes, the
  map, and the oriented planar algebras between which it is a morphism.
-/

open CategoryTheory

namespace BarNatan

variable (R : Type) [CommRing R]

/-- If the Khovanov complexes over dotted cobordisms of oriented tangle diagrams that represent
the same oriented tangle are isomorphic modulo homotopy, then they induce a map from the
oriented tangles to the isomorphism classes of formal complexes of dotted cobordisms modulo
homotopy, which sends the tangle of a diagram to the class of the Khovanov complex of the
diagram, for all auxiliary orders. -/
theorem exists_dottedKhovanovComplex_class
    (hinv : ∀ (s : List Bool) (T T' : OrientedTangleDiagram s),
      (Quot.mk _ T : OrientedTangle s) = Quot.mk _ T' →
      ∀ (lo : LinearOrder (Fin T.numCrossings)) (so : LinearOrder (Fin T.numCrossings → Bool))
        (lo' : LinearOrder (Fin T'.numCrossings))
        (so' : LinearOrder (Fin T'.numCrossings → Bool)),
        Nonempty ((⟨dottedKhovanovComplex R T lo so⟩ :
          KomH (Mat_ (ShiftedDotted R s.length))) ≅ ⟨dottedKhovanovComplex R T' lo' so'⟩)) :
    ∃ Φ : ∀ s, OrientedTangle s →
        Quotient (isIsomorphicSetoid (KomH (Mat_ (ShiftedDotted R s.length)))),
      ∀ (s : List Bool) (T : OrientedTangleDiagram s)
        (lo : LinearOrder (Fin T.numCrossings))
        (so : LinearOrder (Fin T.numCrossings → Bool)),
        Φ s (Quot.mk _ T) = Quotient.mk _ ⟨dottedKhovanovComplex R T lo so⟩ :=
  ⟨fun _ x => Quotient.mk _ ⟨dottedKhovanovComplex R x.out inferInstance
      (LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _))⟩,
    fun s T lo so => Quotient.sound (hinv s _ T (Quot.out_eq _) _ _ lo so)⟩

/-- **The Khovanov complex over dotted cobordisms is a morphism of planar algebras**: let `Φ`
send the tangle of every oriented tangle diagram to the class modulo homotopy of its Khovanov
complex over dotted cobordisms, and let these classes agree for diagrams with isomorphic codes.
Then `Φ` is a morphism from the oriented planar algebra of tangles to the planar algebra of
formal complexes of dotted cobordisms modulo homotopy, regarded as an oriented planar
algebra. -/
theorem isMorphism_dottedKhovanovComplex (C : OrientedPlanarAlgebra OrientedTangle)
    (hC : OrientedTangle.IsPlanarAlgebra C)
    (hcode : ∀ (s : List Bool) (T T' : OrientedTangleDiagram s), T.CodeIso T' →
      ∀ (lo : LinearOrder (Fin T.numCrossings)) (so : LinearOrder (Fin T.numCrossings → Bool))
        (lo' : LinearOrder (Fin T'.numCrossings))
        (so' : LinearOrder (Fin T'.numCrossings → Bool)),
        Nonempty ((⟨dottedKhovanovComplex R T lo so⟩ :
          KomH (Mat_ (ShiftedDotted R s.length))) ≅ ⟨dottedKhovanovComplex R T' lo' so'⟩))
    (Φ : ∀ s, OrientedTangle s →
      Quotient (isIsomorphicSetoid (KomH (Mat_ (ShiftedDotted R s.length)))))
    (hΦ : ∀ (s : List Bool) (T : OrientedTangleDiagram s)
      (lo : LinearOrder (Fin T.numCrossings)) (so : LinearOrder (Fin T.numCrossings → Bool)),
      Φ s (Quot.mk _ T) = Quotient.mk _ ⟨dottedKhovanovComplex R T lo so⟩) :
    C.IsMorphism (dottedKomHPlanarAlgebra R).toOriented Φ := by
  intro d ss s D x
  obtain ⟨D₀, rfl⟩ := D.exists_mk
  obtain ⟨U, hU⟩ := D₀.exists_isActOriented fun i => (x i).out
  have hx : x = fun i => OrientedTangle.mk (x i).out := funext fun i => (Quot.out_eq (x i)).symm
  have hx' : (fun i => Φ (ss i) (x i)) = fun i =>
      Quotient.mk (isIsomorphicSetoid (KomH (Mat_ (ShiftedDotted R (ss i).length))))
        ⟨dottedKhovanovComplex R (x i).out inferInstance
          (LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _))⟩ :=
    funext fun i => (congrArg (Φ (ss i)) (Quot.out_eq (x i)).symm).trans
      (hΦ (ss i) (x i).out _ _)
  rw [hx']
  have hop : C.op (OrientedPlanarArcDiagram.mk D₀) x = OrientedTangle.mk U := by
    conv_lhs => rw [hx]
    exact hC.op_mk hU
  rw [hop]
  have hD := (OrientedPlanarArcDiagram.mk D₀).planar
  have hD' := (OrientedPlanarArcDiagram.mk D₀).oriented
  refine (hΦ s U inferInstance
    (LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _))).trans ?_
  refine Eq.trans ?_ (dottedKomHWiringAlgebra_op R (OrientedPlanarArcDiagram.mk D₀).toArcDiagram hD
    fun i => dottedKhovanovComplex R (x i).out inferInstance
      (LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _))).symm
  obtain ⟨a⟩ := ArcDiagram.nonempty_dottedKhovanovComplex_wireActOriented_iso R
    (OrientedPlanarArcDiagram.mk D₀).toArcDiagram hD hD' (fun i => (x i).out) inferInstance
    (LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)) (fun _ => inferInstance)
    (fun _ => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _))
  obtain ⟨b⟩ := hcode s _ _ hU.codeIso inferInstance
    (LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)) inferInstance
    (LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _))
  refine Quotient.sound ⟨b ≪≫ ?_⟩
  exact Classical.choice ((KomH.nonempty_iso_iff _ _).2 (Kom.nonempty_homotopyEquiv_of_iso a))

/-- **The planar algebra of the Khovanov complexes over dotted cobordisms**: if the class modulo
homotopy of the Khovanov complex over dotted cobordisms of an oriented tangle diagram depends
only on the tangle, and only on the code of the diagram, then the isomorphism classes of the
formal complexes of dotted cobordisms of degree `0` modulo homotopy form a planar algebra `B`
whose operations are induced by the operations `D.dottedComplexOp` of the planar arc diagrams,
and there is a map `Φ` from the oriented tangles to these classes that sends the tangle of
every diagram to the class of its Khovanov complex over dotted cobordisms and is a morphism
from the oriented planar algebra `C` of the oriented tangles to `B` regarded as an oriented
planar algebra, `B'`. -/
theorem exists_planarAlgebra_dottedKhovanovComplex
    (hinv : ∀ (s : List Bool) (T T' : OrientedTangleDiagram s),
      (Quot.mk _ T : OrientedTangle s) = Quot.mk _ T' →
      ∀ (lo : LinearOrder (Fin T.numCrossings)) (so : LinearOrder (Fin T.numCrossings → Bool))
        (lo' : LinearOrder (Fin T'.numCrossings))
        (so' : LinearOrder (Fin T'.numCrossings → Bool)),
        Nonempty ((⟨dottedKhovanovComplex R T lo so⟩ :
          KomH (Mat_ (ShiftedDotted R s.length))) ≅ ⟨dottedKhovanovComplex R T' lo' so'⟩))
    (hcode : ∀ (s : List Bool) (T T' : OrientedTangleDiagram s), T.CodeIso T' →
      ∀ (lo : LinearOrder (Fin T.numCrossings)) (so : LinearOrder (Fin T.numCrossings → Bool))
        (lo' : LinearOrder (Fin T'.numCrossings))
        (so' : LinearOrder (Fin T'.numCrossings → Bool)),
        Nonempty ((⟨dottedKhovanovComplex R T lo so⟩ :
          KomH (Mat_ (ShiftedDotted R s.length))) ≅ ⟨dottedKhovanovComplex R T' lo' so'⟩)) :
    let Cl := fun k => Quotient (isIsomorphicSetoid (KomH (Mat_ (ShiftedDotted R k))))
    ∃ (B : PlanarAlgebraB Cl) (Φ : ∀ s, OrientedTangle s → Cl s.length)
      (C : OrientedPlanarAlgebra OrientedTangle)
      (B' : OrientedPlanarAlgebra fun s => Cl s.length),
      (∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
        (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))),
        B.op D (fun i => Quotient.mk _ ⟨Ω i⟩) = Quotient.mk _ ⟨D.dottedComplexOp Ω⟩) ∧
      (∀ (s : List Bool) (T : OrientedTangleDiagram s) (lo : LinearOrder (Fin T.numCrossings))
        (so : LinearOrder (Fin T.numCrossings → Bool)),
        Φ s (Quot.mk _ T) = Quotient.mk _ ⟨dottedKhovanovComplex R T lo so⟩) ∧
      OrientedTangle.IsPlanarAlgebra C ∧ B.IsOrientedForm B' ∧ C.IsMorphism B' Φ := by
  obtain ⟨Φ, hΦ⟩ := exists_dottedKhovanovComplex_class R hinv
  exact ⟨dottedKomHPlanarAlgebra R, Φ, OrientedTangle.planarAlgebra,
    (dottedKomHPlanarAlgebra R).toOriented, fun D Ω => dottedKomHPlanarAlgebra_op R D Ω, hΦ,
    OrientedTangle.isPlanarAlgebra_planarAlgebra,
    (dottedKomHPlanarAlgebra R).isOrientedForm_toOriented,
    isMorphism_dottedKhovanovComplex R _ OrientedTangle.isPlanarAlgebra_planarAlgebra hcode Φ
      hΦ⟩

end BarNatan
