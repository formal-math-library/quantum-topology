/-
The planar algebra of the formal complexes of dotted cobordisms modulo homotopy.
-/
import Canon.Lemmas.BarNatan.BracketOperation
import Canon.Lemmas.BarNatan.DottedPlanarAssoc
import Canon.Lemmas.BarNatan.WiringAlgebra

/-!
# The planar algebra of formal complexes of dotted cobordisms

The operations of the planar arc diagrams on the formal complexes over the dotted cobordisms of
degree `0` send homotopy equivalent complexes to homotopy equivalent complexes, the radial
diagram acts as the identity up to isomorphism, and the operations are associative up to
isomorphism.  So they induce operations on the isomorphism classes of the formal complexes
modulo homotopy, which make them a planar algebra (Bar-Natan, *Khovanov's homology for tangles
and cobordisms*, Theorem 2, for the category `Cob³•/l` of Section 11.2, with its gradings).

## Main definitions

* `BarNatan.dottedKomHWiringAlgebra`: the operations of the planar wiring diagrams on the
  classes of formal complexes of dotted cobordisms modulo homotopy.
* `BarNatan.dottedKomHPlanarAlgebra`: the planar algebra of these classes.

## Main results

* `BarNatan.dottedKomHPlanarAlgebra_op`: a planar arc diagram `D` sends the classes of formal
  complexes `Ω i` to the class of `D.dottedComplexOp Ω`.
-/

open CategoryTheory

namespace BarNatan

variable (R : Type) [CommRing R]

/-- The operation of a planar arc diagram sends families of formal complexes of dotted
cobordisms that are isomorphic modulo homotopy, hole by hole, to complexes that are isomorphic
modulo homotopy. -/
theorem ArcDiagram.nonempty_komH_iso_dottedComplexOp {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (Ω Ω' : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i))))
    (h : ∀ i, Nonempty ((⟨Ω i⟩ : KomH (Mat_ (ShiftedDotted R (ks i)))) ≅ ⟨Ω' i⟩)) :
    Nonempty ((⟨D.dottedComplexOp hD Ω⟩ : KomH (Mat_ (ShiftedDotted R k))) ≅
      ⟨D.dottedComplexOp hD Ω'⟩) :=
  (KomH.nonempty_iso_iff _ _).2 (nonempty_homotopyEquiv_complexOperation
    (D.isSlotAdditive_shiftedDotOp R hD)
    fun i => Classical.choice ((KomH.nonempty_iso_iff _ _).1 (h i)))

/-- The operations of the planar wiring diagrams on formal complexes of dotted cobordisms
modulo homotopy: the isomorphism classes of the objects of the categories of formal complexes
over the dotted cobordisms of degree `0`, modulo homotopy, with the operations that the planar
arc diagrams induce on complexes. -/
noncomputable def dottedKomHWiringAlgebra :
    WiringAlgebra fun k => Quotient (isIsomorphicSetoid (KomH (Mat_ (ShiftedDotted R k)))) where
  op D hD x := Quotient.mk _ ⟨D.dottedComplexOp hD fun i => (x i).out.as⟩
  op_radial k h x := by
    obtain ⟨a⟩ := ArcDiagram.nonempty_dottedComplexOp_radial_iso R h x.out.as
    exact (Quotient.sound ((KomH.nonempty_iso_iff _ _).2
      (Kom.nonempty_homotopyEquiv_of_iso a))).trans x.out_eq
  op_subst D hD _ _ E hE h x := by
    obtain ⟨a⟩ := D.nonempty_dottedComplexOp_subst_iso R hD E hE h fun i j => (x i j).out.as
    refine Quotient.sound (((KomH.nonempty_iso_iff _ _).2
      (Kom.nonempty_homotopyEquiv_of_iso a)).elim fun a' => ?_)
    obtain ⟨c⟩ := D.nonempty_komH_iso_dottedComplexOp R hD
      (fun i => (Quotient.mk (isIsomorphicSetoid (KomH (Mat_ (ShiftedDotted R _))))
        ⟨(E i).dottedComplexOp (hE i) fun j => (x i j).out.as⟩).out.as)
      (fun i => (E i).dottedComplexOp (hE i) fun j => (x i j).out.as)
      (fun i => Quotient.mk_out (s := isIsomorphicSetoid (KomH (Mat_ (ShiftedDotted R _))))
        ⟨(E i).dottedComplexOp (hE i) fun j => (x i j).out.as⟩)
    exact ⟨a' ≪≫ c.symm⟩

/-- The operations of the planar wiring diagrams on formal complexes of dotted cobordisms
modulo homotopy, on the classes of complexes. -/
theorem dottedKomHWiringAlgebra_op {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))) :
    (dottedKomHWiringAlgebra R).op D hD (fun i => Quotient.mk _ ⟨Ω i⟩) =
      Quotient.mk _ ⟨D.dottedComplexOp hD Ω⟩ :=
  Quotient.sound (D.nonempty_komH_iso_dottedComplexOp R hD _ _
    fun i => Quotient.mk_out (s := isIsomorphicSetoid (KomH (Mat_ (ShiftedDotted R _)))) ⟨Ω i⟩)

/-- The planar algebra of formal complexes of dotted cobordisms modulo homotopy: the isomorphism
classes of the objects of the categories of formal complexes over the dotted cobordisms of
degree `0`, modulo homotopy, on which a planar arc diagram acts through its wiring diagram, by
the operation that it induces on complexes. -/
noncomputable def dottedKomHPlanarAlgebra :
    PlanarAlgebraB fun k => Quotient (isIsomorphicSetoid (KomH (Mat_ (ShiftedDotted R k)))) :=
  (dottedKomHWiringAlgebra R).toPlanarAlgebraB

/-- **The planar algebra of formal complexes of dotted cobordisms modulo homotopy**: a planar
arc diagram `D` sends the classes of formal complexes `Ω i`, one for every hole, to the class of
the complex `D.dottedComplexOp Ω`. -/
theorem dottedKomHPlanarAlgebra_op {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : PlanarArcDiagram (Fin d) ks k) (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))) :
    (dottedKomHPlanarAlgebra R).op D (fun i => Quotient.mk _ ⟨Ω i⟩) =
      Quotient.mk _ ⟨D.dottedComplexOp Ω⟩ :=
  dottedKomHWiringAlgebra_op R D.toArcDiagram D.planar Ω

end BarNatan
