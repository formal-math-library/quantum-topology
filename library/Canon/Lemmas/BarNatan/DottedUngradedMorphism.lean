/-
The Khovanov bracket over dotted cobordisms, without gradings, as a morphism of planar algebras.
-/
import Canon.Lemmas.BarNatan.DottedInvariance
import Canon.Lemmas.BarNatan.DottedUngradedLaws
import Canon.Lemmas.BarNatan.OperationBaseChange

/-!
# The planar algebra of formal complexes over `Cob³•/l`, without gradings

The isomorphism classes of formal complexes over `Cob³•/l` modulo homotopy form a planar algebra.
Forgetting the degree shifts is a morphism to it from the planar algebra of the formal complexes
of shifted smoothings, and it sends the Khovanov complex over dotted cobordisms of a tangle
diagram to the image of the Khovanov bracket.  So this image is an invariant of the tangle up to
homotopy and a morphism of planar algebras (Bar-Natan, *Khovanov's homology for tangles and
cobordisms*, Theorems 1 and 2 over the category of Section 11.2).

## Main result

* `BarNatan.exists_planarAlgebra_morphism_dottedBracketComplex`.
-/

open CategoryTheory

namespace BarNatan

variable (R : Type) [CommRing R]

/-- The image of the Khovanov bracket over `Cob³•/l` has finite length. -/
theorem finiteLength_dottedBracketComplex {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    finiteLength (Mat_ (Cob3Dotl R s.length)) (dottedBracketComplex R T lo so) :=
  (khovanovBracket T lo so).property.imp fun _ => Exists.imp fun _ h i hi =>
    (Free.lift ℤ (Cob3.toDotl R s.length)).mapMat_.map_isZero (h i hi)

/-- Forgetting the degree shifts of the Khovanov complex over dotted cobordisms gives the image
of the Khovanov bracket over `Cob³•/l`. -/
noncomputable def forgetDottedKhovanovComplexIso {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    (komMapMat (ShiftedDotted.forget R s.length)).obj (dottedKhovanovComplex R T lo so) ≅
      ⟨dottedBracketComplex R T lo so, finiteLength_dottedBracketComplex R T lo so⟩ :=
  ObjectProperty.isoMk _ (complexIsoOfEquiv
    (K := ((komMapMat (ShiftedDotted.forget R s.length)).obj
      (dottedKhovanovComplex R T lo so)).obj)
    (L := dottedBracketComplex R T lo so) (fun _ => Equiv.refl _) (fun _ _ => Iso.refl _)
    fun j a b => (Category.comp_id _).trans ((ShiftedDotted.shiftComplex_d R
      (dottedBracketComplex R T lo so) _ (dottedBracketComplex_d_mem_shiftedHom R T lo so)
      j a b).trans (Category.id_comp _).symm))

/-- The operation of a planar arc diagram over `Cob³•/l` respects isomorphism modulo homotopy,
hole by hole. -/
theorem ArcDiagram.nonempty_komH_iso_dotCobLiftOp {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (Ω Ω' : ∀ i, Kom (Mat_ (Cob3Dotl R (ks i))))
    (h : ∀ i, Nonempty ((⟨Ω i⟩ : KomH (Mat_ (Cob3Dotl R (ks i)))) ≅ ⟨Ω' i⟩)) :
    Nonempty ((⟨complexOperation (D.dotCobLift R hD) Ω⟩ : KomH (Mat_ (Cob3Dotl R k))) ≅
      ⟨complexOperation (D.dotCobLift R hD) Ω'⟩) :=
  (KomH.nonempty_iso_iff _ _).2 (nonempty_homotopyEquiv_complexOperation
    (D.isSlotAdditive_dotCobLift R hD)
    fun i => Classical.choice ((KomH.nonempty_iso_iff _ _).1 (h i)))

/-- Forgetting degree shifts commutes with the operations of planar arc diagrams on formal
complexes. -/
theorem ArcDiagram.nonempty_forget_dottedComplexOp_iso {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))) :
    Nonempty ((komMapMat (ShiftedDotted.forget R k)).obj (D.dottedComplexOp hD Ω) ≅
      complexOperation (D.dotCobLift R hD)
        fun i => (komMapMat (ShiftedDotted.forget R (ks i))).obj (Ω i)) :=
  nonempty_komMapMat_complexOperation_iso (D.isSlotAdditive_shiftedDotOp R hD)
    (D.isSlotAdditive_dotCobLift R hD) (fun i => ShiftedDotted.forget R (ks i))
    (ShiftedDotted.forget R k)
    (NatIso.ofComponents (fun _ => Iso.refl _) fun {X Y} f => (Category.comp_id _).trans
      ((D.dotlMap_eq_dotCobLift_map R hD (X := fun i => (X i).obj.obj)
        (Y := fun i => (Y i).obj.obj) fun i => (f i).hom).trans (Category.id_comp _).symm))
    Ω

/-- The operations of the planar wiring diagrams on the isomorphism classes of formal complexes
over `Cob³•/l` modulo homotopy. -/
noncomputable def dotlKomHWiringAlgebra :
    WiringAlgebra fun k => Quotient (isIsomorphicSetoid (KomH (Mat_ (Cob3Dotl R k)))) where
  op D hD x := Quotient.mk _ ⟨complexOperation (D.dotCobLift R hD) fun i => (x i).out.as⟩
  op_radial k h x := by
    obtain ⟨a⟩ := ArcDiagram.nonempty_dotCobLiftOp_radial_iso R h x.out.as
    exact (Quotient.sound ((KomH.nonempty_iso_iff _ _).2
      (Kom.nonempty_homotopyEquiv_of_iso a))).trans x.out_eq
  op_subst D hD _ _ E hE h x := by
    obtain ⟨a⟩ := D.nonempty_dotCobLiftOp_subst_iso R hD E hE h fun i j => (x i j).out.as
    refine Quotient.sound (((KomH.nonempty_iso_iff _ _).2
      (Kom.nonempty_homotopyEquiv_of_iso a)).elim fun a' => ?_)
    obtain ⟨c⟩ := D.nonempty_komH_iso_dotCobLiftOp R hD
      (fun i => (Quotient.mk (isIsomorphicSetoid (KomH (Mat_ (Cob3Dotl R _))))
        ⟨complexOperation ((E i).dotCobLift R (hE i)) fun j => (x i j).out.as⟩).out.as)
      (fun i => complexOperation ((E i).dotCobLift R (hE i)) fun j => (x i j).out.as)
      (fun i => Quotient.mk_out (s := isIsomorphicSetoid (KomH (Mat_ (Cob3Dotl R _))))
        ⟨complexOperation ((E i).dotCobLift R (hE i)) fun j => (x i j).out.as⟩)
    exact ⟨a' ≪≫ c.symm⟩

/-- The operations on classes are induced by the operations on complexes. -/
theorem dotlKomHWiringAlgebra_op {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (Ω : ∀ i, Kom (Mat_ (Cob3Dotl R (ks i)))) :
    (dotlKomHWiringAlgebra R).op D hD (fun i => Quotient.mk _ ⟨Ω i⟩) =
      Quotient.mk _ ⟨complexOperation (D.dotCobLift R hD) Ω⟩ :=
  Quotient.sound (D.nonempty_komH_iso_dotCobLiftOp R hD _ _
    fun i => Quotient.mk_out (s := isIsomorphicSetoid (KomH (Mat_ (Cob3Dotl R _)))) ⟨Ω i⟩)

/-- The class modulo homotopy of a formal complex of shifted smoothings, with the degree shifts
forgotten. -/
noncomputable def forgetShiftClass (k : ℕ)
    (x : Quotient (isIsomorphicSetoid (KomH (Mat_ (ShiftedDotted R k))))) :
    Quotient (isIsomorphicSetoid (KomH (Mat_ (Cob3Dotl R k)))) :=
  Quotient.mk _ ⟨(komMapMat (ShiftedDotted.forget R k)).obj x.out.as⟩

/-- Forgetting the degree shifts of classes is computed on representatives. -/
theorem forgetShiftClass_mk {k : ℕ} (Ω : Kom (Mat_ (ShiftedDotted R k))) :
    forgetShiftClass R k (Quotient.mk _ ⟨Ω⟩) =
      Quotient.mk _ ⟨(komMapMat (ShiftedDotted.forget R k)).obj Ω⟩ :=
  Quotient.sound (nonempty_komH_iso_komMapMat (ShiftedDotted.forget R k)
    (Quotient.mk_out (s := isIsomorphicSetoid (KomH (Mat_ (ShiftedDotted R k)))) ⟨Ω⟩))

/-- Forgetting degree shifts commutes with the operations on classes. -/
theorem forgetShiftClass_op {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : ArcDiagram (Fin d) ks k)
    (hD : D.IsDrawable)
    (y : ∀ i, Quotient (isIsomorphicSetoid (KomH (Mat_ (ShiftedDotted R (ks i)))))) :
    forgetShiftClass R k ((dottedKomHWiringAlgebra R).op D hD y) =
      (dotlKomHWiringAlgebra R).op D hD fun i => forgetShiftClass R (ks i) (y i) := by
  refine ((forgetShiftClass_mk R (D.dottedComplexOp hD fun i => (y i).out.as)).trans
    (Quotient.sound ?_)).trans (dotlKomHWiringAlgebra_op R D hD
      fun i => (komMapMat (ShiftedDotted.forget R (ks i))).obj (y i).out.as).symm
  obtain ⟨a⟩ := D.nonempty_forget_dottedComplexOp_iso R hD fun i => (y i).out.as
  exact (KomH.nonempty_iso_iff _ _).2 (Kom.nonempty_homotopyEquiv_of_iso a)

/-- **The Khovanov bracket over `Cob³•/l` is an invariant of tangles and a morphism of planar
algebras.**  The isomorphism classes of formal complexes over `Cob³•/l` modulo homotopy form a
planar algebra with the operations induced by the planar arc diagrams, and there is a map from
the oriented tangles to them that sends the tangle of every diagram to the class of the image of
its Khovanov bracket and is a morphism of oriented planar algebras. -/
theorem exists_planarAlgebra_morphism_dottedBracketComplex :
    let Cl := fun k => Quotient (isIsomorphicSetoid (KomH (Mat_ (Cob3Dotl R k))))
    ∃ (B : PlanarAlgebraB Cl) (Φ : ∀ s, OrientedTangle s → Cl s.length)
      (C : OrientedPlanarAlgebra OrientedTangle)
      (B' : OrientedPlanarAlgebra fun s => Cl s.length),
      (∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
        (Ω : ∀ i, Kom (Mat_ (Cob3Dotl R (ks i)))),
        B.op D (fun i => Quotient.mk _ ⟨Ω i⟩) =
          Quotient.mk _ ⟨complexOperation (D.toArcDiagram.dotCobLift R D.planar) Ω⟩) ∧
      (∀ (s : List Bool) (T : OrientedTangleDiagram s) (lo : LinearOrder (Fin T.numCrossings))
        (so : LinearOrder (Fin T.numCrossings → Bool)),
        ∃ h : finiteLength (Mat_ (Cob3Dotl R s.length)) (dottedBracketComplex R T lo so),
          Φ s (Quot.mk _ T) = Quotient.mk _ ⟨⟨dottedBracketComplex R T lo so, h⟩⟩) ∧
      OrientedTangle.IsPlanarAlgebra C ∧ B.IsOrientedForm B' ∧ C.IsMorphism B' Φ := by
  intro Cl
  obtain ⟨Φ, hΦ⟩ := exists_dottedKhovanovComplex_class R
    fun _ _ _ h => nonempty_komH_iso_dottedKhovanovComplex R h
  have hmor : OrientedTangle.planarAlgebra.IsMorphism (dottedKomHPlanarAlgebra R).toOriented Φ :=
    isMorphism_dottedKhovanovComplex R OrientedTangle.planarAlgebra
    OrientedTangle.isPlanarAlgebra_planarAlgebra
    (fun _ _ _ h lo so lo' so' =>
      (nonempty_dottedKhovanovComplex_iso_of_codeIso R h lo so lo' so').elim fun a =>
        (KomH.nonempty_iso_iff _ _).2 (Kom.nonempty_homotopyEquiv_of_iso a)) Φ hΦ
  refine ⟨(dotlKomHWiringAlgebra R).toPlanarAlgebraB,
    fun s x => forgetShiftClass R s.length (Φ s x), OrientedTangle.planarAlgebra,
    (dotlKomHWiringAlgebra R).toPlanarAlgebraB.toOriented,
    fun D Ω => dotlKomHWiringAlgebra_op R D.toArcDiagram D.planar Ω,
    fun s T lo so => ⟨finiteLength_dottedBracketComplex R T lo so, ?_⟩,
    OrientedTangle.isPlanarAlgebra_planarAlgebra, PlanarAlgebraB.isOrientedForm_toOriented _, ?_⟩
  · exact (congrArg (forgetShiftClass R s.length) (hΦ s T lo so)).trans
      ((forgetShiftClass_mk R _).trans (Quotient.sound ((KomH.nonempty_iso_iff _ _).2
        (Kom.nonempty_homotopyEquiv_of_iso (forgetDottedKhovanovComplexIso R T lo so)))))
  · intro d ss s D x
    exact (congrArg (forgetShiftClass R s.length) (hmor D x)).trans
      (forgetShiftClass_op R D.toPlanarArcDiagram.toArcDiagram D.toPlanarArcDiagram.planar
        fun i => Φ (ss i) (x i))

end BarNatan
