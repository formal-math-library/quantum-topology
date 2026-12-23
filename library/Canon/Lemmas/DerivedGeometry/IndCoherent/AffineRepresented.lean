import Canon.DerivedGeometry.CoherentSheaves
import Canon.Lemmas.DerivedGeometry.AffineSheaves.SpecPoints
import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleNerve
import Canon.Lemmas.DerivedGeometry.IndCoherent.GroundSpectrum
import Canon.Lemmas.DerivedGeometry.IndCoherent.RepresentedSheaf
import Canon.Lemmas.DerivedGeometry.PointCohomology.Evaluation
import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.DerivedGeometry.ZeroValues
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.RestrictedYoneda
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Presheaves represented by coherent sheaves on affine schemes

The quasi-coherent sheaves on an affine scheme are the modules over an algebra, so the maps between
two of them form a small space.  Hence each coherent sheaf represents a presheaf of small spaces on
the coherent sheaves.

## Main results

* `DerivedGeometry.Prestack.exists_isUniversalArrow_coherentSheaves_spec`
* `DerivedGeometry.GroundSpectrum.nontrivial_of_isUniversalArrow`: over a field, the presheaf that
  the structure sheaf represents is not zero.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

/-- If `G` is represented by an object `x` that is no retract of a zero object, then the value of
`G` at `x` is not connected. -/
theorem InfinityCat.IsUniversalArrow.nontrivial_of_isEmpty_retract {C : SSet.{u + 1}}
    [Quasicategory C] {G : C.op ⟶ kanComplexNerve.{u}} {x z : C _⦋0⦌} (hz : IsZeroVertex C z)
    (hx : IsEmpty (Retract (hoObj x) (hoObj z)))
    {η : SSet.Edge kanComplexNerve.point.{u} (G.app _ (opObjEquiv.symm x))}
    (hη : IsUniversalArrow G η) :
    Nontrivial (hoObj kanComplexNerve.point.{u} ⟶ hoObj (G.app _ (opObjEquiv.symm x))) := by
  by_contra h
  have := not_nontrivial_iff_subsingleton.1 h
  have hz' := isZero_hoObj hz
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (hz'.from_ (hoObj x) ≫ hz'.to_ (hoObj x))
  have key := (hη.comp_opEdge_eq_iff (Edge.id x) e (Edge.id x)).1 (this.elim _ _)
  have hi : Truncated.HomotopyCategory.homMk (Edge.id x).toTruncated = 𝟙 _ :=
    Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj C) x
  rw [hi, Category.comp_id, Category.comp_id] at key
  exact hx.false ⟨hz'.from_ _, hz'.to_ _, he.symm.trans key.symm⟩

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **A coherent sheaf on an affine scheme represents a presheaf of small spaces.** -/
theorem exists_isUniversalArrow_coherentSheaves_spec (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
    (F : (coherentSheaves (Spec A)) _⦋0⦌) :
    ∃ (G : (presheaves.{u} (coherentSheaves (Spec A))) _⦋0⦌)
      (η : SSet.Edge kanComplexNerve.point.{u}
        ((presheaves.toHom G).app _ (opObjEquiv.symm F))),
      IsUniversalArrow (presheaves.toHom G) η := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  obtain ⟨y, hy⟩ := exists_dgPoint_isStronglyInitial hT A
  have hE := isEquivalence_underlyingEvaluation_of_isStronglyInitial (Spec A)
    ((isEquivalence_dgPoints_fst hT (Spec A)).isStronglyInitial_of_app hy)
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra (Spec A)).app _ y)
  generalize underlyingEvaluation (Spec A) y = E at hE
  generalize (dgPoints.algebra (Spec A)).app _ y = v at E hE hR
  subst hR
  have := hE.1
  have := hE.2.1
  have : Quasicategory (coherentSheaves (Spec A)) := quasicategory_fullSubcomplex _
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory (coherentSheaves (Spec A)).op := JoyalHorn.quasicategory_op
  have : Quasicategory (QCoh (Spec A) : SSet.{u + 1}).op := JoyalHorn.quasicategory_op
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj).op := JoyalHorn.quasicategory_op
  have : Quasicategory kanComplexNerve.{u} := quasicategory_infinityCategoryOfSpaces
  have hE' : IsEquivalence (E ≫ (moduleNerveIso R).inv) := hE.comp (isEquivalence_of_isIso _)
  have hf : InfinityCat.IsFullyFaithful (opFunctor.map
      (coherentSheavesIncl (Spec A) ≫ E ≫ (moduleNerveIso R).inv)) := by
    rw [opFunctor.map_comp]
    exact isFullyFaithful_comp_of_quasicategory
      (LanglandsSpectral.isFullyFaithful_of_isFullInclusion
        (isFullInclusion_infinityCat_fullSubcomplex _).op) hE'.op.isFullyFaithful_mapSpace
  obtain ⟨V, hV⟩ := CoherentNerve.exists_eq_vertexOf ((E ≫ (moduleNerveIso R).inv).app _ F.1)
  obtain ⟨e, he⟩ := CoherentNerve.exists_isUniversalArrow_mapsInto V
  have ha : (opFunctor.map (coherentSheavesIncl (Spec A) ≫ E ≫ (moduleNerveIso R).inv)).app _
      (opObjEquiv.symm F) = opObjEquiv.symm (CoherentNerve.vertexOf V) :=
    congrArg opObjEquiv.symm hV
  refine ⟨(CoherentNerve.restrictedYoneda (coherentSheavesIncl (Spec A) ≫ E ≫
    (moduleNerveIso R).inv)).app _ (CoherentNerve.vertexOf V), ?_⟩
  rw [CoherentNerve.toHom_restrictedYoneda]
  exact ⟨Edge.mk e.edge e.src_eq (e.tgt_eq.trans (congrArg _ ha.symm)),
    IsUniversalArrow.comp_fullyFaithful hf (he.of_endpoints_eq rfl ha.symm _ rfl)⟩

end DerivedGeometry.Prestack

namespace DerivedGeometry.GroundSpectrum

variable (k : Type u) [Field k] [CharZero k]

/-- The structure sheaf of the spectrum of a field, as a coherent sheaf. -/
noncomputable abbrev structureCoherent : Prestack.coherentSheaves
    (Prestack.Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))) _⦋0⦌ :=
  ⟨_, (vertex_mem_fullSubcomplex_iff _).2 (structureSheaf_mem_coherentObjects k)⟩

/-- A presheaf on the coherent sheaves of the spectrum of a field that the structure sheaf
represents is not connected at the structure sheaf. -/
theorem nontrivial_of_isUniversalArrow {G : (presheaves.{u} (Prestack.coherentSheaves
      (Prestack.Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))))) _⦋0⦌}
    {η : SSet.Edge kanComplexNerve.point.{u}
      ((presheaves.toHom G).app _ (opObjEquiv.symm (structureCoherent k)))}
    (hη : IsUniversalArrow (presheaves.toHom G) η) :
    Nontrivial (hoObj kanComplexNerve.point.{u} ⟶
      hoObj ((presheaves.toHom G).app _ (opObjEquiv.symm (structureCoherent k)))) := by
  have := Prestack.quasicategory_qcoh
    (Prestack.Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))
  have : Quasicategory (Prestack.coherentSheaves
    (Prestack.Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))) :=
    quasicategory_fullSubcomplex _
  refine hη.nontrivial_of_isEmpty_retract (z := zeroCoherent _)
    ((isFullInclusion_infinityCat_fullSubcomplex _).isZeroVertex_of_app
      (Prestack.isZeroVertex_zeroSheaf _)) ⟨fun r => ?_⟩
  exact (isEmpty_retract_structureSheaf_zeroSheaf k).false
    (r.map (hoFunctor.map (Prestack.coherentSheavesIncl _)).toFunctor)

end DerivedGeometry.GroundSpectrum
