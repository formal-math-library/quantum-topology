import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyLinear
import Canon.Lemmas.DerivedGeometry.DGModule.UnitMaps
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.ProperPushforward.UnitClass
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.FullyFaithfulHo
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves
import Mathlib.Algebra.DualNumber

/-!
# Functions as endomorphisms of the structure sheaf

The endomorphisms of the structure sheaf of the spectrum of an algebra `B`, in the homotopy category
of quasi-coherent sheaves, are the elements of `B`, and composition is multiplication.  So
quasi-coherent sheaves see nilpotent functions, unlike D-modules: over a field `k` of characteristic
zero the pullback from the point to the spectrum of `B` is fully faithful only if `B` is a field,
which the dual numbers are not.

## Main results

* `ComplementaryLemmas.AffineFunctions.nonempty_mulEquiv_end_spec`: the endomorphisms.
* `ComplementaryLemmas.AffineFunctions.isField_of_isFullyFaithful`
* `ComplementaryLemmas.AffineFunctions.not_isFullyFaithful_spec_dualNumber`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.DGModule
open FoundationalLemmas.FullyFaithful (isFullyFaithful_iff_infinityCat)

namespace ComplementaryLemmas.AffineFunctions

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The maps of the free module of rank one to itself are the multiples of the identity. -/
theorem bijective_smul_homId : Function.Bijective fun r : R.1.zeroHomology =>
    r • homId (SemifreeModule.unit R.1.obj).toDGModule := by
  obtain ⟨e, he⟩ := exists_homHomology_unit_equiv (SemifreeModule.unit R.1.obj).toDGModule 0
  have hR : SemifreePair.unitPair R = SemifreePair.unitPair R := rfl
  have h : e (homId (SemifreeModule.unit R.1.obj).toDGModule) =
      (SemifreePair.unitClassEquiv 0 hR).symm (SemifreePair.oneClass R.1) :=
    (he _).trans ((AddEquiv.eq_symm_apply _).2 (Subtype.ext (congrArg
      (RingCon.mkₐ k R.1.obj.homologyIdeal.ringCon) (Subtype.ext Finsupp.single_eq_same))))
  have h' := SemifreePair.bijective_smul_one hR
  rw [← h] at h'
  refine (e.bijective.of_comp_iff' _).1 ?_
  convert h' using 2 with r
  exact map_smul e r _

variable [Algebra ℚ k]

/-- The endomorphisms of the free module of rank one in the homotopy category. -/
theorem nonempty_mulEquiv_end_unit : Nonempty (R.1.zeroHomology ≃*
    End (hoObj (moduleObject R (SemifreeModule.unit R.1.obj)))) := by
  let f : R.1.zeroHomology →ₙ* End (hoObj (moduleObject R (SemifreeModule.unit R.1.obj))) :=
    { toFun := fun r => hoClass (R := R) (r • homId _)
      map_mul' := fun r s => by
        rw [mul_smul, smul_eq_homComp r, hoClass_homComp]
        rfl }
  exact ⟨MulEquiv.ofBijective f (hoClass_bijective.comp (bijective_smul_homId R))⟩

variable {Y : Prestack k} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- If `y` is initial among the dg points, then the endomorphisms of the structure sheaf are the
functions at `y`. -/
theorem nonempty_mulEquiv_end_structureSheaf (hy : IsStronglyInitial y)
    (hR : (dgPoints.algebra Y).app _ y = algebraVertex R) :
    Nonempty (End (hoObj (structureSheaf Y)) ≃* R.1.zeroHomology) := by
  have hE := isEquivalence_underlyingEvaluation_of_isStronglyInitial Y hy
  have hO : ((underlyingEvaluation Y y).app _ (structureSheaf Y)).1.1 =
      (unitSection k).app _ ((dgPoints.algebra Y).app _ y) := evaluation_structureSheaf Y y
  revert hE hO
  generalize underlyingEvaluation Y y = E
  revert E
  rw [hR]
  intro E hE hO
  have hE' : (hoFunctor.map E).toFunctor.IsEquivalence := isEquivalence_hoFunctor_map hE
  have hO' : E.app _ (structureSheaf Y) = moduleObject R (SemifreeModule.unit R.1.obj) :=
    Subtype.ext (Subtype.ext (hO.trans (unitSection_algebraVertex R)))
  obtain ⟨e⟩ := nonempty_mulEquiv_end_unit R
  rw [← hO'] at e
  exact ⟨((Functor.FullyFaithful.ofFullyFaithful
    (hoFunctor.map E).toFunctor).mulEquivEnd _).trans e.symm⟩

omit [Algebra ℚ k] in
/-- Initial points of a prestack have the same functions. -/
theorem nonempty_piZeroObj_iso {x z : Y.points _⦋0⦌} (hx : IsStronglyInitial x)
    (hz : IsStronglyInitial z) :
    Nonempty (piZeroObj (Y.proj.app _ x) ≅ piZeroObj (Y.proj.app _ z)) := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration Y.proj := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨c⟩ := hx.nonempty_edge z
  obtain ⟨i⟩ := SatakeTheory.AnimatedEquivalence.nonempty_iso_of_isInvertibleEdge
    (hx.isInvertibleEdge hz c)
  have j := (homotopyLift (Y.proj ≫ animatedAlgebras.piZero k)).mapIso i
  clear i
  have h : ∀ x, (homotopyLift (Y.proj ≫ animatedAlgebras.piZero k)).obj (hoObj x) =
    nerveEquiv ((Y.proj ≫ animatedAlgebras.piZero k).app _ x) := fun _ => rfl
  rw [h, h, NatTrans.comp_app_apply, NatTrans.comp_app_apply] at j
  exact ⟨j⟩

/-- The endomorphisms of the structure sheaf of the spectrum of an animated algebra are its
components. -/
theorem nonempty_mulEquiv_end_piZeroObj (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (End (hoObj (structureSheaf (Prestack.Spec A))) ≃* piZeroObj A) := by
  have := animatedAlgebras.quasicategory k
  have hi : IsStronglyInitial (Spec.identityPoint A) := HomInitial.isStronglyInitial_identity _
  have hd := SatakeTheory.AnimatedEquivalence.isEquivalence_dgPoints_fst (Prestack.Spec A)
  obtain ⟨y, hy⟩ := (exists_isStronglyInitial_iff_of_isEquivalence hd).2 ⟨_, hi⟩
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra _).app _ y)
  obtain ⟨e⟩ := nonempty_mulEquiv_end_structureSheaf R hy hR.symm
  obtain ⟨i⟩ := nonempty_piZeroObj_iso (hd.isStronglyInitial_app hy) hi
  rw [Spec.proj_identityPoint] at i
  have h : (toAnimated k).app _ (algebraVertex R) = (Prestack.Spec A).proj.app _ y.1.1 :=
    (congrArg ((toAnimated k).app _) hR).trans (Eq.symm y.2)
  change piZeroObj ((Prestack.Spec A).proj.app _ y.1.1) ≅ _ at i
  rw [← h] at i
  exact ⟨e.trans ((zeroHomologyEquiv (algebraVertex R) (0 : Fin 1)).trans
    (CommAlgCat.algEquivOfIso i)).toMulEquiv⟩

variable (k) in
/-- The functions on the spectrum of an algebra, as endomorphisms of its structure sheaf. -/
theorem nonempty_mulEquiv_end_spec (B : Type u) [CommRing B] [Algebra k B] :
    Nonempty (End (hoObj (structureSheaf (Prestack.Spec
      (animatedAlgebras.ofAlgebra (k := k) B)))) ≃* B) := by
  have hB : (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (algebraNerveVertex (CommAlgCat.of k B)) = animatedAlgebras.ofAlgebra B := Subtype.ext
    ((SSet.diagramVertex_homOfVertex_eq _).symm.trans (congrArg SSet.diagramVertex
      ((homOfVertex_curry (algebraPointsMap k) _).trans (algebraPointsMap_const k _))))
  rw [← hB]
  obtain ⟨e⟩ := nonempty_mulEquiv_end_piZeroObj ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (algebraNerveVertex (CommAlgCat.of k B)))
  exact ⟨e.trans (CommAlgCat.algEquivOfIso (piZeroOfAlgebraIso (CommAlgCat.of k B))).toMulEquiv⟩

variable (k) in
/-- The endomorphisms of the structure sheaf of the point are the ground ring. -/
theorem nonempty_mulEquiv_end_point : Nonempty (End (hoObj (structureSheaf (point k))) ≃* k) := by
  let y : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)), algebraVertex (groundSemifree k)),
      rfl⟩
  obtain ⟨e⟩ := nonempty_mulEquiv_end_structureSheaf (groundSemifree k) (y := y)
    ((isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point y).1
      (isStronglyInitial_groundSemifree k)) rfl
  exact ⟨e.trans ((zeroHomologyEquiv (algebraVertex (groundSemifree k)) (0 : Fin 1)).trans
    (AlgEquiv.ofBijective (Algebra.ofId k _)
      (bijective_algebraMap_piZeroObj_ground k)).symm).toMulEquiv⟩

/-- **Quasi-coherent sheaves see nilpotent functions**: if the pullback from the point to the
spectrum of an algebra over a field is fully faithful, then the algebra is a field. -/
theorem isField_of_isFullyFaithful {k : Type u} [Field k] [CharZero k] {B : Type u} [CommRing B]
    [Algebra k B] (h : InfinityCat.IsFullyFaithful (underlyingPullback
      (toPoint (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) B))))) : IsField B := by
  let X := Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) B)
  have := quasicategory_qcoh (point k)
  have := quasicategory_qcoh X
  have h' := (isFullyFaithful_iff_infinityCat _).2 h
  have := faithful_mapHomotopyCategory_of_isFullyFaithful h'
  have := full_mapHomotopyCategory_of_isFullyFaithful h'
  obtain ⟨a⟩ := nonempty_mulEquiv_end_point k
  obtain ⟨b⟩ := nonempty_mulEquiv_end_spec k B
  let F := SSet.Truncated.mapHomotopyCategory ((truncation 2).map (underlyingPullback (toPoint X)))
  let c := (Functor.FullyFaithful.ofFullyFaithful F).mulEquivEnd (hoObj (structureSheaf (point k)))
  have hO : F.obj (hoObj (structureSheaf (point k))) = hoObj (structureSheaf X) :=
    congrArg hoObj (underlyingPullback_structureSheaf (toPoint X))
  rw [hO] at c
  exact MulEquiv.isField (Field.toIsField k) (b.symm.trans (c.symm.trans a))

/-- The pullback of quasi-coherent sheaves from the point to the spectrum of the dual numbers is not
fully faithful. -/
theorem not_isFullyFaithful_spec_dualNumber (k : Type u) [Field k] [CharZero k] :
    ¬ InfinityCat.IsFullyFaithful (underlyingPullback
      (toPoint (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) (DualNumber k))))) := fun h => by
  have := (isField_of_isFullyFaithful h).isDomain
  exact one_ne_zero (congrArg TrivSqZeroExt.snd
    (mul_self_eq_zero.1 (DualNumber.eps_mul_eps (R := k))))

end ComplementaryLemmas.AffineFunctions
