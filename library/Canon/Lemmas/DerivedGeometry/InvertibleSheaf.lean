import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.DerivedGeometry.IndProper.PullbackConservative
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.Operators.Dualisable
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.UnderlyingFunctor
import Canon.Lemmas.InfinityCat.UnitVertexObject

/-!
# Sheaves with values isomorphic to the unit are invertible

Evaluations at the dg points are symmetric monoidal and jointly detect isomorphisms in the
monoidal homotopy category of quasi-coherent sheaves.  So a dualisable sheaf whose value at every
dg point is isomorphic to that of the structure sheaf has an inverse: its coevaluation is an
isomorphism at every dg point.

## Main results

* `DerivedGeometry.Prestack.isIso_homotopyColours_of_forall_evaluation`: detection of isomorphisms.
* `DerivedGeometry.Prestack.exists_tensorInverse_of_forall`: the criterion.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))
  (hv : ∀ v : (DGAlgebra k) _⦋0⦌, IsSymmetricMonoidal (modProj v)) (Y : Prestack k)

include hq hv

/-- **Evaluations at the dg points detect isomorphisms** in the monoidal homotopy category. -/
theorem isIso_homotopyColours_of_forall_evaluation
    {A B : Colours (isOperatorCategory_homotopyIndex
      (⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩ :
        SymmetricMonoidalInfinityCategory.{u + 1}))} (m : A ⟶ B)
    (hm : ∀ y, IsIso ((homotopyColours
      (C := ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩)
      (D := ⟨_, modProj ((dgPoints.algebra Y).app _ y), hv _⟩)
      (isSymMonFunctor_evaluation hq Y y)).map m)) : IsIso m := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩
  have := isEquivalence_underlyingToColours C
  let U := underlyingToColours C
  suffices key : ∀ {a b} (n : a ⟶ b), (∀ y, IsIso ((homotopyColours (C := C)
      (D := ⟨_, modProj ((dgPoints.algebra Y).app _ y), hv _⟩)
      (isSymMonFunctor_evaluation hq Y y)).map (U.map n))) → IsIso n by
    let n := U.preimage ((U.objObjPreimageIso A).hom ≫ m ≫ (U.objObjPreimageIso B).inv)
    have : IsIso n := key n fun y => by
      have := hm y
      simp only [n, Functor.map_preimage, Functor.map_comp]
      infer_instance
    rw [show m = (U.objObjPreimageIso A).inv ≫ U.map n ≫ (U.objObjPreimageIso B).hom by simp [n]]
    infer_instance
  intro a b n hn
  have := quasicategory_qcoh Y
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (QCohTensor Y : SSet.{u + 1}) :=
    quasicategory_coCartesianSections_of_innerFibration _ _
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
  obtain ⟨x', rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (E := (QCoh Y : SSet.{u + 1})) n
  refine (isInvertibleEdge_iff_isIso_class e).1 ?_
  suffices he : (QCohTensor Y : SSet.{u + 1}).IsInvertibleEdge (e.edge).1 by
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl
      (Straightening.isInvertibleEdge_fibre
        (isSymmetricMonoidal_qcohProj hq Y).isCoCartesianFibration _
        (isCoCartesianEdge_of_isInvertibleEdge
          (isSymmetricMonoidal_qcohProj hq Y).isCoCartesianFibration.1 (Edge.mk' _) he))
  refine isInvertibleEdge_coCartesianSections_of_forall (Edge.mk' e.edge.1)
    (z := NFin.pt.{u + 1} 1) ?_ fun y => ?_
  · exact (congrArg (fun φ : (QCoh Y : SSet.{u + 1}) ⟶ NFin.{u + 1} => φ.app _ e.edge)
      (InfinityCat.fibre_ι_comp (qcohProj Y) (NFin.pt.{u + 1} 1))).trans
        (SSet.const_app_one_eq_σ _ _)
  let D : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, modProj ((dgPoints.algebra Y).app _ y), hv _⟩
  have hF := isSymMonFunctor_evaluation hq Y y
  have := isEquivalence_underlyingToColours D
  have : Quasicategory (underlying D.proj : SSet.{u + 1}) := quasicategory_fibre_proj D _
  let g := InfinityCat.underlyingMap (evaluation Y y) hF.1
  have h₁ : IsIso ((underlyingToColours D).map ((hoFunctor.map g).toFunctor.map
      (Truncated.HomotopyCategory.homMk e.toTruncated))) :=
    (NatIso.isIso_map_iff (underlyingColoursIso (C := C) (D := D) hF) _).2 (hn y)
  have := Functor.FullyFaithful.ofFullyFaithful (underlyingToColours D)
  have h₂ : IsIso ((hoFunctor.map g).toFunctor.map
      (Truncated.HomotopyCategory.homMk e.toTruncated)) :=
    this.isIso_of_isIso_map _
  have hI := ((isInvertibleEdge_iff_isIso_class (e.map g)).2 h₂).map
    ((underlying D.proj).ι ≫ (Mod _).ι)
  refine (congrArg _ ?_).mp ((isInvertibleEdge_iff_edge _).1 hI)
  exact congrArg (fun φ : (QCohTensor Y : SSet.{u + 1}) ⟶ moduleFamily k =>
    φ.app _ ((QCoh Y).ι.app _ e.edge))
    (show evaluation Y y ≫ (Mod _).ι =
      coCartesianSectionsEval (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}) y from
      Subcomplex.lift_ι _ _)

variable {Y}

/-- **A dualisable sheaf with values isomorphic to those of the structure sheaf is invertible.** -/
theorem exists_tensorInverse_of_forall {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hx : IsDualisable (qcohProj Y) x)
    (h : ∀ y, Nonempty (hoObj ((InfinityCat.underlyingMap (evaluation Y y)
        (evaluation_proj Y y)).app _ x) ≅
      hoObj ((InfinityCat.underlyingMap (evaluation Y y)
        (evaluation_proj Y y)).app _ (structureSheaf Y)))) :
    ∃ x' : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      Nonempty (objColour (C := ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩) x ⊗
        objColour x' ≅ objColour (structureSheaf Y)) := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩
  obtain ⟨i₀⟩ := nonempty_objColour_iso_unit (C := C)
    ((isUnitVertex_structureSheaf Y).isUnitObject (isSymmetricMonoidal_qcohProj hq Y))
  obtain ⟨d, ⟨p⟩⟩ := (isDualisable_iff_exactPairing (C := C)).1 hx
  let X := objColour (C := C) x
  have hη : IsIso (η_ X d) := by
    refine isIso_homotopyColours_of_forall_evaluation hq hv Y _ fun y => ?_
    let D : SymmetricMonoidalInfinityCategory.{u + 1} :=
      ⟨_, modProj ((dgPoints.algebra Y).app _ y), hv _⟩
    have hF := isSymMonFunctor_evaluation hq Y y
    let G := homotopyColours (C := C) (D := D) hF
    obtain ⟨i⟩ := h y
    let j : G.obj X ≅ 𝟙_ _ :=
      ((underlyingColoursIso (C := C) (D := D) hF).app (hoObj x)).symm ≪≫
        (underlyingToColours D).mapIso i ≪≫
        (underlyingColoursIso (C := C) (D := D) hF).app (hoObj (structureSheaf Y)) ≪≫
        G.mapIso i₀ ≪≫ (Functor.Monoidal.εIso G).symm
    let q : ExactPairing (G.obj X) (G.obj d) := Functor.Monoidal.mapExactPairing G X d
    obtain ⟨-, hη⟩ := ExactPairing.isIso_of_tensorIso (p := q) (Y := 𝟙_ _)
      (whiskerRightIso j _ ≪≫ λ_ _) (whiskerLeftIso _ j ≪≫ λ_ _)
    have hη' : IsIso (Functor.LaxMonoidal.ε G ≫ G.map (η_ X d) ≫
      Functor.OplaxMonoidal.δ G X d) := hη
    have : IsIso (G.map (η_ X d) ≫ Functor.OplaxMonoidal.δ G X d) :=
      IsIso.of_isIso_comp_left (Functor.LaxMonoidal.ε G) _
    exact IsIso.of_isIso_comp_right _ (Functor.OplaxMonoidal.δ G X d)
  have := isEquivalence_underlyingToColours C
  obtain ⟨x', hx'⟩ := Truncated.HomotopyCategory.mk_surjective
    (V := (truncation 2).obj (underlyingSSet C)) ((underlyingToColours C).objPreimage d)
  exact ⟨x', ⟨whiskerLeftIso X ((underlyingToColours C).mapIso (eqToIso hx') ≪≫
    (underlyingToColours C).objObjPreimageIso d) ≪≫ (asIso (η_ X d)).symm ≪≫ i₀.symm⟩⟩

end DerivedGeometry.Prestack
