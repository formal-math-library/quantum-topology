/-
Algebras over little cubes as algebras over families of boxes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Levelwise
import Canon.Bridge.Proofs.InfinityCat.ClassificationLocalization
import Canon.Bridge.Proofs.InfinityCat.ClassificationUlift
import Canon.Bridge.Proofs.InfinityCat.LocalizationIso
import Canon.Bridge.Proofs.InfinityCat.LocalizationOverNerve
import Canon.Bridge.Proofs.InfinityCat.OperadMapInvariance
import Canon.Lemmas.FactorizationHomology.BoxOperad.Algebras

/-!
# Algebras over little cubes as algebras over families of boxes

The reading of families of boxes in the little cubes is a localization at the renumberings, as
soon as it gives a levelwise weak equivalence of classification diagrams.  So restriction along it
is an equivalence from `E_n`-algebras to the algebras over families of boxes that invert the
renumberings, as soon as inert edges of families of boxes and of little cubes correspond.

See more: Lurie, *Higher algebra*, Theorem 5.4.5.9 and Proposition 2.3.3.

## Main results

* `FactorizationHomology.isLocalizationAt_boxTupleToCubes`
* `FactorizationHomology.exists_isEquivalence_littleCubes_boxTupleAlgebras`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory MonoidalClosed Opposite
open InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- The edges of renumberings. -/
abbrev IsReindexingEdge (a : (boxTuples.{u} n) _⦋1⦌) : Prop :=
  BoxTuple.reindexing (ComposableArrows.hom a.down)

/-- **The little cubes are a localization of families of boxes at the renumberings.** -/
theorem isLocalizationAt_boxTupleToCubes
    (hweq : ∀ m, Canon.IsWeakEquivalence
      ((classificationMap (boxReading n) isInvertibleEdge_boxReading).app m)) :
    IsLocalizationAt IsReindexingEdge (boxTupleToCubes.{u} n) := by
  have hloc := isLocalizationAt_iso_precomp (nerveAsSmallIso.{u} (BoxTuple n)).symm
    (isLocalizationAt_of_classificationMap _
      (isWeakEquivalence_classificationMap_asSmall isInvertibleEdge_boxReading hweq))
  rw [Iso.symm_hom, Iso.inv_hom_id_assoc] at hloc
  exact hloc

/-- The intersection of two full simplicial subsets is the full one on the common vertices. -/
theorem fullSubcomplex_inf {X : SSet.{u}} (P Q : Set (X _⦋0⦌)) :
    InfinityCat.fullSubcomplex X P ⊓ InfinityCat.fullSubcomplex X Q =
      InfinityCat.fullSubcomplex X (P ∩ Q) := by
  ext Δ x
  exact forall_and.symm

/-- **`E_n`-algebras are algebras over families of boxes.**  Restriction along the reading in
little cubes is an equivalence from `E_n`-algebras to the algebras over families of boxes that
invert the renumberings. -/
theorem exists_isEquivalence_littleCubes_boxTupleAlgebras
    (C : SymmetricMonoidalInfinityCategory.{u})
    (hweq : ∀ m, Canon.IsWeakEquivalence
      ((classificationMap (boxReading n) isInvertibleEdge_boxReading).app m))
    (hinert : ∀ d, IsInertEdgeOver (boxTuplesProj.{u} n) d →
      IsInertEdgeOver (LittleCubesOperad.liftProj n) ((boxTupleToCubes n).app _ d))
    (hhomotopic : ∀ e, IsInertEdgeOver (LittleCubesOperad.liftProj.{u} n) e →
      ∃ (d : (boxTuples.{u} n) _⦋1⦌) (t : (LittleCubesOperad.lift.{u} n) _⦋2⦌),
        IsInertEdgeOver (boxTuplesProj n) d ∧
        (LittleCubesOperad.lift n).δ 2 t = (boxTupleToCubes n).app _ d ∧
        (LittleCubesOperad.lift n).δ 1 t = e ∧
        ∃ x, (LittleCubesOperad.lift n).δ 0 t = (LittleCubesOperad.lift n).σ 0 x) :
    ∃ R : (littleCubesAlgebras n C : SSet.{u}) ⟶ (boxTupleAlgebras n C : SSet.{u}),
      R ≫ (boxTupleAlgebras n C).ι =
        (littleCubesAlgebras n C).ι ≫ (pre (boxTupleToCubes.{u} n)).app C.total ∧
      IsEquivalence R := by
  let q : C.total ⟶ nerve FinPtd.{u} := C.proj
  have hq : IsCoCartesianFibration q := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hq.1
  have : Quasicategory C.total := SSet.quasicategory_of_innerFibration q
  have hloc := isLocalizationAt_boxTupleToCubes.{u} hweq
  have : Quasicategory (LittleCubesOperad.lift.{u} n) :=
    inferInstanceAs (Quasicategory (SSet.uliftFunctor.{u, 0}.obj (LittleCubesOperad n)))
  let Q : Set (((ihom (boxTuples.{u} n)).obj C.total) _⦋0⦌) :=
    {x | IsOperadMap (boxTuplesProj n) C.proj ((homVertexEquiv _ C.total).symm x)} ∩
      {x | ∀ ⦃U V : BoxTuple n⦄ (f : U ⟶ V), BoxTuple.reindexing f →
        IsInvertibleEdge (Edge.mk' (((homVertexEquiv _ C.total).symm x).app _ (boxTuplesEdge f)))}
  have hT : boxTupleAlgebras n C = fibre ((ihom (boxTuples.{u} n)).map q)
      (homVertexEquiv _ _ (boxTupleToCubes n ≫ LittleCubesOperad.liftProj n)) ⊓
        InfinityCat.fullSubcomplex _ Q := by
    rw [boxTupleAlgebras, operadAlgebras, inf_assoc, fullSubcomplex_inf]
    exact congrArg (fun z : boxTuples.{u} n ⟶ NFin.{u} =>
      fibre ((ihom (boxTuples.{u} n)).map C.proj) (homVertexEquiv _ NFin.{u} z) ⊓
        InfinityCat.fullSubcomplex _ Q) (boxTupleToCubes_comp_liftProj n).symm
  rw [hT]
  refine exists_isEquivalence_restriction_over hq hloc (LittleCubesOperad.liftProj n) _ Q
    (fun h _ hQ a ha => ?_) (fun φ hφ hP => ⟨?_, fun U V f hf => ?_⟩) fun φ h hφ hQ hh => ?_
  · obtain ⟨U, V, f, hf⟩ := ComposableArrows.mk₁_surjective a.down
    have ha' : a = boxTuplesEdge f := ULift.ext _ _ hf
    subst ha'
    have := hQ.2 f ha
    rw [Equiv.symm_apply_apply] at this
    exact (isInvertibleEdge_iff_edge _).1 this
  · show IsOperadMap _ _ _
    rw [Equiv.symm_apply_apply]
    have hP' : IsOperadMap (LittleCubesOperad.liftProj n) C.proj φ := by
      have := hP
      simpa only [Set.mem_ofPred_eq, Equiv.symm_apply_apply] using this
    exact ⟨(Category.assoc _ _ _).trans ((congrArg (boxTupleToCubes n ≫ ·) hP'.1).trans
        (boxTupleToCubes_comp_liftProj n)),
      fun d hd => hP'.2 _ (hinert d hd)⟩
  · rw [Equiv.symm_apply_apply]
    have hinv : IsInvertibleEdge (Edge.mk' ((boxTupleToCubes.{u} n).app _ (boxTuplesEdge f))) :=
      (isInvertibleEdge_iff_edge _).2 (hloc.1 _ (by exact hf))
    exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map φ) rfl (hinv.map φ)
  · show IsOperadMap _ _ _
    rw [Equiv.symm_apply_apply]
    refine IsOperadMap.of_comp hq.1 (boxTupleToCubes n) (p' := boxTuplesProj n) hφ ?_ hhomotopic
    have hQ' : IsOperadMap (boxTuplesProj n) C.proj h := by
      have := hQ.1
      simpa only [Set.mem_ofPred_eq, Equiv.symm_apply_apply] using this
    exact hQ'.of_areNaturallyEquivalentOver hq.1
      ((Category.assoc _ _ _).trans ((congrArg (boxTupleToCubes n ≫ ·) hφ).trans
        (boxTupleToCubes_comp_liftProj n))) hh

end FactorizationHomology

end
