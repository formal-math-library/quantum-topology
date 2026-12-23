import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.SimplicialQCoh
import Canon.Lemmas.DerivedGeometry.SimplicialModules.UnitDetection
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.FamilyTensor.ContractibleSections
import Canon.Lemmas.InfinityCat.Slice
import Mathlib.Algebra.Category.CommAlgCat.Monoidal

/-!
# Quasi-coherent sheaves on the point

The simplicial points of the point are all simplicial algebras, and the ground ring is the
initial one.  So evaluation at it is a trivial fibration from the sheaves on the point to the
modules over the ground ring.

## Main results

* `DerivedGeometry.Prestack.point.exists_evaluation_trivialFibration`, with the formula in
  `DerivedGeometry.Prestack.point.exists_evaluation_trivialFibration_at`.
* `DerivedGeometry.Prestack.point.exists_isEquivalence_QC`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.RelativeLocalization
open DerivedGeometry.SimplicialModuleTuple (fibreVertex)

noncomputable section

namespace DerivedGeometry.Prestack.point

variable (k : Type u) [CommRing k]

/-- The ground ring as a constant simplicial algebra. -/
abbrev groundRing : SimplicialObject (CommAlgCat.{u} k) :=
  (SimplicialObject.const (CommAlgCat.{u} k)).obj (CommAlgCat.of k k)

/-- The ground ring is the initial simplicial algebra. -/
def isInitialGroundRing : Limits.IsInitial (groundRing k) :=
  Limits.IsInitial.ofUniqueHom
    (fun B => { app := fun n => CommAlgCat.isInitialSelf.to (B.obj n)
                naturality := fun _ _ _ => CommAlgCat.isInitialSelf.hom_ext _ _ })
    fun _ _ => NatTrans.ext (funext fun _ => CommAlgCat.isInitialSelf.hom_ext _ _)

/-- The simplicial points of the point are the simplicial algebras. -/
theorem isIso_algebra : IsIso (simplicialPointsOf.algebra (point k)) := by
  have : ∀ n, IsIso ((simplicialPointsOf.algebra (point k)).app n) := fun n => by
    rw [isIso_iff_bijective]
    refine ⟨fun a b h => ?_, fun s => ?_⟩
    · exact Subtype.ext (Prod.ext (a.2.trans ((congrArg _ h).trans b.2.symm)) h)
    · exact ⟨⟨((animatedAlgebras.ofSimplicialAlgebraFunctor k).app n s, s), rfl⟩, rfl⟩
  exact NatIso.isIso_of_isIso_app _

/-- At a simplicial point of the point with the ground ring as algebra, evaluation is a trivial
fibration from the sheaves on the point to the modules over the ground ring. -/
theorem exists_evaluation_trivialFibration_at :
    ∃ v : (simplicialPointsOf (point k) : SSet.{u + 1}) _⦋0⦌,
      (simplicialPointsOf.algebra (point k)).app _ v = nerveEquiv.symm (groundRing k) ∧
      ∃ e : (QC (point k) : SSet.{u + 1}) ⟶
          (fibre (simplicialModuleFamilyProj k) (fibreVertex (groundRing k)) : SSet.{u + 1}),
        (MorphismProperty.monomorphisms SSet.{u + 1}).rlp e ∧
          e ≫ (fibre (simplicialModuleFamilyProj k) (fibreVertex (groundRing k))).ι =
            (QC (point k)).ι ≫ coCartesianSectionsEval (simplicialModuleFamilyProj k)
              (simplicialPointsOf.algebra (point k) ▷ NFin.{u + 1}) v := by
  have : IsIso (SimplicialModuleTuple.nerveBase k) :=
    isIso_lift_nerveMap_fst_nerveSnd
  have : Quasicategory ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗
      NFin.{u + 1}) := quasicategory_of_iso (asIso (SimplicialModuleTuple.nerveBase k))
  have hq := (isCoCartesianFamily_simplicialModuleFamilyProj k).1
  have := isIso_algebra k
  obtain ⟨v, hv⟩ := ((isIso_iff_bijective ((simplicialPointsOf.algebra (point k)).app
    (op ⦋0⦌))).1 inferInstance).2 (nerveEquiv.symm (groundRing k))
  have hinit : IsStronglyInitial v :=
    (isStronglyInitial_app_iff_of_isIso (simplicialPointsOf.algebra (point k)) v).1 (by
      rw [hv]
      exact fun n σ hσ => nerve_boundary_extension_of_isInitial (isInitialGroundRing k) n σ hσ)
  let g : NFin.{u + 1} ⟶ (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗
      NFin.{u + 1} :=
    lift (SSet.const v) (𝟙 _) ≫ simplicialPointsOf.algebra (point k) ▷ NFin.{u + 1}
  have hg : g = lift (SSet.const (nerveEquiv.symm (groundRing k))) (𝟙 _) := by
    change lift _ _ ≫ _ = _
    rw [lift_whiskerRight, SSet.const_comp, hv]
  have sq : IsPullback (Limits.pullback.fst (simplicialModuleFamilyProj k) g)
      (Limits.pullback.snd (simplicialModuleFamilyProj k) g) (simplicialModuleFamilyProj k) g :=
    IsPullback.of_hasPullback _ _
  obtain ⟨e, eπ, het, he⟩ :=
    hq.exists_evaluation_trivialFibration_of_isStronglyInitial hinit sq
  let π := Limits.pullback.snd (simplicialModuleFamilyProj k) g
  let x := fibreVertex (groundRing k)
  have hx : g.app _ (NFin.pt.{u + 1} 1) = x := by
    rw [hg]
    exact Prod.ext (SSet.const_app_vertex
      (Y := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
      (nerveEquiv.symm (groundRing k)) (NFin.pt.{u + 1} 1)) rfl
  have hw : ((fibre π (NFin.pt 1)).ι ≫ Limits.pullback.fst _ g) ≫ simplicialModuleFamilyProj k =
      SSet.const x := by
    rw [Category.assoc, sq.w, ← Category.assoc, fibre_ι_comp, SSet.const_comp, hx]
  let φ : (fibre π (NFin.pt 1) : SSet.{u + 1}) ⟶
      (fibre (simplicialModuleFamilyProj k) x : SSet.{u + 1}) :=
    Subcomplex.lift _ (range_le_fibre _ _ _ hw)
  have hw' : (fibre (simplicialModuleFamilyProj k) x).ι ≫ simplicialModuleFamilyProj k =
      SSet.const (NFin.pt.{u + 1} 1) ≫ g := by
    rw [fibre_ι_comp, SSet.const_comp, hx]
  let ψ : (fibre (simplicialModuleFamilyProj k) x : SSet.{u + 1}) ⟶
      (fibre π (NFin.pt 1) : SSet.{u + 1}) :=
    Subcomplex.lift (sq.lift _ _ hw') (range_le_fibre _ _ _ (sq.lift_snd _ _ _))
  have : IsIso φ := ⟨ψ, by
    rw [← cancel_mono (fibre π (NFin.pt 1)).ι, Category.assoc, Subcomplex.lift_ι,
      Category.id_comp]
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, Subcomplex.lift_ι]
    · rw [Category.assoc, sq.lift_snd, comp_const, fibre_ι_comp], by
    rw [← cancel_mono (fibre (simplicialModuleFamilyProj k) x).ι, Category.assoc,
      Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, sq.lift_fst, Category.id_comp]⟩
  refine ⟨v, hv, fibreMap e eπ (NFin.pt 1) ≫ φ, MorphismProperty.comp_mem _ _ _
    (fun _ _ i hi => fibreMap_rlp eπ he _ i hi) (MorphismProperty.rlp_of_isIso _ φ), ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (fibreMap e eπ (NFin.pt 1) ≫ ·)
    (Subcomplex.lift_ι _ _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ Limits.pullback.fst _ g) (Subcomplex.lift_ι _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg ((QC (point k)).ι ≫ ·) het)))

/-- Evaluation at the ground ring is a trivial fibration from the sheaves on the point to the
modules over the ground ring. -/
theorem exists_evaluation_trivialFibration :
    ∃ e : (QC (point k) : SSet.{u + 1}) ⟶
        (fibre (simplicialModuleFamilyProj k) (fibreVertex (groundRing k)) : SSet.{u + 1}),
      (MorphismProperty.monomorphisms SSet.{u + 1}).rlp e :=
  let ⟨_, _, e, he, _⟩ := exists_evaluation_trivialFibration_at k
  ⟨e, he⟩

/-- The sheaves on the point are equivalent to the modules over the ground ring. -/
theorem exists_isEquivalence_QC :
    ∃ e : (QC (point k) : SSet.{u + 1}) ⟶
        (fibre (simplicialModuleFamilyProj k) (fibreVertex (groundRing k)) : SSet.{u + 1}),
      IsEquivalence e := by
  obtain ⟨e, he⟩ := exists_evaluation_trivialFibration k
  have : IsIso (SimplicialModuleTuple.nerveBase k) :=
    isIso_lift_nerveMap_fst_nerveSnd
  have : Quasicategory ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗
      NFin.{u + 1}) := quasicategory_of_iso (asIso (SimplicialModuleTuple.nerveBase k))
  have := (isCoCartesianFamily_simplicialModuleFamilyProj k).1.1
  have := quasicategory_fibre (simplicialModuleFamilyProj k) (fibreVertex (groundRing k))
  have : InnerFibration e := ⟨fun {_ _} i hi => he i (by cases hi; exact MorphismProperty.monomorphisms.infer_property _)⟩
  have : Quasicategory (QC (point k) : SSet.{u + 1}) := quasicategory_of_innerFibration e
  exact ⟨e, isEquivalence_of_trivialFibration e fun n =>
    he _ (MorphismProperty.monomorphisms.infer_property _)⟩

end DerivedGeometry.Prestack.point

end
