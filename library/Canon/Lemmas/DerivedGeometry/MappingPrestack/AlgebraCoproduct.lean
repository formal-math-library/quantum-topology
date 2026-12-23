import Canon.Lemmas.DerivedGeometry.AnimatedDG.JointResolution
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorSemifree
import Canon.Lemmas.DerivedGeometry.MappingPrestack.PairSlice
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoherentCoproduct
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.DerivedGeometry.DG.Comparison

/-!
# Coproducts of animated algebras

The tensor product of semifree algebras is their coproduct in the infinity-category of dg
algebras, strictly on mapping spaces.  Over a base where these model all animated algebras, two
animated algebras therefore have a coproduct, which is initial among the arrows out of the second
into ends of arrows out of the first.

## Main results

* `DerivedGeometry.exists_isStronglyInitial_pair_dgAlgebra`: coproducts of dg algebras.
* `DerivedGeometry.exists_isStronglyInitial_underObjects_sliceEnd`: coproducts of animated
  algebras.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SimplicialCategory InfinityCat SSet

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Pairs of semifree algebras have a strongly initial cocone, their tensor product. -/
theorem exists_isStronglyInitial_pair_dgAlgebra
    (p : (∐ fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) ⟶ DGAlgebra k) :
    ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c := by
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  let v : ULift.{u + 1} Bool → (DGAlgebra k) _⦋0⦌ := fun j =>
    SSet.yonedaEquiv (Sigma.ι (fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) j ≫ p)
  let m : ULift.{u + 1} Bool → (semifreeAlgebras k).Obj := fun j =>
    (v j : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) _).obj ⟨⟨0⟩⟩
  let R := m ⟨true⟩
  let Q := m ⟨false⟩
  let m' : (semifreeAlgebras k).Obj := ⟨CommDGAlgCat.tensor R.1 Q.1, isSemifree_tensor R.2 Q.2⟩
  let inc : ∀ j, m j ⟶ m' := fun j => match j with
    | .up true => homOfMap (X := R) (Y := m') (CommDGAlgCat.tensorLeft R.1 Q.1)
    | .up false => homOfMap (X := Q) (Y := m') (CommDGAlgCat.tensorRight R.1 Q.1)
  refine CoherentNerve.exists_isStronglyInitial_coproduct inc (fun y d => ?_) p fun j => ?_
  · let e (X : (semifreeAlgebras k).Obj) := mapsUnderFormsEquiv X.1 y.1 d
    have key : ∀ x : (sHom m' y).obj d,
        e R (CoherentNerve.sComp (CoherentNerve.constSimplex (inc ⟨true⟩) d) x) =
            CommDGAlgCat.tensorLeft R.1 Q.1 ≫ e m' x ∧
          e Q (CoherentNerve.sComp (CoherentNerve.constSimplex (inc ⟨false⟩) d) x) =
            CommDGAlgCat.tensorRight R.1 Q.1 ≫ e m' x := fun x =>
      ⟨mapsUnderFormsEquiv_sPrecomp (X := R) (Y := m') _ d x,
        mapsUnderFormsEquiv_sPrecomp (X := Q) (Y := m') _ d x⟩
    refine ⟨fun x x' h => (e m').injective (CommDGAlgCat.tensor_hom_ext ?_ ?_), fun f => ?_⟩
    · exact (key x).1.symm.trans ((congrArg (e R) (congrFun h ⟨true⟩)).trans (key x').1)
    · exact (key x).2.symm.trans ((congrArg (e Q) (congrFun h ⟨false⟩)).trans (key x').2)
    · let x := (e m').symm (CommDGAlgCat.tensorDesc (e R (f ⟨true⟩)) (e Q (f ⟨false⟩)))
      have hx : e m' x = CommDGAlgCat.tensorDesc (e R (f ⟨true⟩)) (e Q (f ⟨false⟩)) :=
        Equiv.apply_symm_apply _ _
      refine ⟨x, funext ?_⟩
      rintro ⟨_ | _⟩
      · exact (e Q).injective ((key x).2.trans
          ((congrArg (_ ≫ ·) hx).trans (CommDGAlgCat.tensorRight_tensorDesc _ _)))
      · exact (e R).injective ((key x).1.trans
          ((congrArg (_ ≫ ·) hx).trans (CommDGAlgCat.tensorLeft_tensorDesc _ _)))
  · exact SSet.yonedaEquiv.injective
      ((CoherentNerve.eq_vertexOf_obj (v j)).trans (SSet.yonedaEquiv_const _).symm)

/-- **Coproducts of animated algebras.** When semifree algebras model all animated algebras, the
arrows out of `a` into ends of arrows out of `s` have a strongly initial object. -/
theorem exists_isStronglyInitial_underObjects_sliceEnd
    (hE : InfinityCat.IsEquivalence (toAnimated k)) (s a : (animatedAlgebras k) _⦋0⦌) :
    ∃ u : (underObjects (InfinityCat.LeftLocalization.sliceEnd s) a) _⦋0⦌,
      IsStronglyInitial u := by
  obtain ⟨hD, hA, G, -, hG⟩ := id hE
  let E : ULift.{u + 1} Bool → SSet.{u + 1} := fun _ => Δ[0]
  let p : (∐ E) ⟶ animatedAlgebras k :=
    Sigma.desc fun j => if j.down then SSet.const s else SSet.const a
  obtain ⟨c, hc⟩ := exists_isStronglyInitial_pair_dgAlgebra (p ≫ G)
  obtain ⟨h, x, hp, hx, rfl⟩ := altSlice.exists_eq_coconeVertexOf c
  have hh : IsColimitCocone h x :=
    (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x hp hx).2 hc
  have hE' : IsColimitCocone (h ≫ toAnimated k) ((toAnimated k).app _ x) :=
    (preservesSmallColimits_iff _).1 (IsEquivalence.preservesSmallColimits.{u + 1} hE)
      _ (fun _ => inferInstance) h x hh
  have hpp : AreNaturallyEquivalent (ι₀ ≫ h ≫ toAnimated k) p := by
    have := hG.comp_left p
    rwa [← Category.assoc, ← hp, Category.assoc, Category.comp_id] at this
  obtain ⟨h', x', hp', hh', -⟩ := hE'.exists_of_areNaturallyEquivalent hpp
  obtain ⟨hx', -⟩ := id hh'
  refine InfinityCat.LeftLocalization.exists_isStronglyInitial_underObjects_sliceEnd s a p
    (Sigma.ι_desc _ _) (Sigma.ι_desc _ _) ⟨_,
      (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h' x' hp' hx').1 hh'⟩

end DerivedGeometry
