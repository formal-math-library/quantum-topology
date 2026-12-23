import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentStable
import Canon.Lemmas.DerivedGeometry.BaseChange.OpenSubprestack
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.AffinePushforwardHomology
import Canon.Lemmas.DerivedGeometry.CoherentSheavesIso
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.DerivedGeometry.QCohStable
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.HoEquivalence

/-!
# Pushforward from a point

On a prestack with affine diagonal the slice under any dg point maps to the prestack by an affine
left fibration of dg points, and sheaves on the slice are the modules over the algebra of the
point.  So evaluation at the dg point has a right adjoint, whose value at every dg point is
restriction of scalars of a base change of the module, and which keeps connective objects
connective.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.3, 1.5.4.

## Main results

* `DerivedGeometry.Prestack.exists_point_pushforward`: the right adjoint, with its connectivity.
* `DerivedGeometry.Prestack.underlyingPullback_comp_underlyingEvaluation`: evaluation of a
  pullback is evaluation at the image.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat InfinityCat.LocalComma

noncomputable section

namespace DerivedGeometry.Prestack

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

variable {k : Type u} [Field k] [CharZero k]

/-- Evaluation of a pullback is evaluation at the image of the dg point. -/
theorem underlyingPullback_comp_underlyingEvaluation {U X : Prestack k} (j : U ⟶ X)
    (o : (dgPoints U : SSet.{u + 1}) _⦋0⦌) :
    underlyingPullback j ≫ underlyingEvaluation U o =
      underlyingEvaluation X ((dgPointsMap j).app _ o) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  let y := (dgPointsMap j).app _ o
  refine (cancel_mono (underlying (modProj ((dgPoints.algebra X).app _ y))).ι).1 ?_
  refine Eq.trans ?_ (Subcomplex.lift_ι _ _).symm
  have h : pullback j ≫ evaluation U o ≫ (Mod ((dgPoints.algebra X).app _ y)).ι =
      evaluation X y ≫ (Mod ((dgPoints.algebra X).app _ y)).ι := pullback_evaluation_ι j o
  have h' : pullback j ≫ evaluation U o = evaluation X y :=
    (cancel_mono (Mod ((dgPoints.algebra X).app _ y)).ι).1 ((Category.assoc _ _ _).trans h)
  rw [← h']
  rfl

variable {X : Prestack k}

/-- **Pushforward from a dg point** of a prestack with affine diagonal: evaluation at the point has
a right adjoint that sends connective modules to connective sheaves. -/
theorem exists_point_pushforward (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hdiag : HasAffineDiagonal X.proj) (z : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    ∃ G : (underlying (modProj ((dgPoints.algebra X).app _ z)) : SSet.{u + 1}) ⟶ QCoh X,
      Nonempty ((hoFunctor.map (underlyingEvaluation X z)).toFunctor ⊣
        (hoFunctor.map G).toFunctor) ∧
      ∀ b : (underlying (modProj ((dgPoints.algebra X).app _ z)) : SSet.{u + 1}) _⦋0⦌,
        (∀ a, ∀ n < 0, ((tupleOf b.1.1).obj a).toDGModule.HomologyVanishes n) →
          G.app _ b ∈ connectiveSheaves X := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := pointSlice.quasicategory_base X
  let U := pointSlice X z.1.1
  let j : U ⟶ X := pointSlice.toBase X z.1.1
  let o : (dgPoints U : SSet.{u + 1}) _⦋0⦌ := pointSlice.identityDGPoint X z
  have ho : IsStronglyInitial o := pointSlice.isStronglyInitial_identityDGPoint X z hT
  have hj : SSet.leftFibrations (dgPointsMap j) := pointSlice.leftFibrations_dgPointsMap X z.1.1
  have haff := isAffineMorphism_dgPointsMap_of_isStronglyInitial hT hdiag j hj
    ⟨_, HomInitial.isStronglyInitial_identity z.1.1⟩
  obtain ⟨hXs, -, -⟩ := qcoh_stable_cocomplete hM exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange X
  obtain ⟨hUs, -, -⟩ := qcoh_stable_cocomplete hM exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange U
  have hX := hXs.quasicategory
  have hU := hUs.quasicategory
  obtain ⟨Gj, adjj, -, -, -, hval⟩ := exists_affinePushforward j hj haff hX hU
  -- sheaves on the slice are the modules over the algebra of the point
  have hoz : (dgPointsMap j).app _ o = z := pointSlice.dgPointsMap_identityDGPoint X z
  have key : ∀ {v : (dgPoints X : SSet.{u + 1}) _⦋0⦌}, (dgPointsMap j).app _ o = v →
      ∃ G : (underlying (modProj ((dgPoints.algebra X).app _ v)) : SSet.{u + 1}) ⟶ QCoh X,
        Nonempty ((hoFunctor.map (underlyingEvaluation X v)).toFunctor ⊣
          (hoFunctor.map G).toFunctor) ∧
        ∀ b : (underlying (modProj ((dgPoints.algebra X).app _ v)) : SSet.{u + 1}) _⦋0⦌,
          (∀ a, ∀ n < 0, ((tupleOf b.1.1).obj a).toDGModule.HomologyVanishes n) →
            G.app _ b ∈ connectiveSheaves X := by
    rintro v rfl
    let y := (dgPointsMap j).app _ o
    have hE := pointSlice.isEquivalence_underlyingEvaluation X z hT hM
    have hD : Quasicategory (underlying (modProj ((dgPoints.algebra X).app _ y)) : SSet.{u + 1}) :=
      isStableCategory_underlying_modProj.quasicategory
    let D : SSet.QCat.{u + 1} :=
      ⟨(underlying (modProj ((dgPoints.algebra X).app _ y)) : SSet.{u + 1}), hD⟩
    let E : (⟨_, hU⟩ : SSet.QCat.{u + 1}) ⟶ D := ObjectProperty.homMk (underlyingEvaluation U o)
    obtain ⟨Ψ, ⟨a₁⟩, -, -, ⟨ε⟩⟩ := exists_adjoints_of_isEquivalence (Φ := E) hE
    obtain ⟨adjE⟩ := (Adjunction.nonempty_iff_bicategory _ _).2 ⟨a₁⟩
    obtain ⟨adj⟩ := Adjunction.nonempty_comp adjj adjE
    refine ⟨Ψ.hom ≫ Gj.hom, ⟨?_⟩, fun b hb => ?_⟩
    · rw [← underlyingPullback_comp_underlyingEvaluation j o]
      exact adj.homotopyCategoryAdjunction
    have hΨ : ∀ a, ∀ n < 0,
        ((valueTuple U (Ψ.hom.app _ b) o).obj a).toDGModule.HomologyVanishes n := fun a n hn => by
      have := D.property
      have h : AreNaturallyEquivalent (Ψ.hom ≫ E.hom) (𝟙 D.obj) :=
        areNaturallyEquivalent_of_isIso ε.hom (hm := ε.isIso_hom)
      obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent h b
      exact forall_tupleOf_of_retract ⟨i.hom, i.inv, i.hom_inv_id⟩
        (fun M => M.HomologyVanishes n) (fun g h hgh hN => hN.of_maps g h hgh)
        (fun a => hb a n hn) a
    intro x a n hn
    obtain ⟨w, hw⟩ := (exists_isStronglyInitial_pointFibreProduct_iff (dgPointsMap j) x).1 (haff x)
    obtain ⟨e⟩ := ho.nonempty_edge
      ((Limits.pullback.fst (dgPointsMap j) (altSlice.forget _)).app _ w)
    exact (forall_homologyVanishes_affinePushforward_iff hq (hval hq x w hw) _ n).2
      (fun a => connective_valueTuple_of_edge _ hM e hΨ a n hn) a
  exact key hoz

end DerivedGeometry.Prestack

end
