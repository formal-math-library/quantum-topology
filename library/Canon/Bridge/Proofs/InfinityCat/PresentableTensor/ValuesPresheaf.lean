import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FamilyOperations
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FamilyUniqueness
import Canon.InfinityCat.PresentableTensor
import Canon.InfinityFoundations.Yoneda
import Canon.Lemmas.InfinityCat.AdjunctionOp

/-!
# The presheaf of values of a functor with a left adjoint

Let `i : J ⟶ C` be a map and `ιD : D ⟶ P(J')` a functor to presheaves.  A map
`H : Cᵒᵖ ⊗ A ⟶ D` gives the presheaf `(j, j') ↦ ιD (H (i j, a)) j'` on `J ⊗ J'` for each `a`;
for evaluation it is a functor from `RFun(Cᵒᵖ, D)` to the presheaves on `J ⊗ J'`.

See more: Lurie, *Higher algebra*, Proposition 4.8.1.17.

## Main definitions and results

* `InfinityCat.pairValues`, `InfinityCat.valuesPresheaf`.
* `InfinityCat.pairValues_whiskerRight`: naturality.
* `InfinityCat.exists_isUniversalFamily_leftAdjoint`: the family of the unit of an adjunction.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open InfinityFoundations (evaluation)
open SSet.edgewiseSubdivision (toOp toSelf)

noncomputable section

namespace InfinityCat

open SSet.TwistedArrow

variable {A A' C D J J' : SSet.{w + 1}} (i : J ⟶ C) (ιD : D ⟶ presheaves.{w} J')

/-- The values `(a, (j, j')) ↦ ιD (H (i j, a)) j'`. -/
def pairValues (H : C.op ⊗ A ⟶ D) : A ⊗ (J ⊗ J').op ⟶ kanComplexNerve.{w} :=
  lift (snd _ _ ≫ opFunctor.map (snd J J'))
    (lift (snd _ _ ≫ opFunctor.map (fst J J' ≫ i)) (fst _ _) ≫ H ≫ ιD) ≫ evaluation J'

/-- The values are natural in the parameter. -/
theorem pairValues_whiskerRight (U : A' ⟶ A) (H : C.op ⊗ A ⟶ D) :
    U ▷ (J ⊗ J').op ≫ pairValues i ιD H = pairValues i ιD ((C.op ◁ U) ≫ H) := by
  simp only [pairValues, ← Category.assoc, comp_lift, whiskerRight_fst, whiskerRight_snd,
    lift_whiskerLeft]

/-- The values of a family of targets of the second projection, with arrows out of `j'`. -/
theorem pairValues_eq (k : (J ⊗ J' : SSet.{w + 1}) ⟶ C ⊗ D) (hk : k ≫ fst C D = fst J J' ≫ i)
    (H : C.op ⊗ A ⟶ D) :
    lift (snd A _ ≫ opFunctor.map (snd J J')) ((A ◁ opFunctor.map k ≫ evalPair H) ≫ ιD) ≫
      evaluation J' = pairValues i ιD H := by
  simp only [pairValues, evalPair, ← Category.assoc, comp_lift, whiskerLeft_fst, whiskerLeft_snd]
  rw [Category.assoc (snd _ _) (opFunctor.map k), ← Functor.map_comp, hk]

/-- The values of the evaluation, as a functor to presheaves on the product. -/
def valuesPresheaf :
    (rightAdjointFunctors C.op D : SSet.{w + 1}) ⟶ presheaves.{w} (J ⊗ J') :=
  MonoidalClosed.curry ((β_ _ _).hom ≫
    pairValues i ιD (MonoidalClosed.uncurry (rightAdjointFunctors C.op D).ι))

variable {C D Y : SSet.{u}} [Quasicategory C] [Quasicategory D]

omit [Quasicategory C] in
/-- The arrows of a map, as a universal family along itself. -/
theorem isUniversalFamily_id (f : Y ⟶ D) :
    IsArrowFamily f (fst D Y.op) f (edgewiseSubdivision.map f) ∧
      IsUniversalFamily f (fst D Y.op) f (edgewiseSubdivision.map f) := by
  refine ⟨⟨map_comp_toOp f, by rw [map_comp_toSelf, lift_fst]⟩, fun y e he => ?_⟩
  exact (isUniversalArrow_id (f.app _ y)).of_eq (by rw [sliceAt, lift_fst]) rfl (by
    refine (he.trans (map_idArrow f y)).trans ?_
    exact congrArg (fun t : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => D.map t.op (f.app _ y))
      (Subsingleton.elim _ _))

/-- A functor naturally equivalent to `f` followed by a left adjoint has a universal family of
arrows from `f` to the right adjoint. -/
theorem exists_isUniversalFamily_leftAdjoint (f : Y ⟶ D) {L : D ⟶ C} {R : C ⟶ D}
    (hL : IsLeftAdjoint L R) {V : Y ⟶ C} (h : NatEquiv (f ≫ L) V) :
    ∃ φ, IsArrowFamily f (fst C Y.op ≫ R) V φ ∧ IsUniversalFamily f (fst C Y.op ≫ R) V φ := by
  obtain ⟨hid, hidu⟩ := isUniversalFamily_id f
  obtain ⟨φ, hφ, hu⟩ := hidu.exists_comp_leftAdjoint hid hL
  rw [whiskerRight_fst] at hφ hu
  exact hu.exists_of_natEquiv hφ h

end InfinityCat
