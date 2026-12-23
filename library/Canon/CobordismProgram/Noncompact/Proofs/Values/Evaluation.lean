import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Assembly
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.CornerPairs
import Canon.CobordismProgram.Noncompact.Proofs.Values.CapTheories
import Canon.CobordismProgram.Noncompact.Proofs.DualObjects.Objects

/-!
# Evaluation at the point on the births

Let the critical points of the last time be minima, saddles and births of indices zero and one.
For a target whose objects have duals, evaluation of such theories at the labelled point is a weak
equivalence onto the components of objects with a good cap.  Every target has a part on the
objects with duals which sees the same theories, so in every target it is a weak equivalence onto
the image of these components of the part.

## Main definitions

* `CobordismProgram.Noncompact.capCoreObjects`: the components of objects with a good cap.

## Main results

* `CobordismProgram.Noncompact.liftsTo_precomp_labelledPoint_birth`
* `CobordismProgram.Noncompact.liftsTo_evalAt_labelledPoint_birth`
* `CobordismProgram.Noncompact.liftsTo_evalAt_labelledPoint_birth_of_part`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow CobordismLow.DualLink CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionTwo.Generation (noCriticalSub_le minimumSub_le saddleSub_le birthSub)
open CobordismLow.DimensionTwo.Framed (labelledPoint CriticalData)
open CobordismLow.Slices (elementMap baseDirection)
open CobordismLow.Local (corep model evalModel)
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace CobordismProgram.Noncompact

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Evaluation on the births, in maps of diagrams.**  When the objects of the target have duals,
restriction to the labelled point is a weak equivalence from the maps out of the bordisms with
minima, saddles and births of indices zero and one onto the objects with a good cap. -/
theorem liftsTo_precomp_labelledPoint_birth (hC : IsSymmetricMonoidalComplete C)
    (hT' : HasDuals (C ⋙ NUpleSimplicialSpace.truncation 1 1)) :
    LiftsTo (capObjects hC) (mapSpace.precomp (elementMap (labelledPoint
      fun J ↦ J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne)) (model C)) := by
  let s := (extSing.vertexEquiv Slices.Directions).symm baseDirection
  obtain ⟨g, hg, hgc⟩ := exists_isWeakEquivalence_capTheories hC s
  have h := (liftsTo_comp_iff hg _).2 (exists_isWeakEquivalence_cornerPairs hC hT' s)
  rw [reassoc_of% hgc, ← Canon.mapSpace.precomp_comp, Local.elementMap_comp] at h
  exact h

/-- The components of objects of the target with a good cap. -/
def capCoreObjects (hC : IsSymmetricMonoidalComplete C) :
    Set (SSet.π₀ ((Functor.uncurry.obj C).obj (objectIndex 2))) :=
  SSet.mapπ₀ ((evalModel C (objectIndex 2)).hom ≫
    Canon.InjectiveReplacement.counit (Functor.uncurry.obj C) (objectIndex 2)) '' capObjects hC

/-- **Evaluation on the births, for targets whose objects have duals**, is a weak equivalence
onto the components of objects with a good cap. -/
theorem liftsTo_evalAt_labelledPoint_birth (hC : IsSymmetricMonoidalComplete C)
    (hT' : HasDuals (C ⋙ NUpleSimplicialSpace.truncation 1 1)) :
    LiftsTo (capCoreObjects hC) (coherentNat.evalAt (F := birthSub.toDiagram)
      (G := Functor.uncurry.obj C) (objectIndex 2)
      (labelledPoint fun J ↦ J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne)) := by
  have := Local.kanComplex_mapSpace_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
    (corep (objectIndex 2))
  have : SSet.KanComplex ((Functor.uncurry.obj C).obj (objectIndex 2)) :=
    (hC.2 _).2.1 _
  let p := elementMap (labelledPoint fun J ↦ J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne)
  have h := (liftsTo_precomp_labelledPoint_birth hC hT').postcomp
    ((Canon.IsWeakEquivalence.of_isIso (evalModel C (objectIndex 2)).hom).comp
      (DimensionOne.isWeakEquivalence_counit (Functor.uncurry.obj C) (objectIndex 2)))
  have h' := (liftsTo_comp_iff (Canon.IsWeakEquivalence.of_isIso
    (Bridge.coherentNatIso birthSub.toDiagram (Functor.uncurry.obj C)).hom) _).2 h
  refine Eq.subst (motive := LiftsTo (capCoreObjects hC)) ?_ h'
  rw [← Category.assoc (Bridge.coherentNatIso _ _).hom, ← Bridge.precomp_coherentNatIso p,
    Category.assoc]
  refine (congrArg (coherentNat.precomp p _ ≫ ·)
    (DimensionOne.coherentNatIso_evalCorep_counit (Functor.uncurry.obj C) (objectIndex 2))).trans ?_
  exact (coherentNat.precomp_evalAt p _ _).trans
    (congrArg (fun t ↦ coherentNat.evalAt (G := Functor.uncurry.obj C) (objectIndex 2) t)
      (Slices.elementMap_app_id _))

/-- **Evaluation on the births in every target.**  Through the part on the objects with duals it
is a weak equivalence onto the image of the components with a good cap there. -/
theorem liftsTo_evalAt_labelledPoint_birth_of_part {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) {ι : D ⟶ C}
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
      ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
        ∀ v : zeroIndex 2 ⟶ K.unop,
          ((C.obj m).map v.op).app (op ⦋0⦌) z ∈ dualizableObjects hC m)
    (hD : IsSymmetricMonoidalComplete D)
    (hT' : HasDuals (D ⋙ NUpleSimplicialSpace.truncation 1 1)) :
    LiftsTo (SSet.mapπ₀ ((Functor.uncurry.map ι).app (objectIndex 2)) '' capCoreObjects hD)
      (coherentNat.evalAt (F := birthSub.toDiagram) (G := Functor.uncurry.obj C) (objectIndex 2)
        (labelledPoint fun J ↦ J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne)) := by
  have := isIso_postcomp_of_noCriticalSub_le hC hι hD
    (noCriticalSub_le.trans (minimumSub_le.trans saddleSub_le))
  let i : (D.obj (1 : ℕ)).core ⟶ (C.obj (1 : ℕ)).core :=
    (ι.app (1 : ℕ)).app (op (zeroIndex 2))
  obtain ⟨hmem, hw⟩ := liftsTo_evalAt_labelledPoint_birth hD hT'
  let H : Set (SSet.π₀ (D.obj (1 : ℕ)).core) := capCoreObjects hD
  have hv : ∀ (K : SSet.{0}) (T : Set (SSet.π₀ K)) (Δ : SimplexCategoryᵒᵖ) (x : K.obj Δ),
      x ∈ (componentsSubcomplex K T).obj Δ ↔
        ∀ v : ⦋0⦌ ⟶ Δ.unop, SSet.π₀.mk (K.map v.op x) ∈ T := fun K T Δ x ↦
    ⟨fun h v ↦ by rw [SimplexCategory.eq_const_of_zero v]; exact h _, fun h j ↦ h _⟩
  obtain ⟨φ, hφ, hφw⟩ := exists_equivalence_image_of_dualObjects (S := birthSub.toDiagram) hC hι
    (labelledPoint fun J ↦ J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne) {o | SSet.π₀.mk o ∈ H}
    (componentsSubcomplex _ H) (fun Δ x ↦ hv _ H Δ x)
    (componentsSubcomplex _ (SSet.mapπ₀ i '' H)) (fun Δ x ↦ (hv _ _ Δ x).trans <|
      forall_congr' fun v ↦ ⟨fun ⟨c, hc, he⟩ ↦ by
        obtain ⟨o, rfl⟩ := SSet.π₀.mk_surjective c
        rw [SSet.mapπ₀_mk] at he
        obtain ⟨o', ho'⟩ :=
          ((hι _ _).1.mem_range_of_π₀_eq he).1 ⟨o, rfl⟩
        have : SSet.KanComplex ((C.obj (1 : ℕ)).obj (op (zeroIndex 2))) := (hC.2 (1 : ℕ)).2.1 _
        have e : SSet.π₀.mk o' = SSet.π₀.mk o :=
          injective_mapπ₀_of_componentInclusion (hι (1 : ℕ) (op (zeroIndex 2))).1
            ((SSet.mapπ₀_mk i o').trans ((congrArg SSet.π₀.mk ho').trans
              (he.symm.trans (SSet.mapπ₀_mk i o).symm)))
        exact ⟨o', (congrArg (· ∈ H) e).mpr hc, ho'⟩,
      fun ⟨o, ho, he⟩ ↦ ⟨_, ho, (SSet.mapπ₀_mk i o).trans (congrArg SSet.π₀.mk he)⟩⟩)
    ⟨_, Canon.componentsLift_ι _ _ hmem, (Bridge.isWeakEquivalence_iff _).1 hw⟩
  refine ⟨fun z ↦ ?_, ?_⟩
  · refine Eq.subst (motive := fun t ↦ SSet.π₀.mk (t.app (op ⦋0⦌) z) ∈
      SSet.mapπ₀ i '' H) hφ ?_
    exact Canon.π₀_mk_mem_of_componentsSubcomplex _ _
  · refine Eq.subst (motive := fun t ↦ Canon.IsWeakEquivalence t) ?_
      ((Bridge.isWeakEquivalence_iff _).2 hφw)
    exact (cancel_mono (componentsSubcomplex _ _).ι).1
      (hφ.trans (Canon.componentsLift_ι _ _ _).symm)

end CobordismProgram.Noncompact
