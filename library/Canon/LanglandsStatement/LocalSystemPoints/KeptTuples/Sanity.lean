import Canon.LanglandsStatement.LocalSystemPoints.KeptTuples
import Canon.Lemmas.InfinityCat.PullbackCoproductClasses
import Canon.Lemmas.LanglandsStatement.GlobalNodeExamples

/-!
# Tests for tuples of the factorisation operad as tuples of Hecke actions

* The tuples of Hecke actions over the operations with a colour of the factorisation operad as
  output are, by this map, the tuples of the factorisation operad over their operations.
* The points and their labels stay, and only one map over the operations and algebras does this.
* The tuples of the module or of a scalar are no values.
* Where one colour acts on the module and another is the output, each point of the scheme is a
  tuple, and it goes to the tuple with this point.
-/

namespace LanglandsStatement.KeptTuplesSanity

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad

noncomputable section

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The tuples at colours are the tuples of Hecke actions over their operations. -/
theorem isPullback_colourTuples_toHecke :
    IsPullback (colourTuples.toHecke X) (colourTuples X).hom (heckeTuples X).hom
      (colourBaseToHecke (k := k)) := by
  refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (v₁₃ := nerveMap (CategoryOfElements.π _))
    (h₂₂ := reducedHeckeChains) ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip
  have h := (IsPullback.of_hasPullback (reducedColourChains (k := k))
    (nerveMap (CategoryOfElements.π (colourToHecke ⋙ heckeTupleFunctor X)))).flip.paste_horiz
      (isPullback_nerveMap_elements_precomp colourToHecke (heckeTupleFunctor X))
  rw [reducedColourChains_toHecke] at h
  rwa [colourTuples.toHecke, pullback.lift_snd]

/-- **The tuples of Hecke actions over operations with a colour as output are those of the
factorisation operad.** -/
theorem isPullback_toHecke :
    IsPullback (keptTuples.toHecke X) (pullback.fst _ _) (heckeTuples X).hom
      (colourBaseToHecke (k := k)) := by
  refine (isPullback_colourTuples_toHecke X).of_iso
    (colourTuples.isPullback_toOperationTuples X).isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact (Category.comp_id _).trans (Iso.hom_inv_id_assoc _ _).symm
  · exact (Category.comp_id _).trans (IsPullback.isoPullback_hom_fst _).symm

/-- The reduced components of an animated algebra. -/
abbrev reducedAlgebra (A : (animatedAlgebras k) _⦋0⦌) : CommAlgCat.{u} k :=
  ((animatedAlgebras.reducedPiZero k).app _ A).obj 0

/-- An operation with a colour as output and an algebra. -/
abbrev colourPoint (κ : ColourOperation.{u + 1}) (A : (animatedAlgebras k) _⦋0⦌) :
    (nerve ColourOperation.{u + 1} ⊗ animatedAlgebras k : SSet.{u + 1}) _⦋0⦌ :=
  (ComposableArrows.mk₀ κ, A)

/-- A tuple of the factorisation operad, as a vertex. -/
abbrev operationPoint (κ : ColourOperation.{u + 1}) (A : (animatedAlgebras k) _⦋0⦌)
    (x : OperationTuple X (κ.kept, reducedAlgebra A)) : (operationTuples X).left _⦋0⦌ :=
  elementsOverMk reducedChains (operationTupleFunctor X)
    (colourBaseToFactorisation.app _ (colourPoint κ A)) (ULift.up x)

/-- A tuple of Hecke actions, as a vertex. -/
abbrev heckePoint (κ : ColourOperation.{u + 1}) (A : (animatedAlgebras k) _⦋0⦌)
    (x : HeckeTuple X (κ.whole', reducedAlgebra A)) : (heckeTuples X).left _⦋0⦌ :=
  elementsOverMk reducedHeckeChains (heckeTupleFunctor X)
    (colourBaseToHecke.app _ (colourPoint κ A)) (ULift.up x)

/-- The vertex `v` is the tuple `x` of the factorisation operad. -/
def IsTupleAt (κ : ColourOperation.{u + 1}) (A : (animatedAlgebras k) _⦋0⦌)
    (x : OperationTuple X (κ.kept, reducedAlgebra A)) (v : (keptTuples X) _⦋0⦌) : Prop :=
  (pullback.fst colourBaseToFactorisation (operationTuples X).hom).app _ v = colourPoint κ A ∧
    (pullback.snd colourBaseToFactorisation (operationTuples X).hom).app _ v =
      operationPoint X κ A x

/-- The vertex `w` is the tuple of Hecke actions with the point `x i` at the label `i`. -/
def HasPoints (κ : ColourOperation.{u + 1}) (A : (animatedAlgebras k) _⦋0⦌)
    (x : Fin (outputSlot κ.whole').labels → (testScheme (reducedAlgebra A) ⟶ X))
    (w : (heckeTuples X).left _⦋0⦌) : Prop :=
  ∃ h, w = heckePoint X κ A ⟨x, h⟩

/-- The tuple of the factorisation operad of a tuple at a colour. -/
theorem toOperationTuples_elementsOverMk
    (σ : (nerve ColourOperation.{u + 1} ⊗ animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
    (y : (colourToHecke ⋙ heckeTupleFunctor X).obj ((reducedColourChains.app _ σ).obj 0)) :
    (colourTuples.toOperationTuples X).app _ (elementsOverMk reducedColourChains
      (colourToHecke ⋙ heckeTupleFunctor X) σ y) =
    elementsOverMk reducedChains (operationTupleFunctor X) (colourBaseToFactorisation.app _ σ)
      ((colourTupleIso X).hom.app _ y) := by
  have h₁ : colourTuples.toOperationTuples X ≫ (operationTuples X).hom =
      (colourTuples X).hom ≫ colourBaseToFactorisation := pullback.lift_fst _ _ _
  have h₂ : colourTuples.toOperationTuples X ≫ pullback.snd _ _ = pullback.snd _ _ ≫
      nerveMap (NatTrans.mapElements (colourTupleIso X).hom ⋙
        Functor.Elements.precomp colourToFactorisation (operationTupleFunctor X)) :=
    pullback.lift_snd _ _ _
  refine elementsOver_ext _ ?_ ?_
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) _).trans ?_
    rw [NatTrans.comp_app_apply]
    exact (congrArg _ (fst_elementsOverMk reducedColourChains σ y)).trans
      (fst_elementsOverMk reducedChains (F := operationTupleFunctor X)
        (colourBaseToFactorisation.app _ σ) ((colourTupleIso X).hom.app _ y)).symm
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ _) _).trans ?_
    refine (congrArg (ConcreteCategory.hom ((nerveMap _).app _))
      (snd_elementsOverMk reducedColourChains σ y)).trans ?_
    refine Eq.trans ?_ (snd_elementsOverMk reducedChains (F := operationTupleFunctor X)
      (colourBaseToFactorisation.app _ σ) ((colourTupleIso X).hom.app _ y)).symm
    exact ComposableArrows.ext₀ ((congrArg (NatTrans.mapElements (colourTupleIso X).hom ⋙
      Functor.Elements.precomp colourToFactorisation (operationTupleFunctor X)).obj
      (liftElements_obj_zero _ _ y)).trans (liftElements_obj_zero (operationTupleFunctor X)
        (reducedChains.app _ (colourBaseToFactorisation.app _ σ))
        ((colourTupleIso X).hom.app _ y)).symm)

/-- The tuple of Hecke actions of a tuple at a colour. -/
theorem toHecke_elementsOverMk
    (σ : (nerve ColourOperation.{u + 1} ⊗ animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
    (y : (colourToHecke ⋙ heckeTupleFunctor X).obj ((reducedColourChains.app _ σ).obj 0)) :
    (colourTuples.toHecke X).app _ (elementsOverMk reducedColourChains
      (colourToHecke ⋙ heckeTupleFunctor X) σ y) =
    elementsOverMk reducedHeckeChains (heckeTupleFunctor X) (colourBaseToHecke.app _ σ) y := by
  have h₁ : colourTuples.toHecke X ≫ (heckeTuples X).hom =
      (colourTuples X).hom ≫ colourBaseToHecke := pullback.lift_fst _ _ _
  have h₂ : colourTuples.toHecke X ≫ pullback.snd _ _ = pullback.snd _ _ ≫
      nerveMap (Functor.Elements.precomp colourToHecke (heckeTupleFunctor X)) :=
    pullback.lift_snd _ _ _
  refine elementsOver_ext _ ?_ ?_
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) _).trans ?_
    rw [NatTrans.comp_app_apply]
    exact (congrArg _ (fst_elementsOverMk reducedColourChains σ y)).trans
      (fst_elementsOverMk reducedHeckeChains (F := heckeTupleFunctor X)
        (colourBaseToHecke.app _ σ) y).symm
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ _) _).trans ?_
    refine (congrArg (ConcreteCategory.hom ((nerveMap _).app _))
      (snd_elementsOverMk reducedColourChains σ y)).trans ?_
    refine Eq.trans ?_ (snd_elementsOverMk reducedHeckeChains (F := heckeTupleFunctor X)
      (colourBaseToHecke.app _ σ) y).symm
    exact ComposableArrows.ext₀ ((congrArg
      (Functor.Elements.precomp colourToHecke (heckeTupleFunctor X)).obj
      (liftElements_obj_zero _ _ y)).trans (liftElements_obj_zero (heckeTupleFunctor X)
        (reducedHeckeChains.app _ (colourBaseToHecke.app _ σ)) y).symm)

/-- **The points and their labels stay**: a tuple `x` of the factorisation operad becomes the tuple
with the same point at each label. -/
theorem toHecke_point {κ : ColourOperation.{u + 1}} {A : (animatedAlgebras k) _⦋0⦌}
    {x : OperationTuple X (κ.kept, reducedAlgebra A)} {v : (keptTuples X) _⦋0⦌}
    (hv : IsTupleAt X κ A x v) :
    HasPoints X κ A (fun i => x.1 (κ.labelEquiv i)) ((keptTuples.toHecke X).app _ v) := by
  obtain ⟨h₁, h₂⟩ := hv
  let e := (colourTuples.isPullback_toOperationTuples X).isoPullback
  let y := (colourTupleEquiv X (κ, reducedAlgebra A)).symm x
  let w : (colourTuples X).left _⦋0⦌ := elementsOverMk reducedColourChains
    (colourToHecke ⋙ heckeTupleFunctor X) (colourPoint κ A) (ULift.up y)
  have hw : e.hom.app _ w = v := by
    refine pullback_app_ext ?_ ?_
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (IsPullback.isoPullback_hom_fst _ : e.hom ≫ _ = _) _) w).trans (Eq.trans ?_ h₁.symm)
      exact fst_elementsOverMk _ _ _
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (IsPullback.isoPullback_hom_snd _ : e.hom ≫ _ = _) _) w).trans (Eq.trans ?_ h₂.symm)
      refine (toOperationTuples_elementsOverMk X _ _).trans ?_
      exact congrArg (fun z => elementsOverMk reducedChains (operationTupleFunctor X)
        (colourBaseToFactorisation.app _ (colourPoint κ A)) (ULift.up z))
        ((colourTupleEquiv X (κ, reducedAlgebra A)).apply_symm_apply x)
  refine ⟨y.2, ?_⟩
  have h : e.hom ≫ keptTuples.toHecke X = colourTuples.toHecke X := Iso.hom_inv_id_assoc _ _
  rw [← hw]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h _) w).trans (toHecke_elementsOverMk X _ _)

/-- **Nothing else keeps points and labels**: a map over the operations and algebras that does so on
vertices is this one. -/
theorem eq_toHecke {φ : keptTuples X ⟶ (heckeTuples X).left}
    (h : φ ≫ (heckeTuples X).hom = pullback.fst _ _ ≫ colourBaseToHecke)
    (hφ : ∀ κ A x v, IsTupleAt X κ A x v →
      HasPoints X κ A (fun i => x.1 (κ.labelEquiv i)) (φ.app _ v)) :
    φ = keptTuples.toHecke X := by
  refine (isDiscreteLeftFibration_nerveElements reducedHeckeChains (heckeTupleFunctor X)).hom_ext
    (h.trans (keptTuples.toHecke_hom X).symm) fun v => ?_
  obtain ⟨c, A, hc⟩ : ∃ κ A,
      (pullback.fst colourBaseToFactorisation (operationTuples X).hom).app _ v =
        colourPoint κ A := by
    let c : (nerve ColourOperation.{u + 1} ⊗ animatedAlgebras k : SSet.{u + 1}) _⦋0⦌ :=
      (pullback.fst colourBaseToFactorisation (operationTuples X).hom).app _ v
    exact ⟨(c.1 : ComposableArrows ColourOperation.{u + 1} 0).obj 0, c.2,
      Prod.ext (ComposableArrows.ext₀ rfl) rfl⟩
  obtain ⟨σ, a, ha⟩ := exists_elementsOverMk reducedChains
    ((pullback.snd colourBaseToFactorisation (operationTuples X).hom).app _ v)
  have hσ : σ = colourBaseToFactorisation.app _ (colourPoint c A) := by
    rw [← hc, ← snd_app_pullback, ha]
    exact (fst_elementsOverMk reducedChains σ a).symm
  subst hσ
  obtain ⟨h₁, e₁⟩ := hφ c A a.down v ⟨hc, ha⟩
  obtain ⟨h₂, e₂⟩ := toHecke_point X ⟨hc, ha⟩
  exact e₁.trans e₂.symm

/-- Its values are the tuples over operations with a colour of the factorisation operad as output,
so none of those of the module. -/
theorem exists_toHecke_iff {ρ : HeckeOperation.{u}} {A : (animatedAlgebras k) _⦋0⦌}
    (P : (heckeTuples X).left _⦋0⦌)
    (hP : (heckeTuples X).hom.app _ P = (ComposableArrows.mk₀ ρ, A)) :
    (∃ v, (keptTuples.toHecke X).app _ v = P) ↔ ∃ a, outputSlot ρ = .colour a := by
  have key : ∀ v : (keptTuples X) _⦋0⦌, (heckeTuples X).hom.app _ ((keptTuples.toHecke X).app _ v) =
      colourBaseToHecke.app _
        ((pullback.fst colourBaseToFactorisation (operationTuples X).hom).app _ v) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (keptTuples.toHecke_hom X) _)
  constructor
  · rintro ⟨v, rfl⟩
    have h := congrArg
      (fun p : (nerve HeckeOperation.{u} ⊗ animatedAlgebras k : SSet.{u + 1}) _⦋0⦌ =>
        (p.1 : ComposableArrows HeckeOperation.{u} 0).obj 0) ((key v).symm.trans hP)
    change ColourOperation.whole' _ = ρ at h
    rw [← h]
    exact ⟨_, ColourOperation.outputSlot_whole' _⟩
  · rintro ⟨a, ha⟩
    obtain ⟨κ, rfl⟩ : ∃ κ : ColourOperation.{u + 1}, κ.whole' = ρ := by
      obtain ⟨s, t, h, r⟩ := ρ
      induction r using Fin.addCases with
      | left b => exact ⟨⟨s, t, h, b⟩, rfl⟩
      | right b =>
        refine absurd ((slot_natAdd b).symm.trans ha) ?_
        cases b using Fin.lastCases <;> simp
    obtain ⟨w, hw, -⟩ := exists_pullback_app (r₁ := (heckeTuples X).hom) (r₂ := colourBaseToHecke) P
      (colourPoint κ A) (hP.trans (Prod.ext (ComposableArrows.ext₀ rfl) rfl))
    exact ⟨(isPullback_toHecke X).isoPullback.inv.app _ w, (ConcreteCategory.congr_hom
      (NatTrans.congr_app (isPullback_toHecke X).isoPullback_inv_fst _) w).trans hw⟩

/-- The operation in which the first of two colours acts on the module and the second is the
output. -/
def secondColour : ColourOperation.{u + 1} :=
  ⟨HeckeExamples.obj 2 true 0 0, HeckeExamples.obj 1 true 0 2, HeckeExamples.firstActs, (0 : Fin 1)⟩

/-- **Example**: where one colour acts and another is the output, every point of `X` is a tuple of
the factorisation operad, and it becomes the tuple of Hecke actions with this point. -/
theorem exists_toHecke_secondColour (A : (animatedAlgebras k) _⦋0⦌)
    (x : testScheme (reducedAlgebra A) ⟶ X) :
    ∃ y v, IsTupleAt X secondColour A y v ∧ (∀ i, y.1 i = x) ∧
      HasPoints X secondColour A (fun _ => x) ((keptTuples.toHecke X).app _ v) := by
  let y : OperationTuple X (secondColour.kept, reducedAlgebra A) :=
    ⟨fun _ => x, fun _ _ hn => absurd trivial hn⟩
  obtain ⟨v, h₁, h₂⟩ := exists_pullback_app (r₁ := colourBaseToFactorisation)
    (r₂ := (operationTuples X).hom) (n := 0) (colourPoint secondColour A)
    (operationPoint X secondColour A y)
    (fst_elementsOverMk reducedChains (F := operationTupleFunctor X)
      (colourBaseToFactorisation.app _ (colourPoint secondColour A)) (ULift.up y)).symm
  exact ⟨y, v, ⟨h₁, h₂⟩, fun _ => rfl, toHecke_point X ⟨h₁, h₂⟩⟩

end

end LanglandsStatement.KeptTuplesSanity
