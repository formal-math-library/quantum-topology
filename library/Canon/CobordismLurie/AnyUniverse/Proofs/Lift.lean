import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Comparison.UliftWeakEquivalence
import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismLurie.AnyUniverse.Proofs.Lift.Equivariant
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Coherent transformations and symmetric monoidal functors in a larger universe

Homotopy coherent transformations and symmetric monoidal functors between lifted small objects
are the lifted small ones.  So what the cobordism hypothesis says of small
targets holds of their lifts, with the lifted bordisms, groups and frames.

## Main results

* `CobordismLurie.AnyUniverse.symmMonoidalFunLiftIso`: functors between lifted `Γ`-objects.
* `CobordismLurie.AnyUniverse.isEssentiallyConstant_liftGamma`,
  `CobordismLurie.AnyUniverse.isWeakEquivalence_liftedEvalPoint_liftGamma`,
  `CobordismLurie.AnyUniverse.isWeakEquivalence_liftedEvalFrames_liftGamma`: the transfer.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat
open HigherBord

noncomputable section

namespace CobordismLurie.AnyUniverse

/-- A simplex of a standard simplex, moved between universes. -/
def simplexLift {a : SimplexCategory} {m : SimplexCategoryᵒᵖ} :
    (SSet.stdSimplex.obj a : SSet.{0}).obj m ≃ (SSet.stdSimplex.obj a : SSet.{u}).obj m :=
  SSet.stdSimplex.objEquiv.trans SSet.stdSimplex.objEquiv.symm

section CoherentNat

variable {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{0}}

/-- The simplices of the source of a family, lowered. -/
def argDown {A : SSet.{0}} {a b : SimplexCategory} {q : SimplexCategoryᵒᵖ}
    (z : (SSet.uliftFunctor.{u, 0}.obj A ⊗ SSet.stdSimplex.obj a ⊗ SSet.stdSimplex.obj b :
      SSet.{u}).obj q) :
    (A ⊗ SSet.stdSimplex.obj a ⊗ SSet.stdSimplex.obj b : SSet.{0}).obj q :=
  (ULift.down.{u, 0} z.1, simplexLift.symm z.2.1, simplexLift.symm z.2.2)

/-- The simplices of the source of a family, lifted. -/
def argUp {A : SSet.{0}} {a b : SimplexCategory} {q : SimplexCategoryᵒᵖ}
    (z : (A ⊗ SSet.stdSimplex.obj a ⊗ SSet.stdSimplex.obj b : SSet.{0}).obj q) :
    (SSet.uliftFunctor.{u, 0}.obj A ⊗ SSet.stdSimplex.obj a ⊗ SSet.stdSimplex.obj b :
      SSet.{u}).obj q :=
  (ULift.up.{u, 0} z.1, simplexLift z.2.1, simplexLift z.2.2)

/-- A map out of the source of a family, lifted. -/
def homUp {A B : SSet.{0}} {a b : SimplexCategory}
    (g : A ⊗ SSet.stdSimplex.obj a ⊗ SSet.stdSimplex.obj b ⟶ B) :
    (SSet.uliftFunctor.{u, 0}.obj A ⊗ SSet.stdSimplex.obj a ⊗ SSet.stdSimplex.obj b : SSet.{u}) ⟶
      SSet.uliftFunctor.{u, 0}.obj B where
  app q := TypeCat.ofHom fun z => ULift.up.{u, 0} (g.app q (argDown z))
  naturality _ _ f := by
    ext z
    exact congrArg ULift.up (NatTrans.naturality_apply g f (argDown z))

/-- A map out of the source of a lifted family, lowered. -/
def homDown {A B : SSet.{0}} {a b : SimplexCategory}
    (g : (SSet.uliftFunctor.{u, 0}.obj A ⊗ SSet.stdSimplex.obj a ⊗ SSet.stdSimplex.obj b :
      SSet.{u}) ⟶ SSet.uliftFunctor.{u, 0}.obj B) :
    A ⊗ SSet.stdSimplex.obj a ⊗ SSet.stdSimplex.obj b ⟶ B where
  app q := TypeCat.ofHom fun z => (g.app q (argUp z)).down
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun z =>
    congrArg ULift.down (NatTrans.naturality_apply g f (argUp z))

/-- A family, lifted. -/
def familyUp {m : SimplexCategory} (φ : CoherentFamily F G (SSet.stdSimplex.obj m)) :
    CoherentFamily (F ⋙ SSet.uliftFunctor.{u, 0}) (G ⋙ SSet.uliftFunctor.{u, 0})
      (SSet.stdSimplex.obj m) := fun n σ => homUp.{u} (φ n σ)

/-- A lifted family, lowered. -/
def familyDown {m : SimplexCategory}
    (φ : CoherentFamily (F ⋙ SSet.uliftFunctor.{u, 0}) (G ⋙ SSet.uliftFunctor.{u, 0})
      (SSet.stdSimplex.obj m)) :
    CoherentFamily F G (SSet.stdSimplex.obj m) := fun n σ => homDown.{u} (φ n σ)

/-- The lift of a coherent family is coherent. -/
theorem isCoherent_familyUp {m : SimplexCategory}
    {φ : CoherentFamily F G (SSet.stdSimplex.obj m)} (h : φ.IsCoherent) :
    (familyUp.{u} φ).IsCoherent := fun k n θ σ => by
  ext q z
  exact congrArg ULift.up (ConcreteCategory.congr_hom (congr_app (h k n θ σ) q) (argDown z))

/-- The lowering of a coherent family is coherent. -/
theorem isCoherent_familyDown {m : SimplexCategory}
    {φ : CoherentFamily (F ⋙ SSet.uliftFunctor.{u, 0}) (G ⋙ SSet.uliftFunctor.{u, 0})
      (SSet.stdSimplex.obj m)} (h : φ.IsCoherent) :
    (familyDown φ).IsCoherent := fun k n θ σ => by
  ext q z
  exact congrArg ULift.down (ConcreteCategory.congr_hom (congr_app (h k n θ σ) q) (argUp z))

variable (F G)

/-- Coherent transformations between lifted diagrams are the lifted coherent transformations. -/
def coherentNatLiftIso : SSet.uliftFunctor.{u, 0}.obj (coherentNat F G) ≅
    coherentNat (F ⋙ SSet.uliftFunctor.{u, 0}) (G ⋙ SSet.uliftFunctor.{u, 0}) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun φ => ⟨familyUp φ.down.1, isCoherent_familyUp φ.down.2⟩
      invFun := fun φ => ULift.up ⟨familyDown φ.1, isCoherent_familyDown φ.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })
    fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

end CoherentNat

section Functors

variable {n : ℕ}

/-- The diagram of a lifted `Γ`-object is the lifted diagram. -/
def uncurryLiftIso (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    Functor.uncurry.obj A ⋙ SSet.uliftFunctor.{u, 0} ≅ Functor.uncurry.obj (liftGamma.{u} A) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

/-- The diagram of a lifted `Γ`-object times a walking cell is the lifted such diagram. -/
def sourceLiftIso (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    Functor.uncurry.obj (liftGamma.{u} A) ⊗
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell.{u} n).obj k.unop) ≅
      (Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell.{0} n).obj k.unop)) ⋙ SSet.uliftFunctor.{u, 0} :=
  NatIso.ofComponents
    (fun _ => NatIso.ofComponents
      (fun _ => Equiv.toIso
        { toFun := fun z => ULift.up.{u, 0} (ULift.down.{u, 0} z.1, ULift.up.{0, 0} z.2.down)
          invFun := fun z => (ULift.up.{u, 0} z.down.1, ULift.up.{u, 0} z.down.2.down)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
      fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

variable (A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- The level `k` of the functors between lifted `Γ`-objects is the lifted level of the functors. -/
def symmMonoidalFunLiftApp (k : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.uliftFunctor.{u, 0}.obj ((symmMonoidalFun A B).obj k) ≅
      (symmMonoidalFun (liftGamma.{u} A) (liftGamma.{u} B)).obj k where
  hom := (coherentNatLiftIso _ _).hom ≫ coherentNat.precomp (sourceLiftIso A k).hom _ ≫
    coherentNat.postcomp _ (uncurryLiftIso B).hom
  inv := coherentNat.precomp (sourceLiftIso A k).inv _ ≫
    coherentNat.postcomp _ (uncurryLiftIso B).inv ≫ (coherentNatLiftIso _ _).inv
  hom_inv_id := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  inv_hom_id := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The functors between lifted `Γ`-objects are the lifted functors. -/
def symmMonoidalFunLiftIso :
    symmMonoidalFun A B ⋙ SSet.uliftFunctor.{u, 0} ≅
      symmMonoidalFun (liftGamma.{u} A) (liftGamma.{u} B) :=
  NatIso.ofComponents (symmMonoidalFunLiftApp A B) fun _ =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

variable {A B}

/-- Functors into a lift form an `∞`-groupoid when the functors into the small object do. -/
theorem isEssentiallyConstant_liftGamma (h : IsEssentiallyConstant (symmMonoidalFun A B)) :
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{u} A) (liftGamma.{u} B)) :=
  IsEssentiallyConstant.of_iso (symmMonoidalFunLiftIso A B) fun k =>
    CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map (h k)

/-- The lift of functors is compatible with evaluation at an object. -/
theorem symmMonoidalFunLiftIso_evalObj (p : (A.obj (1 : ℕ)).Obj) :
    (symmMonoidalFunLiftIso A B).hom.app (op (zeroIndex n)) ≫
        symmMonoidalFun.evalObj (liftGamma.{u} B) (A := liftGamma.{u} A) (ULift.up p) =
      SSet.uliftFunctor.{u, 0}.map (symmMonoidalFun.evalObj B p) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

end Functors

section Frames

variable (n : ℕ) (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- The framed theories with values in a lift are the lifted framed theories. -/
def framedTheoriesLiftIso :
    liftSSet.{u} (symmMonoidalFun (PBordFrGamma n n) Z).core ≅
      (symmMonoidalFun (liftGamma.{u} (PBordFrGamma n n)) (liftGamma.{u} Z)).core :=
  (symmMonoidalFunLiftIso (PBordFrGamma n n) Z).app (op (zeroIndex n))

/-- The lift of the framed theories respects the action of the orthogonal group. -/
theorem framedTheoriesLiftIso_smul (c : SimplexCategoryᵒᵖ)
    (g : (liftSSet.{u}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))).obj c)
    (y : (liftSSet.{u} (symmMonoidalFun (PBordFrGamma n n) Z).core).obj c) :
    (framedTheoriesLiftIso n Z).hom.app c (smulApp _ _ g y) =
      smulApp _ _ g ((framedTheoriesLiftIso n Z).hom.app c y) :=
  rfl

/-- Evaluation at the framed point with values in a lift is the lifted evaluation. -/
theorem framedTheoriesLiftIso_evalPoint :
    (framedTheoriesLiftIso n Z).hom ≫ liftedEvalPoint n (liftGamma.{u} Z) =
      liftSSet.map.{u} (PBordFrGamma.evalPoint n Z) :=
  symmMonoidalFunLiftIso_evalObj (PBordFrGamma.point n)

variable {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

variable {n Z}

/-- Restriction along the frames with values in a lift is a weak equivalence when the small one
is. -/
theorem isWeakEquivalence_liftedEvalFrames_liftGamma
    (h : IsWeakEquivalence (PBordStrGamma.evalFrames n E Z)) :
    IsWeakEquivalence (liftedEvalFrames n E (liftGamma.{u} Z)) := by
  refine @isWeakEquivalence_curry_of_lift
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)) _ _ _ _ _
    (liftSSet.grpObj _).toMonObj (liftSSet.modObj _ _) _
    (symmMonoidalFun.modObj (liftSSet.{u} (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin n) ℝ))) (liftGamma.{u} (PBordFrGamma n n)) (liftGamma.{u} Z)
      (op (zeroIndex n))) (fun _ _ _ => rfl) _ _ _ _ _ _
    ((symmMonoidalFunLiftIso (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) Z).app
      (op (zeroIndex n))).hom (Iso.isIso_hom _) (framedTheoriesLiftIso n Z).hom (Iso.isIso_hom _)
    (fun c g k => (framedTheoriesLiftIso_smul n Z c g (ULift.up.{u, 0} k)).symm)
    (fun _ _ _ => rfl) h

omit [TopologicalSpace X] in
/-- Evaluation at the point with values in a lift is a weak equivalence when the small one is. -/
theorem isWeakEquivalence_liftedEvalPoint_liftGamma
    (h : IsWeakEquivalence (PBordFrGamma.evalPoint n Z)) :
    IsWeakEquivalence (liftedEvalPoint n (liftGamma.{u} Z)) := by
  refine IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_of_isIso (framedTheoriesLiftIso n Z).hom) ?_
  rw [framedTheoriesLiftIso_evalPoint]
  exact CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map h

end Frames

end CobordismLurie.AnyUniverse
