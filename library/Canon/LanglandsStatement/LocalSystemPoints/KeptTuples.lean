import Canon.LanglandsStatement.HeckeActionOperad.AlgebraPart
import Canon.LanglandsStatement.LocalSystemPoints
import Canon.Lemmas.InfinityCat.CosieveNerve
import Canon.Lemmas.InfinityCat.ElementsPullback

/-!
# The tuples over operations whose output is a colour of the factorisation operad

An operation of Hecke actions whose output is a colour of the factorisation operad gives an
operation of that operad, and a tuple over it is a tuple over this one, with the same supports.
The tuples over these operations form a part of all tuples that is closed under parts.

## Main definitions

* `LanglandsStatement.colourTuples X`: the tuples over these operations, with their maps
  `colourTuples.toHecke` and `colourTuples.toOperationTuples`.
* `LanglandsStatement.keptTuples.toHecke X`: tuples of the factorisation operad as tuples of Hecke
  actions.
* `LanglandsStatement.colourSupport X`: the supports of these tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsStatement

namespace ColourOperation

variable (κ : ColourOperation.{u + 1})

/-- Such an operation as one of Hecke actions. -/
abbrev whole' : HeckeOperation.{u} :=
  (KeptOperation.toWhole _).obj κ

/-- Such an operation as one of the factorisation operad. -/
abbrev kept : FactorisationOperation.{u + 1} :=
  (KeptOperation.toKept _).obj κ

/-- The output is that colour. -/
theorem outputSlot_whole' : outputSlot (whole' κ) = .colour κ.root :=
  slot_castAdd κ.root

/-- The labels of the output are those of the colour. -/
def labelEquiv :
    Fin (outputSlot (whole' κ)).labels ≃ (FactorisationOperation.colour κ.kept).Label :=
  finCongr (congrArg Slot.labels κ.outputSlot_whole')

/-- The clusters are those of the colour. -/
theorem sameCluster_iff (i j : Fin (outputSlot (whole' κ)).labels) :
    (outputSlot (whole' κ)).SameCluster i j ↔
      (FactorisationOperation.colour κ.kept).cluster (κ.labelEquiv i) (κ.labelEquiv j) := by
  have key : ∀ (s : Slot κ.tgt) (h : s = .colour κ.root) (i j : Fin s.labels), s.SameCluster i j ↔
      (κ.tgt.points.colour κ.root).cluster (Fin.cast (congrArg Slot.labels h) i)
        (Fin.cast (congrArg Slot.labels h) j) := by
    intro s h i j
    subst h
    rfl
  exact key _ κ.outputSlot_whole' i j

variable {κ} {κ' : ColourOperation.{u + 1}} (f : κ ⟶ κ')

/-- The labels of a part go to the same labels. -/
theorem labelEquiv_outputSlotLabel (i : Fin (outputSlot (whole' κ')).labels) :
    κ.labelEquiv (outputSlotLabel ((KeptOperation.toWhole _).map f) i) =
      FactorisationOperation.labelMap ((KeptOperation.toKept _).map f) (κ'.labelEquiv i) := by
  have key : ∀ (s : Slot κ'.tgt) (t : Slot κ.tgt) (hs : s = .colour κ'.root)
      (ht : t = .colour κ.root) (h : slotMap f.post s = some t)
      (h' : f.post.points.index κ'.root = some κ.root) (i : Fin s.labels),
      Fin.cast (congrArg Slot.labels ht) (slotLabel f.post s t h i) =
        f.post.points.label κ'.root κ.root h' (Fin.cast (congrArg Slot.labels hs) i) := by
    intro s t hs ht h h' i
    subst hs ht
    rfl
  exact key _ _ κ'.outputSlot_whole' κ.outputSlot_whole'
    (slotMap_outputSlot ((KeptOperation.toWhole _).map f))
    ((KeptOperation.toKept _).map f).map_root i

/-- The inclusion is injective. -/
theorem toWhole_injective :
    Function.Injective (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1}).obj := by
  rintro ⟨s, t, h, b⟩ ⟨s', t', h', b'⟩ e
  obtain ⟨rfl, rfl, eh, eb⟩ := InfinityCat.Operation.mk.inj e
  obtain rfl := eq_of_heq eh
  obtain rfl := (HeckeActionOperad.algebraEmbedding.strictMono _).injective (eq_of_heq eb)
  rfl

instance : (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1}).Full :=
  ⟨fun g => ⟨g, rfl⟩⟩

instance : (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1}).Faithful :=
  ⟨fun h => h⟩

/-- Every part of such an operation is one. -/
theorem exists_toWhole_eq (κ : ColourOperation.{u + 1}) (ρ : HeckeOperation.{u})
    (f : whole' κ ⟶ ρ) :
    ∃ κ', (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1}).obj κ' = ρ := by
  obtain ⟨s, t, h, r⟩ := ρ
  obtain ⟨a, ha, -⟩ :=
    (HeckeActionOperad.algebraEmbedding.map_eq_some f.post r κ.root).1 f.map_root
  exact ⟨⟨s, t, h, a⟩, congrArg (InfinityCat.Operation.mk s t h) ha⟩

end ColourOperation

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- An operation with a colour as output, with an algebra. -/
abbrev ColourOperationWithAlgebra (k : Type u) [Field k] : Type (u + 1) :=
  ColourOperation.{u + 1} × CommAlgCat.{u} k

/-- It as an operation of Hecke actions with an algebra. -/
def colourToHecke : ColourOperationWithAlgebra k ⥤ HeckeOperationWithAlgebra k :=
  (KeptOperation.toWhole _).prod (𝟭 _)

/-- It as an operation of the factorisation operad with an algebra. -/
def colourToFactorisation : ColourOperationWithAlgebra k ⥤ OperationWithAlgebra k :=
  (KeptOperation.toKept _).prod (𝟭 _)

/-- Tuples over a colour as output are tuples over its operation of the factorisation operad. -/
def colourTupleEquiv (p : ColourOperationWithAlgebra k) :
    HeckeTuple X ((colourToHecke (k := k)).obj p) ≃
      OperationTuple X ((colourToFactorisation (k := k)).obj p) where
  toFun x := ⟨fun j => x.1 (p.1.labelEquiv.symm j), fun i j h => x.2 _ _ fun h' => h (by
    exact Eq.mp (congrArg₂ (FactorisationOperation.colour p.1.kept).cluster
      (p.1.labelEquiv.apply_symm_apply i) (p.1.labelEquiv.apply_symm_apply j))
      ((p.1.sameCluster_iff _ _).1 h'))⟩
  invFun x := ⟨fun i => x.1 (p.1.labelEquiv i),
    fun i j h => x.2 _ _ fun h' => h ((p.1.sameCluster_iff i j).2 h')⟩
  left_inv x := Subtype.ext (funext fun i => congrArg x.1 (p.1.labelEquiv.symm_apply_apply i))
  right_inv x := Subtype.ext (funext fun i => congrArg x.1 (p.1.labelEquiv.apply_symm_apply i))

/-- The correspondence of tuples commutes with restriction. -/
theorem colourTupleEquiv_map {p p' : ColourOperationWithAlgebra k} (f : p ⟶ p')
    (x : HeckeTuple X ((colourToHecke (k := k)).obj p)) :
    colourTupleEquiv X p' (HeckeTuple.map X ((colourToHecke (k := k)).map f) x) =
      OperationTuple.map X ((colourToFactorisation (k := k)).map f) (colourTupleEquiv X p x) := by
  refine Subtype.ext (funext fun j => ?_)
  change _ ≫ x.1 (outputSlotLabel ((KeptOperation.toWhole _).map f.1) (p'.1.labelEquiv.symm j)) =
    _ ≫ x.1 (p.1.labelEquiv.symm
      (FactorisationOperation.labelMap ((KeptOperation.toKept _).map f.1) j))
  refine congrArg (fun l => (algSpec (CommRingCat.of k)).map f.2.op ≫ x.1 l)
    (p.1.labelEquiv.injective ?_)
  refine (ColourOperation.labelEquiv_outputSlotLabel f.1 _).trans ?_
  rw [Equiv.apply_symm_apply]
  exact congrArg _ (p'.1.labelEquiv.apply_symm_apply j)

/-- The tuples over colours as outputs, as those of the factorisation operad. -/
def colourTupleIso : colourToHecke ⋙ heckeTupleFunctor X ≅
    colourToFactorisation ⋙ operationTupleFunctor X :=
  NatIso.ofComponents
    (fun p => (Equiv.ulift.trans ((colourTupleEquiv X p).trans Equiv.ulift.symm)).toIso)
    fun {p _} f => by
      ext x
      exact congrArg ULift.up
        (colourTupleEquiv_map X f
          (ULift.down (α := HeckeTuple X ((colourToHecke (k := k)).obj p)) x))

/-- The same for tuples with a further point. -/
def colourPairIso : colourToHecke ⋙ heckePairFunctor X ≅
    colourToFactorisation ⋙ operationPairFunctor X :=
  NatIso.ofComponents
    (fun p => (Equiv.ulift.trans (((colourTupleEquiv X p).prodCongr (Equiv.refl _)).trans
      Equiv.ulift.symm)).toIso)
    fun {p _} f => by
      ext x
      exact congrArg ULift.up (Prod.ext (colourTupleEquiv_map X f (ULift.down
        (α := HeckeTuple X ((colourToHecke (k := k)).obj p) × (testScheme p.2 ⟶ X)) x).1) rfl)

/-- The pairs whose point counts, over colours as outputs. -/
def colourSupportProperty :
    ObjectProperty (colourToHecke ⋙ heckePairFunctor X).Elements :=
  (heckeSupportProperty X).inverseImage
    (Functor.Elements.precomp colourToHecke (heckePairFunctor X))

/-- A point counts at a colour exactly when it is an incidence. -/
theorem colourSupport_iff (e : (colourToHecke ⋙ heckePairFunctor X).Elements) :
    colourSupportProperty X e ↔ operationIncidenceProperty X
      ((NatTrans.mapElements (colourPairIso X).hom ⋙
        Functor.Elements.precomp colourToFactorisation (operationPairFunctor X)).obj e) := by
  obtain ⟨⟨κ, R⟩, ⟨⟨x, z⟩⟩⟩ := e
  have key : ∀ (s : Slot κ.tgt) (h : s = .colour κ.root)
      (x : Fin s.labels → (testScheme R ⟶ X)), slotSupports X s x z ↔
        ((κ.tgt.points.colour κ.root).isHecke = true ∧
          LiesInGraphs (fun i => (x (Fin.cast (congrArg Slot.labels h).symm i)).left) (𝟙 _)
            z.left) := by
    intro s h x
    subst h
    rfl
  exact key _ κ.outputSlot_whole' x.1

/-- The incidences of the factorisation operad of the points that count. -/
def colourSupportToIncidence :
    (colourSupportProperty X).FullSubcategory ⥤ (operationIncidenceProperty X).FullSubcategory :=
  (operationIncidenceProperty X).lift ((colourSupportProperty X).ι ⋙
    NatTrans.mapElements (colourPairIso X).hom ⋙
      Functor.Elements.precomp colourToFactorisation (operationPairFunctor X))
    fun e => (colourSupport_iff X e.obj).1 e.property

/-- Chains of operations with a colour as output, with chains of algebras. -/
def colourOperationChains : nerve ColourOperation.{u + 1} ⊗ nerve (CommAlgCat.{u} k) ⟶
    nerve (ColourOperationWithAlgebra k) where
  app _ := ↾fun x => x.1.prod' x.2
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The same with animated algebras, by the reduced quotients of `π₀`. -/
def reducedColourChains : nerve ColourOperation.{u + 1} ⊗ animatedAlgebras k ⟶
    nerve (ColourOperationWithAlgebra k) :=
  (nerve ColourOperation.{u + 1} ◁ animatedAlgebras.reducedPiZero k) ≫ colourOperationChains

/-- The chains as chains of operations of Hecke actions. -/
def colourBaseToHecke : (nerve ColourOperation.{u + 1} : SSet.{u + 1}) ⊗ animatedAlgebras k ⟶
    nerve HeckeOperation.{u} ⊗ animatedAlgebras k :=
  lift (fst _ _ ≫ nerveMap (KeptOperation.toWhole _)) (snd _ _)

/-- The chains as chains of operations of the factorisation operad. -/
def colourBaseToFactorisation :
    (nerve ColourOperation.{u + 1} : SSet.{u + 1}) ⊗ animatedAlgebras k ⟶
      nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k :=
  lift (fst _ _ ≫ nerveMap (KeptOperation.toKept _)) (snd _ _)

theorem reducedColourChains_toHecke :
    reducedColourChains (k := k) ≫ nerveMap colourToHecke =
      colourBaseToHecke ≫ reducedHeckeChains :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

theorem reducedColourChains_toFactorisation :
    reducedColourChains (k := k) ≫ nerveMap colourToFactorisation =
      colourBaseToFactorisation ≫ reducedChains :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- The tuples over the operations with a colour as output. -/
abbrev colourTuples : Over ((nerve ColourOperation.{u + 1} : SSet.{u + 1}) ⊗ animatedAlgebras k) :=
  nerveElements reducedColourChains (colourToHecke ⋙ heckeTupleFunctor X)

/-- These tuples among all. -/
def colourTuples.toHecke : (colourTuples X).left ⟶ (heckeTuples X).left :=
  pullback.lift (pullback.fst _ _ ≫ colourBaseToHecke)
    (pullback.snd _ _ ≫ nerveMap (Functor.Elements.precomp colourToHecke (heckeTupleFunctor X)))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) reducedColourChains_toHecke.symm).trans
      ((pullback.condition_assoc _).trans (Category.assoc _ _ _).symm)))

/-- These tuples as tuples over the operations of the factorisation operad. -/
def colourTuples.toOperationTuples : (colourTuples X).left ⟶ (operationTuples X).left :=
  pullback.lift (pullback.fst _ _ ≫ colourBaseToFactorisation)
    (pullback.snd _ _ ≫ nerveMap (NatTrans.mapElements (colourTupleIso X).hom ⋙
      Functor.Elements.precomp colourToFactorisation (operationTupleFunctor X)))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) reducedColourChains_toFactorisation.symm).trans
      ((pullback.condition_assoc _).trans (Category.assoc _ _ _).symm)))

/-- The algebras are kept. -/
theorem colourTuples.toHecke_toAlgebras :
    colourTuples.toHecke X ≫ heckeTuples.toAlgebras X = (colourTuples X).hom ≫ snd _ _ := by
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ snd _ _) (pullback.lift_fst _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_snd _ _))

/-- The algebras are kept. -/
theorem colourTuples.toOperationTuples_toAlgebras :
    colourTuples.toOperationTuples X ≫ operationTuples.toAlgebras X =
      (colourTuples X).hom ≫ snd _ _ := by
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ snd _ _) (pullback.lift_fst _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_snd _ _))

/-- The tuples over colours are closed under parts. -/
theorem colourTuples.isDiscreteLeftFibration_toHecke :
    IsDiscreteLeftFibration (colourTuples.toHecke X) := by
  refine IsDiscreteLeftFibration.of_comp (p := (heckeTuples X).hom)
    (isDiscreteLeftFibration_nerveElements _ _) ?_
  have e : colourTuples.toHecke X ≫ (heckeTuples X).hom =
      (colourTuples X).hom ≫ colourBaseToHecke :=
    pullback.lift_fst _ _ _
  rw [e]
  exact (isDiscreteLeftFibration_nerveElements _ _).comp
    ((isDiscreteLeftFibration_nerveMap_of_cosieve _ ColourOperation.toWhole_injective
      ColourOperation.exists_toWhole_eq).prod_id _)

/-- The tuples at colours are the tuples of the factorisation operad over their operations. -/
theorem colourTuples.isPullback_toOperationTuples :
    IsPullback (colourTuples X).hom (colourTuples.toOperationTuples X)
      (colourBaseToFactorisation (k := k)) (operationTuples X).hom := by
  refine IsPullback.flip (IsPullback.of_right (h₁₂ := pullback.snd _ _)
    (v₁₃ := nerveMap (CategoryOfElements.π _)) (h₂₂ := reducedChains) ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback _ _).flip)
  have h := (IsPullback.of_hasPullback (reducedColourChains (k := k))
    (nerveMap (CategoryOfElements.π (colourToHecke ⋙ heckeTupleFunctor X)))).flip.paste_horiz
      (isPullback_nerveMap_elements_of_iso colourToFactorisation (operationTupleFunctor X)
        (colourTupleIso X))
  rw [reducedColourChains_toFactorisation] at h
  rwa [colourTuples.toOperationTuples, pullback.lift_snd]

/-- The tuples of the factorisation operad over the operations that operations of Hecke actions
with a colour as output give. -/
abbrev keptTuples : SSet.{u + 1} :=
  pullback (colourBaseToFactorisation (k := k)) (operationTuples X).hom

/-- **Tuples of the factorisation operad as tuples of Hecke actions.**  An operation of Hecke
actions whose output is a colour of the factorisation operad gives an operation of that operad with
the same output.  A tuple over the latter has a point of `X` at each label of this colour, and it
becomes the tuple over the former with the same points.  `X` is any scheme over any field `k`; in
the source it is a smooth and complete curve over an algebraically closed field of characteristic
zero.

See more: gaitsgory-outline-gl2 p.34
Convention: auxiliary, the identity on the points x of Ran(X) that comprise the source's quadruples; the library has the terms (X^J)_dR of Ran(X) twice, over the operations of the factorisation operad, where representations live, and over those of Hecke actions, and this map takes the one form to the other. -/
def keptTuples.toHecke : keptTuples X ⟶ (heckeTuples X).left :=
  (colourTuples.isPullback_toOperationTuples X).isoPullback.inv ≫ colourTuples.toHecke X

/-- They lie over the operations and algebras. -/
theorem keptTuples.toHecke_hom :
    keptTuples.toHecke X ≫ (heckeTuples X).hom = pullback.fst _ _ ≫ colourBaseToHecke :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (IsPullback.isoPullback_inv_fst _))))

/-- They keep the algebras. -/
theorem keptTuples.toHecke_toAlgebras :
    keptTuples.toHecke X ≫ heckeTuples.toAlgebras X =
      pullback.snd _ _ ≫ operationTuples.toAlgebras X := by
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ snd _ _) (keptTuples.toHecke_hom X)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans ?_)
  refine Eq.trans ?_ (pullback.condition_assoc (f := colourBaseToFactorisation (k := k)) _)
  exact (congrArg (_ ≫ ·) (lift_snd _ _)).symm

/-- The tuples at these operations are closed under parts. -/
theorem keptTuples.isDiscreteLeftFibration_toHecke :
    IsDiscreteLeftFibration (keptTuples.toHecke X) := by
  refine IsDiscreteLeftFibration.of_comp (p := (heckeTuples X).hom)
    (isDiscreteLeftFibration_nerveElements _ _) ?_
  rw [keptTuples.toHecke_hom]
  exact (IsDiscreteLeftFibration.pullback_fst (isDiscreteLeftFibration_nerveElements _ _) _).comp
    ((isDiscreteLeftFibration_nerveMap_of_cosieve _ ColourOperation.toWhole_injective
      ColourOperation.exists_toWhole_eq).prod_id _)

/-- The supports over the tuples at colours. -/
def colourSupport : Over (colourTuples X).left :=
  Over.mk (Y := pullback (reducedColourChains (k := k))
      (nerveMap ((colourSupportProperty X).ι ⋙
        CategoryOfElements.π (colourToHecke ⋙ heckePairFunctor X))))
    (pullback.lift (pullback.fst _ _)
      (pullback.snd _ _ ≫ nerveMap ((colourSupportProperty X).ι ⋙
        NatTrans.mapElements ((colourToHecke (k := k)).whiskerLeft (heckePairTuple X))))
      (by rw [pullback.condition, Category.assoc]; rfl))

end LanglandsStatement

end
