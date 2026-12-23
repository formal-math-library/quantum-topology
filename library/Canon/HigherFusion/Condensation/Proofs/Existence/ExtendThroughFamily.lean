import Canon.HigherFusion.Condensation.Proofs.Existence.FamilyStep
import Canon.HigherFusion.Condensation.Proofs.FullSub.Fibrant
import Canon.HigherFusion.Condensation.Proofs.Presheaves.SliceDwyerKan
import Canon.HigherFusion.Condensation.Proofs.Restriction.PairsEquivalence
import Canon.HigherFusion.Condensation.Proofs.Restriction.PairsFunctor
import Canon.HigherFusion.Condensation.Proofs.Restriction.Part
import Canon.HigherFusion.Condensation.Proofs.Restriction.SlicePairs
import Canon.HigherFusion.Condensation.Proofs.Restriction.StrictUniqueness

/-!
# Extending a functor through a family over its target

Let `F` be a monomorphism from a full subobject of `T` to `B`. Suppose that for every object `t`
of `T` the part of the slice at `t`, read over `B` along `F`, maps into a member of a family over
`B`, so that restriction along this map is an equivalence into every slice and every member. Then
after the completion of the nerve of the slices and the family `F` extends to `T`, the extension
taking `t` to that member: the nerve of the pairs that agree maps to both, equivalently to `T`.

## Main results

* `HigherFusion.Condensation.exists_extendThroughFamily`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

universe u

namespace HigherFusion.Condensation

open Canon HigherCat HigherCat.NUpleSimplicialSpace

-- the labels of a family are used as objects of its category
attribute [local implicit_reducible] FamilyOver Pairs

variable {n : ℕ}

section

variable {B : MultiSimplicialSpace.{u} (n + 1)} {ι ι' : Type u}
  (y : ι → (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌) (r : ι' → ι)

/-- The map from the underlying nerve of slices does not see the labels. -/
theorem sliceNerveMap_underlying_reindex :
    enrichedNerveMap (underlyingFunctor (reindexFunctor (n := n) (slices y) r)) ≫
        enrichedNerveMap (underlyingCounit (n := n) (FamilyOver (slices y))) ≫ sliceNerveMap B y =
      enrichedNerveMap (underlyingCounit (n := n) (FamilyOver (slices fun i => y (r i)))) ≫
        sliceNerveMap B fun i => y (r i) := by
  rw [← Category.assoc, enrichedNerveMap_underlyingCounit_naturality, Category.assoc,
    enrichedNerveMap_reindex_sliceNerveMap]

end

/-- Maps of nerves of underlying categories compose as the functors do. -/
theorem enrichedNerveMap_underlyingFunctor_comp {C D E : Type u}
    [EnrichedCategory (NUpleSimplicialSpace.{u} n) C]
    [EnrichedCategory (NUpleSimplicialSpace.{u} n) D]
    [EnrichedCategory (NUpleSimplicialSpace.{u} n) E]
    (G : EnrichedFunctor (NUpleSimplicialSpace.{u} n) C D)
    (H : EnrichedFunctor (NUpleSimplicialSpace.{u} n) D E) :
    enrichedNerveMap (underlyingFunctor (G.comp _ H)) =
      enrichedNerveMap (underlyingFunctor G) ≫ enrichedNerveMap (underlyingFunctor H) := by
  rw [← enrichedNerveMap_comp]
  refine enrichedNerveMap_congr _ fun k l => Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    ((underlyingSegal n).map_comp (G.map (i : C) (j : C)) (H.map _ _)) k) l) f

section LiftFunctor

variable {B : MultiSimplicialSpace.{u} (n + 1)} {C D : Type u}
  [EnrichedCategory (NUpleSimplicialSpace.{u} n) C]
  [EnrichedCategory (NUpleSimplicialSpace.{u} n) D] {x y : C → Over B} {φ : FamilyAction C x}
  {s : ∀ i, x i ⟶ y i} {G : EnrichedFunctor (NUpleSimplicialSpace.{u} n) D C}
  {H : ∀ i j : D, enrichedHom (n := n) i j ⟶ mapsAlongLevels (y (G.obj i)) (y (G.obj j))}
  {Hid : ∀ i, enrichedId i ≫ H i i = mapsAlongLevels.id (y (G.obj i))}
  {Hcomp : ∀ i j l, enrichedComp i j l ≫ H i l =
    (H i j ⊗ₘ H j l) ≫ mapsAlongLevels.comp _ _ _}
  {w : ∀ i j, (G.map i j ≫ φ.map (G.obj i) (G.obj j)) ≫
      mapsAlongLevels.postcomp (x (G.obj i)) (s (G.obj j)) =
    H i j ≫ mapsAlongLevels.precomp (s (G.obj i)) (y (G.obj j))}

/-- The functor into pairs, followed by the projection to the category acting. -/
theorem enrichedNerveMap_liftFunctor_fst :
    enrichedNerveMap (underlyingFunctor (Pairs.liftFunctor φ s G H Hid Hcomp w)) ≫
        enrichedNerveMap (underlyingFunctor (Pairs.fstFunctor φ s)) =
      enrichedNerveMap (underlyingFunctor G) := by
  have e : ∀ i j, (Pairs.liftFunctor φ s G H Hid Hcomp w).map i j ≫
      (Pairs.fstFunctor φ s).map _ _ = G.map i j := fun i j => pullback.lift_fst _ _ _
  rw [← enrichedNerveMap_underlyingFunctor_comp]
  refine enrichedNerveMap_congr _ fun k l => Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (congrArg (underlyingSegal n).map (e i j)) k) l) f

/-- The functor into pairs, followed by the projection to the targets. -/
theorem enrichedNerveMap_liftFunctor_snd
    {L : EnrichedFunctor (NUpleSimplicialSpace.{u} n) D (FamilyOver y)} (hobj : L.obj = G.obj)
    (hmap : ∀ i j, HEq (L.map i j) (H i j)) :
    enrichedNerveMap (underlyingFunctor (Pairs.liftFunctor φ s G H Hid Hcomp w)) ≫
        enrichedNerveMap (underlyingFunctor (Pairs.sndFunctor φ s)) =
      enrichedNerveMap (underlyingFunctor L) := by
  have e : ∀ i j, (Pairs.liftFunctor φ s G H Hid Hcomp w).map i j ≫
      (Pairs.sndFunctor φ s).map _ _ = H i j := fun i j => pullback.lift_snd _ _ _
  rw [← enrichedNerveMap_underlyingFunctor_comp]
  obtain ⟨Lobj, Lmap, _, _⟩ := L
  subst hobj
  refine enrichedNerveMap_congr _ fun k l => Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (congrArg (underlyingSegal n).map
      ((e i j).trans (eq_of_heq (hmap i j)).symm)) k) l) f

end LiftFunctor

variable {T B : NUpleSimplicialSpace.{u} (n + 1)}
  (S : Set (SSet.π₀ (T.obj (op (zeroIndex (n + 1))))))

/-- The objects labelling the slices: those of `T`, and again the chosen ones. -/
abbrev extensionPoint : T.Obj ⊕ (fullSub T S).Obj → T.Obj :=
  Sum.elim (fun t => t) fun w => objMap (fullSubι T S) w

variable {S} (F : fullSub T S ⟶ B) {J : Type u}
  (Q : J → Over (B : MultiSimplicialSpace.{u} (n + 1))) (a : T.Obj → J)
  (η : ∀ t, (Over.map F).obj (part S (sliceOver T t)) ⟶ Q (a t))

/-- The labels in the family: the given one, or the slice at the value of `F`. -/
abbrev extensionLabel : T.Obj ⊕ (fullSub T S).Obj → B.Obj ⊕ J :=
  Sum.elim (fun t => Sum.inr (a t)) fun w => Sum.inl (objMap F w)

/-- The slices of `T` act on their parts, read over `B`. -/
noncomputable abbrev extensionAction :
    FamilyAction (n := n) (FamilyOver (slices (B := T) (extensionPoint S)))
      fun l => (Over.map F).obj (part S (slices (B := T) (extensionPoint S) l)) :=
  (FamilyAction.parts S (slices (B := T) (extensionPoint S))).push F

/-- The maps from the parts to the members: the given one, or the map of slices induced by `F`. -/
noncomputable def extensionMap : ∀ l : T.Obj ⊕ (fullSub T S).Obj,
    (Over.map F).obj (part S (slices (B := T) (extensionPoint S) l)) ⟶
      withSlices B Q (extensionLabel F a l) := fun l => match l with
  | Sum.inl t => η t
  | Sum.inr w => Over.homMk
      ((slicePartIso S (objMap (fullSubι T S) w) (π₀_mk_objMap_fullSubι_mem S w)).inv ≫
        sliceMapTo F (y := w) (y' := objMap F w) rfl)
      (by
        refine (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 ?_)
        refine (sliceMapTo_sliceProj F (y := w) (y' := objMap F w) rfl).trans ?_
        exact (congrArg (· ≫ F) (slicePartIso_hom_part S (objMap (fullSubι T S) w)
          (π₀_mk_objMap_fullSubι_mem S w)).symm).trans (Category.assoc _ _ _))

/-- At the chosen objects the map from the part carries a map of slices of the subobject to one of
slices of `B` as soon as that map does. -/
theorem restrictAlong_comm {w w' : (fullSub T S).Obj} {X : MultiSimplicialSpace.{u} (n + 1)}
    (ω : slice (fullSub T S) w ⊗ X ⟶ slice (fullSub T S) w')
    (α : (mapsAlong (sliceOver T (objMap (fullSubι T S) w))
      (sliceOver T (objMap (fullSubι T S) w'))).obj (op X))
    (β : slice B (objMap F w) ⊗ X ⟶ slice B (objMap F w'))
    (h₁ : ω ≫ sliceMapTo (fullSubι T S) (y := w') (y' := objMap (fullSubι T S) w') rfl =
      sliceMapTo (fullSubι T S) (y := w) (y' := objMap (fullSubι T S) w) rfl ▷ X ≫ α.1)
    (h₂ : ω ≫ sliceMapTo F (y := w') (y' := objMap F w') rfl =
      sliceMapTo F (y := w) (y' := objMap F w) rfl ▷ X ≫ β) :
    ((mapsAlongLevels.restrictAlong S _ _).app (op X) α).1 ≫
        (slicePartIso S (objMap (fullSubι T S) w') (π₀_mk_objMap_fullSubι_mem S w')).inv ≫
          sliceMapTo F (y := w') (y' := objMap F w') rfl =
      ((slicePartIso S (objMap (fullSubι T S) w) (π₀_mk_objMap_fullSubι_mem S w)).inv ≫
        sliceMapTo F (y := w) (y' := objMap F w) rfl) ▷ X ≫ β := by
  let iv := slicePartIso S (objMap (fullSubι T S) w) (π₀_mk_objMap_fullSubι_mem S w)
  let iv' := slicePartIso S (objMap (fullSubι T S) w') (π₀_mk_objMap_fullSubι_mem S w')
  let α' := (mapsAlongLevels.restrictAlong S _ _).app (op X) α
  have hα : α'.1 ≫ iv'.inv = iv.inv ▷ X ≫ ω := by
    refine (Iso.comp_inv_eq _).2 ((cancel_mono (partι S _).left).1 ?_)
    refine (mapsAlongLevels.restrictAlong_partι S _ _ α).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
    refine Eq.trans ?_ (congrArg (fun t => iv.inv ▷ X ≫ ω ≫ t)
      (slicePartHom_partι S (objMap (fullSubι T S) w') (π₀_mk_objMap_fullSubι_mem S w')).symm)
    refine Eq.trans ?_ (congrArg (iv.inv ▷ X ≫ ·) h₁).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ α.1) (comp_whiskerRight _ _ X))
    exact congrArg (fun t => t ▷ X ≫ α.1) ((Iso.eq_inv_comp iv).2
      (slicePartHom_partι S (objMap (fullSubι T S) w) (π₀_mk_objMap_fullSubι_mem S w)))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sliceMapTo F rfl) hα).trans
    ((Category.assoc _ _ _).trans ((congrArg (iv.inv ▷ X ≫ ·) h₂).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ β) (comp_whiskerRight _ _ X).symm)))))

/-- The slices of a diagram act on their images under a map. -/
noncomputable abbrev imageAction {W B' : NUpleSimplicialSpace.{u} (n + 1)} (h : W ⟶ B') :
    FamilyAction (n := n) (FamilyOver (slices (B := W) fun w : W.Obj => w))
      fun w => (Over.map h).obj (slices (B := W) (fun w : W.Obj => w) w) :=
  (FamilyAction.self (slices (B := W) fun w : W.Obj => w)).push h

/-- The maps of slices of a diagram induced by a map. -/
noncomputable abbrev imageMap {W B' : NUpleSimplicialSpace.{u} (n + 1)} (h : W ⟶ B') :
    ∀ w : FamilyOver (slices (B := W) fun w : W.Obj => w),
      (Over.map h).obj (slices (B := W) (fun w : W.Obj => w) w) ⟶
        slices (B := B') (fun w : W.Obj => objMap h w) w :=
  sliceMapsTo h (y := fun w : W.Obj => w) (y' := fun w => objMap h w) fun _ => rfl

/-- A map of slices of the subobject, with compatible ones of `T`, as a morphism acting. -/
noncomputable abbrev chosenFst :=
  Pairs.fstFunctor (imageAction (fullSubι T S)) (imageMap (fullSubι T S))

/-- The triples of compatible maps of slices of the subobject, of `T` and of `B`. -/
abbrev ChosenTriples : Type u :=
  Pairs ((imageAction F).comp (chosenFst (S := S)))
    fun i : Pairs (imageAction (fullSubι T S)) (imageMap (fullSubι T S)) =>
      imageMap F ((chosenFst (S := S)).obj i)

/-- A triple gives a map of slices of `T`. -/
noncomputable abbrev chosenToPoints :
    EnrichedFunctor (NUpleSimplicialSpace.{u} n) (ChosenTriples F)
      (FamilyOver (slices (B := T) (extensionPoint S))) :=
  EnrichedFunctor.comp _ (Pairs.fstFunctor ((imageAction F).comp (chosenFst (S := S))) _)
    ((Pairs.sndFunctor (imageAction (fullSubι T S)) (imageMap (fullSubι T S))).comp _
      (reindexFunctor (n := n) (slices (B := T) (extensionPoint S)) Sum.inr))

/-- In a triple the maps from the parts are respected. -/
theorem chosenToPoints_comm (v v' : ChosenTriples F) :
    ((chosenToPoints F).map v v' ≫ (extensionAction F).map _ _) ≫
        mapsAlongLevels.postcomp _ (extensionMap F Q a η ((chosenToPoints F).obj v')) =
      pullback.snd _ _ ≫
        mapsAlongLevels.precomp (extensionMap F Q a η ((chosenToPoints F).obj v))
          (withSlices B Q (extensionLabel F a ((chosenToPoints F).obj v'))) := by
  refine NatTrans.ext (funext fun k => SSet.hom_ext fun l =>
    ConcreteCategory.hom_ext _ _ fun f => ?_)
  let K := chosenFst (S := S)
  let s₃ := fun i : Pairs (imageAction (fullSubι T S)) (imageMap (fullSubι T S)) =>
    imageMap F (K.obj i)
  let p₁ := Pairs.fstFunctor ((imageAction F).comp K) s₃
  let f₁ := ((p₁.map v v').app k).app l f
  have c₁ := congrArg (fun t => (t.app k).app l f₁)
    (pullback.condition
      (f := (imageAction (fullSubι T S)).map v v' ≫
        mapsAlongLevels.postcomp _ (imageMap (fullSubι T S) v'))
      (g := mapsAlongLevels.precomp (imageMap (fullSubι T S) v)
        (slices (B := T) (fun w : (fullSub T S).Obj => objMap (fullSubι T S) w) v')))
  have c₂ := congrArg (fun t => (t.app k).app l f)
    (pullback.condition (f := ((imageAction F).comp K).map v v' ≫
        mapsAlongLevels.postcomp _ (s₃ v'))
      (g := mapsAlongLevels.precomp (s₃ v)
        (slices (B := B) (fun w : (fullSub T S).Obj => objMap F w) v')))
  exact Subtype.ext (restrictAlong_comm F (w := v) (w' := v')
    (((K.map v v').app k).app l f₁).1
    ((((Pairs.sndFunctor (imageAction (fullSubι T S)) (imageMap (fullSubι T S))).map v v').app
      k).app l f₁)
    ((((Pairs.sndFunctor ((imageAction F).comp K) s₃).map v v').app k).app l f).1
    (congrArg Subtype.val c₁) (congrArg Subtype.val c₂))

/-- The triples, among the pairs of maps of slices of `T` and of members. -/
noncomputable def chosenLift :
    EnrichedFunctor (NUpleSimplicialSpace.{u} n) (ChosenTriples F)
      (Pairs (extensionAction F) (extensionMap F Q a η)) :=
  Pairs.liftFunctor (extensionAction F) (extensionMap F Q a η) (chosenToPoints F)
    (fun _ _ => pullback.snd _ _) (fun _ => pullback.lift_snd _ _ _)
    (fun _ _ _ => pullback.lift_snd _ _ _) (chosenToPoints_comm F Q a η)

variable {Q a η} [Mono F] (hT : IsCompleteNFoldSegal T) (fT : IsInjectivelyFibrant T)
  (hB : IsCompleteNFoldSegal B) (fB : IsInjectivelyFibrant B)
  (hP : ∀ i, IsRightFibration (withSlices B Q i).hom) (hη : ∀ t, Mono (η t).left)
  (hηs : ∀ t j k, HigherCat.IsWeakEquivalence
    (((underlyingSegal n).map (mapsAlongLevels.precomp (η t) (withSlices B Q j))).app k))

include hη in
/-- The maps from the parts are monomorphisms. -/
theorem mono_extensionMap (l : T.Obj ⊕ (fullSub T S).Obj) :
    Mono (extensionMap F Q a η l).left :=
  match l with
  | Sum.inl t => hη t
  | Sum.inr w => @mono_comp _ _ _ _ _
      (slicePartIso S (objMap (fullSubι T S) w) (π₀_mk_objMap_fullSubι_mem S w)).inv
      (IsIso.mono_of_iso _) (sliceMapTo F rfl) (mono_sliceMapTo F rfl)

include hP fB hηs in
/-- Restriction along them is an equivalence on underlying morphisms. -/
theorem isWeakEquivalence_underlying_precomp_extensionMap :
    ∀ (l l' : T.Obj ⊕ (fullSub T S).Obj) (k : (MultiSimplex n)ᵒᵖ),
      HigherCat.IsWeakEquivalence (((underlyingSegal n).map (mapsAlongLevels.precomp
      (extensionMap F Q a η l) (withSlices B Q (extensionLabel F a l')))).app k) :=
  fun l l' k => match l, l', k with
  | Sum.inl t, l', k => hηs t _ k
  | Sum.inr w, l', k => isWeakEquivalence_underlying_precomp (extensionMap F Q a η (Sum.inr w))
      (hP _).isInjectiveFibration fB (fun R => by
        have h₁ := (hP (extensionLabel F a l')).restrictsTrivially_sliceMapTo_whiskerRight fB F
          (y := w) (y' := objMap F w) rfl R
        let e := whiskerRightIso
          (slicePartIso S (objMap (fullSubι T S) w) (π₀_mk_objMap_fullSubι_mem S w)).symm R
        change RestrictsTrivially _ ((_ ≫ sliceMapTo F rfl) ▷ R)
        exact (congrArg (RestrictsTrivially _) (comp_whiskerRight _ _ R)).mpr
          ((RestrictsTrivially.of_levelwise (hP _).isInjectiveFibration
            (f := e.hom) fun c => IsWeakEquivalence.of_isIso (e.hom.app c)).comp h₁)) k

/-- The nerve of slices of a diagram has Kan objects of morphisms. -/
theorem kanComplex_slices_hom {X : NUpleSimplicialSpace.{u} (n + 1)} (fX : IsInjectivelyFibrant X)
    {ι : Type u} (y : ι → X.Obj) (i i' : FamilyOver (slices (B := X) y))
    (k : (MultiSimplex n)ᵒᵖ) :
    SSet.KanComplex ((enrichedHom (n := n) i i').obj k) :=
  kanComplex_mapsAlongLevels_obj (x := slices (B := X) y i)
    (isInjectiveFibration_sliceProj X _ fX) fX k

/-- Underlying objects of morphisms of slices are n-fold Segal spaces. -/
theorem isNFoldSegal_underlying_slices_hom {X : NUpleSimplicialSpace.{u} (n + 1)}
    (fX : IsInjectivelyFibrant X) (hX : IsNFoldSegal X) {ι : Type u} (y : ι → X.Obj)
    (i i' : FamilyOver (slices (B := X) y)) :
    IsNFoldSegal ((underlyingSegal n).obj (enrichedHom (n := n) i i')) :=
  isNFoldSegal_underlyingSegal n _ (kanComplex_slices_hom fX y i i')
    (isNFoldSegal_mapsAlongLevels_slice (y i) (y i') fX hX.1 hX).1

/-- The nerve of triples, sent to the chosen objects. -/
noncomputable abbrev chosenNerveMap :
    enrichedNerve (n := n) (Underlying (n := n) (ChosenTriples F)) ⟶ fullSub T S :=
  enrichedNerveMap (underlyingFunctor (n := n)
      (Pairs.fstFunctor ((imageAction F).comp (chosenFst (S := S))) _)) ≫
    enrichedNerveMap (underlyingFunctor (n := n) (chosenFst (S := S))) ≫
      enrichedNerveMap (underlyingCounit (n := n)
        (FamilyOver (slices (B := fullSub T S) fun w : (fullSub T S).Obj => w))) ≫
        sliceNerveMap (fullSub T S) fun w : (fullSub T S).Obj => w

include hT fT hB fB in
/-- The nerve of triples is Dwyer–Kan equivalent to the chosen objects. -/
theorem isDwyerKanEquivalence_chosenNerveMap :
    IsNFoldSegal (enrichedNerve (n := n) (Underlying (n := n) (ChosenTriples F))) ∧
      IsDwyerKanEquivalence (chosenNerveMap F) := by
  have hW := isCompleteNFoldSegal_fullSub hT S
  have fW := isInjectivelyFibrant_fullSub fT S
  have : Mono (fullSubι T S) := mono_fullSubι T S
  have : ∀ v, Mono (imageMap (fullSubι T S) v).left := fun v =>
    mono_sliceMapTo (fullSubι T S) (y := v) (y' := objMap (fullSubι T S) v) rfl
  have hm : ∀ v : Pairs (imageAction (fullSubι T S)) (imageMap (fullSubι T S)),
      Mono ((fun i => imageMap F ((chosenFst (S := S)).obj i)) v).left := fun v =>
    mono_sliceMapTo F (y := v) (y' := objMap F v) rfl
  have k₀ := kanComplex_slices_hom (n := n) fW fun w : (fullSub T S).Obj => w
  have s₀ := isNFoldSegal_underlying_slices_hom fW hW.1 fun w : (fullSub T S).Obj => w
  have hF₁ : ∀ v : FamilyOver (slices (B := fullSub T S) fun w : (fullSub T S).Obj => w),
      IsInjectiveFibration (slices (B := T)
        (fun w : (fullSub T S).Obj => objMap (fullSubι T S) w) v).hom :=
    fun v => isInjectiveFibration_sliceProj T _ fT
  have hF₂ : ∀ v : Pairs (imageAction (fullSubι T S)) (imageMap (fullSubι T S)),
      IsInjectiveFibration (slices (B := B)
        (fun w : (fullSub T S).Obj => objMap F w) v).hom :=
    fun v => isInjectiveFibration_sliceProj B _ fB
  have hs₁ : ∀ (v v' : FamilyOver (slices (B := fullSub T S) fun w : (fullSub T S).Obj => w)) k,
      HigherCat.IsWeakEquivalence (((underlyingSegal n).map (mapsAlongLevels.precomp
        (imageMap (fullSubι T S) v)
        (slices (B := T) (fun w : (fullSub T S).Obj => objMap (fullSubι T S) w) v'))).app k) :=
    fun v v' => isWeakEquivalence_underlying_precomp_sliceMapsTo (fullSubι T S) fT hT.1
      (fun _ => rfl) v _
  have hs₂ : ∀ (v v' : Pairs (imageAction (fullSubι T S)) (imageMap (fullSubι T S))) k,
      HigherCat.IsWeakEquivalence (((underlyingSegal n).map (mapsAlongLevels.precomp
        (imageMap F ((chosenFst (S := S)).obj v))
        (slices (B := B) (fun w : (fullSub T S).Obj => objMap F w) v'))).app k) :=
    fun v v' => isWeakEquivalence_underlying_precomp_sliceMapsTo F fB hB.1 (fun _ => rfl) v _
  have kE := Pairs.kanComplex_hom (imageAction (fullSubι T S)) (imageMap (fullSubι T S))
    hF₁ fT k₀
  have sE := fun v v' => (isNFoldSegal_iff_of_levelwise
    ((underlyingSegal n).map ((chosenFst (S := S)).map v v'))
    (kanComplex_underlyingSegal_obj n _ (kE v v')) (kanComplex_underlyingSegal_obj n _ (k₀ v v'))
    (Pairs.isWeakEquivalence_underlying_fst (imageAction (fullSubι T S)) (imageMap (fullSubι T S))
      hF₁ fT k₀ hs₁ v v')).2 (s₀ v v')
  refine ⟨@Pairs.isNFoldSegal_enrichedNerve _ _ _ _ _ _
    ((imageAction F).comp (chosenFst (S := S))) _ hm hF₂ fB kE sE hs₂, ?_⟩
  exact (@Pairs.isDwyerKanEquivalence_fstFunctor _ _ _ _ _ _
      ((imageAction F).comp (chosenFst (S := S))) _ hm hF₂ fB kE hs₂).comp_of_isNFoldSegal
    ((Pairs.isDwyerKanEquivalence_fstFunctor (imageAction (fullSubι T S))
      (imageMap (fullSubι T S)) hF₁ fT k₀ hs₁).comp_of_isNFoldSegal
        (isDwyerKanEquivalence_sliceNerveMap (y := fun w : (fullSub T S).Obj => w) fW hW.1
          fun z => ⟨z, isEquivalentObj_self _ _⟩) hW.1) hW.1

omit [Mono F] in
/-- On triples the inclusion of the chosen objects is given by the maps of slices of `T`. -/
theorem chosenNerveMap_fullSubι :
    chosenNerveMap F ≫ fullSubι T S =
      enrichedNerveMap (underlyingFunctor (n := n) (chosenToPoints F)) ≫
        enrichedNerveMap (underlyingCounit (n := n)
          (FamilyOver (slices (B := T) (extensionPoint S)))) ≫
          sliceNerveMap T (extensionPoint S) := by
  refine Eq.trans ?_ (congrArg (· ≫ _)
    ((enrichedNerveMap_underlyingFunctor_comp _ _).trans
      (congrArg (_ ≫ ·) (enrichedNerveMap_underlyingFunctor_comp _ _)))).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((sliceNerveMap_pairs_underlying (fullSubι T S) (fun _ => rfl)
      (imageAction (fullSubι T S)) fun _ _ _ _ _ => rfl).trans (congrArg (fun t => _ ≫ t)
        (sliceNerveMap_underlying_reindex (extensionPoint S) Sum.inr).symm)))).trans ?_)
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- A triple gives a map of slices of `B`. -/
noncomputable abbrev chosenToBase :
    EnrichedFunctor (NUpleSimplicialSpace.{u} n) (ChosenTriples F)
      (FamilyOver (slices (B := B) fun w : (fullSub T S).Obj => objMap F w)) :=
  Pairs.sndFunctor ((imageAction F).comp (chosenFst (S := S))) _

omit [Mono F] in
/-- On triples `F` is given by the maps of slices of `B`. -/
theorem chosenNerveMap_comp :
    chosenNerveMap F ≫ F = enrichedNerveMap (underlyingFunctor (n := n) (chosenToBase F)) ≫
      enrichedNerveMap (underlyingFunctor (reindexFunctor (n := n) (slices (B := B) fun x => x)
        fun w : (fullSub T S).Obj => objMap F w)) ≫
      enrichedNerveMap (underlyingCounit (n := n) (FamilyOver (slices (B := B) fun x => x))) ≫
        sliceNerveMap B fun x => x := by
  let M := Pairs.mapFunctor (imageAction F) (imageMap F) (chosenFst (S := S))
  have e₁ : enrichedNerveMap (underlyingFunctor (n := n)
      (Pairs.fstFunctor ((imageAction F).comp (chosenFst (S := S))) _)) ≫
        enrichedNerveMap (underlyingFunctor (n := n) (chosenFst (S := S))) =
      enrichedNerveMap (underlyingFunctor (n := n) M) ≫
        enrichedNerveMap (underlyingFunctor (Pairs.fstFunctor (imageAction F) (imageMap F))) :=
    (enrichedNerveMap_underlyingFunctor_comp _ _).symm.trans
      enrichedNerveMap_liftFunctor_fst.symm
  have e₂ : enrichedNerveMap (underlyingFunctor (n := n) M) ≫
      enrichedNerveMap (underlyingFunctor (Pairs.sndFunctor (imageAction F) (imageMap F))) =
      enrichedNerveMap (underlyingFunctor (n := n) (chosenToBase F)) :=
    enrichedNerveMap_liftFunctor_snd
      (C := FamilyOver (slices (B := fullSub T S) fun w : (fullSub T S).Obj => w))
      (L := chosenToBase F) rfl fun _ _ => HEq.rfl
  calc chosenNerveMap F ≫ F = (enrichedNerveMap (underlyingFunctor (n := n)
        (Pairs.fstFunctor ((imageAction F).comp (chosenFst (S := S))) _)) ≫
          enrichedNerveMap (underlyingFunctor (n := n) (chosenFst (S := S)))) ≫
        (enrichedNerveMap (underlyingCounit (n := n)
          (FamilyOver (slices (B := fullSub T S) fun w : (fullSub T S).Obj => w))) ≫
            sliceNerveMap (fullSub T S) fun w : (fullSub T S).Obj => w) ≫ F := by
        simp only [Category.assoc]
    _ = _ := (congrArg (· ≫ _) e₁).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (sliceNerveMap_pairs_underlying F (fun _ => rfl) (imageAction F)
          fun _ _ _ _ _ => rfl)).trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) e₂).trans (congrArg (fun t => _ ≫ t)
              (sliceNerveMap_underlying_reindex (B := B) (fun x => x)
                fun w : (fullSub T S).Obj => objMap F w).symm)))))

omit [Mono F] in
/-- The two ways from triples to the nerve of the family agree. -/
theorem chosenLift_snd :
    enrichedNerveMap (underlyingFunctor (n := n) (chosenLift F Q a η)) ≫
        enrichedNerveMap (underlyingFunctor (n := n)
          (Pairs.sndFunctor (extensionAction F) (extensionMap F Q a η))) ≫
        enrichedNerveMap (underlyingFunctor (reindexFunctor (n := n) (withSlices B Q)
          (extensionLabel F a))) =
      enrichedNerveMap (underlyingFunctor (n := n) (chosenToBase F)) ≫
        enrichedNerveMap (underlyingFunctor (reindexFunctor (n := n) (slices (B := B) fun x => x)
          fun w : (fullSub T S).Obj => objMap F w)) ≫
        enrichedNerveMap (underlyingFunctor
          (reindexFunctor (n := n) (withSlices B Q) Sum.inl)) := by
  let L : EnrichedFunctor (NUpleSimplicialSpace.{u} n) (ChosenTriples F)
      (FamilyOver fun l => withSlices B Q (extensionLabel F a l)) :=
    EnrichedFunctor.comp _ (chosenToBase F)
      (reindexFunctor (n := n) (fun l => withSlices B Q (extensionLabel F a l)) Sum.inr)
  have e : enrichedNerveMap (underlyingFunctor (n := n) (chosenLift F Q a η)) ≫
      enrichedNerveMap (underlyingFunctor (n := n)
        (Pairs.sndFunctor (extensionAction F) (extensionMap F Q a η))) =
      enrichedNerveMap (underlyingFunctor (n := n) L) :=
    enrichedNerveMap_liftFunctor_snd (C := FamilyOver (slices (B := T) (extensionPoint S)))
      (L := L) rfl fun _ _ => heq_of_eq (Category.comp_id _)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
  refine (enrichedNerveMap_underlyingFunctor_comp _ _).symm.trans (Eq.trans ?_
    ((enrichedNerveMap_underlyingFunctor_comp _ _).trans
      (congrArg (_ ≫ ·) (enrichedNerveMap_underlyingFunctor_comp _ _))))
  refine enrichedNerveMap_congr _ fun k l => Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (congrArg (underlyingSegal n).map (Category.assoc _ _ _)) k) l) f

include hT fT hB fB hP hη hηs

/-- **Extension through a family.** -/
theorem exists_extendThroughFamily {Y : NUpleSimplicialSpace.{u} (n + 1)}
    (hY : IsCompleteNFoldSegal Y) (fY : IsInjectivelyFibrant Y)
    (c : enrichedNerve (n := n) (Underlying (n := n) (FamilyOver (withSlices B Q))) ⟶ Y)
    (g : B ⟶ Y)
    (hg : SSet.π₀.mk (coherentNat.ofNatTrans ((enrichedNerveMap (underlyingCounit (n := n)
          (FamilyOver (slices (B := B) fun x => x))) ≫ sliceNerveMap B fun x => x) ≫ g)) =
        SSet.π₀.mk (coherentNat.ofNatTrans (enrichedNerveMap (underlyingFunctor
          (reindexFunctor (n := n) (withSlices B Q) Sum.inl)) ≫ c))) :
    ∃ ψ : T ⟶ Y, SSet.π₀.mk (coherentNat.ofNatTrans (fullSubι T S ≫ ψ)) =
        SSet.π₀.mk (coherentNat.ofNatTrans (F ≫ g)) ∧
      ∀ t, SSet.π₀.mk (objMap ψ t) = SSet.π₀.mk (objMap c
        (enrichedNerveObj (C := Underlying (n := n) (FamilyOver (withSlices B Q)))
          (Sum.inr (a t)))) := by
  let s := extensionMap F Q a η
  have : ∀ l, Mono (s l).left := mono_extensionMap F hη
  have hs := isWeakEquivalence_underlying_precomp_extensionMap F fB hP hηs
  have hPf : ∀ l, IsInjectiveFibration (withSlices B Q (extensionLabel F a l)).hom := fun l =>
    (hP _).isInjectiveFibration
  have kC := kanComplex_slices_hom (n := n) fT (extensionPoint S)
  have sC := isNFoldSegal_underlying_slices_hom fT hT.1 (extensionPoint S)
  let σT := enrichedNerveMap (underlyingCounit (n := n)
    (FamilyOver (slices (B := T) (extensionPoint S)))) ≫ sliceNerveMap T (extensionPoint S)
  let fstN := enrichedNerveMap (underlyingFunctor (n := n)
    (Pairs.fstFunctor (extensionAction F) s))
  let Ψ := enrichedNerveMap (underlyingFunctor (n := n)
      (Pairs.sndFunctor (extensionAction F) s)) ≫
    enrichedNerveMap (underlyingFunctor (reindexFunctor (n := n) (withSlices B Q)
      (extensionLabel F a))) ≫ c
  have hN := Pairs.isNFoldSegal_enrichedNerve (extensionAction F) s hPf fB kC sC hs
  have hπ : IsDwyerKanEquivalence (fstN ≫ σT) :=
    (Pairs.isDwyerKanEquivalence_fstFunctor (extensionAction F) s hPf fB kC
      hs).comp_of_isNFoldSegal (isDwyerKanEquivalence_sliceNerveMap (y := extensionPoint S) fT hT.1
        fun z => ⟨Sum.inl z, isEquivalentObj_self _ _⟩) hT.1
  obtain ⟨γ, hγ⟩ := (isWeakEquivalence_precomp_of_isDwyerKanEquivalence hπ hN hT.1
    hY).bijective_mapπ₀.2 (SSet.π₀.mk (coherentNat.ofNatTrans Ψ))
  obtain ⟨ψ, rfl⟩ := exists_ofNatTrans_eq fY γ
  rw [SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans] at hγ
  refine ⟨ψ, ?_, fun t => ?_⟩
  · obtain ⟨hN₂, hπW⟩ := isDwyerKanEquivalence_chosenNerveMap F hT fT hB fB
    have hW := isCompleteNFoldSegal_fullSub hT S
    refine (isWeakEquivalence_precomp_of_isDwyerKanEquivalence hπW hN₂ hW.1
      hY).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans,
      coherentNat.precomp_ofNatTrans]
    have key : ∀ {X₁ X₂ : NUpleSimplicialSpace.{u} (n + 1)} (h : X₁ ⟶ X₂)
        {f f' : X₂ ⟶ Y},
        SSet.π₀.mk (coherentNat.ofNatTrans f) = SSet.π₀.mk (coherentNat.ofNatTrans f') →
        SSet.π₀.mk (coherentNat.ofNatTrans (h ≫ f)) =
          SSet.π₀.mk (coherentNat.ofNatTrans (h ≫ f')) := fun h f f' e => by
      rw [← coherentNat.precomp_ofNatTrans, ← coherentNat.precomp_ofNatTrans,
        ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, e]
    have e₀ : enrichedNerveMap (underlyingFunctor (n := n) (chosenLift F Q a η)) ≫ fstN =
        enrichedNerveMap (underlyingFunctor (n := n) (chosenToPoints F)) :=
      enrichedNerveMap_liftFunctor_fst
    have l₁ : chosenNerveMap F ≫ fullSubι T S ≫ ψ =
        enrichedNerveMap (underlyingFunctor (n := n) (chosenLift F Q a η)) ≫
          (fstN ≫ σT) ≫ ψ := by
      rw [← Category.assoc, chosenNerveMap_fullSubι, ← e₀]
      simp only [σT, Category.assoc]
    have l₂ : chosenNerveMap F ≫ F ≫ g =
        enrichedNerveMap (underlyingFunctor (n := n) (chosenToBase F)) ≫
          enrichedNerveMap (underlyingFunctor (reindexFunctor (n := n)
            (slices (B := B) fun x => x) fun w : (fullSub T S).Obj => objMap F w)) ≫
          ((enrichedNerveMap (underlyingCounit (n := n)
            (FamilyOver (slices (B := B) fun x => x))) ≫ sliceNerveMap B fun x => x) ≫ g) := by
      rw [← Category.assoc, chosenNerveMap_comp]
      simp only [Category.assoc]
    have l₃ : enrichedNerveMap (underlyingFunctor (n := n) (chosenLift F Q a η)) ≫ Ψ =
        enrichedNerveMap (underlyingFunctor (n := n) (chosenToBase F)) ≫
          enrichedNerveMap (underlyingFunctor (reindexFunctor (n := n)
            (slices (B := B) fun x => x) fun w : (fullSub T S).Obj => objMap F w)) ≫
          enrichedNerveMap (underlyingFunctor
            (reindexFunctor (n := n) (withSlices B Q) Sum.inl)) ≫ c := by
      have h := congrArg (fun t => t ≫ c) (chosenLift_snd (Q := Q) (a := a) (η := η) F)
      simp only [Category.assoc] at h
      exact h
    exact (congrArg (fun t => SSet.π₀.mk (coherentNat.ofNatTrans t)) l₁).trans
      ((key _ hγ).trans ((congrArg (fun t => SSet.π₀.mk (coherentNat.ofNatTrans t)) l₃).trans
        ((key _ (key _ hg.symm)).trans
          (congrArg (fun t => SSet.π₀.mk (coherentNat.ofNatTrans t)) l₂).symm)))
  · have h := (congrArg SSet.π₀.mk (coherentNat.evalAt_ofNatTrans _ _ _)).symm.trans
      ((π₀_mk_evalAt_congr (enrichedNerveObj
        (C := Underlying (n := n) (Pairs (extensionAction F) s)) (Sum.inl t)) hγ).trans
          (congrArg SSet.π₀.mk (coherentNat.evalAt_ofNatTrans _ _ _)))
    refine Eq.trans ?_ (h.trans ?_)
    · exact congrArg (fun z => SSet.π₀.mk (objMap ψ z))
        ((congrArg (objMap σT) (objMap_enrichedNerveMap
            (underlyingFunctor (n := n) (Pairs.fstFunctor (extensionAction F) s))
            (Sum.inl t))).trans
          ((congrArg (objMap (sliceNerveMap T (extensionPoint S)))
            (objMap_enrichedNerveMap (underlyingCounit (n := n)
              (FamilyOver (slices (B := T) (extensionPoint S)))) (Sum.inl t))).trans
                (objMap_sliceNerveMap (B := T) (extensionPoint S) (Sum.inl t)))).symm
    · exact congrArg (fun z => SSet.π₀.mk (objMap c z))
        ((congrArg (objMap (enrichedNerveMap
          (underlyingFunctor (reindexFunctor (n := n) (withSlices B Q) (extensionLabel F a)))))
            (objMap_enrichedNerveMap (underlyingFunctor (n := n)
              (Pairs.sndFunctor (extensionAction F) s)) (Sum.inl t))).trans
                (objMap_enrichedNerveMap (underlyingFunctor (reindexFunctor (n := n)
                  (withSlices B Q) (extensionLabel F a))) (Sum.inl t)))

end HigherFusion.Condensation
