/-
A surface beside two discs stands for two labels, in the reading of an action.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachTwoData
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.ReadingElements
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.CollarTwice

/-!
# The surface beside two discs, read

In the reading of an action, beside two discs are the triples: multiplying the discs takes the
tensor product of the labels, attaching the first disc acts by the first label, and forgetting
the surface keeps the two labels.  So the surface beside two discs stands for two labels beside
an object of the module.

## Main definitions

* `FactorizationHomology.Bridge.tupleTwo`: two labels beside an object.
* `FactorizationHomology.Bridge.readingTwoElements`: the data of the surface beside two discs.

## Main results

* `FactorizationHomology.Bridge.isEquivalence_mulFst_prod'_two`: keeping the surface and keeping
  the two discs are together an equivalence.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
  PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

open Mfld2Op DiskFunctor

section Tuples

variable {k : Type w} [CommRing k] (A M : Pr.{w, w, w + 1} k)

/-- Three objects as an object of the product of the family of three. -/
abbrev tripleFunctor : M.carrier × A.carrier × A.carrier ⥤ (triple M A A).total :=
  Functor.pi' fun j => match j with
    | 0 => CategoryTheory.Prod.fst M.carrier (A.carrier × A.carrier)
    | 1 => CategoryTheory.Prod.snd M.carrier (A.carrier × A.carrier) ⋙
        CategoryTheory.Prod.fst A.carrier A.carrier
    | 2 => CategoryTheory.Prod.snd M.carrier (A.carrier × A.carrier) ⋙
        CategoryTheory.Prod.snd A.carrier A.carrier

theorem isEquivalence_tripleFunctor : (tripleFunctor A M).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (tripleFunctor A M)
    (Functor.prod' (tripleFst M A A) (Functor.prod' (tripleSnd M A A) (tripleThd M A A)))
    (Iso.refl _)
    (eqToIso (Functor.pi_ext _ _ fun j => by fin_cases j <;> rfl))).isEquivalence_functor

/-- Forgetting the first of three objects keeps the two labels. -/
theorem tripleFunctor_comp_tripleSndThd :
    tripleFunctor A M ⋙ Hom.functor (Hom.tripleSndThd M A A) =
      CategoryTheory.Prod.snd M.carrier (A.carrier × A.carrier) ⋙ labelPair A.carrier ⋙
        pairLabels A :=
  Functor.pi_ext _ _ fun j => by fin_cases j <;> rfl

variable [MonoidalCategory A.carrier]

/-- Multiplying the two labels beside an object. -/
theorem tripleFunctor_comp_actionTensorHom
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))) :
    tripleFunctor A M ⋙ Hom.functor (actionTensorHom A M hA) =
      ((𝟭 M.carrier).prod (tensor A.carrier)) ⋙ pairFunctor M A :=
  Functor.pi_ext _ _ fun j => by
    fin_cases j
    · rfl
    · exact CategoryTheory.Functor.ext (fun _ => rfl) fun p q f => by
        exact (MonoidalCategory.tensorHom_def f.2.1 f.2.2).symm.trans
          ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Two labels beside a given object. -/
abbrev tupleTwo (m : M.carrier) : A.carrier × A.carrier ⥤ (triple M A A).total :=
  CategoryTheory.Prod.sectR m (A.carrier × A.carrier) ⋙ tripleFunctor A M

theorem tupleTwo_comp_actionTensorHom (m : M.carrier)
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))) :
    tupleTwo A M m ⋙ Hom.functor (actionTensorHom A M hA) =
      tensor A.carrier ⋙ CategoryTheory.Prod.sectR m A.carrier ⋙ pairFunctor M A :=
  congrArg (CategoryTheory.Prod.sectR m (A.carrier × A.carrier) ⋙ ·)
    (tripleFunctor_comp_actionTensorHom A M hA)

omit [MonoidalCategory A.carrier] in
theorem tupleTwo_comp_tripleSndThd (m : M.carrier) :
    tupleTwo A M m ⋙ Hom.functor (Hom.tripleSndThd M A A) =
      labelPair A.carrier ⋙ pairLabels A :=
  congrArg (CategoryTheory.Prod.sectR m (A.carrier × A.carrier) ⋙ ·)
    (tripleFunctor_comp_tripleSndThd A M)

variable [MonoidalRightAction A.carrier M.carrier]

/-- Acting by the first label on a given object. -/
theorem tupleTwo_comp_actionLeftHom (m : M.carrier) (hM : IsCocontinuousMultilinear k
      (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip)) :
    tupleTwo A M m ⋙ Hom.functor (actionLeftHom A M hM) =
      ((CategoryTheory.Prod.fst A.carrier A.carrier ⋙
        (MonoidalRightAction.curriedAction A.carrier M.carrier).flip.obj m).prod'
          (CategoryTheory.Prod.snd A.carrier A.carrier)) ⋙ pairFunctor M A :=
  Functor.pi_ext _ _ fun j => by
    fin_cases j
    · refine CategoryTheory.Functor.ext (fun _ => rfl) fun p q f => ?_
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      change ((MonoidalRightAction.curriedAction A.carrier M.carrier).flip.map (𝟙 m)).app p.1 ≫
        ((MonoidalRightAction.curriedAction A.carrier M.carrier).flip.obj m).map f.1 = _
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      rfl
    · rfl

end Tuples

variable {k : Type w} [CommRing k] {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
  {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
  {A M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier] (hS : SendsAttachmentsTo 𝔽 c A M)

/-- The object of three beside two discs. -/
def tripleIn : M.carrier × A.carrier × A.carrier ⥤
    (familiesReading 𝔽).obj ⟨withTwoDisks S, trivial⟩ :=
  tripleFunctor A M ⋙ totalCast (readObj_withTwoDisks hS).symm

theorem isEquivalence_tripleIn : (tripleIn hS).IsEquivalence := by
  have := isEquivalence_tripleFunctor A M
  have := isEquivalence_totalCast (readObj_withTwoDisks hS).symm
  exact inferInstanceAs (tripleFunctor A M ⋙ totalCast _).IsEquivalence

/-- The object of two labels beside two discs. -/
def twoIn (m : M.carrier) :
    A.carrier × A.carrier ⥤ (familiesReading 𝔽).obj ⟨withTwoDisks S, trivial⟩ :=
  tupleTwo A M m ⋙ totalCast (readObj_withTwoDisks hS).symm

/-- Multiplying the discs takes the product. -/
def twoInMulIso (m : M.carrier) :
    twoIn hS m ⋙ (familiesReading 𝔽).app (X := ⟨withTwoDisks S, trivial⟩)
      (Y := ⟨withDisk S, trivial⟩) (attachMulHom S) ≅
    tensor A.carrier ⋙ CategoryTheory.Prod.sectR m A.carrier ⋙ pairIn hS :=
  castIn (arr_attachMulHom hS) (readObj_withTwoDisks hS) (readObj_withDisk hS)
    (tupleTwo_comp_actionTensorHom A M m hS.tensor)

/-- Attaching the first disc acts by the first label. -/
def twoInLeftIso (hc : Surface.IsProperAtEnd c) (m : M.carrier) :
    twoIn hS m ⋙ (familiesReading 𝔽).app (X := ⟨withTwoDisks S, trivial⟩)
      (Y := ⟨withDisk S, trivial⟩) (attachLeftHom c hc) ≅
    ((CategoryTheory.Prod.fst A.carrier A.carrier ⋙
      (MonoidalRightAction.curriedAction A.carrier M.carrier).flip.obj m).prod'
        (CategoryTheory.Prod.snd A.carrier A.carrier)) ⋙ pairIn hS :=
  castIn (arr_attachLeftHom hS hc) (readObj_withTwoDisks hS) (readObj_withDisk hS)
    (tupleTwo_comp_actionLeftHom A M m hS.act)

/-- Forgetting the surface keeps the two labels. -/
def twoInTwoIso (m : M.carrier) :
    twoIn hS m ⋙ (familiesReading 𝔽).app (X := ⟨withTwoDisks S, trivial⟩)
      (Y := ⟨Disk2Op.planes 2, trivial⟩) (forgetFirstHom S) ≅
    labelPair A.carrier ⋙ labelsIn hS :=
  castIn (arr_forgetFirstHom hS) (readObj_withTwoDisks hS) (readObj_planes_two hS)
    (tupleTwo_comp_tripleSndThd A M m)

variable (h𝔽 : 𝔽 ≫ PrOp.proj k = (Mfld2Op.{w + 1} false).2)
  {K : PlaneCoordinates (familiesReading 𝔽) A.carrier} (η₁ : K.one ≅ planeIn hS)
  (η₂ : K.mult 2 ≅ labelsIn hS) (hc : Surface.IsProperAtEnd c)

include h𝔽 η₂ in
/-- Keeping the surface and keeping the two discs are together an equivalence. -/
theorem isEquivalence_mulFst_prod'_two :
    (((familiesReading 𝔽).app (X := ⟨withTwoDisks S, trivial⟩) (Y := ⟨single S, trivial⟩)
      (attachMulHom S ≫ Fam.memberHom (withDisk S) 0)).prod' ((familiesReading 𝔽).app
        (X := ⟨withTwoDisks S, trivial⟩) (Y := K.planesObj 2) (forgetFirstHom S))).IsEquivalence := by
  obtain ⟨e₀⟩ := nonempty_fstIso hS h𝔽
  have := isEquivalence_tripleIn hS
  have h₂ : (labelPair A.carrier ⋙ K.mult 2).IsEquivalence := by
    have := isEquivalence_pairFunctor A A
    have := isEquivalence_totalCast (readObj_planes_two hS).symm
    have : (labelPair A.carrier ⋙ labelsIn hS).IsEquivalence := by
      have h : labelPair A.carrier ⋙ pairLabels A = pairFunctor A A :=
        Functor.pi_ext _ _ fun j => by fin_cases j <;> rfl
      have : (pairFunctor A A ⋙ totalCast (readObj_planes_two hS).symm).IsEquivalence :=
        @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (isEquivalence_pairFunctor A A)
          (isEquivalence_totalCast _)
      exact @Functor.isEquivalence_of_iso _ _ _ _ _ _
        (Functor.isoWhiskerRight (eqToIso h.symm) (totalCast (readObj_planes_two hS).symm)) this
    exact Functor.isEquivalence_of_iso (Functor.isoWhiskerLeft _ η₂.symm)
  have : ((surfaceEquiv hS).functor.prod (labelPair A.carrier ⋙ K.mult 2)).IsEquivalence :=
    ((surfaceEquiv hS).prod (labelPair A.carrier ⋙ K.mult 2).asEquivalence).isEquivalence_functor
  let im : tripleIn hS ⋙ (familiesReading 𝔽).app (X := ⟨withTwoDisks S, trivial⟩)
      (Y := ⟨withDisk S, trivial⟩) (attachMulHom S) ≅
      ((𝟭 M.carrier).prod (tensor A.carrier)) ⋙ pairIn hS :=
    castIn (arr_attachMulHom hS) (readObj_withTwoDisks hS) (readObj_withDisk hS)
      (tripleFunctor_comp_actionTensorHom A M hS.tensor)
  let i₀ : tripleIn hS ⋙ (familiesReading 𝔽).app (X := ⟨withTwoDisks S, trivial⟩)
      (Y := ⟨single S, trivial⟩) (attachMulHom S ≫ Fam.memberHom (withDisk S) 0) ≅
      CategoryTheory.Prod.fst M.carrier _ ⋙ (surfaceEquiv hS).functor :=
    Functor.isoWhiskerLeft _ ((familiesReading 𝔽).mapComp (D := ⟨withTwoDisks S, trivial⟩)
        (D' := ⟨withDisk S, trivial⟩) (D'' := ⟨single S, trivial⟩) _ _ _ rfl) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight im _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e₀
  let i₁ : tripleIn hS ⋙ (familiesReading 𝔽).app (X := ⟨withTwoDisks S, trivial⟩)
      (Y := K.planesObj 2) (forgetFirstHom S) ≅
      CategoryTheory.Prod.snd M.carrier _ ⋙ labelPair A.carrier ⋙ K.mult 2 :=
    castIn (arr_forgetFirstHom hS) (readObj_withTwoDisks hS) (readObj_planes_two hS)
        (tripleFunctor_comp_tripleSndThd A M) ≪≫
      Functor.isoWhiskerLeft (CategoryTheory.Prod.snd M.carrier _)
        (Functor.isoWhiskerLeft _ η₂.symm)
  let i : tripleIn hS ⋙ ((familiesReading 𝔽).app (X := ⟨withTwoDisks S, trivial⟩)
      (Y := ⟨single S, trivial⟩) (attachMulHom S ≫ Fam.memberHom (withDisk S) 0)).prod'
      ((familiesReading 𝔽).app (X := ⟨withTwoDisks S, trivial⟩) (Y := K.planesObj 2)
        (forgetFirstHom S)) ≅ (surfaceEquiv hS).functor.prod (labelPair A.carrier ⋙ K.mult 2) :=
    NatIso.ofComponents (fun p => Iso.prod (i₀.app p) (i₁.app p))
      fun f => Prod.ext (i₀.hom.naturality f) (i₁.hom.naturality f)
  have := Functor.isEquivalence_of_iso i.symm
  exact Functor.isEquivalence_of_comp_left (tripleIn hS) _

/-- The surface beside two discs stands for two labels beside a given object. -/
def readingTwoElements (m : M.carrier) : TwoDiscElements (readingElements hS h𝔽 η₁ hc) m
    (⟨withTwoDisks S, trivial⟩ : {D // IsFamily.{w} D}) where
  mulBase := attachMulHom S
  leftBase := attachLeftHom c hc
  twoBase := forgetFirstHom S
  value := twoIn hS m
  mulIso := twoInMulIso hS m
  leftIso := twoInLeftIso hS hc m
  twoIso := twoInTwoIso hS m ≪≫ Functor.isoWhiskerLeft _ η₂.symm
  base_ext f g h₀ h₁ := withTwoDisks_hom_ext f g h₀ h₁
  exists_map {p q} a b := by
    have := isEquivalence_mulFst_prod'_two hS h𝔽 η₂
    let P := ((familiesReading 𝔽).app (X := ⟨withTwoDisks S, trivial⟩) (Y := ⟨single S, trivial⟩)
      (attachMulHom S ≫ Fam.memberHom (withDisk S) 0)).prod' ((familiesReading 𝔽).app
        (X := ⟨withTwoDisks S, trivial⟩) (Y := K.planesObj 2) (forgetFirstHom S))
    have h : P.map (P.preimage (X := p) (Y := q) (a, b)) = (a, b) := P.map_preimage _
    exact ⟨P.preimage (X := p) (Y := q) (a, b), congrArg Prod.fst h, congrArg Prod.snd h⟩
  map_ext {p q} φ ψ h₁ h₂ := by
    have := isEquivalence_mulFst_prod'_two hS h𝔽 η₂
    exact (((familiesReading 𝔽).app (X := ⟨withTwoDisks S, trivial⟩) (Y := ⟨single S, trivial⟩)
      (attachMulHom S ≫ Fam.memberHom (withDisk S) 0)).prod' ((familiesReading 𝔽).app
        (X := ⟨withTwoDisks S, trivial⟩) (Y := K.planesObj 2) (forgetFirstHom S))).map_injective
      (Prod.ext h₁ h₂)

end FactorizationHomology.Bridge

end
