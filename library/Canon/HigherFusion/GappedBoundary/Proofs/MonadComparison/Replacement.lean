/-
Passing to an injectively fibrant space without changing coherent maps or compositions.
-/
import Canon.HigherFusion.Condensation.Proofs.Existence.Models
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.GeneratingObject
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.StrictReading
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.Main
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# An injectively fibrant model of a space of three-fold type

A complete fold Segal space maps by levelwise weak equivalences to an injectively fibrant one.
There a class of coherent maps is the class of a strict map, compatibly with restriction of
shapes, and no two classes are identified. A levelwise weak equivalence is an equivalence on
arrows and on arrows between arrows, and whiskering followed by composition with a fixed arrow
commutes with it, so that this composite is fully faithful, or an equivalence, on one side when
it is so on the other.

## Main definitions

* `HigherFusion.fibrantModel`, `HigherFusion.toFibrantModel`: the space and the map.
* `HigherFusion.whiskerFstMapIso`, `HigherFusion.whiskerActionMapIso`: the two squares.

## Main results

* `HigherFusion.exists_π₀_mk_ofNatTrans_eq`, `π₀_mk_precomp_eq`, `π₀_mk_eq_of_postcomp_eq`
* `HigherFusion.isEquivalence_map_homSpaceMap`, `isEquivalence_map_homSpaceMap₂`
* `HigherFusion.fullyFaithful_whiskerAction_iff`, `isEquivalence_whiskerAction_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

section Span

variable {n : ℕ} {P A B D P' A' B' D' : NUpleSimplicialSpace.{0} (n + 2)} {α : P ⟶ A}
  {β : P ⟶ B} {γ : P ⟶ D} {α' : P' ⟶ A'} {β' : P' ⟶ B'} {γ' : P' ⟶ D'} {q : P ⟶ P'}
  {fA : A ⟶ A'} {fB : B ⟶ B'} {fD : D ⟶ D'}

variable {a a' : A.Obj} {b b' : B.Obj} {d d' : D.Obj}

/-- Composition of arrows along spans is natural in maps of spans. -/
def arrowCompMapIso (h : IsPairSpan α β) (h' : IsPairSpan α' β') (eα : q ≫ α' = α ≫ fA)
    (eβ : q ≫ β' = β ≫ fB) (eγ : q ≫ γ' = γ ≫ fD) (τ : SpanPoint α β γ a b d)
    (τ' : SpanPoint α β γ a' b' d') (σ : SpanPoint α' β' γ' (objMap fA a) (objMap fB b)
      (objMap fD d)) (σ' : SpanPoint α' β' γ' (objMap fA a') (objMap fB b') (objMap fD d'))
    (hσ : σ.pt = objMap q τ.pt) (hσ' : σ'.pt = objMap q τ'.pt) :
    (hoCat.map (homSpaceMap fA a a')).prod (hoCat.map (homSpaceMap fB b b')) ⋙
        arrowComp h' σ σ' ≅
      arrowComp h τ τ' ⋙ hoCat.map (homSpaceMap fD d d') := by
  obtain ⟨s, hs₁, hs₂, hs₃⟩ := σ
  obtain ⟨s', hs₁', hs₂', hs₃'⟩ := σ'
  subst hσ hσ'
  have := (isPairSpan_homSpaceMapOfEq h τ.fst_eq τ'.fst_eq τ.snd_eq τ'.snd_eq).isEquivalence
  exact spanMapIso (spanCompIso _ _) (spanCompIso _ _) (hoCat.map (homSpaceMap q τ.pt τ'.pt))
    (hoMapIso (homSpaceMapOfEq_square eα.symm τ.fst_eq τ'.fst_eq rfl rfl rfl rfl hs₁
      hs₁'))
    (hoMapIso (homSpaceMapOfEq_square eβ.symm τ.snd_eq τ'.snd_eq rfl rfl rfl rfl hs₂
      hs₂'))
    (hoMapIso (homSpaceMapOfEq_square eγ.symm τ.third_eq τ'.third_eq rfl rfl rfl rfl hs₃
      hs₃'))

end Span

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X)
  (hX' : IsCompleteNFoldSegal X') (F : X ⟶ X')

section Squares

variable {x y z : X.Obj} {a a' : (X.homSpace x y).Obj} {b b' : (X.homSpace y z).Obj}
  {d d' : (X.homSpace x z).Obj}

/-- The image of a composable pair. -/
abbrev pointImage (τ : (arrowSpan hX x y z).Point a b d) :
    (arrowSpan hX' (objMap F x) (objMap F y) (objMap F z)).Point (objMap (homSpaceMap F x y) a)
      (objMap (homSpaceMap F y z) b) (objMap (homSpaceMap F x z) d) :=
  readPoint hX' F τ.pt τ.fst_eq τ.snd_eq τ.third_eq

/-- Composition of arrows between arrows is natural in a map. -/
def compMapIso₂ (τ : (arrowSpan hX x y z).Point a b d)
    (τ' : (arrowSpan hX x y z).Point a' b' d') :
    (hoCat.map (homSpaceMap (homSpaceMap F x y) a a')).prod
          (hoCat.map (homSpaceMap (homSpaceMap F y z) b b')) ⋙
        (arrowSpan hX' _ _ _).comp (pointImage hX hX' F τ) (pointImage hX hX' F τ') ≅
      (arrowSpan hX x y z).comp τ τ' ⋙
        hoCat.map (homSpaceMap (homSpaceMap F x z) d d') :=
  arrowCompMapIso _ _ (compSpaceMap_comp_compFirst F x y z) (compSpaceMap_comp_compSecond F x y z)
    (compSpaceMap_comp_compComposite F x y z) τ τ' _ _ rfl rfl

/-- Whiskering is natural in a map. -/
def whiskerFstMapIso (τ : (arrowSpan hX x y z).Point a b d)
    (τ' : (arrowSpan hX x y z).Point a' b' d') (k : hoCat ((X.homSpace x y).homSpace a a')) :
    (arrowSpan hX x y z).whiskerFst τ τ' k ⋙
        hoCat.map (homSpaceMap (homSpaceMap F x z) d d') ≅
      hoCat.map (homSpaceMap (homSpaceMap F y z) b b') ⋙
        (arrowSpan hX' _ _ _).whiskerFst (pointImage hX hX' F τ) (pointImage hX hX' F τ')
          ((hoCat.map (homSpaceMap (homSpaceMap F x y) a a')).obj k) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (compMapIso₂ hX hX' F τ τ').symm ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg ((arrowSpan hX' _ _ _).comp _ _).map
        (Prod.ext ((hoCat.map (homSpaceMap (homSpaceMap F x y) a a')).map_id k) rfl)

/-- Whiskering followed by composition with a fixed arrow is natural in a map. -/
def whiskerActionMapIso (τ : (arrowSpan hX x y z).Point a b d)
    (τ' : (arrowSpan hX x y z).Point a' b' d') (k : hoCat ((X.homSpace x y).homSpace a a'))
    {c : (X.homSpace x z).Obj} (e : hoCat ((X.homSpace x z).homSpace d' c)) :
    ((arrowSpan hX x y z).whiskerFst τ τ' k ⋙
          compRight (isCompleteNFoldSegal_homSpace hX x z) d e) ⋙
        hoCat.map (homSpaceMap (homSpaceMap F x z) d c) ≅
      hoCat.map (homSpaceMap (homSpaceMap F y z) b b') ⋙
        (arrowSpan hX' _ _ _).whiskerFst (pointImage hX hX' F τ) (pointImage hX hX' F τ')
            ((hoCat.map (homSpaceMap (homSpaceMap F x y) a a')).obj k) ⋙
          compRight (isCompleteNFoldSegal_homSpace hX' _ _) _
            ((hoCat.map (homSpaceMap (homSpaceMap F x z) d' c)).obj e) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (compRightMapIso _ _ _ d e) ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (whiskerFstMapIso hX hX' F τ τ' k) _ ≪≫ Functor.associator _ _ _

end Squares

section Equivalences

variable (hF : ∀ K, IsWeakEquivalence (F.app K))
include hX hX' hF

/-- A levelwise weak equivalence is an equivalence on arrows. -/
theorem isEquivalence_map_homSpaceMap (x y : X.Obj) :
    (hoCat.map (homSpaceMap F x y)).IsEquivalence :=
  have h := (isCompleteNFoldSegal_homSpace hX x y).1
  have h' := (isCompleteNFoldSegal_homSpace hX' (objMap F x) (objMap F y)).1
  HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal h h' _
    (SplitColimits.isDwyerKanEquivalence_of_levels _ h.kanComplex_level h'.kanComplex_level
      (isWeakEquivalence_homSpaceMapOfEq_app F rfl rfl hX.1.kanComplex_level
        hX'.1.kanComplex_level hF))

/-- A levelwise weak equivalence is an equivalence on arrows between arrows. -/
theorem isEquivalence_map_homSpaceMap₂ (x y : X.Obj) (a a' : (X.homSpace x y).Obj) :
    (hoCat.map (homSpaceMap (homSpaceMap F x y) a a')).IsEquivalence := by
  have h₁ := isCompleteNFoldSegal_homSpace hX x y
  have h₁' := isCompleteNFoldSegal_homSpace hX' (objMap F x) (objMap F y)
  have h := (isCompleteNFoldSegal_homSpace h₁ a a').1
  have h' := (isCompleteNFoldSegal_homSpace h₁' (objMap (homSpaceMap F x y) a)
    (objMap (homSpaceMap F x y) a')).1
  exact HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal h h' _
    (SplitColimits.isDwyerKanEquivalence_of_levels _ h.kanComplex_level h'.kanComplex_level fun K =>
      isWeakEquivalence_homSpaceMapOfEq_app _ rfl rfl h₁.1.kanComplex_level h₁'.1.kanComplex_level
        (isWeakEquivalence_homSpaceMapOfEq_app F rfl rfl hX.1.kanComplex_level
          hX'.1.kanComplex_level hF) K)

variable {x y z : X.Obj} {a a' : (X.homSpace x y).Obj} {b b' : (X.homSpace y z).Obj}
  {d d' : (X.homSpace x z).Obj} (τ : (arrowSpan hX x y z).Point a b d)
  (τ' : (arrowSpan hX x y z).Point a' b' d') (k : hoCat ((X.homSpace x y).homSpace a a'))
  {c : (X.homSpace x z).Obj} (e : hoCat ((X.homSpace x z).homSpace d' c))

/-- Whiskering then composing is fully faithful before a levelwise weak equivalence exactly when
it is so after it. -/
theorem fullyFaithful_whiskerAction_iff :
    ((((arrowSpan hX x y z).whiskerFst τ τ' k ⋙
            compRight (isCompleteNFoldSegal_homSpace hX x z) d e)).Full ∧
        (((arrowSpan hX x y z).whiskerFst τ τ' k ⋙
            compRight (isCompleteNFoldSegal_homSpace hX x z) d e)).Faithful) ↔
      (((arrowSpan hX' _ _ _).whiskerFst (pointImage hX hX' F τ) (pointImage hX hX' F τ')
            ((hoCat.map (homSpaceMap (homSpaceMap F x y) a a')).obj k) ⋙
          compRight (isCompleteNFoldSegal_homSpace hX' _ _) _
            ((hoCat.map (homSpaceMap (homSpaceMap F x z) d' c)).obj e)).Full ∧
        ((arrowSpan hX' _ _ _).whiskerFst (pointImage hX hX' F τ) (pointImage hX hX' F τ')
            ((hoCat.map (homSpaceMap (homSpaceMap F x y) a a')).obj k) ⋙
          compRight (isCompleteNFoldSegal_homSpace hX' _ _) _
            ((hoCat.map (homSpaceMap (homSpaceMap F x z) d' c)).obj e)).Faithful) :=
  have := isEquivalence_map_homSpaceMap₂ hX hX' F hF y z b b'
  have := isEquivalence_map_homSpaceMap₂ hX hX' F hF x z d c
  fullyFaithful_iff_of_square _ _ (whiskerActionMapIso hX hX' F τ τ' k e)

/-- Whiskering then composing is an equivalence before a levelwise weak equivalence exactly when
it is one after it. -/
theorem isEquivalence_whiskerAction_iff :
    ((arrowSpan hX x y z).whiskerFst τ τ' k ⋙
        compRight (isCompleteNFoldSegal_homSpace hX x z) d e).IsEquivalence ↔
      ((arrowSpan hX' _ _ _).whiskerFst (pointImage hX hX' F τ) (pointImage hX hX' F τ')
          ((hoCat.map (homSpaceMap (homSpaceMap F x y) a a')).obj k) ⋙
        compRight (isCompleteNFoldSegal_homSpace hX' _ _) _
          ((hoCat.map (homSpaceMap (homSpaceMap F x z) d' c)).obj e)).IsEquivalence := by
  have := isEquivalence_map_homSpaceMap₂ hX hX' F hF y z b b'
  have := isEquivalence_map_homSpaceMap₂ hX hX' F hF x z d c
  let i := whiskerActionMapIso hX hX' F τ τ' k e
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · have := Functor.isEquivalence_of_iso i
    exact Functor.isEquivalence_of_comp_left (hoCat.map (homSpaceMap (homSpaceMap F y z) b b')) _
  · have := Functor.isEquivalence_of_iso i.symm
    exact Functor.isEquivalence_of_comp_right _
      (hoCat.map (homSpaceMap (homSpaceMap F x z) d c))

end Equivalences

section Model

variable {m : ℕ} {Y : NUpleSimplicialSpace.{0} m}

/-- The injectively fibrant space under a given one. -/
abbrev fibrantModel (Y : NUpleSimplicialSpace.{0} m) : NUpleSimplicialSpace.{0} m :=
  Canon.InjectiveReplacement.obj Y

/-- The map into the injectively fibrant space. -/
abbrev toFibrantModel (Y : NUpleSimplicialSpace.{0} m) : Y ⟶ fibrantModel Y :=
  Canon.InjectiveReplacement.unit Y

/-- The map into the injectively fibrant space is a levelwise weak equivalence. -/
theorem isWeakEquivalence_toFibrantModel (Y : NUpleSimplicialSpace.{0} m)
    (K : (Fin m → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((toFibrantModel Y).app K) :=
  (Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y K)

variable (hY : IsCompleteNFoldSegal Y)
include hY

/-- The fibrant space is injectively fibrant. -/
theorem isInjectivelyFibrant_fibrantModel : Canon.IsInjectivelyFibrant (fibrantModel Y) :=
  Canon.InjectiveReplacement.isInjectivelyFibrant fun K => hY.2.1 K.unop

/-- The fibrant space is complete. -/
theorem isCompleteNFoldSegal_fibrantModel : IsCompleteNFoldSegal (fibrantModel Y) :=
  (isCompleteNFoldSegal_iff_of_levelwise (toFibrantModel Y) (fun K => hY.2.1 K.unop)
    (isInjectivelyFibrant_fibrantModel hY).kanComplex_obj
    (isWeakEquivalence_toFibrantModel Y)).1 hY

/-- **A coherent map is strict in the fibrant space.** -/
theorem exists_π₀_mk_ofNatTrans_eq {S : NUpleSimplicialSpace.{0} m} (a : CoherentMap S Y) :
    ∃ μ : S ⟶ fibrantModel Y, SSet.π₀.mk (coherentNat.ofNatTrans μ) =
      SSet.π₀.mk ((coherentNat.postcomp S (toFibrantModel Y)).app (op ⦋0⦌) a) :=
  Condensation.exists_ofNatTrans_eq (isInjectivelyFibrant_fibrantModel hY) _

omit hY in
/-- The restriction of a strict representative represents the restriction. -/
theorem π₀_mk_precomp_eq {S S' : NUpleSimplicialSpace.{0} m} (i : S' ⟶ S) (a : CoherentMap S Y)
    {Z : NUpleSimplicialSpace.{0} m} {w : Y ⟶ Z} {μ : S ⟶ Z}
    (h : SSet.π₀.mk (coherentNat.ofNatTrans μ) =
      SSet.π₀.mk ((coherentNat.postcomp S w).app (op ⦋0⦌) a)) :
    SSet.π₀.mk (coherentNat.ofNatTrans (i ≫ μ)) =
      SSet.π₀.mk ((coherentNat.postcomp S' w).app (op ⦋0⦌)
        ((coherentNat.precomp i Y).app (op ⦋0⦌) a)) := by
  have h' := congrArg (SSet.mapπ₀ (coherentNat.precomp i Z)) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans] at h'
  exact h'.trans (congrArg (fun t => SSet.π₀.mk (t.app (op ⦋0⦌) a))
    (coherentNat.precomp_postcomp i w))

/-- **No two classes of coherent maps are identified.** -/
theorem π₀_mk_eq_of_postcomp_eq {S : NUpleSimplicialSpace.{0} m} {a b : CoherentMap S Y}
    (h : SSet.π₀.mk ((coherentNat.postcomp S (toFibrantModel Y)).app (op ⦋0⦌) a) =
      SSet.π₀.mk ((coherentNat.postcomp S (toFibrantModel Y)).app (op ⦋0⦌) b)) :
    SSet.π₀.mk a = SSet.π₀.mk b :=
  (Bridge.isWeakEquivalence_postcomp S (isWeakEquivalence_toFibrantModel Y)
    (fun K => hY.2.1 K.unop)
      (isInjectivelyFibrant_fibrantModel hY).kanComplex_obj).bijective_mapπ₀.1
    ((SSet.mapπ₀_mk _ _).trans (h.trans (SSet.mapπ₀_mk _ _).symm))

/-- Two coherent maps with one strict representative are in one class. -/
theorem π₀_mk_eq_of_ofNatTrans_eq {S : NUpleSimplicialSpace.{0} m} {a b : CoherentMap S Y}
    {μ ν : S ⟶ fibrantModel Y}
    (ha : SSet.π₀.mk (coherentNat.ofNatTrans μ) =
      SSet.π₀.mk ((coherentNat.postcomp S (toFibrantModel Y)).app (op ⦋0⦌) a))
    (hb : SSet.π₀.mk (coherentNat.ofNatTrans ν) =
      SSet.π₀.mk ((coherentNat.postcomp S (toFibrantModel Y)).app (op ⦋0⦌) b))
    (h : SSet.π₀.mk (coherentNat.ofNatTrans μ) = SSet.π₀.mk (coherentNat.ofNatTrans ν)) :
    SSet.π₀.mk a = SSet.π₀.mk b :=
  π₀_mk_eq_of_postcomp_eq hY (ha.symm.trans (h.trans hb))

end Model

end HigherFusion

end
