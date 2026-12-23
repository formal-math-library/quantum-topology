import Canon.AlgebraicGeometry.IndCoh.TStructure
import Canon.Lemmas.ComplementaryLemmas.DerivedCategory.OriginOfLine
import Canon.Lemmas.ComplementaryLemmas.IndCoh.CompactComplexes
import Canon.Lemmas.ComplementaryLemmas.IndCoh.ReflectsObjects
import Canon.Lemmas.ComplementaryLemmas.StableBridge.DerivedAdjoints
import Canon.Lemmas.ComplementaryLemmas.StableBridge.TStructures
import Canon.Lemmas.InfinityCat.AdjunctionOp
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.PrLDuality.RightFamilies
import Canon.Lemmas.InfinityCat.TwoCellComponents
import Mathlib.AlgebraicGeometry.Scheme

/-!
# Ind-coherent sheaves on a line and its origin

The theory of ind-coherent sheaves on the inclusion `i` of the origin in the affine line over `ℚ`.
Both are regular, so ind-coherent sheaves are quasi-coherent, that is, complexes of modules over `ℚ`
and over `ℚ[X]`.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat
open InfinityCat.DerivedHo EnrichedDGCategory FurtherNotions.StableExample
  FurtherTheory.DerivedInfinityCategory
open Polynomial
open ComplementaryLemmas.OriginOfLine (toPoint)

noncomputable section

namespace ComplementaryLemmas.IndCohTheory.OriginOfLine

attribute [local instance] HasDerivedCategory.standard

/-- A functor with adjoints on both sides is continuous and exact. -/
theorem isContinuousExact_of_adjunctions {C D : SSet.QCat.{1}} {F H : C ⟶ D} {G : D ⟶ C}
    (a : InfinityCat.Adjunction F G) (b : InfinityCat.Adjunction G H) :
    IsContinuousExact.{0} G.hom :=
  ⟨fun _ _ _ _ hc => a.op.mapsToColimit hc, fun _ _ _ _ hc => b.mapsToColimit hc⟩

/-- The identity is adjoint to itself. -/
theorem nonempty_adjunction_id (C : SSet.QCat.{1}) :
    Nonempty (InfinityCat.Adjunction (𝟙 C) (𝟙 C)) :=
  (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨Bicategory.Adjunction.id C⟩

/-- The identity is continuous and exact. -/
theorem isContinuousExact_id (C : SSet.QCat.{1}) : IsContinuousExact.{0} (𝟙 C.obj) :=
  isContinuousExact_of_adjunctions (G := 𝟙 C) (nonempty_adjunction_id C).some
    (nonempty_adjunction_id C).some

/-- Functors that compose to the identity do so on homotopy categories. -/
theorem nonempty_functor_comp_iso {C D : SSet.QCat.{1}} {F : C ⟶ D} {G : D ⟶ C}
    (i : F ≫ G ≅ 𝟙 C) : Nonempty (HoCat.functor F ⋙ HoCat.functor G ≅ 𝟭 _) := by
  have := C.property
  obtain ⟨e⟩ := (areNaturallyEquivalent_of_isIso i.hom (hm := i.isIso_hom)).nonempty_iso_hoFunctor
  exact ⟨(eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp F.hom G.hom))).symm ≪≫ e ≪≫
    eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_id C.obj))⟩

/-- Complexes of modules over a ring. -/
abbrev complexes (R : Type) [Ring R] : SSet.QCat.{1} := derivedQCat (ModuleCat.{0} R)

instance isEquivalence_toDerived_moduleCat (R : Type) [Ring R] :
    (toDerived (ModuleCat.{0} R)).IsEquivalence := isEquivalence_toDerived.{_, 0}

/-- `i^!`: maps out of the functions on the origin. -/
def shriek : complexes ℚ[X] ⟶ complexes ℚ :=
  ObjectProperty.homMk (derivedFunctor (ModuleCat.restrictCoextendScalarsAdj toPoint))

/-- `i^!` has a left adjoint, restriction of scalars on derived categories. -/
theorem exists_push : ∃ P : complexes ℚ ⟶ complexes ℚ[X],
    Nonempty (InfinityCat.Adjunction P shriek) ∧
      Nonempty (HoCat.functor P ⋙ toDerived (ModuleCat.{0} ℚ[X]) ≅
        toDerived (ModuleCat.{0} ℚ) ⋙ ComplementaryLemmas.OriginOfLine.push) :=
  exists_adjunction_derivedFunctor.{_, _, 0} (ModuleCat.restrictCoextendScalarsAdj toPoint)

/-- `i_*`: restriction of scalars. -/
def push : complexes ℚ ⟶ complexes ℚ[X] := exists_push.choose

/-- Restriction of scalars has a left adjoint. -/
theorem exists_pull : ∃ P : complexes ℚ[X] ⟶ complexes ℚ,
    Nonempty (InfinityCat.Adjunction P push) :=
  have : ((ModuleCat.restrictScalars toPoint).mapDerivedCategory).IsRightAdjoint :=
    ComplementaryLemmas.OriginOfLine.isRightAdjoint_push
  exists_adjunction_of_mapDerivedCategory.{_, _, 0} exists_push.choose_spec.2.some
    exists_push.choose_spec.1.some

/-- `i^*`: the fibre at the origin. -/
def pull : complexes ℚ[X] ⟶ complexes ℚ := exists_pull.choose

/-- `i_*` is not full: `Ext¹(ℚ, ℚ)` is zero over `ℚ`, but not over `ℚ[X]`. -/
theorem not_full_push : ¬ (HoCat.functor push).Full := fun h => by
  obtain ⟨e⟩ := exists_push.choose_spec.2
  let E := toDerived (ModuleCat.{0} ℚ)
  have : (E ⋙ ComplementaryLemmas.OriginOfLine.push).Full :=
    have : (HoCat.functor exists_push.choose).Full := h
    .of_iso e
  have : ((E.inv ⋙ E) ⋙ ComplementaryLemmas.OriginOfLine.push).Full :=
    Functor.Full.comp E.inv (E ⋙ ComplementaryLemmas.OriginOfLine.push)
  exact ComplementaryLemmas.OriginOfLine.not_full_push
    (.of_iso (F := (E.inv ⋙ E) ⋙ ComplementaryLemmas.OriginOfLine.push)
      (Functor.isoWhiskerRight E.asEquivalence.counitIso ComplementaryLemmas.OriginOfLine.push))

/-- `i_*` is not fully faithful. -/
theorem not_isFullyFaithful_push : ¬ InfinityCat.IsFullyFaithful push.hom := fun h =>
  not_full_push ⟨fun {X Y} f => by
    have := (complexes ℚ).property
    have := (complexes ℚ[X]).property
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    exact (MappingClass.bijective_map_of_isHomotopyEquivalence push.hom
      (isFullyFaithful_iff.1 h x y)).2 f⟩

/-- `i^* i_*` is not the identity, for any right adjoint `i_*` of `i^*`. -/
theorem isEmpty_comp_pull {r : complexes ℚ ⟶ complexes ℚ[X]} (a : Bicategory.Adjunction pull r) :
    IsEmpty (r ≫ pull ≅ 𝟙 (complexes ℚ)) := ⟨fun i => by
  obtain ⟨e⟩ := nonempty_functor_comp_iso i
  have b := TwoCells.homotopyAdjunction a
  have : (HoCat.functor r).Full := (b.fullyFaithfulROfCompIsoId e).full
  exact not_full_push (.of_iso
    (b.rightAdjointUniq exists_pull.choose_spec.some.homotopyCategoryAdjunction))⟩

/-- `i^! i_*` is not the identity. -/
theorem isEmpty_push_shriek : IsEmpty (push ≫ shriek ≅ 𝟙 (complexes ℚ)) := ⟨fun i => by
  obtain ⟨e⟩ := nonempty_functor_comp_iso i
  exact not_full_push
    (exists_push.choose_spec.1.some.homotopyCategoryAdjunction.fullyFaithfulLOfCompIsoId e).full⟩

/-- The sheaves on the origin `0` and the line `1`, with the functors of the inclusion. -/
abbrev data : IndCohTheoryData.{1} (Fin 2) where
  qcoh := (ComposableArrows.mk₁ pull.hom.op).leftOp
  quasicategory_qcoh
    | 0 => (complexes ℚ).property
    | 1 => (complexes ℚ[X]).property
  t
    | 0 => tStructure (isTStructure_derived ℚ)
    | 1 => tStructure (isTStructure_derived ℚ[X])
  indCoh := (ComposableArrows.mk₁ shriek.hom.op).leftOp
  quasicategory_indCoh
    | 0 => (complexes ℚ).property
    | 1 => (complexes ℚ[X]).property
  indCohPush := ComposableArrows.mk₁ push.hom
  indCohPush_obj
    | 0 => rfl
    | 1 => rfl
  Ψ
    | 0 => 𝟙 _
    | 1 => 𝟙 _

/-- Compact complexes are bounded below. -/
theorem plus_of_isCompactObject (R : Type) [Ring R] [IsNoetherianRing R]
    {G : (complexes R).obj _⦋0⦌} (hG : IsCompactObject.{0} G) :
    (tStructure (isTStructure_derived R)).plus G := by
  obtain ⟨n, hn⟩ := exists_mem_coconnectiveUpTo_of_isCardinalCompact hG
  exact ⟨n, show G ∈ coconnectiveUpTo _ _ (-(-n)) by rwa [neg_neg]⟩

/-- Full subcategories are fully faithful. -/
theorem isFullyFaithful_ι {C : SSet.{1}} [Quasicategory C] (P : Set (C _⦋0⦌)) :
    InfinityCat.IsFullyFaithful ((InfinityCat.fullSubcomplex C P).ι ≫ 𝟙 C) :=
  (congrArg InfinityCat.IsFullyFaithful (Category.comp_id _)).mpr
    (isFullyFaithful_fullSubcomplex_ι (X := C) _)

/-- The complexes in degrees at least `n`. -/
theorem ge_iff {R : Type} [Ring R] (n : ℤ) (x : (complexes R).obj _⦋0⦌) :
    (tStructure (isTStructure_derived R)).ge n x ↔
      ((toDerived (ModuleCat.{0} R)).obj (Truncated.HomotopyCategory.mk x)).IsGE n :=
  (RightCompleteness.mem_coconnectiveUpTo_iff (hasConeCofibres_derived _)
    (isStableCategory_derivedInfinityCategory _) _ _).trans
      ((DerivedCategory.isGE_Q_obj_iff _ _).symm.trans
        ⟨fun _ => DerivedCategory.TStructure.t.isGE_of_iso (toDerivedObjIso x).symm n,
          fun _ => DerivedCategory.TStructure.t.isGE_of_iso (toDerivedObjIso x) n⟩)

/-- The complexes in degrees at most `n`. -/
theorem le_iff {R : Type} [Ring R] (n : ℤ) (x : (complexes R).obj _⦋0⦌) :
    (tStructure (isTStructure_derived R)).le n x ↔
      ((toDerived (ModuleCat.{0} R)).obj (Truncated.HomotopyCategory.mk x)).IsLE n :=
  (RightCompleteness.mem_connectiveFrom_iff (hasConeCofibres_derived _)
    (isStableCategory_derivedInfinityCategory _) _ _).trans
      ((DerivedCategory.isLE_Q_obj_iff _ _).symm.trans
        ⟨fun _ => DerivedCategory.TStructure.t.isLE_of_iso (toDerivedObjIso x).symm n,
          fun _ => DerivedCategory.TStructure.t.isLE_of_iso (toDerivedObjIso x) n⟩)

/-- `i_*` is left exact for the t-structures. -/
theorem ge_push (n : ℤ) {x : (complexes ℚ).obj _⦋0⦌}
    (hx : (tStructure (isTStructure_derived ℚ)).ge n x) :
    (tStructure (isTStructure_derived ℚ[X])).ge n (push.hom.app _ x) := by
  have := (ge_iff n x).1 hx
  have : ((toDerived (ModuleCat.{0} ℚ) ⋙ ComplementaryLemmas.OriginOfLine.push).obj
      (Truncated.HomotopyCategory.mk x)).IsGE n :=
    isGE_mapDerivedCategory_obj (ModuleCat.restrictScalars toPoint) _ n
  exact (ge_iff n _).2 (DerivedCategory.TStructure.t.isGE_of_iso
    (exists_push.choose_spec.2.some.app (Truncated.HomotopyCategory.mk x)).symm n)

/-- Ind-coherent sheaves on the origin `0` and on the line `1`. -/
def theory : AlgebraicGeometry.IndCohTheory.{0, 1} (Fin 2) where
  toIndCohTheoryData := data
  IsCoh X F := ∃ G : (data.indCoh.obj (op X)) _⦋0⦌, IsCompactObject.{0} G ∧
    Nonempty (SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj _)
      ((data.Ψ X).app _ G) ≅ SSet.Truncated.HomotopyCategory.mk F)
  isCoh_iff _ _ := Iff.rfl
  isCompactlyGenerated
    | 0 => isCompactlyGenerated_derived ℚ
    | 1 => isCompactlyGenerated_derived ℚ[X]
  continuousExact_Ψ
    | 0 => isContinuousExact_id (complexes ℚ)
    | 1 => isContinuousExact_id (complexes ℚ[X])
  tIndCoh
    | 0 => data.t 0
    | 1 => data.t 1
  le_iff
    | 0, _, _ => Iff.rfl
    | 1, _, _ => Iff.rfl
  ge_Ψ
    | 0, _, _, h => h
    | 1, _, _, h => h
  plus_of_isCompactObject
    | 0, _, h => plus_of_isCompactObject ℚ h
    | 1, _, h => plus_of_isCompactObject ℚ[X] h
  isFullyFaithful_Ψ
    | 0 => have := (complexes ℚ).property; isFullyFaithful_ι (C := (complexes ℚ).obj) _
    | 1 => have := (complexes ℚ[X]).property; isFullyFaithful_ι (C := (complexes ℚ[X]).obj) _
  exists_of_ge
    | 0, _, F, h => ⟨F, h, ⟨Iso.refl _⟩⟩
    | 1, _, F, h => ⟨F, h, ⟨Iso.refl _⟩⟩
  continuousExact_push {X Y} f := match X, Y, f with
    | 0, 0, _ => isContinuousExact_id (complexes ℚ)
    | 0, 1, _ => isContinuousExact_of_adjunctions exists_pull.choose_spec.some
        exists_push.choose_spec.1.some
    | 1, 1, _ => isContinuousExact_id (complexes ℚ[X])
    | 1, 0, f => absurd (leOfHom f) (by decide)
  ge_push {X Y} f := match X, Y, f with
    | 0, 0, _ => fun _ _ h => h
    | 0, 1, _ => fun n _ h => ge_push n h
    | 1, 1, _ => fun _ _ h => h
    | 1, 0, f => absurd (leOfHom f) (by decide)
  push_Ψ {X Y} f := match X, Y, f with
    | 0, 0, _ => ⟨𝟙 _, nonempty_adjunction_id (complexes ℚ), areNaturallyEquivalent_refl _⟩
    | 0, 1, _ => ⟨push, exists_pull.choose_spec, areNaturallyEquivalent_refl _⟩
    | 1, 1, _ => ⟨𝟙 _, nonempty_adjunction_id (complexes ℚ[X]), areNaturallyEquivalent_refl _⟩
    | 1, 0, f => absurd (leOfHom f) (by decide)
  adj_proper {X Y} f := match X, Y, f with
    | 0, 0, _ => fun _ => nonempty_adjunction_id (complexes ℚ)
    | 0, 1, _ => fun _ => exists_push.choose_spec.1
    | 1, 1, _ => fun _ => nonempty_adjunction_id (complexes ℚ[X])
    | 1, 0, f => absurd (leOfHom f) (by decide)
  adj_open {X Y} f := match X, Y, f with
    | 0, 0, _ => fun _ => nonempty_adjunction_id (complexes ℚ)
    | 0, 1, _ => fun h => absurd h not_isFullyFaithful_push
    | 1, 1, _ => fun _ => nonempty_adjunction_id (complexes ℚ[X])
    | 1, 0, f => absurd (leOfHom f) (by decide)

/-- A functor of infinity-categories, on derived categories. -/
def onDerived (L : complexes ℚ[X] ⟶ complexes ℚ) :
    DerivedCategory (ModuleCat.{0} ℚ[X]) ⥤ DerivedCategory (ModuleCat.{0} ℚ) :=
  (toDerived _).inv ⋙ HoCat.functor L ⋙ toDerived _

/-- The functor on derived categories is given by that of infinity-categories. -/
def onDerivedIso (L : complexes ℚ[X] ⟶ complexes ℚ) :
    HoCat.functor L ⋙ toDerived _ ≅ toDerived _ ⋙ onDerived L :=
  Functor.isoWhiskerRight (toDerived _).asEquivalence.unitIso (HoCat.functor L ⋙ toDerived _)

/-- `i_*` on derived categories is given by that of infinity-categories. -/
theorem nonempty_pushIso :
    Nonempty ((toDerived _).inv ⋙ HoCat.functor push ⋙ toDerived _ ≅
      ComplementaryLemmas.OriginOfLine.push) :=
  let ⟨e⟩ := exists_push.choose_spec.2
  ⟨Functor.isoWhiskerLeft (toDerived _).inv e ≪≫ Functor.isoWhiskerRight
    (toDerived _).asEquivalence.counitIso ComplementaryLemmas.OriginOfLine.push⟩

/-- A left adjoint of `i_*` is one on derived categories. -/
theorem nonempty_onDerived_adjunction {L : complexes ℚ[X] ⟶ complexes ℚ}
    (a : HoCat.functor L ⊣ HoCat.functor push) :
    Nonempty (onDerived L ⊣ ComplementaryLemmas.OriginOfLine.push) :=
  let ⟨e⟩ := nonempty_pushIso
  ⟨((toDerived _).asEquivalence.symm.toAdjunction.comp
    (a.comp (toDerived _).asEquivalence.toAdjunction)).ofNatIsoRight e⟩

/-- `i^*` is left adjoint to `i_*` on derived categories. -/
theorem nonempty_onDerived_pull_adjunction :
    Nonempty (onDerived pull ⊣ ComplementaryLemmas.OriginOfLine.push) :=
  nonempty_onDerived_adjunction exists_pull.choose_spec.some.homotopyCategoryAdjunction

/-- A right adjoint of `i_*` is one on derived categories. -/
theorem nonempty_adjunction_onDerived {L : complexes ℚ[X] ⟶ complexes ℚ}
    (a : HoCat.functor push ⊣ HoCat.functor L) :
    Nonempty (ComplementaryLemmas.OriginOfLine.push ⊣ onDerived L) :=
  let ⟨e⟩ := nonempty_pushIso
  ⟨((toDerived _).asEquivalence.symm.toAdjunction.comp
    (a.comp (toDerived _).asEquivalence.toAdjunction)).ofNatIsoLeft e⟩

/-- `i^!` is not left adjoint to `i_*`. -/
theorem isEmpty_adjunction_shriek_push : IsEmpty (Bicategory.Adjunction shriek push) := ⟨fun a => by
  obtain ⟨b⟩ := nonempty_onDerived_adjunction (TwoCells.homotopyAdjunction a)
  obtain ⟨c⟩ := nonempty_adjunction_onDerived
    exists_push.choose_spec.1.some.homotopyCategoryAdjunction
  exact (ComplementaryLemmas.OriginOfLine.isEmpty_push_adjunction b).false c⟩

/-- `i^*` is right exact for the t-structures. -/
theorem le_pull (n : ℤ) {x : (complexes ℚ[X]).obj _⦋0⦌}
    (hx : (tStructure (isTStructure_derived ℚ[X])).le n x) :
    (tStructure (isTStructure_derived ℚ)).le n (pull.hom.app _ x) := by
  obtain ⟨a⟩ := nonempty_onDerived_pull_adjunction
  have := (le_iff n x).1 hx
  have : ((toDerived _ ⋙ onDerived pull).obj (Truncated.HomotopyCategory.mk x)).IsLE n :=
    isLE_obj_of_adjunction a _ n
  exact (le_iff n _).2 (DerivedCategory.TStructure.t.isLE_of_iso
    ((onDerivedIso pull).app (Truncated.HomotopyCategory.mk x)).symm n)

/-- `i^*` is not left exact for the t-structures. -/
theorem not_ge_pull : ¬ ∀ (n : ℤ) (x : (complexes ℚ[X]).obj _⦋0⦌),
    (tStructure (isTStructure_derived ℚ[X])).ge n x →
      (tStructure (isTStructure_derived ℚ)).ge n (pull.hom.app _ x) := fun h => by
  obtain ⟨a⟩ := nonempty_onDerived_pull_adjunction
  obtain ⟨p⟩ := exists_push.choose_spec.2
  refine ComplementaryLemmas.OriginOfLine.not_isGE_obj_push a ?_
  let V := (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℚ ℚ)
  obtain ⟨y, hy⟩ := Truncated.HomotopyCategory.mk_surjective ((toDerived _).objPreimage V)
  let v : (toDerived _).obj (Truncated.HomotopyCategory.mk y) ≅ V :=
    eqToIso (congrArg _ hy) ≪≫ (toDerived _).objObjPreimageIso V
  have : ((HoCat.functor pull ⋙ toDerived _).obj
      ((HoCat.functor push).obj (Truncated.HomotopyCategory.mk y))).IsGE 0 :=
    (ge_iff 0 _).1 (h 0 _ (ge_push 0 ((ge_iff 0 y).2
      (DerivedCategory.TStructure.t.isGE_of_iso v.symm 0))))
  exact DerivedCategory.TStructure.t.isGE_of_iso ((onDerivedIso pull).app ((HoCat.functor push).obj
    (Truncated.HomotopyCategory.mk y)) ≪≫ (onDerived pull).mapIso
      (p.app (Truncated.HomotopyCategory.mk y) ≪≫ ComplementaryLemmas.OriginOfLine.push.mapIso v)) 0

/-- The inclusion of the origin. -/
abbrev incl : (0 : Fin 2) ⟶ 1 := homOfLE (Fin.zero_le 1)

/-- The origin is its self-intersection, if this is not derived. -/
theorem isPullback_incl : IsPullback (𝟙 0) (𝟙 0) incl incl := IsKernelPair.id_of_mono incl

/-- The schemes `0` and `1`. -/
abbrev schemes : Fin 2 ⥤ AlgebraicGeometry.Scheme.{0} :=
  ComposableArrows.mk₁ (AlgebraicGeometry.Spec.map (CommRingCat.ofHom toPoint))

end ComplementaryLemmas.IndCohTheory.OriginOfLine
