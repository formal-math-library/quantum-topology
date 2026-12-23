import Canon.Bridge.Proofs.InfinityCat.DiscreteColimitSpaces
import Canon.Bridge.Proofs.InfinityFoundations.LeftFibrationColimit
import Canon.DerivedGeometry.Ran
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamIdempotent
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.CoherentRelative

/-!
# The Ran space as a colimit of prestacks

Over an animated algebra `A` the de Rham prestack of a functor of sets `F` has the discrete space
`F ((π₀ A)_red)` as its fibre.  Colimits of prestacks are computed fibrewise, and in spaces the
colimit of the tuples over surjections is the set of non-empty finite subsets, because every such
subset is the set of entries of an injective tuple, unique up to a unique bijection.  So the Ran
space is the colimit of the de Rham prestacks of the powers.

## Main results

* `DerivedGeometry.fibreIso`: the fibres of the de Rham prestack of a functor of sets.
* `DerivedGeometry.Prestack.isColimitCocone_ranCocone`.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  AlgebraicGeometry InfinityFoundations InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A map carries a constant simplex to the constant simplex at the image. -/
theorem app_const_app {S N : SSet.{u + 1}} (r : S ⟶ N) (a : S _⦋0⦌) (n : SimplexCategoryᵒᵖ)
    (t : (Δ[0] : SSet.{u + 1}).obj n) :
    r.app n ((SSet.const a : Δ[0] ⟶ S).app n t) =
      N.map (n.unop.const ⦋0⦌ 0).op (r.app _ a) :=
  NatTrans.naturality_apply r (n.unop.const ⦋0⦌ 0).op a

/-- Constant simplices at vertices with one image have one image. -/
theorem app_map_eq_app_map {P S N : SSet.{u + 1}} (p : P ⟶ N) (r : S ⟶ N) {x : P _⦋0⦌}
    {a : S _⦋0⦌} (h : p.app _ x = r.app _ a) {n : SimplexCategoryᵒᵖ} (f : op ⦋0⦌ ⟶ n) :
    p.app n (P.map f x) = r.app n (S.map f a) :=
  (NatTrans.naturality_apply p f x).trans
    ((congrArg (N.map f) h).trans (NatTrans.naturality_apply r f a).symm)

variable (A : (animatedAlgebras k) _⦋0⦌)

/-- The reduced quotient of `π₀ A`. -/
abbrev reducedQuotient : CommAlgCat.{u} k :=
  ((animatedAlgebras.reducedPiZero k).app _ A).obj 0

/-- The functor taking a prestack to its fibre over `A`, as a Kan complex. -/
abbrev fibreKan : Prestack k ⥤ InfinityCat.Kan.{u + 1} :=
  CoherentNerve.underlying (pullbackEnrichedFunctor (SSet.const A : Δ[0] ⟶ animatedAlgebras k)) ⋙
    CoherentNerve.underlying pointEnrichedFunctor

/-- A functor of sets gives a discrete space at `A`: the set of its values at `(π₀ A)_red`. -/
abbrev reducedValueKan : (CommAlgCat.{u} k ⥤ Type u) ⥤ InfinityCat.Kan.{u + 1} :=
  (evaluation _ _).obj (reducedQuotient A) ⋙ uliftFunctor.{u + 1} ⋙ discreteKanComplex

/-- The chain of algebras of a simplex of the fibre over `A` is constant. -/
theorem fibre_chain (F : CommAlgCat.{u} k ⥤ Type u) (n : SimplexCategoryᵒᵖ)
    (z : ((fibreKan A).obj (deRhamOfFunctor.obj F)).obj.obj n) :
    (z.1.1.1.1 : ComposableArrows F.Elements n.unop.len) ⋙ CategoryOfElements.π F =
      (nerve (CommAlgCat.{u} k)).map (n.unop.const ⦋0⦌ 0).op
        ((animatedAlgebras.reducedPiZero k).app _ A) := by
  refine Eq.trans z.1.1.2 ?_
  exact (congrArg ((animatedAlgebras.reducedPiZero k).app n) z.2).trans
    (app_const_app (animatedAlgebras.reducedPiZero k) A n z.1.2)

/-- The first algebra of a simplex of the fibre over `A`. -/
theorem fibre_chain_zero (F : CommAlgCat.{u} k ⥤ Type u) (n : SimplexCategoryᵒᵖ)
    (z : ((fibreKan A).obj (deRhamOfFunctor.obj F)).obj.obj n) :
    ((z.1.1.1.1 : ComposableArrows F.Elements n.unop.len).obj 0).1 = reducedQuotient A :=
  congrArg (fun c : ComposableArrows (CommAlgCat.{u} k) n.unop.len => c.obj 0)
    (fibre_chain A F n z)

/-- The element of a simplex of the fibre over `A`. -/
def fibreValue (F : CommAlgCat.{u} k ⥤ Type u) (n : SimplexCategoryᵒᵖ)
    (z : ((fibreKan A).obj (deRhamOfFunctor.obj F)).obj.obj n) :
    F.obj (reducedQuotient A) :=
  F.map (eqToHom (fibre_chain_zero A F n z))
    ((z.1.1.1.1 : ComposableArrows F.Elements n.unop.len).obj 0).2

theorem fibreValue_eq {F : CommAlgCat.{u} k ⥤ Type u} {n : SimplexCategoryᵒᵖ}
    {z : ((fibreKan A).obj (deRhamOfFunctor.obj F)).obj.obj n}
    (t : F.obj (reducedQuotient A)) :
    fibreValue A F n z = t ↔
      (z.1.1.1.1 : ComposableArrows F.Elements n.unop.len).obj 0 = ⟨reducedQuotient A, t⟩ := by
  have key : ∀ (e : F.Elements) (h : e.1 = reducedQuotient A),
      F.map (eqToHom h) e.2 = t ↔ e = ⟨reducedQuotient A, t⟩ := by
    rintro ⟨b, s⟩ h
    dsimp at h
    subst h
    rw [eqToHom_refl, F.map_id]
    exact ⟨fun h => congrArg (Sigma.mk (reducedQuotient A)) h,
      fun h => eq_of_heq (Sigma.mk.inj_iff.1 h).2⟩
  exact key _ (fibre_chain_zero A F n z)

/-- The simplex of the fibre over `A` of a value at `(π₀ A)_red`. -/
def fibreSimplex (F : CommAlgCat.{u} k ⥤ Type u) (n : SimplexCategoryᵒᵖ)
    (t : F.obj (reducedQuotient A)) : ((fibreKan A).obj (deRhamOfFunctor.obj F)).obj.obj n :=
  ⟨(⟨((nerve F.Elements).map (n.unop.const ⦋0⦌ 0).op
      (nerveEquiv.symm (⟨reducedQuotient A, t⟩ : F.Elements)),
    (animatedAlgebras k).map (n.unop.const ⦋0⦌ 0).op A), by
      exact app_map_eq_app_map (nerveMap (CategoryOfElements.π F))
        (animatedAlgebras.reducedPiZero k) (ComposableArrows.ext₀ rfl) (n.unop.const ⦋0⦌ 0).op⟩,
    (Δ[0] : SSet.{u + 1}).map (n.unop.const ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0)), rfl⟩

theorem bijective_fibreValue (F : CommAlgCat.{u} k ⥤ Type u) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (fibreValue A F n) := by
  refine ⟨fun z z' h => ?_, fun t => ⟨fibreSimplex A F n t, (fibreValue_eq A t).2 rfl⟩⟩
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_)
  · exact elements_chain_ext ((fibre_chain A F n z).trans (fibre_chain A F n z').symm)
      (((fibreValue_eq A _).1 h).trans ((fibreValue_eq A _).1 rfl).symm)
  · exact z.2.trans ((congrArg ((SSet.const A : Δ[0] ⟶ animatedAlgebras k).app n)
      (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)).trans z'.2.symm)
  · exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _

/-- The fibre over `A` of the de Rham prestack of a functor of sets, as a map to its values. -/
def fibreToValue (F : CommAlgCat.{u} k ⥤ Type u) :
    (fibreKan A).obj (deRhamOfFunctor.obj F) ⟶ (reducedValueKan A).obj F :=
  ObjectProperty.homMk
    { app := fun n => ↾fun z => (ULift.up (fibreValue A F n z) :
        ULift.{u + 1} (F.obj (reducedQuotient A)))
      naturality := fun n m φ => by
        ext z
        obtain ⟨t, rfl⟩ : ∃ t, fibreSimplex A F n t = z :=
          ⟨_, (bijective_fibreValue A F n).1 ((fibreValue_eq A _).2 rfl)⟩
        refine ULift.ext _ _ ?_
        exact ((fibreValue_eq A t).2 rfl).trans ((fibreValue_eq A t).2 rfl).symm }

/-- The fibres over `A` of the de Rham prestacks of functors of sets are their values. -/
def fibreIso : deRhamOfFunctor ⋙ fibreKan A ≅ reducedValueKan A :=
  NatIso.ofComponents
    (fun F =>
      have : IsIso (fibreToValue A F).hom := by
        have : ∀ n, IsIso ((fibreToValue A F).hom.app n) := fun n =>
          (isIso_iff_bijective _).2
            (Equiv.ulift.symm.bijective.comp (bijective_fibreValue A F n))
        exact NatIso.isIso_of_isIso_app _
      ObjectProperty.isoMk _ (asIso (fibreToValue A F).hom))
    (fun {F F'} α => by
      refine ObjectProperty.hom_ext _ (SSet.hom_ext fun n => ?_)
      ext z
      obtain ⟨t, rfl⟩ : ∃ t, fibreSimplex A F n t = z :=
        ⟨_, (bijective_fibreValue A F n).1 ((fibreValue_eq A _).2 rfl)⟩
      refine ULift.ext _ _ ?_
      exact ((fibreValue_eq A (α.app _ t)).2 rfl).trans
        (congrArg (α.app (reducedQuotient A)) ((fibreValue_eq A t).2 rfl)).symm)

/-- The map from prestacks to spaces of the fibre over `A`, on the nerve. -/
theorem ofNerve_comp_leftFibrationFibre :
    CoherentNerve.ofNerve (Prestack k) ≫ leftFibrationFibre A =
      nerveMap (fibreKan A) ≫ CoherentNerve.ofNerve InfinityCat.Kan.{u + 1} := by
  change CoherentNerve.ofNerve (Prestack k) ≫
    CoherentNerve.mapOfEnriched (pullbackEnrichedFunctor (SSet.const A : Δ[0] ⟶ _)) ≫
      CoherentNerve.mapOfEnriched pointEnrichedFunctor = _
  rw [← Category.assoc, CoherentNerve.ofNerve_comp_mapOfEnriched, Category.assoc,
    CoherentNerve.ofNerve_comp_mapOfEnriched]
  rfl

namespace Prestack

variable (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))

/-- Functors of sets on algebras, in the universe of prestacks. -/
abbrev LargeFunctors (k : Type u) [CommRing k] : Type (u + 2) :=
  InducedCategory (CommAlgCat.{u} k ⥤ Type u)
    (ULift.down : ULift.{u + 2} (CommAlgCat.{u} k ⥤ Type u) → CommAlgCat.{u} k ⥤ Type u)

/-- The powers, in the universe of prestacks. -/
def largePowers : RanIndex.{u} ⥤ LargeFunctors k where
  obj I := ULift.up ((ranIndexForget ⋙ powers (algebraPoints X)).obj I)
  map g := InducedCategory.homMk ((ranIndexForget ⋙ powers (algebraPoints X)).map g)
  map_id _ := InducedCategory.hom_ext ((ranIndexForget ⋙ powers (algebraPoints X)).map_id _)
  map_comp _ _ :=
    InducedCategory.hom_ext ((ranIndexForget ⋙ powers (algebraPoints X)).map_comp _ _)

/-- The cocone of sets of entries, in the universe of prestacks. -/
def largeCocone : Cocone (largePowers X) where
  pt := ULift.up (powersCocone (algebraPoints X)).pt
  ι :=
    { app := fun I => InducedCategory.homMk
        ((powersCocone (algebraPoints X)).ι.app (ranIndexForget.obj I))
      naturality := fun _ _ g => InducedCategory.hom_ext
        ((powersCocone (algebraPoints X)).ι.naturality (ranIndexForget.map g)) }

/-- The tuples of points over `(π₀ A)_red` and their sets of entries. -/
abbrev valueCocone : Cocone (largePowers X ⋙ inducedFunctor ULift.down ⋙
    (CategoryTheory.evaluation _ _).obj (reducedQuotient A) ⋙
      CategoryTheory.uliftFunctor.{u + 1}) :=
  (inducedFunctor ULift.down ⋙ (CategoryTheory.evaluation _ _).obj (reducedQuotient A) ⋙
    CategoryTheory.uliftFunctor.{u + 1}).mapCocone (largeCocone X)

/-- Every non-empty finite set is the set of entries of an injective tuple, which maps uniquely to
every tuple with that set of entries. -/
theorem isWeakEquivalence_elementsApex_valueCocone :
    HigherCat.IsWeakEquivalence (elementsApex (valueCocone A X)) := by
  refine isWeakEquivalence_elementsApex _ fun t => ?_
  obtain ⟨⟨T, hT, hne⟩⟩ := t
  have := hT.to_subtype
  have := hne.to_subtype
  let I : RanIndex.{u} := ULiftHom.objUp.{u + 2, u + 1} (ULift.up.{u + 2} (op ⟨(T : Type u)⟩))
  refine ⟨⟨I, ULift.up (ULift.up (fun p : T => p.1))⟩,
    ULift.ext _ _ (Subtype.ext Subtype.range_coe), ?_⟩
  rintro ⟨J, ⟨⟨f⟩⟩⟩ he
  have hr : Set.range f = T := congrArg Subtype.val (congrArg ULift.down he)
  let g : (ranIndexForget.obj J).unop ⟶ ⟨(T : Type u)⟩ :=
    ⟨fun i => ⟨f i, (Set.ext_iff.1 hr (f i)).1 ⟨i, rfl⟩⟩, fun t => by
      obtain ⟨i, hi⟩ := (Set.ext_iff.1 hr t.1).2 t.2
      exact ⟨i, Subtype.ext hi⟩⟩
  refine ⟨{ default := ⟨ULift.up (InducedCategory.homMk g.op), rfl⟩
            uniq := fun a => Subtype.ext <| ULift.ext _ _ <| InducedCategory.hom_ext <|
              Quiver.Hom.unop_inj (FiniteSurjections.Hom.ext (funext fun i => Subtype.ext ?_)) }⟩
  exact congrFun (congrArg ULift.down (congrArg ULift.down a.2)) i

/-- **The Ran space is the colimit of the de Rham prestacks of the powers.** -/
theorem isColimitCocone_ranCocone :
    InfinityCat.IsColimitCocone (ranCocone X) (ranVertex X) := by
  have hx : ι₁ ≫ ranCocone X = SSet.const (ranVertex X) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (ι₁_nerveCocone (ranPrestackCocone X))).trans (const_comp _ _))
  refine isColimitCocone_of_leftFibrationFibre hx fun A => ?_
  have : SSet.kanComplexNerve.{u + 1}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  let D : LargeFunctors k ⥤ InfinityCat.Kan.{u + 1} :=
    inducedFunctor ULift.down ⋙ deRhamOfFunctor ⋙ fibreKan A
  let h := nerveCocone (largeCocone X)
  let x : (nerve (LargeFunctors k)) _⦋0⦌ := nerveEquiv.symm (largeCocone X).pt
  have hh : ι₁ ≫ h = SSet.const x := ι₁_nerveCocone _
  have hD : ranCocone X ≫ leftFibrationFibre A =
      h ≫ nerveMap D ≫ CoherentNerve.ofNerve InfinityCat.Kan.{u + 1} := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (ofNerve_comp_leftFibrationFibre A)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (nerveCocone_comp_nerveMap (ranPrestackCocone X) (fibreKan A))).trans ?_)
    refine Eq.trans ?_ ((congrArg (· ≫ _) (nerveCocone_comp_nerveMap (largeCocone X) D)).symm.trans
      (Category.assoc _ _ _))
    rfl
  have hDx : (leftFibrationFibre A).app _ (ranVertex X) =
      (nerveMap D ≫ CoherentNerve.ofNerve InfinityCat.Kan.{u + 1}).app _ x := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (ofNerve_comp_leftFibrationFibre A) (op ⦋0⦌)) _).trans ?_
    exact congrArg ((CoherentNerve.ofNerve InfinityCat.Kan.{u + 1}).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)
  refine (iff_of_eq (congrArg₂ InfinityCat.IsColimitCocone hD hDx)).2 ?_
  refine (InfinityCat.IsColimitCocone.comp_iff_of_areNaturallyEquivalent
    ((CoherentNerve.areNaturallyEquivalent_nerveMap
      (Functor.isoWhiskerLeft (inducedFunctor ULift.down) (fibreIso A))).comp_right
        (CoherentNerve.ofNerve InfinityCat.Kan.{u + 1})) hh).2 ?_
  exact isColimitCocone_nerveMap_discrete (largeCocone X) (inducedFunctor ULift.down ⋙
    (CategoryTheory.evaluation _ _).obj (reducedQuotient A) ⋙ CategoryTheory.uliftFunctor.{u + 1})
    (isWeakEquivalence_elementsApex_valueCocone A X)

end Prestack

end DerivedGeometry

end
