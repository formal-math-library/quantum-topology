import Canon.DerivedGeometry.DeRham
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteExtension
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscretePartStack
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.SchemePointsSheaf
import Canon.Lemmas.DerivedGeometry.SchemeStacks.OrdinaryPoints
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.LocalOverPullback
import Canon.Lemmas.InfinityCat.UniversalMapRestriction
import Canon.Lemmas.InfinityCat.UniversalMapUnique

/-!
# The classical points of the stack of a scheme

A universal map from the points of a scheme to a derived stack is an equivalence over ordinary
algebras: both the stack, restricted to discrete animated algebras, and the elements of the points
of the scheme are universal for the left fibrations there that extend to derived stacks.

## Main results

* `DerivedGeometry.isDerivedStack_pullback_discreteExtension`.
* `DerivedGeometry.isEquivalence_schemeOnClassicalPoints`.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

open animatedAlgebras in
/-- The left fibration of the points of a scheme over the discrete part gives a derived stack
along the reflection. -/
theorem isDerivedStack_pullback_discreteExtension (X : Over (Spec (CommRingCat.of k))) :
    IsDerivedStack ((Over.pullback (reflection k)).obj
      (discreteExtension (largeSchemePoints X))) := by
  let F := largeSchemePoints X
  let G := discreteExtension F
  let p : Over (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) :=
    Over.mk (nerveMap (CategoryOfElements.π F))
  have h := isDerivedStack_nerveElements_schemePoints X (areNaturallyEquivalent_reflectedAlgebra k)
  have key : ∀ {T U : SSet.{u + 1}} (f : T ⟶ U) (w : U ⟶ animatedAlgebras k),
      IsLocalOver (nerveElements (reflectedAlgebra k) F) f w →
        IsLocalOver (Over.mk (pullback.snd G.hom (reflection k))) f w := fun {T U} f w hw => by
    have h₀ : IsLocalOver p f (w ≫ reflectedAlgebra k) :=
      (IsLocalOver.iff_of_isPullback (V := p) (V' := nerveElements (reflectedAlgebra k) F)
        (t := pullback.snd _ _) (r := reflectedAlgebra k)
        (IsPullback.of_hasPullback (reflectedAlgebra k) p.hom).flip f w).1 hw
    rw [reflectedAlgebra, ← Category.assoc] at h₀
    exact (IsLocalOver.pullback_iff (reflection k) f w).2
      ((IsLocalOver.iff_of_isPullback (V := p) (V' := G) (t := pullback.fst _ _)
        (r := discreteToAlgebras k)
        (IsPullback.of_hasPullback p.hom (discreteToAlgebras k)) f (w ≫ reflection k)).2 h₀)
  exact ⟨MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback G.hom (reflection k)) (leftFibrations_discreteExtension F),
    fun n Φ hΦ => key _ Φ (h.2.1 n Φ hΦ),
    fun A B e he hf Y hY => key _ Y (h.2.2 A B e he hf Y hY)⟩

/-- The elements of the points of a scheme and of their large version have the same nerve. -/
abbrev enlargePoints (X : Over (Spec (CommRingCat.of k))) :
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements ⥤ (largeSchemePoints X).Elements where
  obj x := ⟨x.1, ⟨x.2⟩⟩
  map f := CategoryOfElements.homMk _ _ f.val (ULift.ext _ _ f.2)

instance isIso_nerveMap_enlargePoints (X : Over (Spec (CommRingCat.of k))) :
    IsIso (nerveMap (enlargePoints X)) :=
  ⟨nerveMap
    ({ obj := fun x => ⟨x.1, x.2.down⟩
       map := fun f => CategoryOfElements.homMk _ _ f.val (congrArg ULift.down f.2) } :
      (largeSchemePoints X).Elements ⥤ ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements),
    rfl, rfl⟩

open animatedAlgebras in
/-- **A universal map from the points of a scheme to a derived stack is an equivalence on
ordinary algebras.** -/
theorem isEquivalence_schemeOnClassicalPoints [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {X : Over (Spec (CommRingCat.of k))}
    {W : Over (animatedAlgebras k)} (η : (schemeOrdinaryPoints k).obj X ⟶ W)
    (hη : IsUniversalMapTo IsDerivedStack η) :
    InfinityCat.IsEquivalence (schemeOnClassicalPoints η) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_discretePart k
  let π := nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj X))
  let A : (animatedAlgebras k).Subcomplex := discretePart k
  let P : Over (A : SSet.{u + 1}) := Over.mk (π ≫ ofAlgebraToDiscrete k)
  let η' : (Over.map A.ι).obj P ⟶ W := Over.homMk η.left (Over.w η)
  have hle : SSet.Subcomplex.range η.left ≤ A.preimage W.hom := by
    rintro d _ ⟨x, rfl⟩
    change W.hom.app d (η.left.app d x) ∈ A.obj d
    rw [← NatTrans.comp_app_apply, Over.w η]
    exact range_ofAlgebraFunctor_le k d ⟨π.app d x, rfl⟩
  let V : Over (A : SSet.{u + 1}) := Over.mk (A.fromPreimage W.hom)
  let η₀ : P ⟶ V := Over.homMk (SSet.Subcomplex.lift η.left hle)
    ((cancel_mono A.ι).1 (Over.w η))
  let u : P ⟶ discreteExtension (largeSchemePoints X) :=
    Over.homMk (nerveMap (enlargePoints X) ≫ (toDiscreteExtension _).left) (by
      rw [Category.assoc, Over.w (toDiscreteExtension (largeSchemePoints X))]
      rfl)
  have hu : InfinityCat.IsEquivalence u.left := by
    have hq : Quasicategory (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements) :=
      inferInstance
    exact (isEquivalence_of_isIso (nerveMap (enlargePoints X))).comp
      (isEquivalence_toDiscreteExtension _)
  have hV : leftFibrations V.hom := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (LeftLocalization.isPullback_fromPreimage W.hom A) hη.1
  have hloc : ∀ G : Over (A : SSet.{u + 1}), leftFibrations G.hom →
      IsDerivedStack ((Over.pullback (reflection k)).obj G) → IsLocalAlong η₀ G :=
    fun G hG hG' => IsLocalAlong.preimage A (reflection k) (reflectionHomotopy k)
      lift_zero_reflectionHomotopy lift_one_reflectionHomotopy whiskerLeft_ι_reflectionHomotopy
      isInvertibleEdge_reflection_track hη.1 (η := η') η₀ (SSet.Subcomplex.lift_ι η.left hle) hG
      (hη.2.2 _ hG'.1 hG')
  have hG := leftFibrations_discreteExtension (largeSchemePoints X)
  let Q : ObjectProperty (Over (A : SSet.{u + 1})) := fun G => IsLocalAlong η₀ G
  obtain ⟨e, he, he'⟩ := IsUniversalMapTo.exists_isEquivalenceOver (P := Q) (η := η₀) (η' := u)
    ⟨hV, hloc V hV (isDerivedStack_pullback_discretePart hT hη.2.1), fun _ _ h => h⟩
    ⟨hG, hloc _ hG (isDerivedStack_pullback_discreteExtension X),
      fun _ hG' _ => isLocalAlong_of_isEquivalence u hu hG'⟩
  have := hV.innerFibration
  have := hG.innerFibration
  have hVq : Quasicategory V.left := quasicategory_of_innerFibration V.hom
  have hGq : Quasicategory (discreteExtension (largeSchemePoints X)).left :=
    quasicategory_of_innerFibration (discreteExtension (largeSchemePoints X)).hom
  have h₀ : InfinityCat.IsEquivalence η₀.left :=
    IsEquivalence.of_comp_right he.isEquivalence
      (hu.of_areNaturallyEquivalent he'.areNaturallyEquivalent.symm)
  let N := fibreProduct W.hom (ofAlgebraFunctor k)
  have sq : IsPullback (N.ι ≫ fst _ _) (N.ι ≫ snd _ _) W.hom (ofAlgebraFunctor k) :=
    isPullback_fibreProduct W.hom (ofAlgebraFunctor k)
  have hB := LeftLocalization.isPullback_fromPreimage W.hom A
  let m := hB.lift (N.ι ≫ fst _ _) ((N.ι ≫ snd _ _) ≫ ofAlgebraToDiscrete k)
    (sq.w.trans ((congrArg ((N.ι ≫ snd _ _) ≫ ·)
      (SSet.Subcomplex.lift_ι (ofAlgebraFunctor k) (range_ofAlgebraFunctor_le k)).symm).trans
        (Category.assoc _ _ _).symm))
  have sqm : IsPullback m (N.ι ≫ snd _ _) V.hom (ofAlgebraToDiscrete k) := by
    refine IsPullback.of_right ?_ (hB.lift_snd _ _ _) hB
    rw [hB.lift_fst, ofAlgebraToDiscrete, SSet.Subcomplex.lift_ι]
    exact sq
  have ho := isEquivalence_ofAlgebraToDiscrete k
  obtain ⟨-, -, g, -, hg⟩ := id ho
  have hm : InfinityCat.IsEquivalence m :=
    ((leftFibrations.isCoCartesianFibration hV).exists_isEquivalence_lift_of_isPullback sqm ho
      hg.symm).1
  have hcomp : schemeOnClassicalPoints η ≫ m = η₀.left := by
    refine (cancel_mono (A.preimage W.hom).ι).1 ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (SSet.Subcomplex.lift_ι η.left hle).symm)
    exact (congrArg (schemeOnClassicalPoints η ≫ ·) (hB.lift_fst _ _ _)).trans rfl
  exact IsEquivalence.of_comp_right hm (hcomp.symm ▸ h₀)

end DerivedGeometry

end
