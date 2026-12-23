import Canon.DerivedGeometry.AlgebrasAgree
import Canon.DerivedGeometry.ClassicalAmong
import Canon.DerivedGeometry.ClassicalAmong.KanExtension
import Canon.DerivedGeometry.SchemeStack.ElementsFibration
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.ClassicalStacks
import Canon.Lemmas.DerivedGeometry.CorepresentedPoints
import Canon.Lemmas.DerivedGeometry.DGExamples.OddClosedGenerator
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.Discrete
import Canon.Lemmas.DerivedGeometry.NoPoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.SpecComponents
import Canon.Lemmas.InfinityCat.UniversalMapExtension

/-!
# Tests of stackified left Kan extensions

Every prestack on ordinary algebras has a stackified left Kan extension, a derived stack, unique up
to equivalence; maps from it to a derived stack are maps to the restriction of this stack.  A
derived stack is classical exactly when it is the stackified left Kan extension of its own
restriction.

The functor that an ordinary algebra corepresents extends to the one that it corepresents on
animated algebras, and the derived stack of a scheme has the points of the scheme on ordinary
algebras.  The derived self-intersection of the origin of the line does not come from its
restriction, the left Kan extension of the functor without points is no derived stack, and a single
algebra is no prestack.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace DerivedGeometry.KanExtensionSanity

variable {k : Type u} [CommRing k]

/-- The restriction of a prestack to ordinary algebras. -/
abbrev restriction (Y : Over (animatedAlgebras k)) :
    Over (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) :=
  (Over.pullback (animatedAlgebras.ofAlgebraFunctor k)).obj Y

variable {X : Over (nerve (CommAlgCat.{u} k) : SSet.{u + 1})} {Y Z : Over (animatedAlgebras k)}

/-- A map `η` to the restriction of `Y`, on the points of `Y`. -/
abbrev onPoints (η : X ⟶ restriction Y) :
    (Over.map (animatedAlgebras.ofAlgebraFunctor k)).obj X ⟶ Y :=
  ((Over.mapPullbackAdj _).homEquiv X Y).symm η

/-- Every universal map from the points of `X` over animated algebras comes from a stackified left
Kan extension. -/
theorem exists_of_isUniversalMapTo (hX : leftFibrations X.hom)
    {η : (Over.map (animatedAlgebras.ofAlgebraFunctor k)).obj X ⟶ Y}
    (hη : IsUniversalMapTo IsDerivedStack η) :
    ∃ η' : X ⟶ restriction Y, IsStackifiedKanExtension η' ∧ onPoints η' = η :=
  have e := Equiv.symm_apply_apply ((Over.mapPullbackAdj _).homEquiv X Y) η
  ⟨_, ⟨hX, e.symm ▸ hη⟩, e⟩

/-- Every prestack on ordinary algebras has a stackified left Kan extension. -/
theorem exists_isStackifiedKanExtension (hX : leftFibrations X.hom) :
    ∃ (Y : Over (animatedAlgebras k)) (η : X ⟶ restriction Y), IsStackifiedKanExtension η := by
  obtain ⟨Y, η, hη⟩ := exists_isUniversalMapTo_isDerivedStack
    ((Over.map (animatedAlgebras.ofAlgebraFunctor k)).obj X)
  obtain ⟨η', hη', -⟩ := exists_of_isUniversalMapTo hX hη
  exact ⟨Y, η', hη'⟩

/-- It is a derived stack. -/
theorem isDerivedStack {η : X ⟶ restriction Y} (hη : IsStackifiedKanExtension η) :
    IsDerivedStack Y :=
  hη.2.2.1

/-- Composition with the restriction of a map of prestacks is composition with the map. -/
theorem onPoints_comp (η : X ⟶ restriction Y) (g : Y ⟶ Z) :
    onPoints (η ≫ (Over.pullback _).map g) = onPoints η ≫ g :=
  Adjunction.homEquiv_naturality_right_symm _ _ _

/-- **Adjunction, existence.** Every map from `X` to the restriction of a derived stack `Z` comes
from a map `Y ⟶ Z`. -/
theorem exists_extension {η : X ⟶ restriction Y} (hη : IsStackifiedKanExtension η)
    (hZ : IsDerivedStack Z) (f : X ⟶ restriction Z) :
    ∃ g : Y ⟶ Z, AreNaturallyEquivalentOver Z.hom
      (onPoints (η ≫ (Over.pullback _).map g)).left (onPoints f).left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨g, hg⟩ := (hη.2.2.2 Z hZ.1 hZ).exists_comp_areNaturallyEquivalentOver hZ.1 (onPoints f)
  exact ⟨g, (onPoints_comp η g).symm ▸ hg⟩

/-- **Adjunction, uniqueness.** Maps from `Y` to a derived stack are determined by their
restrictions along `η`. -/
theorem extension_unique {η : X ⟶ restriction Y} (hη : IsStackifiedKanExtension η)
    (hZ : IsDerivedStack Z) {g g' : Y ⟶ Z} (h : AreNaturallyEquivalentOver Z.hom
      (onPoints (η ≫ (Over.pullback _).map g)).left
      (onPoints (η ≫ (Over.pullback _).map g')).left) :
    AreNaturallyEquivalentOver Z.hom g.left g'.left := by
  have := animatedAlgebras.quasicategory k
  rw [onPoints_comp, onPoints_comp] at h
  exact hη.2.areNaturallyEquivalentOver hZ.1 hZ h

/-- **Uniqueness.** Two stackified left Kan extensions of `X` are equivalent, by a map that carries
the one unit to the other. -/
theorem exists_isEquivalenceOver {Y' : Over (animatedAlgebras k)} {η : X ⟶ restriction Y}
    {η' : X ⟶ restriction Y'} (hη : IsStackifiedKanExtension η)
    (hη' : IsStackifiedKanExtension η') :
    ∃ e : Y ⟶ Y', IsEquivalenceOver Y.hom Y'.hom e.left ∧ AreNaturallyEquivalentOver Y'.hom
      (onPoints (η ≫ (Over.pullback _).map e)).left (onPoints η').left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨e, he, h⟩ := hη.2.exists_isEquivalenceOver hη'.2
  exact ⟨e, he, (onPoints_comp η e).symm ▸ h⟩

/-- The points over ordinary algebras, with their inclusion, are those of the restriction. -/
def restrictionIso (Y : Over (animatedAlgebras k)) :
    (Over.map (animatedAlgebras.ofAlgebraFunctor k)).obj (restriction Y) ≅ classicalPoints Y :=
  let h := isPullback_fibreProduct Y.hom (animatedAlgebras.ofAlgebraFunctor k)
  Over.isoMk h.isoPullback.symm
    ((congrArg (h.isoPullback.inv ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.hom) h.isoPullback_inv_fst).trans
        Limits.pullback.condition)))

theorem restrictionIso_hom (Y : Over (animatedAlgebras k)) :
    (restrictionIso Y).hom ≫ classicalPointsInclusion Y = onPoints (𝟙 (restriction Y)) :=
  Over.OverMorphism.ext ((isPullback_fibreProduct Y.hom
    (animatedAlgebras.ofAlgebraFunctor k)).isoPullback_inv_fst.trans (Category.id_comp _).symm)

/-- **Classical stacks.**  A prestack `Y` is a classical stack exactly when it is the stackified
left Kan extension of its own restriction. -/
theorem isClassicalAmong_iff (hY : leftFibrations Y.hom) :
    IsClassicalAmong IsDerivedStack Y ↔ IsStackifiedKanExtension (𝟙 (restriction Y)) := by
  have h : IsStackifiedKanExtension (𝟙 (restriction Y)) ↔
      IsUniversalMapTo IsDerivedStack (onPoints (𝟙 (restriction Y))) :=
    and_iff_right (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback Y.hom (animatedAlgebras.ofAlgebraFunctor k)) hY)
  rw [h, ← restrictionIso_hom]
  exact ⟨fun h => ⟨h.1, h.2.1, fun W hW hW' =>
      (isLocalAlong_of_isIso hW (restrictionIso Y).hom).comp (h.2.2 W hW hW')⟩,
    fun h => ⟨h.1, h.2.1, fun W hW hW' =>
      (isLocalAlong_of_isIso hW (restrictionIso Y).hom).of_comp_left (h.2.2 W hW hW')⟩⟩

section

variable [Algebra ℚ k]

/-- A stackified left Kan extension is a classical stack. -/
theorem isClassicalAmong {η : X ⟶ restriction Y} (hη : IsStackifiedKanExtension η) :
    IsClassicalAmong IsDerivedStack Y :=
  isUniversalMapTo_classicalPointsInclusion hη.2

/-- **Affine schemes.**  The functor corepresented by an algebra `R` on ordinary algebras has as
stackified left Kan extension the one that `R` corepresents on animated algebras. -/
theorem exists_spec (R : CommAlgCat.{u} k) :
    ∃ η : (ClassicalPrestack.elementsFibrationFunctor k).obj (coyoneda.obj (op R)) ⟶
        restriction (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (ComposableArrows.mk₀ R))).obj,
      IsStackifiedKanExtension η ∧
        (onPoints η).left.app (op ⦋0⦌)
          (ComposableArrows.mk₀ (Functor.elementsMk (coyoneda.obj (op R)) R (𝟙 R))) =
          Prestack.Spec.identityPoint _ := by
  let X := ClassicalPrestack.ofFunctor (coyoneda.obj (op R))
  obtain ⟨η, h, hη⟩ := X.exists_isUniversalMapTo_spec
    (Functor.Elements.isInitialOfCorepresentableBy (.coyoneda (op R))) IsDerivedStack
    (SatakeTheory.AnimatedEquivalence.isDerivedStack_spec _)
  obtain ⟨η', hη', e⟩ := exists_of_isUniversalMapTo
    (X := (ClassicalPrestack.elementsFibrationFunctor k).obj (coyoneda.obj (op R)))
    X.leftFibrations_pointsProjection hη
  exact ⟨η', hη', e ▸ h⟩

/-- **Schemes.**  On ordinary algebras the derived stack of a scheme `S` has the points of `S`. -/
theorem isEquivalence_scheme {S : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {η : (ClassicalPrestack.elementsFibrationFunctor k).obj
      ((AlgebraicGeometry.Scheme.schemePoints (CommRingCat.of k)).obj S) ⟶ restriction Y}
    (hη : IsStackifiedKanExtension η) : InfinityCat.IsEquivalence η.left := by
  have h := isEquivalence_schemeOnClassicalPoints
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (onPoints η) hη.2
  have sq := isPullback_fibreProduct Y.hom (animatedAlgebras.ofAlgebraFunctor k)
  have := quasicategory_of_leftFibrations
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hη.2.1)
  have e : schemeOnClassicalPoints (onPoints η) = η.left ≫ sq.isoPullback.inv := by
    refine sq.hom_ext (Eq.symm ?_) (Eq.symm ?_)
    · exact (Category.assoc _ _ _).trans (congrArg (η.left ≫ ·) sq.isoPullback_inv_fst)
    · exact (Category.assoc _ _ _).trans
        ((congrArg (η.left ≫ ·) sq.isoPullback_inv_snd).trans (Over.w η))
  exact ((Iso.eq_comp_inv _).1 e).symm ▸ h.comp (isEquivalence_of_isIso sq.isoPullback.hom)

end

/-- **A derived stack that is not classical.**  The derived self-intersection of the origin of the
line is not the stackified left Kan extension of its restriction. -/
theorem not_isStackifiedKanExtension_closedOddVertex :
    IsDerivedStack (Prestack.Spec DGExamples.closedOddVertex).obj ∧
      ¬ IsStackifiedKanExtension
        (𝟙 (restriction (Prestack.Spec DGExamples.closedOddVertex).obj)) := by
  let A := DGExamples.closedOddVertex
  refine ⟨SatakeTheory.AnimatedEquivalence.isDerivedStack_spec _, fun h => ?_⟩
  have := animatedAlgebras.quasicategory ℚ
  obtain ⟨v, hv, -⟩ := Prestack.exists_isStronglyInitial_classicalPoint A
  obtain ⟨x, hx, hxv⟩ := exists_isStronglyInitial_of_classicalPointsInclusion
    ((isClassicalAmong_iff (Prestack.Spec A).property).2 h) hv
  have := quasicategory_of_leftFibrations (Prestack.Spec A).property
  obtain ⟨e, ⟨I⟩⟩ := hx.exists_invStruct (HomInitial.isStronglyInitial_identity A)
  have hA : A ∈ discreteAnimatedObjects ℚ := Prestack.Spec.proj_identityPoint A ▸
    mem_discreteAnimatedObjects_of_isInvertibleEdge ℚ
      (isInvertibleEdge_of_invStruct (I.map (Prestack.Spec A).proj))
      (hxv ▸ ofAlgebraFunctor_mem_discreteAnimatedObjects ℚ _)
  exact not_subsingleton_iff_nontrivial.2 DGExamples.nontrivial_homotopyGroup_one
    ((animatedAlgebras.isTruncated_zero_iff _).2 ((mem_discreteAnimatedObjects_iff ℚ _).1 hA).2 1
      Nat.one_pos)

/-- **Stackification is needed.**  The prestack without points is the left Kan extension of its
restriction among all prestacks, and it is no derived stack. -/
theorem not_isStackifiedKanExtension_noPoints (k : Type u) [CommRing k] :
    IsUniversalMapTo ⊤ (onPoints (𝟙 (restriction (noPoints k)))) ∧
      ¬ IsStackifiedKanExtension (𝟙 (restriction (noPoints k))) := by
  refine ⟨restrictionIso_hom (noPoints k) ▸ ⟨leftFibrations_noPoints k, trivial, fun W hW _ => ?_⟩,
    fun h => not_isDerivedStack_noPoints k h.2.2.1⟩
  exact isLocalAlong_of_isIso hW _

/-- **A single algebra.**  One vertex over a nonzero algebra is no prestack, as it has no points
over the algebras to which that algebra maps. -/
theorem not_isStackifiedKanExtension_vertex (R : CommAlgCat.{u} k) [Nontrivial R]
    (η : Over.mk (SSet.const (ComposableArrows.mk₀ R) : Δ[0] ⟶ nerve (CommAlgCat.{u} k)) ⟶
      restriction Y) : ¬ IsStackifiedKanExtension η := by
  intro h
  let f : R ⟶ CommAlgCat.of k PUnit.{u + 1} := CommAlgCat.ofHom
    { toFun := fun _ => 0, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  obtain ⟨e, -, he⟩ := h.1.exists_lift_edge (stdSimplex.obj₀Equiv.symm 0) (ComposableArrows.mk₁ f)
    (ComposableArrows.ext₀ rfl)
  have h₁ : CommAlgCat.of k PUnit.{u + 1} = R :=
    congrArg (fun a : ComposableArrows (CommAlgCat.{u} k) 1 => a.obj 1) he.symm
  exact not_subsingleton R (h₁ ▸ (inferInstance : Subsingleton PUnit))

end DerivedGeometry.KanExtensionSanity

end
