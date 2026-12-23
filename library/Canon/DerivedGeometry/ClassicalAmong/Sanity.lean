import Canon.DerivedGeometry.AlgebrasAgree
import Canon.DerivedGeometry.ClassicalAmong
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.SchemeStack
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.DerivedGeometry.AnimatedInitial
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.ClassicalStacks
import Canon.Lemmas.DerivedGeometry.DGExamples.OddClosedGenerator
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.Discrete
import Canon.Lemmas.DerivedGeometry.PointStack
import Canon.Lemmas.DerivedGeometry.ReducedPoints.SpecComponents
import Canon.Lemmas.InfinityCat.CorepresentedFibreProduct
import Canon.Lemmas.InfinityCat.UniversalMapExtension

/-!
# Tests of classical stacks

A derived stack is classical exactly when the map from the stackified left Kan extension of its
restriction to ordinary algebras is an equivalence, and exactly when it is the stackified left Kan
extension of some prestack on ordinary algebras.  So the stacks of schemes and of groupoids on
algebras are classical.  An affine derived scheme is classical exactly when its algebra is discrete;
the derived self-intersection of the origin of the line is not.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace DerivedGeometry.ClassicalAmongSanity

variable {k : Type u} [CommRing k]

/-- A classical stack is a derived stack. -/
theorem isDerivedStack_of_isClassicalAmong {Y : Over (animatedAlgebras k)}
    (h : IsClassicalAmong IsDerivedStack Y) : IsDerivedStack Y :=
  h.2.1

/-! ### The two descriptions of the classical stacks -/

/-- **Colocalisation.**  Let `L` be the stackified left Kan extension of the restriction of a
derived stack `Y` to ordinary algebras.  Then `Y` is classical exactly when the map `L ⟶ Y` under
this restriction is an equivalence. -/
theorem isClassicalAmong_iff_isEquivalenceOver {Y L : Over (animatedAlgebras k)}
    (hY : IsDerivedStack Y) {η : classicalPoints Y ⟶ L} (hη : IsUniversalMapTo IsDerivedStack η)
    {c : L ⟶ Y}
    (hc : AreNaturallyEquivalentOver Y.hom (η ≫ c).left (classicalPointsInclusion Y).left) :
    IsClassicalAmong IsDerivedStack Y ↔ IsEquivalenceOver L.hom Y.hom c.left := by
  have := animatedAlgebras.quasicategory k
  exact hη.isUniversalMapTo_iff_isEquivalenceOver hY.1 hY hc

/-- Every derived stack `Y` has such a stack `L` with such a map. -/
theorem exists_isClassicalAmong_iff {Y : Over (animatedAlgebras k)} (hY : IsDerivedStack Y) :
    ∃ (L : Over (animatedAlgebras k)) (η : classicalPoints Y ⟶ L) (c : L ⟶ Y),
      IsUniversalMapTo IsDerivedStack η ∧
      AreNaturallyEquivalentOver Y.hom (η ≫ c).left (classicalPointsInclusion Y).left ∧
      (IsClassicalAmong IsDerivedStack Y ↔ IsEquivalenceOver L.hom Y.hom c.left) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨L, η, hη⟩ := exists_isUniversalMapTo_isDerivedStack (classicalPoints Y)
  obtain ⟨c, hc⟩ := (hη.2.2 Y hY.1 hY).exists_comp_areNaturallyEquivalentOver hY.1
    (classicalPointsInclusion Y)
  exact ⟨L, η, c, hη, hc, isClassicalAmong_iff_isEquivalenceOver hY hη hc⟩

/-- A derived stack that is the left Kan extension of its restriction to ordinary algebras, without
stackification, is classical. -/
theorem isClassicalAmong_of_isUniversalMapTo_top {Y : Over (animatedAlgebras k)}
    (hY : IsDerivedStack Y) (h : IsUniversalMapTo ⊤ (classicalPointsInclusion Y)) :
    IsClassicalAmong IsDerivedStack Y :=
  ⟨hY.1, hY, fun W hW _ => h.2.2 W hW trivial⟩

/-- Maps from a classical stack to a derived stack are determined by their values on points over
ordinary algebras. -/
theorem areNaturallyEquivalentOver_of_isClassicalAmong {Y Z : Over (animatedAlgebras k)}
    (h : IsClassicalAmong IsDerivedStack Y) (hZ : IsDerivedStack Z) {f g : Y ⟶ Z}
    (e : AreNaturallyEquivalentOver Z.hom (classicalPointsInclusion Y ≫ f).left
      (classicalPointsInclusion Y ≫ g).left) : AreNaturallyEquivalentOver Z.hom f.left g.left :=
  have := animatedAlgebras.quasicategory k
  IsUniversalMapTo.areNaturallyEquivalentOver h hZ.1 hZ e

section

variable [Algebra ℚ k]

/-- The universal derived stack under the points of a prestack on ordinary algebras is classical. -/
theorem isClassicalAmong_of_isUniversalMapTo {X : Over (nerve (CommAlgCat.{u} k) : SSet.{u + 1})}
    {Y : Over (animatedAlgebras k)}
    {η : (Over.map (animatedAlgebras.ofAlgebraFunctor k)).obj X ⟶ Y}
    (hη : IsUniversalMapTo IsDerivedStack η) : IsClassicalAmong IsDerivedStack Y :=
  isUniversalMapTo_classicalPointsInclusion hη

/-- **Essential image.**  The classical stacks are the stackified left Kan extensions of the
prestacks on ordinary algebras. -/
theorem isClassicalAmong_iff_exists (Y : Over (animatedAlgebras k)) :
    IsClassicalAmong IsDerivedStack Y ↔
      ∃ X : Over (nerve (CommAlgCat.{u} k) : SSet.{u + 1}), leftFibrations X.hom ∧
        ∃ η : (Over.map (animatedAlgebras.ofAlgebraFunctor k)).obj X ⟶ Y,
          IsUniversalMapTo IsDerivedStack η := by
  refine ⟨fun h => ?_, fun ⟨_, _, _, hη⟩ => isClassicalAmong_of_isUniversalMapTo hη⟩
  have sq := isPullback_fibreProduct Y.hom (animatedAlgebras.ofAlgebraFunctor k)
  let X : Over (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) := Over.mk
    ((fibreProduct Y.hom (animatedAlgebras.ofAlgebraFunctor k)).ι ≫
      CartesianMonoidalCategory.snd _ _)
  let e : (Over.map (animatedAlgebras.ofAlgebraFunctor k)).obj X ≅ classicalPoints Y :=
    Over.isoMk (Iso.refl _) ((Category.id_comp _).trans ((Category.assoc _ _ _).symm.trans sq.w))
  exact ⟨X, MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq h.1,
    e.hom ≫ classicalPointsInclusion Y, h.1, h.2.1, fun W hW hW' =>
      (isLocalAlong_of_isIso hW e.hom).comp (h.2.2 W hW hW')⟩

/-- A derived stack equivalent to a classical stack is classical. -/
theorem isClassicalAmong_of_isEquivalenceOver {Y Z : Over (animatedAlgebras k)}
    (hZ : IsDerivedStack Z) {e : Y ⟶ Z} (he : IsEquivalenceOver Y.hom Z.hom e.left)
    (h : IsClassicalAmong IsDerivedStack Y) : IsClassicalAmong IsDerivedStack Z := by
  have := animatedAlgebras.quasicategory k
  have := hZ.1.innerFibration
  obtain ⟨X, hX, η, hη⟩ := (isClassicalAmong_iff_exists Y).1 h
  exact isClassicalAmong_of_isUniversalMapTo ((hη.isUniversalMapTo_iff_isEquivalenceOver hZ.1 hZ
    (CatTransfer.areNaturallyEquivalentOver_rfl (η ≫ e).left)).2 he)

/-! ### Schemes, groupoids and affine derived schemes -/

/-- Every scheme has a derived stack, the universal one under its points on algebras, and this is
classical. -/
theorem exists_isClassicalAmong_scheme (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) :
    ∃ (Y : Over (animatedAlgebras k)) (η : (schemeAnimatedPoints k).obj X ⟶ Y),
      IsUniversalMapTo IsDerivedStack η ∧ IsClassicalAmong IsDerivedStack Y := by
  obtain ⟨η, hη⟩ := Classical.choose_spec (exists_isStackifiedKanExtension_schemePoints k)
  have h := (hη X).2
  exact ⟨_, 𝟙 _, ⟨h.1, h.2.1, fun W hW _ => isLocalAlong_of_isIso hW (𝟙 _)⟩,
    isClassicalAmong_of_isUniversalMapTo h⟩

/-- The derived stack of a prestack in groupoids on algebras is classical, such as the classifying
stack of a group. -/
theorem isClassicalAmong_classicalPrestack {X : ClassicalPrestack k}
    {Y : Over (animatedAlgebras k)} {η : X.animatedPoints ⟶ Y}
    (hη : IsUniversalMapTo IsDerivedStack η) : IsClassicalAmong IsDerivedStack Y :=
  isUniversalMapTo_classicalPointsInclusion hη

/-- **Affine derived schemes.**  The stack `Spec A` of an animated algebra `A` is classical exactly
when `A` is discrete. -/
theorem isClassicalAmong_spec_iff (A : (animatedAlgebras k) _⦋0⦌) :
    IsClassicalAmong IsDerivedStack (Prestack.Spec A).obj ↔ A ∈ discreteAnimatedObjects k := by
  have := animatedAlgebras.quasicategory k
  have hS : IsDerivedStack (Prestack.Spec A).obj :=
    SatakeTheory.AnimatedEquivalence.isDerivedStack_spec A
  have hA : IsStronglyInitial (Prestack.Spec.identityPoint A) :=
    HomInitial.isStronglyInitial_identity A
  constructor
  · intro h
    obtain ⟨v, hv, -⟩ := Prestack.exists_isStronglyInitial_classicalPoint A
    obtain ⟨x, hx, hxv⟩ := exists_isStronglyInitial_of_classicalPointsInclusion h hv
    have := quasicategory_of_leftFibrations (Prestack.Spec A).property
    obtain ⟨e, ⟨I⟩⟩ := hx.exists_invStruct hA
    exact Prestack.Spec.proj_identityPoint A ▸ mem_discreteAnimatedObjects_of_isInvertibleEdge k
      (isInvertibleEdge_of_invStruct (I.map (Prestack.Spec A).proj))
      (hxv ▸ ofAlgebraFunctor_mem_discreteAnimatedObjects k _)
  · intro h
    rw [← vertex_mem_fullSubcomplex_iff, ← essentialImage_ofAlgebraFunctor k] at h
    obtain ⟨R, e, he⟩ := (vertex_mem_fullSubcomplex_iff _).1 h
    obtain ⟨I⟩ := he.nonempty_invStruct
    obtain ⟨x, -, hx, hxR, -⟩ := (Prestack.Spec A).property.exists_isStronglyInitial_of_invertible
      hA (Prestack.Spec.proj_identityPoint A) I.inv ⟨⟨e, I.invHomId, I.homInvId⟩⟩
    exact isUniversalMapTo_classicalPointsInclusion_of_isStronglyInitial hS hx hxR

end

/-- **The derived self-intersection of the origin of the line**, the spectrum of the dual numbers
with `ε` in degree one, is a derived stack and not a classical one. -/
theorem not_isClassicalAmong_closedOddVertex :
    IsDerivedStack (Prestack.Spec DGExamples.closedOddVertex).obj ∧
      ¬ IsClassicalAmong IsDerivedStack (Prestack.Spec DGExamples.closedOddVertex).obj := by
  refine ⟨SatakeTheory.AnimatedEquivalence.isDerivedStack_spec _, fun h => ?_⟩
  have h₀ := ((mem_discreteAnimatedObjects_iff ℚ _).1 ((isClassicalAmong_spec_iff _).1 h)).2
  exact not_subsingleton_iff_nontrivial.2 DGExamples.nontrivial_homotopyGroup_one
    ((animatedAlgebras.isTruncated_zero_iff _).2 h₀ 1 Nat.one_pos)

/-- The point is a classical stack, over every ring. -/
theorem isClassicalAmong_point (k : Type u) [CommRing k] :
    IsClassicalAmong IsDerivedStack (Prestack.point k).obj := by
  have h := Prestack.point.isDerivedStack k
  refine isUniversalMapTo_classicalPointsInclusion_of_isStronglyInitial h
    (x := animatedAlgebras.ofAlgebra k) animatedAlgebras.isStronglyInitial_ofAlgebra
    (R := ComposableArrows.mk₀ (CommAlgCat.of k k)) (Subtype.ext ?_)
  refine Eq.trans ?_ (diagramVertex_homOfVertex_eq _)
  exact congrArg diagramVertex ((homOfVertex_curry (algebraPointsMap k)
    (ComposableArrows.mk₀ (CommAlgCat.of k k))).trans
      (algebraPointsMap_const k (CommAlgCat.of k k))).symm

end DerivedGeometry.ClassicalAmongSanity

end
