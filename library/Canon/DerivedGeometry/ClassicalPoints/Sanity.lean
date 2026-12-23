import Canon.DerivedGeometry.ClassicalPoints
import Canon.DerivedGeometry.DeRhamPrestack
import Canon.DerivedGeometry.DiscreteAlgebras.Sanity
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassifyingPairs
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ExtensionPoints
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.OrdinaryAlgebras
import Canon.Lemmas.DerivedGeometry.FunctorPrestackMaps
import Canon.Lemmas.DerivedGeometry.ReducedPoints.SpecComponents
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Analysis.Complex.Basic

/-!
# Tests of points over discrete algebras

The points of a prestack in groupoids lie over the discrete algebras of their algebras, as a left
fibration over ordinary algebras with the groupoids as fibres.  `Spec B` has a point over `R`
exactly when `B` maps to `R`, and the classifying prestack of the multiplicative group has a point
with the units as loops.  The map of classifying prestacks of a homomorphism is injective on edges
exactly when the homomorphism is.

The points over discrete algebras are the pairs with one image, and a simplicial set of points over
discrete algebras loses none of its vertices.  Those of `Spec A` are the maps out of `π₀(A)`; all
animated algebras have the commutative algebras as classical points, and the single point `Spec ℚ`
has none over the zero algebra.  Restriction to discrete algebras has as left adjoint the extension
to animated algebras and as right adjoint `F ↦ (A ↦ F(π₀ A))`, and the restriction of the left Kan
extension of a prestack in groupoids is that prestack.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace DerivedGeometry.ClassicalPointsSanity

variable {k : Type u} [CommRing k]

/-- A point over `R` lies over the image of `R`. -/
theorem animatedPoints_vertex (X : ClassicalPrestack k) (a : X.obj) :
    X.animatedPoints.hom.app (op ⦋0⦌) (ComposableArrows.mk₀ a) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ (X.p.obj a)) := by
  change (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) _ = _
  congr 1
  exact ComposableArrows.ext₀ rfl

/-- The map of a morphism of prestacks sends a point to its image. -/
theorem animatedPointsMap_vertex {X Y : ClassicalPrestack k}
    (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (a : X.obj) :
    (ClassicalPrestack.animatedPointsMap F).left.app (op ⦋0⦌) (ComposableArrows.mk₀ a) =
      ComposableArrows.mk₀ (F.obj a) :=
  ComposableArrows.ext₀ rfl

/-- The map of the identity is the identity, and that of a composite is the composite. -/
theorem animatedPointsMap_id_comp {X Y Z : ClassicalPrestack k}
    (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    ClassicalPrestack.animatedPointsMap (BasedFunctor.id X.toBasedCategory) = 𝟙 X.animatedPoints ∧
      ClassicalPrestack.animatedPointsMap (BasedFunctor.comp F G) =
        ClassicalPrestack.animatedPointsMap F ≫ ClassicalPrestack.animatedPointsMap G :=
  ⟨Over.OverMorphism.ext rfl, Over.OverMorphism.ext rfl⟩

/-- The points form a left fibration over ordinary algebras, whose fibre over `R` is the nerve of
the groupoid of points over `R`. -/
theorem exists_leftFibration_animatedPoints (X : ClassicalPrestack k) :
    ∃ π : X.animatedPoints.left ⟶ nerve (CommAlgCat.{u} k), SSet.leftFibrations π ∧
      π ≫ animatedAlgebras.ofAlgebraFunctor k = X.animatedPoints.hom ∧
      ∀ R : CommAlgCat.{u} k, Nonempty (nerve (X.p.Fiber R) ≅
        pullback π (SSet.const (nerveEquiv.symm R) : Δ[0] ⟶ nerve (CommAlgCat.{u} k))) :=
  ⟨X.pointsProjection, X.leftFibrations_pointsProjection, rfl,
    fun R => ⟨(X.isPullback_fibre R).isoPullback⟩⟩

/-- Example: `Spec B` has a point over the discrete algebra of `R` exactly when there is a map of
algebras from `B` to `R`. -/
theorem exists_animatedPoint_spec_iff (B R : CommAlgCat.{u} k) :
    (∃ v : (ClassicalPrestack.ofFunctor (coyoneda.obj (op B))).animatedPoints.left _⦋0⦌,
      (ClassicalPrestack.ofFunctor (coyoneda.obj (op B))).animatedPoints.hom.app _ v =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)) ↔
      Nonempty (B ⟶ R) := by
  refine ⟨fun ⟨v, hv⟩ => ?_, fun ⟨f⟩ => ⟨ComposableArrows.mk₀ ⟨R, f⟩, ?_⟩⟩
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
    obtain ⟨e⟩ := nonempty_iso_of_ofAlgebraFunctor_eq ((animatedPoints_vertex _ a).symm.trans hv)
    exact ⟨a.2 ≫ e.hom⟩
  · exact animatedPoints_vertex _ _

/-- Non-example: the affine scheme of the complex numbers has no real point. -/
theorem not_exists_animatedPoint_complex :
    ¬ ∃ v : (ClassicalPrestack.ofFunctor
        (coyoneda.obj (op (CommAlgCat.of ℝ ℂ)))).animatedPoints.left _⦋0⦌,
      (ClassicalPrestack.ofFunctor
        (coyoneda.obj (op (CommAlgCat.of ℝ ℂ)))).animatedPoints.hom.app _ v =
          (animatedAlgebras.ofAlgebraFunctor ℝ).app (op ⦋0⦌)
            (ComposableArrows.mk₀ (CommAlgCat.of ℝ ℝ)) := by
  rw [exists_animatedPoint_spec_iff]
  rintro ⟨f⟩
  have h : f.hom Complex.I * f.hom Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have h' : ∀ x : ℝ, x * x ≠ -1 := fun x hx => by nlinarith
  exact h' _ h

/-- The classifying prestack of a functor of groups `G` has a point over the ground ring whose loops
are the elements of `G(k)`. -/
theorem exists_loops_classifying (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) :
    ∃ v : (ClassicalPrestack.classifying G).animatedPoints.left _⦋0⦌,
      (ClassicalPrestack.classifying G).animatedPoints.hom.app _ v =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (CommAlgCat.of k k)) ∧
      Nonempty (SSet.Edge v v ≃ G.obj (CommAlgCat.of k k)) := by
  let a : (ClassicalPrestack.classifying G).obj := ⟨CommAlgCat.of k k, PUnit.unit⟩
  refine ⟨nerveEquiv.symm a, animatedPoints_vertex _ a, ⟨nerve.homEquiv.trans
    { toFun f := f.elem
      invFun g := ⟨𝟙 _, g, rfl⟩
      left_inv f := ActedFunctor.QuotientPoint.Hom.ext
        (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k) _ _)) rfl
      right_inv _ := rfl }⟩⟩

/-- Example: for the multiplicative group these loops are the units of the ground ring. -/
theorem exists_loops_multiplicativeGroup :
    ∃ v : (ClassicalPrestack.classifying (forget₂ (CommAlgCat.{u} k) CommRingCat ⋙
        forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙
          forget₂ CommGrpCat GrpCat)).animatedPoints.left _⦋0⦌,
      Nonempty (SSet.Edge v v ≃ kˣ) :=
  let ⟨v, _, h⟩ := exists_loops_classifying _
  ⟨v, h⟩

/-- The map of classifying prestacks of a homomorphism of functors of groups is injective on edges
exactly when the homomorphism is injective. -/
theorem injective_animatedPointsMap_classifyingHom_iff {G G' : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    (φ : G' ⟶ G) :
    Function.Injective ((ClassicalPrestack.animatedPointsMap
      (ClassicalPrestack.classifyingHom φ)).left.app (op ⦋1⦌)) ↔
      ∀ R, Function.Injective (φ.app R) := by
  let F := (ClassicalPrestack.classifyingHom φ).toFunctor
  refine ⟨fun h R g g' hg => ?_, fun h e e' he => ?_⟩
  · let loop (g : G'.obj R) : (⟨R, PUnit.unit⟩ : (ClassicalPrestack.classifying G').obj) ⟶
      ⟨R, PUnit.unit⟩ := ⟨𝟙 R, g, rfl⟩
    have he : F.map (loop g) = F.map (loop g') := ActedFunctor.QuotientPoint.Hom.ext rfl hg
    have h' := @h (ComposableArrows.mk₁ (loop g)) (ComposableArrows.mk₁ (loop g'))
      (ComposableArrows.ext₁ rfl rfl (he.trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
    have h'' := congrArg (fun s : ComposableArrows (ClassicalPrestack.classifying G').obj 1 =>
      Arrow.mk s.hom) h'
    have h₃ : loop g = loop g' := (Arrow.mk_inj _ _).1 h''
    exact congrArg ActedFunctor.QuotientPoint.Hom.elem h₃
  · obtain ⟨⟨R, x⟩, ⟨S, y⟩, f, hf⟩ := ComposableArrows.mk₁_surjective e
    obtain ⟨⟨R', x'⟩, ⟨S', y'⟩, f', hf'⟩ := ComposableArrows.mk₁_surjective e'
    subst hf hf'
    have h' := congrArg (fun s : ComposableArrows (ClassicalPrestack.classifying G).obj 1 =>
      Arrow.mk s.hom) he
    obtain rfl : R = R' := congrArg (fun s => s.left.base) h'
    obtain rfl : S = S' := congrArg (fun s => s.right.base) h'
    have h₁ : F.map f = F.map f' := (Arrow.mk_inj _ _).1 h'
    exact congrArg ComposableArrows.mk₁ (ActedFunctor.QuotientPoint.Hom.ext
      (congrArg ActedFunctor.QuotientPoint.Hom.base h₁ :)
      (h _ (congrArg ActedFunctor.QuotientPoint.Hom.elem h₁ :)))

/-- A simplex has a lift to the points over discrete algebras exactly when its image is the image
of a chain of commutative algebras. -/
theorem mem_range_inclusion_iff (Y : Over (animatedAlgebras k)) (n : SimplexCategoryᵒᵖ)
    (y : Y.left.obj n) :
    (∃ z, (classicalPointsInclusion Y).left.app n z = y) ↔
      ∃ r, Y.hom.app n y = (animatedAlgebras.ofAlgebraFunctor k).app n r :=
  ⟨fun ⟨⟨⟨y', r⟩, h⟩, hy⟩ => ⟨r, by rw [← hy]; exact h⟩, fun ⟨r, h⟩ => ⟨⟨(y, r), h⟩, rfl⟩⟩

/-- Every point of a prestack in groupoids is a point over a discrete algebra. -/
theorem inclusion_surjective_animatedPoints (X : ClassicalPrestack k) (n : SimplexCategoryᵒᵖ) :
    Function.Surjective ((classicalPointsInclusion X.animatedPoints).left.app n) :=
  fun y => (mem_range_inclusion_iff _ n y).2 ⟨X.pointsProjection.app n y, rfl⟩

/-- A simplicial set with no point over a discrete algebra has no classical points. -/
theorem isEmpty_classicalPoints (Y : Over (animatedAlgebras k)) (n : SimplexCategoryᵒᵖ)
    (h : ∀ y r, Y.hom.app n y ≠ (animatedAlgebras.ofAlgebraFunctor k).app n r) :
    IsEmpty ((classicalPoints Y).left.obj n) :=
  ⟨fun z => h z.1.1 z.1.2 z.2⟩

/-- Example: all animated algebras, over themselves, have the commutative algebras as points
over discrete algebras. -/
theorem bijective_classicalPoints_final (n : SimplexCategoryᵒᵖ) :
    Function.Bijective fun z : (classicalPoints (Over.mk (𝟙 (animatedAlgebras k)))).left.obj n =>
      z.1.2 :=
  ⟨fun z w h => Subtype.ext (Prod.ext (z.2.trans ((congrArg _ h).trans w.2.symm)) h),
    fun r => ⟨⟨((animatedAlgebras.ofAlgebraFunctor k).app n r, r), rfl⟩, rfl⟩⟩

/-- The points over discrete algebras, over the nerve of the category of algebras. -/
abbrev toAlgebras (Y : Over (animatedAlgebras k)) :
    (classicalPoints Y).left ⟶ nerve (CommAlgCat.{u} k) :=
  (fibreProduct Y.hom (animatedAlgebras.ofAlgebraFunctor k)).ι ≫ snd _ _

/-- The points over discrete algebras are the pullback along the discrete embedding. -/
theorem isPullback_classicalPoints (Y : Over (animatedAlgebras k)) :
    IsPullback (classicalPointsInclusion Y).left (toAlgebras Y) Y.hom
      (animatedAlgebras.ofAlgebraFunctor k) :=
  isPullback_fibreProduct _ _

/-- For a prestack, given by its left fibration, they are a left fibration over the nerve of the
category of algebras: the restriction of the prestack to ordinary algebras. -/
theorem leftFibrations_toAlgebras (Y : Prestack k) : SSet.leftFibrations (toAlgebras Y.obj) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (isPullback_classicalPoints Y.obj) Y.property

/-- Example: the points over ordinary algebras of the affine derived scheme of an animated algebra
`A` are the maps out of `π₀(A)`. -/
theorem exists_trivialFibration_classicalPoints_spec (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ e : (classicalPoints (Prestack.Spec A).obj).left ⟶ (ClassicalPrestack.ofFunctor
        (coyoneda.obj (op (nerveEquiv ((animatedAlgebras.piZero k).app _ A))))).points,
      SSet.trivialFibrations e ∧ e ≫ ClassicalPrestack.pointsProjection _ = toAlgebras _ := by
  let F := Prestack.componentPoints A
  let i : (classicalPoints (functorPrestack F).obj).left ⟶ (ClassicalPrestack.ofFunctor F).points :=
    classicalElements F
  have hi : IsIso i := Iso.isIso_hom _
  exact ⟨classicalPointsMap (Prestack.specToComponents A).hom ≫ i,
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp.comp_mem _ _
      (Prestack.rlp_classicalPointsMap_specToComponents A) fun _ _ _ _ => inferInstance,
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (classicalElements_π F)).trans
      (classicalPointsMap_algebra _))⟩

/-- Extension to animated algebras is left adjoint to restriction: the maps over animated algebras
from the animated points of a prestack in groupoids `X` to `Y` are the maps over algebras from the
points of `X` to the points of `Y` over discrete algebras. -/
theorem exists_equiv_animatedPoints_hom (X : ClassicalPrestack k) (Y : Over (animatedAlgebras k)) :
    ∃ e : (X.animatedPoints ⟶ Y) ≃
        {m : X.points ⟶ (classicalPoints Y).left // m ≫ toAlgebras Y = X.pointsProjection},
      ∀ f : X.animatedPoints ⟶ Y, (e f).1 ≫ (classicalPointsInclusion Y).left = f.left :=
  let h := isPullback_classicalPoints Y
  ⟨{ toFun f := ⟨h.lift f.left X.pointsProjection (Over.w f), h.lift_snd _ _ _⟩
     invFun m := Over.homMk (m.1 ≫ (classicalPointsInclusion Y).left)
       ((Category.assoc _ _ _).trans ((congrArg (m.1 ≫ ·) h.w).trans
         ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) m.2))))
     left_inv _ := Over.OverMorphism.ext (h.lift_fst _ _ _)
     right_inv m := Subtype.ext
       (h.hom_ext (h.lift_fst _ _ _) ((h.lift_snd _ _ _).trans m.2.symm)) },
    fun _ => h.lift_fst _ _ _⟩

/-- Right Kan extension is right adjoint to restriction: the maps from a prestack `X` to
`A ↦ F(π₀ A)` are the maps over algebras from the points of `X` over ordinary algebras to those of
`F`. -/
theorem exists_equiv_hom_functorPrestack (X : Prestack k) (F : CommAlgCat.{u} k ⥤ Type u) :
    ∃ e : (X ⟶ functorPrestack F) ≃ {m : (classicalPoints X.obj).left ⟶
        (ClassicalPrestack.ofFunctor F).points //
          m ≫ (ClassicalPrestack.ofFunctor F).pointsProjection = toAlgebras X.obj},
      ∀ f, (e f).1 = classicalPointsMap f.hom ≫ classicalElements F := by
  have hm (f : X ⟶ functorPrestack F) : (classicalPointsMap f.hom ≫ classicalElements F) ≫
      nerveMap (CategoryOfElements.π F) = toAlgebras X.obj :=
    (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (classicalElements_π F)).trans (classicalPointsMap_algebra _))
  exact ⟨Equiv.ofBijective (fun f => ⟨_, hm f⟩)
    ⟨fun f _ h =>
        (existsUnique_hom_functorPrestack (hm f)).unique rfl (congrArg Subtype.val h).symm,
      fun m => (existsUnique_hom_functorPrestack m.2).exists.imp fun _ h => Subtype.ext h⟩,
    fun _ => rfl⟩

/-- Every prestack in groupoids has a left Kan extension to animated algebras: a universal map from
its animated points to a left fibration. -/
theorem exists_extension (X : ClassicalPrestack k) :
    ∃ (D : Over (animatedAlgebras k)) (i : X.animatedPoints ⟶ D), SSet.IsUniversalMapTo ⊤ i := by
  let e (j : PEmpty.{u + 2}) :
      Over.mk (𝟙 (animatedAlgebras k)) ⟶ Over.mk (𝟙 (animatedAlgebras k)) := j.elim
  have : ∀ j, Mono (e j).left := fun j => j.elim
  exact SSet.exists_isUniversalMapTo_of_mono e ⊤
    (fun _ _ => ⟨fun _ j => j.elim, fun _ => trivial⟩) X.animatedPoints

/-- The points of the left Kan extension over discrete algebras are those of the prestack. -/
theorem exists_isEquivalence_classicalPoints_extension (X : ClassicalPrestack k)
    {D : Over (animatedAlgebras k)} {i : X.animatedPoints ⟶ D} (hi : SSet.IsUniversalMapTo ⊤ i) :
    ∃ m : X.points ⟶ (classicalPoints D).left, m ≫ toAlgebras D = X.pointsProjection ∧
      m ≫ (classicalPointsInclusion D).left = i.left ∧ InfinityCat.IsEquivalence m := by
  have h := isPullback_classicalPoints D
  have hD : SSet.leftFibrations (pullback.snd D.hom (animatedAlgebras.ofAlgebraFunctor k)) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _) hi.1
  have := hD.innerFibration
  have : SSet.Quasicategory X.points := inferInstanceAs (SSet.Quasicategory (nerve _))
  have := SSet.quasicategory_of_innerFibration
    (pullback.snd D.hom (animatedAlgebras.ofAlgebraFunctor k))
  have he :=
    (X.isEquivalenceOver_extensionPoints hi.1 i fun W hW => hi.2.2 W hW trivial).isEquivalence
  refine ⟨X.toExtensionPoints i ≫ h.isoPullback.inv, ?_, ?_,
    he.comp (InfinityCat.isEquivalence_of_isIso _)⟩
  · rw [Category.assoc, h.isoPullback_inv_snd]
    exact pullback.lift_snd _ _ _
  · rw [Category.assoc, h.isoPullback_inv_fst]
    exact pullback.lift_fst _ _ _

/-- The rationals, as a simplicial set over animated algebras with one vertex. -/
abbrev rationals : Over (animatedAlgebras ℚ) :=
  Over.mk (SSet.const ((animatedAlgebras.ofAlgebraFunctor ℚ).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (CommAlgCat.of ℚ ℚ))) : Δ[0] ⟶ animatedAlgebras ℚ)

/-- Example: the rationals are a classical point of this simplicial set. -/
theorem exists_classicalPoint_rationals :
    ∃ z : (classicalPoints rationals).left _⦋0⦌,
      z.1.2 = ComposableArrows.mk₀ (CommAlgCat.of ℚ ℚ) :=
  ⟨⟨(SSet.yonedaEquiv (𝟙 Δ[0]), ComposableArrows.mk₀ (CommAlgCat.of ℚ ℚ)),
    by
      change rationals.hom.app _ _ = _
      simp
      rfl⟩, rfl⟩

/-- Non-example: no classical point of it lies over the zero algebra. -/
theorem not_exists_classicalPoint_zero :
    ¬ ∃ z : (classicalPoints rationals).left _⦋0⦌,
      z.1.2 = ComposableArrows.mk₀ (CommAlgCat.of ℚ PUnit.{1}) := by
  rintro ⟨⟨⟨t, r⟩, h⟩, rfl : r = _⟩
  refine DiscreteAlgebrasSanity.rationals_ne_zero_algebra (congrArg Subtype.val ?_)
  have h' : rationals.hom.app _ t = _ := h
  simp at h'
  exact h'

end DerivedGeometry.ClassicalPointsSanity

end
