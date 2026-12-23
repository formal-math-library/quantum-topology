import Canon.DerivedGeometry.ClassifyingMap
import Canon.InfinityCat.EquivalentOver.Sanity
import Canon.Lemmas.DerivedGeometry.ClassifyingMap.TwoPointSections
import Canon.Lemmas.FurtherTheory.ClassifyingMap.UnitLoops
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Point
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.Algebra.Algebra.Rat

/-!
# Tests for maps of classifying prestacks

The map of classifying prestacks of a homomorphism preserves identities and composites, lies
over algebras, keeps the trivial torsor and acts on its automorphisms as the homomorphism acts
on points: squaring on the multiplicative group squares them, and the homomorphism from the trivial
group gives none but the identity.  The maps of classifying stacks induced by a homomorphism are
one homotopy class, and every homomorphism has one.  The identity is induced by the identity, and
it is not induced when the trivial torsors go to two separate points.
-/

namespace DerivedGeometry.ClassifyingMapSanity

universe u

open CategoryTheory Simplicial Opposite WithConv FurtherTheory

variable {k : Type u} [CommRing k] {H H' H'' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] [CommRing H''] [HopfAlgebra k H'']

/-- On points it is composition with the map of functions. -/
theorem pointsPrecomp_ofConv (π : H →ₐc[k] H') (R : CommAlgCat.{u} k)
    (s : HopfAlgebra.Points k H' R) :
    ((pointsPrecomp π R s : HopfAlgebra.Points k H R) : WithConv (H →ₐ[k] R)).ofConv =
      ((s : WithConv (H' →ₐ[k] R)).ofConv).comp (π : H →ₐ[k] H') :=
  rfl

/-- The identity homomorphism gives the identity. -/
theorem classifyingPointsMap_id :
    classifyingPointsMap (BialgHom.id k H) = 𝟙 (classifyingPoints k H) := by
  ext : 1
  rfl

/-- Composite homomorphisms give composite maps, in the opposite order on functions. -/
theorem classifyingPointsMap_comp (π : H →ₐc[k] H') (σ : H' →ₐc[k] H'') :
    classifyingPointsMap σ ≫ classifyingPointsMap π = classifyingPointsMap (σ.comp π) := by
  ext : 1
  rfl

/-- The trivial torsor goes to the trivial torsor. -/
theorem classifyingPointsMap_trivialTorsor (π : H →ₐc[k] H') :
    (classifyingPointsMap π).left.app (op ⦋0⦌) (trivialTorsor k H') = trivialTorsor k H :=
  ComposableArrows.ext₀ rfl

/-- An automorphism over the identity goes to one whose point is the composite. -/
theorem classifyingFunctor_map_elem (π : H →ₐc[k] H')
    {a b : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H'))}
    (f : a ⟶ b) :
    ((classifyingFunctor π).map f).elem = pointsPrecomp π b.base f.elem ∧
      ((classifyingFunctor π).map f).base = f.base :=
  ⟨rfl, rfl⟩

/-- The homomorphism from the trivial group kills every point. -/
theorem pointsPrecomp_counit (R : CommAlgCat.{u} k) (s : HopfAlgebra.Points k k R) :
    pointsPrecomp (Bialgebra.counitBialgHom k H) R s = 1 := by
  have : s = 1 :=
    Units.ext (WithConv.ofConv_injective (Subsingleton.elim (α := k →ₐ[k] R) _ _))
  rw [this, map_one]

/-- The automorphism of the trivial torsor given by a point goes to that of its image. -/
theorem classifyingPointsMap_torsorLoop (π : H →ₐc[k] H') (p : HopfAlgebra.Points k H' k) :
    (classifyingPointsMap π).left.app (op ⦋1⦌) (torsorLoop p) =
      torsorLoop (pointsPrecomp π (CommAlgCat.of k k) p) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Squaring on the multiplicative group** takes the automorphism of the trivial torsor given by
an invertible number to that given by its square. -/
theorem classifyingPointsMap_square (a : kˣ) :
    (classifyingPointsMap (squareMap k)).left.app (op ⦋1⦌) (torsorLoop (scalarPoint a)) =
      torsorLoop (scalarPoint (a ^ 2)) :=
  (classifyingPointsMap_torsorLoop _ _).trans
    (congrArg torsorLoop (Units.ext (WithConv.ofConv_injective (lift_comp_squareMap a))))

/-- Over the rationals squaring moves the automorphism given by `2`, and not to the identity. -/
theorem classifyingPointsMap_square_two :
    let two := torsorLoop (scalarPoint (Units.mk0 (2 : ℚ) two_ne_zero))
    (classifyingPointsMap (squareMap ℚ)).left.app (op ⦋1⦌) two ≠ two ∧
      (classifyingPointsMap (squareMap ℚ)).left.app (op ⦋1⦌) two ≠
        torsorLoop (scalarPoint (1 : ℚˣ)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg Units.val (torsorLoop_unitPoint_injective
      ((classifyingPointsMap_square _).symm.trans h))
    norm_num at this
  · have := congrArg Units.val (torsorLoop_unitPoint_injective
      ((classifyingPointsMap_square _).symm.trans h))
    norm_num at this

/-- The identity is induced by the identity homomorphism. -/
theorem isInducedClassifyingMap_id {Z : Prestack k} (η : classifyingPoints k H ⟶ Z.obj) :
    IsInducedClassifyingMap (BialgHom.id k H) η η (𝟙 Z) := by
  have := SSet.leftFibrations.innerFibration Z.property
  unfold IsInducedClassifyingMap
  rw [classifyingPointsMap_id]
  simpa using InfinityCat.EquivalentOverSanity.areNaturallyEquivalentOver_refl Z.proj η.left

/-- **Classifying stacks.**  The maps of classifying stacks induced by a homomorphism are one
homotopy class over algebras: there is such a map, and another one is induced exactly when it is
equivalent to it. -/
theorem exists_isInducedClassifyingMap_iff (π : H →ₐc[k] H') {Z' Z : Prestack k}
    {η' : classifyingPoints k H' ⟶ Z'.obj} {η : classifyingPoints k H ⟶ Z.obj}
    (h' : IsClassifyingStack k H' η') (h : IsClassifyingStack k H η) :
    ∃ f : Z' ⟶ Z, ∀ g : Z' ⟶ Z, IsInducedClassifyingMap π η' η g ↔
      InfinityCat.AreNaturallyEquivalentOver Z.proj g.hom.left f.hom.left := by
  have := animatedAlgebras.quasicategory k
  have hq := SSet.leftFibrations.isCoCartesianFibration Z.property
  obtain ⟨z, hz⟩ := (h'.2.2 Z.obj Z.property h.2.1).exists_comp_areNaturallyEquivalentOver
    Z.property (classifyingPointsMap π ≫ η)
  refine ⟨ObjectProperty.homMk z, fun g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · exact h'.areNaturallyEquivalentOver Z.property h.2.1 (f := g.hom) (f' := z)
      (InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans hq hg
        (InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm hq hz))
  · exact InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans hq
      (InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_left η'.left hg) hz

/-- A map that commutes with the map of classifying prestacks on the nose is induced. -/
theorem isInducedClassifyingMap_of_comp_eq (π : H →ₐc[k] H') {Z' Z : Prestack k}
    {η' : classifyingPoints k H' ⟶ Z'.obj} {η : classifyingPoints k H ⟶ Z.obj} {f : Z' ⟶ Z}
    (h : η' ≫ f.hom = classifyingPointsMap π ≫ η) :
    IsInducedClassifyingMap π η' η f := by
  have := SSet.leftFibrations.innerFibration Z.property
  have e : η'.left ≫ f.hom.left = (classifyingPointsMap π).left ≫ η.left :=
    congrArg CommaMorphism.left h
  unfold IsInducedClassifyingMap
  rw [e]
  exact InfinityCat.EquivalentOverSanity.areNaturallyEquivalentOver_refl _ _

/-- The identity is not induced by any homomorphism when the trivial torsors go to two separate
points. -/
theorem not_isInducedClassifyingMap_two_points (π : H →ₐc[k] H') :
    ¬ IsInducedClassifyingMap π (twoPointPrestack.ofClassifying k H' false)
      (twoPointPrestack.ofClassifying k H true) (𝟙 _) := by
  intro h
  refine twoPointPrestack.not_areNaturallyEquivalentOver_ofClassifying k H' ?_
  have e : (classifyingPointsMap π).left ≫ (twoPointPrestack.ofClassifying k H true).left =
      (twoPointPrestack.ofClassifying k H' true).left := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact Over.w (classifyingPointsMap π)
    · rfl
  rw [← e]
  simpa [IsInducedClassifyingMap] using h

open MonoidalCategory CartesianMonoidalCategory

/-- The constant prestack with two isomorphic points. -/
noncomputable def twoIsomorphicPoints (k : Type u) [CommRing k] : Prestack k :=
  ⟨Over.mk (fst (animatedAlgebras k) (nerve (Codiscrete (ULift.{u + 1} Bool)))), by
    have : SSet.KanComplex (nerve (Codiscrete (ULift.{u + 1} Bool))) :=
      @HigherCat.kanComplex_nerve_of_groupoid _
        (Groupoid.ofIsIso fun f => ⟨⟨(), rfl, rfl⟩⟩)
    exact MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (IsPullback.of_is_product' (tensorProductIsBinaryProduct _ _)
        SSet.stdSimplex.isTerminalObj₀).flip
      (InfinityFoundations.leftFibrations_toPoint _)⟩

/-- The map from a classifying prestack to the point named by `b`. -/
noncomputable def toIsomorphicPoint (k : Type u) [CommRing k] (H : Type u) [CommRing H]
    [HopfAlgebra k H] (b : Bool) : classifyingPoints k H ⟶ (twoIsomorphicPoints k).obj :=
  Over.homMk
    (lift (classifyingPoints k H).hom
      (SSet.const (nerveEquiv.symm (Codiscrete.mk (ULift.up b)))))
    (lift_fst _ _)

/-- Only equivalence is asked: between two isomorphic points the identity is induced although
the two maps to them differ. -/
theorem exists_isInducedClassifyingMap_ne :
    ∃ (Z : Prestack k) (η' : classifyingPoints k H ⟶ Z.obj) (η : classifyingPoints k H ⟶ Z.obj),
      IsInducedClassifyingMap (BialgHom.id k H) η' η (𝟙 Z) ∧
        η'.left ≫ (𝟙 Z : Z ⟶ Z).hom.left ≠
          (classifyingPointsMap (BialgHom.id k H)).left ≫ η.left := by
  refine ⟨twoIsomorphicPoints k, toIsomorphicPoint k H false, toIsomorphicPoint k H true, ?_, ?_⟩
  · have := SSet.leftFibrations.innerFibration (twoIsomorphicPoints k).property
    unfold IsInducedClassifyingMap
    rw [classifyingPointsMap_id]
    simp only [ObjectProperty.FullSubcategory.id_hom, Over.id_left, Category.comp_id,
      Category.id_comp]
    let a : nerve (Codiscrete (ULift.{u + 1} Bool)) _⦋1⦌ :=
      ComposableArrows.mk₁ (show Codiscrete.mk (ULift.up false) ⟶ Codiscrete.mk (ULift.up true)
        from ())
    refine InfinityCat.areNaturallyEquivalentOver_of_transformation
      (lift (fst _ Δ[1] ≫ (classifyingPoints k H).hom) (snd _ _ ≫ SSet.yonedaEquiv.symm a))
      ?_ ?_ ?_ fun c => ?_
    · refine CartesianMonoidalCategory.hom_ext _ _ (by simp; rfl) ?_
      refine (Category.assoc _ _ _).trans
        ((congrArg (SSet.ι₀ ≫ ·) (lift_snd _ _)).trans (Eq.trans ?_ (lift_snd _ _).symm))
      ext n x
      rfl
    · refine CartesianMonoidalCategory.hom_ext _ _ (by simp; rfl) ?_
      refine (Category.assoc _ _ _).trans
        ((congrArg (SSet.ι₁ ≫ ·) (lift_snd _ _)).trans (Eq.trans ?_ (lift_snd _ _).symm))
      ext n x
      rfl
    · exact (lift_fst _ _).trans (congrArg _ (lift_fst _ _).symm)
    · let g : Codiscrete.mk (ULift.up.{u + 1} false) ⟶ Codiscrete.mk (ULift.up.{u + 1} true) := ()
      let φ : nerve (Codiscrete (ULift.{u + 1} Bool)) ⟶
          animatedAlgebras k ⊗ nerve (Codiscrete (ULift.{u + 1} Bool)) :=
        lift (SSet.const ((classifyingPoints k H).hom.app _ c)) (𝟙 _)
      have : IsIso g := ⟨⟨(), rfl, rfl⟩⟩
      refine InfinityCat.isInvertibleEdge_of_edge_eq (f := (nerve.edgeMk g).map φ) ?_
        (((InfinityCat.EquivalenceSanity.isInvertibleEdge_nerve_iff g).2 this).map φ)
      show φ.app _ a = _
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv a, ← SSet.yonedaEquiv_comp]
      refine congrArg SSet.yonedaEquiv ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · refine Eq.trans (by simp [φ]) (((Category.assoc _ _ _).trans
          ((congrArg (lift (SSet.const c) (𝟙 Δ[1]) ≫ ·) (lift_fst _ _)).trans
            ((lift_fst_assoc _ _ _).trans (SSet.const_comp _ _)))).symm)
      · refine Eq.trans (by simp [φ]) (((Category.assoc _ _ _).trans
          ((congrArg (lift (SSet.const c) (𝟙 Δ[1]) ≫ ·) (lift_snd _ _)).trans
            (lift_snd_assoc _ _ _))).symm)
  · intro h
    have h1 := congrArg (fun g => g.app (op ⦋0⦌) (trivialTorsor k H)) h
    have h2 := congrArg (fun z => (nerveEquiv z.2 : Codiscrete (ULift.{u + 1} Bool)).as.down) h1
    exact Bool.false_ne_true h2

end DerivedGeometry.ClassifyingMapSanity
