import Canon.DerivedGeometry.BaseChange
import Canon.DerivedGeometry.PerfectStack.Sanity
import Canon.Lemmas.DerivedGeometry.AnimatedInitial
import Canon.Lemmas.DerivedGeometry.EmptyDMod
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectStackTransfer
import Canon.Lemmas.FurtherTheorems.PerfectStacks.Equivalence
import Canon.Lemmas.StatementNotions.DerivedGeometry.BaseChange.Examples

/-!
# Tests of perfect morphisms

* `isPerfectMorphism_of_isAffineMorphism`: affine morphisms are perfect, whatever the target; so are
  identities, `isPerfectMorphism_id`, and maps of affine derived schemes, `isPerfectMorphism_spec`.
* `isPerfectMorphism_fst`: base changes of perfect morphisms are perfect, and by
  `isPerfectMorphism_iff_fst` a morphism is perfect when its base changes to affines are.
* `isPerfectStack_of_isPerfectMorphism`: over an affine derived scheme the source of a perfect
  morphism is a perfect stack, and so it is over the point.
* `exists_isDerivedStack_not_isPerfectMorphism_toPoint`: the union of the open and closed points of
  the spectrum of a countable product of copies of `ℚ` is a derived stack with affine diagonal whose
  map to the point is no perfect morphism, though its identity is one.
* `isCompact_structureSheaf_fibre`: on the fibres over affines the structure sheaf is compact.
* `exists_isPerfectMorphism_not_isAffineMorphism`: the map from the prestack without points to the
  point is perfect and not affine.
* `not_isPerfectMorphism_twoPoints`: two copies of the point, a prestack that is no stack, have no
  perfect morphism to the point.
-/

namespace FurtherTheory.PerfectMorphismSanity

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open DerivedGeometry DerivedGeometry.Prestack InfinityCat FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- The first projection of the fibre product with an identity is an equivalence on points. -/
theorem isEquivalence_fst_id {A Y : Prestack k} (u : A ⟶ Y) :
    InfinityCat.IsEquivalence (Hom.points (fibreProduct.fst u (𝟙 Y))) :=
  isEquivalence_of_pointwise
    (isPointwiseEquivalence_of_rlp ((isPointwiseEquivalence_id Y).rlp_monomorphisms_fst u))

/-- Example: the empty stack, whose points are the zero algebras, over the point. -/
theorem isPerfectMorphism_toPoint_zeroLocus :
    IsPerfectMorphism (toPoint (⟨zeroLocus k, leftFibrations_zeroLocus k⟩ : Prestack k)) :=
  StatementNotions.isPerfectMorphism_toPoint_zeroLocus

/-- Affine morphisms are perfect, whatever their target. -/
theorem isPerfectMorphism_of_isAffineMorphism {X Y : Prestack k} (f : X ⟶ Y)
    (hf : IsAffineMorphism (Hom.points f)) : IsPerfectMorphism f := fun A u => by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  obtain ⟨x, hx⟩ := exists_isStronglyInitial_fibreProduct_id u
  obtain ⟨v, hv⟩ := hf.exists_isStronglyInitial_pullback
    (fibreProduct.leftFibrations_snd u (𝟙 Y)) hx
  obtain ⟨w, hw⟩ := (exists_isStronglyInitial_iff_of_iso
    (fibreProduct.isPullback_mapRight_snd u (𝟙 Y) f).isoPullback).2 ⟨v, hv⟩
  have h := FurtherNotions.isPerfectStack_of_isStronglyInitial
    (Y := Prestack.fibreProduct u (f ≫ 𝟙 Y)) hw
  rwa [Category.comp_id] at h

/-- Every map between affines is a perfect morphism. -/
theorem isPerfectMorphism_spec {A B : (animatedAlgebras k) _⦋0⦌} (f : Spec A ⟶ Spec B) :
    IsPerfectMorphism f := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (Spec B).property
  refine isPerfectMorphism_of_isAffineMorphism f (isAffineMorphism_of_isStronglyInitial
    hasPushouts _ (Spec B).property ?_ ⟨_, AffineOpenPoints.isStronglyInitial_identityPoint A⟩
    ⟨_, AffineOpenPoints.isStronglyInitial_identityPoint B⟩)
  rw [Hom.points_proj]
  exact (Spec A).property

/-- Every identity is a perfect morphism. -/
theorem isPerfectMorphism_id (Y : Prestack k) : IsPerfectMorphism (𝟙 Y) := fun A u =>
  (isPerfectStack_iff_of_isEquivalence _ (isEquivalence_fst_id u)).2
    (FurtherNotions.isPerfectStack_spec A)

/-- A perfect morphism to an affine has a perfect stack as source. -/
theorem isPerfectStack_of_isPerfectMorphism {A : (animatedAlgebras k) _⦋0⦌} {X : Prestack k}
    (f : X ⟶ Spec A) (hf : IsPerfectMorphism f) : IsPerfectStack X :=
  (isPerfectStack_iff_of_isEquivalence (fibreProduct.snd (𝟙 (Spec A)) f)
    (isEquivalence_of_pointwise (isPointwiseEquivalence_of_rlp
      (InfinityCat.pathFibreProduct.trivialFibrations_snd_id f.hom (Spec A).property)))).1
    (hf A (𝟙 _))

/-- A base change of a perfect morphism is a perfect morphism. -/
theorem isPerfectMorphism_fst {X Y Y' : Prestack k} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (hf : IsPerfectMorphism f) : IsPerfectMorphism (fibreProduct.fst g f) := fun A u =>
  (isPerfectStack_iff_of_isEquivalence _ (isEquivalence_pasteFst u g f)).1 (hf A (u ≫ g))

/-- A perfect morphism to the point has a perfect stack as source: the ground ring is the initial
algebra. -/
theorem isPerfectStack_of_isPerfectMorphism_toPoint {X : Prestack k}
    (hX : IsPerfectMorphism (toPoint X)) : IsPerfectStack X := by
  have := animatedAlgebras.quasicategory k
  let A : (animatedAlgebras k) _⦋0⦌ := animatedAlgebras.ofAlgebra k
  let u := toPoint (Spec A)
  have : IsIso (Limits.pullback.fst (point k).obj.hom (point k).obj.hom) :=
    inferInstanceAs (IsIso (Limits.pullback.fst (𝟙 (animatedAlgebras k : SSet.{u + 1})) (𝟙 _)))
  have he : trivialFibrations (SSet.VerticalPath.ends (point k).obj.hom) := by
    rw [← Category.comp_id (SSet.VerticalPath.ends (point k).obj.hom),
      ← IsIso.hom_inv_id (Limits.pullback.fst (point k).obj.hom (point k).obj.hom),
      ← Category.assoc, SSet.VerticalPath.ends_fst]
    exact MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp _ _
      (point k).property.rlp_monomorphisms_source (MorphismProperty.rlp_of_isIso _ _)
  have hA : trivialFibrations (InfinityCat.altSlice.forget
      (SSet.const A : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k)) :=
    InfinityCat.HomInitial.trivialFibrations_forget
      (InfinityCat.IsStronglyInitial.isHomInitial animatedAlgebras.isStronglyInitial_ofAlgebra)
  have ht : trivialFibrations (Hom.points (fibreProduct.snd u (toPoint X))) :=
    MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp _ _
      (trivialFibrations_of_isPullback (IsPullback.of_hasPullback
        (InfinityCat.imagesOfPair u.hom (toPoint X).hom)
        (SSet.VerticalPath.ends (point k).obj.hom)).flip he)
      (trivialFibrations_of_isPullback (IsPullback.of_hasPullback
        (InfinityCat.altSlice.forget (SSet.const A : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k))
        X.proj) hA)
  exact (isPerfectStack_iff_of_isEquivalence (fibreProduct.snd u (toPoint X))
    (isEquivalence_of_pointwise (isPointwiseEquivalence_of_rlp ht))).1 (hX A u)

/-- Perfection of a morphism is seen on its base changes to the affines over the target. -/
theorem isPerfectMorphism_iff_fst {X Y : Prestack k} (f : X ⟶ Y) :
    IsPerfectMorphism f ↔ ∀ (A : (animatedAlgebras k) _⦋0⦌) (u : Spec A ⟶ Y),
      IsPerfectMorphism (fibreProduct.fst u f) :=
  ⟨fun hf _ u => isPerfectMorphism_fst f u hf,
    fun h A u => isPerfectStack_of_isPerfectMorphism _ (h A u)⟩

/-- On every fibre of a perfect morphism over an affine the structure sheaf is compact and
dualisable. -/
theorem isCompact_structureSheaf_fibre {X Y : Prestack k} (f : X ⟶ Y) (hf : IsPerfectMorphism f)
    {A : (animatedAlgebras k) _⦋0⦌} (u : Spec A ⟶ Y) :
    SSet.IsCardinalCompact Cardinal.aleph0.{u} (structureSheaf (fibreProduct u f)) ∧
      InfinityCat.IsDualisable (qcohProj (fibreProduct u f))
        (structureSheaf (fibreProduct u f)) :=
  PerfectStackSanity.isCompact_structureSheaf (hf A u)

/-- A derived stack with affine diagonal that is no perfect stack: its map to the point is no
perfect morphism, its identity is one. -/
theorem exists_isDerivedStack_not_isPerfectMorphism_toPoint :
    ∃ Y : Prestack (ℕ → ULift.{u} ℚ), IsDerivedStack Y.obj ∧ HasAffineDiagonal Y.proj ∧
      ¬ IsPerfectStack Y ∧ ¬ IsPerfectMorphism (toPoint Y) ∧ IsPerfectMorphism (𝟙 Y) :=
  have ⟨Y, hY, hd, _, hp⟩ :=
    PerfectStackSanity.exists_isDerivedStack_hasAffineDiagonal_not_isPerfectStack
  ⟨Y, hY, hd, hp, fun h => hp (isPerfectStack_of_isPerfectMorphism_toPoint h),
    isPerfectMorphism_id Y⟩

/-- A map from a prestack without points is a perfect morphism. -/
theorem isPerfectMorphism_of_isEmpty {X Y : Prestack k} (f : X ⟶ Y)
    (hX : ∀ n, IsEmpty (X.points _⦋n⦌)) : IsPerfectMorphism f := fun _ u =>
  PerfectStackSanity.isPerfectStack_of_isEmpty _ fun n =>
    ⟨fun z => (hX n).false ((Hom.points (fibreProduct.snd u f)).app _ z)⟩

/-- Some perfect morphism is not affine: the map to the point from the prestack without points. -/
theorem exists_isPerfectMorphism_not_isAffineMorphism :
    ∃ X : Prestack k, IsPerfectMorphism (toPoint X) ∧
      ¬ IsAffineMorphism (Hom.points (toPoint X)) :=
  ⟨emptyLocus k, isPerfectMorphism_of_isEmpty _ fun _ => isEmpty_points_emptyLocus _, fun h =>
    (h (animatedAlgebras.ofAlgebra k)).elim fun c _ => (isEmpty_points_emptyLocus _).false c.1.1⟩

/-- Two disjoint points are no perfect stack. -/
theorem not_isPerfectStack_twoPoints : ¬ IsPerfectStack (Prestack.twoPoints k) := fun h => by
  obtain ⟨A, -⟩ := exists_subsingleton_piZero k
  let y (b : Bool) : (Prestack.twoPoints k).points _⦋0⦌ := (A, ⟨b⟩)
  obtain ⟨z, ⟨e⟩, ⟨e'⟩⟩ := exists_common_target h.1 (y false) (y true) rfl
  exact Bool.false_ne_true (congrArg ULift.down
    ((Prestack.twoPoints.label_eq_of_edge e).trans (Prestack.twoPoints.label_eq_of_edge e').symm))

/-- A perfect morphism whose target is no perfect stack: a map to two disjoint points from a
prestack without points. -/
theorem exists_isPerfectMorphism_not_isPerfectStack :
    ∃ (X Y : Prestack k) (f : X ⟶ Y), IsPerfectMorphism f ∧ ¬ IsPerfectStack Y := by
  have f : emptyLocus k ⟶ Prestack.twoPoints k :=
    ObjectProperty.homMk (Over.homMk (lift (emptyLocus k).proj
      (SSet.const (⟨true⟩ : ULift.{u + 1} Bool))) (lift_fst _ _))
  have hX : ∀ n, IsEmpty ((emptyLocus k).points _⦋n⦌) := fun _ => isEmpty_points_emptyLocus _
  exact ⟨emptyLocus k, Prestack.twoPoints k, f, isPerfectMorphism_of_isEmpty f hX,
    not_isPerfectStack_twoPoints⟩

/-- Two disjoint points over the point are no perfect morphism. -/
theorem not_isPerfectMorphism_twoPoints :
    ¬ IsPerfectMorphism (toPoint (Prestack.twoPoints k)) := by
  obtain ⟨A, -⟩ := exists_subsingleton_piZero k
  let s (b : Bool) : Spec A ⟶ Prestack.twoPoints k :=
    ObjectProperty.homMk (Over.homMk (lift (Spec A).proj
      (SSet.const (⟨b⟩ : ULift.{u + 1} Bool))) (lift_fst _ _))
  have hu : ∀ {W : Prestack k} (f g : W ⟶ point k), f = g := fun f g =>
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((Category.comp_id _).symm.trans
      ((Over.w f.hom).trans ((Over.w g.hom).symm.trans (Category.comp_id _)))))
  refine StatementNotions.not_isPerfectMorphism_of_lifts (s false) (s true)
    (hu _ (toPoint (Spec A))) (hu _ _) fun z h => ?_
  obtain ⟨⟨e₀⟩, ⟨e₁⟩⟩ := h
  exact Bool.false_ne_true (congrArg ULift.down
    ((Prestack.twoPoints.label_eq_of_edge e₀).trans (Prestack.twoPoints.label_eq_of_edge e₁).symm))

end FurtherTheory.PerfectMorphismSanity
