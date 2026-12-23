import Canon.LanglandsStatement.Hecke.Local
import Canon.LanglandsStatement.Hecke.Stack
import Canon.Lemmas.LanglandsSpectral.HK.Segal.DiscLifts
import Canon.Lemmas.SatakeTheory.LocalHecke.DiscToComplement

/-!
# Restriction of modifications to the disc

A modification of bundles on a smooth projective curve at a tuple of points restricts to the disc
around the tuple, along the inclusion of the disc in the curve.

## Main definitions

* `LanglandsStatement.heckeRestriction`: the map from the Hecke stack to the local Hecke stack.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsSmoothProjectiveCurve X.hom] {ι : Type} [Fintype ι]

/-- The inclusion of the disc around a tuple in the curve, which takes the punctured disc to the
complement of the graphs, exists. -/
theorem exists_tupleDiscToCurve {R : CommAlgCat.{u} k} (x : ULift.{u} ι → (testScheme R ⟶ X)) :
    ∃ i : tupleDiscScheme (x ∘ ULift.up) ∅ ⟶ X ⊗ testScheme R,
      IsDiscToCurve (tupleDisc (x ∘ ULift.up) ∅) (𝟙 R) i ∧
        ∃ j : tupleDiscScheme (x ∘ ULift.up) Set.univ ⟶ graphsComplement x,
          j ≫ graphsComplementι x = tuplePuncture (x ∘ ULift.up) ≫ i := by
  obtain ⟨i, hi⟩ := exists_discToComplement (Fin.elim0 : Fin 0 → (testScheme R ⟶ X))
    (tupleDisc (x ∘ ULift.up) ∅) (𝟙 R) fun l => l.elim0
  obtain ⟨j, hj⟩ := exists_discToComplement x (tupleDisc (x ∘ ULift.up) Set.univ) (𝟙 R)
    fun l => by
      rw [PuncturedDiscData.testHom_id, Category.id_comp]
      exact (Set.Finite.mem_toFinset _).2 ⟨l.down, trivial, rfl⟩
  exact ⟨_, hi, j, LanglandsSpectral.discToCurve_eq hj (Eq.mp
    (congrArg (IsDiscToCurve (tupleDisc (x ∘ ULift.up) Set.univ) · _) (Category.comp_id (𝟙 R)))
    (hi.functionsTestHom_comp (tupleDiscHom (𝟙 R) _ (Set.subset_univ ∅))))⟩

/-- The inclusion of the disc around a tuple in the curve. -/
def tupleDiscToCurve {R : CommAlgCat.{u} k} (x : ULift.{u} ι → (testScheme R ⟶ X)) :
    tupleDiscScheme (x ∘ ULift.up) ∅ ⟶ X ⊗ testScheme R :=
  (exists_tupleDiscToCurve x).choose

/-- The inclusion of the punctured disc around a tuple in the complement of the graphs. -/
def tuplePuncturedToCurve {R : CommAlgCat.{u} k} (x : ULift.{u} ι → (testScheme R ⟶ X)) :
    tupleDiscScheme (x ∘ ULift.up) Set.univ ⟶ graphsComplement x :=
  (exists_tupleDiscToCurve x).choose_spec.2.choose

theorem isDiscToCurve_tupleDiscToCurve {R : CommAlgCat.{u} k}
    (x : ULift.{u} ι → (testScheme R ⟶ X)) :
    IsDiscToCurve (tupleDisc (x ∘ ULift.up) ∅) (𝟙 R) (tupleDiscToCurve x) :=
  (exists_tupleDiscToCurve x).choose_spec.1

theorem tuplePuncturedToCurve_ι {R : CommAlgCat.{u} k} (x : ULift.{u} ι → (testScheme R ⟶ X)) :
    tuplePuncturedToCurve x ≫ graphsComplementι x =
      tuplePuncture (x ∘ ULift.up) ≫ tupleDiscToCurve x :=
  (exists_tupleDiscToCurve x).choose_spec.2.choose_spec

/-- The inclusions of the discs commute with inverse images of tuples. -/
theorem tupleDiscMap_toCurve {R R' : CommAlgCat.{u} k} {x : ULift.{u} ι → (testScheme R ⟶ X)}
    {x' : ULift.{u} ι → (testScheme R' ⟶ X)} (f : R ⟶ R') (h : ∀ i, x' i = testHom f ≫ x i) :
    tupleDiscMap (x := x ∘ ULift.up) (x' := x' ∘ ULift.up) f (fun i => h (ULift.up i)) ∅ ≫
      tupleDiscToCurve x = tupleDiscToCurve x' ≫ X ◁ testHom f := by
  have e : 𝟙 R ≫ f = f ≫ 𝟙 R' := (Category.id_comp f).trans (Category.comp_id f).symm
  exact LanglandsSpectral.discToCurve_eq (D := tupleDisc (x' ∘ ULift.up) ∅)
    ((isDiscToCurve_tupleDiscToCurve x).functionsTestHom_comp
      (tupleDiscHom (x := x ∘ ULift.up) (x' := x' ∘ ULift.up) f (fun i => h (ULift.up i))
        (subset_refl ∅)))
    (Eq.mpr (congrArg (IsDiscToCurve (tupleDisc (x' ∘ ULift.up) ∅) · _) e)
      ((isDiscToCurve_tupleDiscToCurve x').comp_testHom f))

/-- The inclusions of the punctured discs commute with inverse images of tuples. -/
theorem tupleDiscMap_puncturedToCurve {R R' : CommAlgCat.{u} k}
    {x : ULift.{u} ι → (testScheme R ⟶ X)} {x' : ULift.{u} ι → (testScheme R' ⟶ X)} (f : R ⟶ R')
    (h : ∀ i, x' i = testHom f ≫ x i) :
    tupleDiscMap (x := x ∘ ULift.up) (x' := x' ∘ ULift.up) f (fun i => h (ULift.up i)) Set.univ ≫
      tuplePuncturedToCurve x = tuplePuncturedToCurve x' ≫ graphsComplementMap (testHom f) x x' h := by
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, Category.assoc, tuplePuncturedToCurve_ι, graphsComplementMap_ι,
    ← Category.assoc, ← Category.assoc, tupleDiscMap_puncture, tuplePuncturedToCurve_ι,
    Category.assoc, Category.assoc, tupleDiscMap_toCurve]

/-- The restriction of a modification to the disc around its points.

See more: gaitsgory-outline-gl2 p.28 -/
def HeckePoint.toLocal (A : HeckePoint X G (ULift.{u} ι)) : LocalHeckePoint X G ι where
  algebra := A.algebra
  points := A.points ∘ ULift.up
  source := A.source.pullback (tupleDiscToCurve A.points)
  target := A.target.pullback (tupleDiscToCurve A.points)
  modification := (SchemeTorsor.MapOver.ofPullback A.source _).pullIso (.ofPullback A.target _)
    (tuplePuncturedToCurve A.points) (tuplePuncturedToCurve_ι A.points) A.modification

/-- The restriction of a morphism of modifications. -/
def HeckePoint.toLocalMap {A C : HeckePoint X G (ULift.{u} ι)} (m : HeckePoint.Hom A C) :
    LocalHeckePoint.Hom A.toLocal C.toLocal where
  map := m.map
  points_eq i := m.points_eq (ULift.up i)
  source := m.source.restrict _ (tupleDiscMap_toCurve m.map m.points_eq)
  target := m.target.restrict _ (tupleDiscMap_toCurve m.map m.points_eq)
  modification_eq := by
    have h := tupleDiscMap_toCurve m.map m.points_eq
    have hC := SchemeTorsor.MapOver.eq_pullIso_iff.2 m.modification_comm
    have hs : (m.source.restrict _ h).compOver (.ofPullback A.source _) h =
        (SchemeTorsor.MapOver.ofPullback C.source _).compOver m.source rfl :=
      SchemeTorsor.MapOver.ext (SchemeTorsor.MapOver.restrict_hom_fst _ _ _)
    have ht : (m.target.restrict _ h).compOver (.ofPullback A.target _) h =
        (SchemeTorsor.MapOver.ofPullback C.target _).compOver m.target rfl :=
      SchemeTorsor.MapOver.ext (SchemeTorsor.MapOver.restrict_hom_fst _ _ _)
    have hw : (tuplePuncturedToCurve C.points ≫ graphsComplementMap _ A.points C.points m.points_eq) ≫
        graphsComplementι A.points =
          tuplePuncture (C.points ∘ ULift.up) ≫ tupleDiscToCurve C.points ≫ X ◁ testHom m.map := by
      rw [Category.assoc, graphsComplementMap_ι, ← Category.assoc, tuplePuncturedToCurve_ι,
        Category.assoc]
    have h₁ := SchemeTorsor.MapOver.pullIso_compOver
      (SchemeTorsor.MapOver.ofPullback C.source (tupleDiscToCurve C.points))
      (SchemeTorsor.MapOver.ofPullback C.target (tupleDiscToCurve C.points)) m.source m.target rfl
      (tuplePuncturedToCurve C.points) (graphsComplementMap _ A.points C.points m.points_eq) rfl
      (tuplePuncturedToCurve_ι C.points) (graphsComplementMap_ι _ _ _ _) hw A.modification
    have h₂ := SchemeTorsor.MapOver.pullIso_compOver (m.source.restrict _ h) (m.target.restrict _ h)
      (.ofPullback A.source _) (.ofPullback A.target _) h
      (tupleDiscMap (x := A.points ∘ ULift.up) (x' := C.points ∘ ULift.up) m.map
        (fun i => m.points_eq (ULift.up i)) Set.univ) (tuplePuncturedToCurve A.points)
      (tupleDiscMap_puncturedToCurve m.map m.points_eq) (tupleDiscMap_puncture _ _)
      (tuplePuncturedToCurve_ι A.points) hw A.modification
    rw [hs, ht, h₁, ← hC] at h₂
    exact h₂

/-- The map from the Hecke stack to the local Hecke stack that restricts a modification to the disc
around its points.

See more: gaitsgory-outline-gl2 p.28 -/
def heckeRestriction : (heckeStack X G (ULift.{u} ι)).toBasedCategory ⥤ᵇ
    (localHeckeStack X G ι).toBasedCategory where
  obj A := HeckePoint.toLocal A
  map m := HeckePoint.toLocalMap m
  map_id A :=
    have h : X ◁ testHom (𝟙 (HeckePoint.algebra A)) = 𝟙 _ :=
      (congrArg (X ◁ ·) (PuncturedDiscData.testHom_id _)).trans (MonoidalCategory.whiskerLeft_id _ _)
    LocalHeckePoint.Hom.mk_congr
      (SchemeTorsor.MapOver.restrict_idMap h (tupleDiscMap_id _ _)
        (tupleDiscMap_toCurve _ (HeckePoint.Hom.points_eq (𝟙 A))))
      (SchemeTorsor.MapOver.restrict_idMap h (tupleDiscMap_id _ _)
        (tupleDiscMap_toCurve _ (HeckePoint.Hom.points_eq (𝟙 A))))
  map_comp m n :=
    have h : X ◁ testHom n.map ≫ X ◁ testHom m.map = X ◁ testHom (m.map ≫ n.map) :=
      (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
        (congrArg (X ◁ ·) (PuncturedDiscData.testHom_comp _ _).symm)
    LocalHeckePoint.Hom.mk_congr
      (SchemeTorsor.MapOver.restrict_compOver' n.source m.source h _ _
        (tupleDiscMap_comp _ _ rfl _ _ _ _) (tupleDiscMap_toCurve _ n.points_eq)
        (tupleDiscMap_toCurve _ m.points_eq) (tupleDiscMap_toCurve _ (HeckePoint.Hom.points_eq (m ≫ n))))
      (SchemeTorsor.MapOver.restrict_compOver' n.target m.target h _ _
        (tupleDiscMap_comp _ _ rfl _ _ _ _) (tupleDiscMap_toCurve _ n.points_eq)
        (tupleDiscMap_toCurve _ m.points_eq) (tupleDiscMap_toCurve _ (HeckePoint.Hom.points_eq (m ≫ n))))
  w := rfl

end LanglandsStatement

end
