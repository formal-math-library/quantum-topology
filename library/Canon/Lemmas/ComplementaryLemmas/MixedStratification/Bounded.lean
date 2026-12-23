import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.TStructure.Induced

/-!
# Exact functors on bounded derived categories

An exact functor `F : A ⥤ B` of abelian categories induces a triangulated functor
`ComplementaryLemmas.mapBounded F : DerivedCategory.Bounded A ⥤ DerivedCategory.Bounded B`. It is exact for
the canonical t-structures, and adjunctions, natural isomorphisms and composites of exact functors
carry over.
-/

noncomputable section

namespace ComplementaryLemmas

open CategoryTheory Limits DerivedCategory Pretriangulated

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasDerivedCategory.{w₃} C]

section Functor

variable (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor keeps the complexes in degrees at most `n`. -/
theorem le_mapDerivedCategory_obj {n : ℤ} {X : DerivedCategory A} (h : TStructure.t.le n X) :
    TStructure.t.le n (F.mapDerivedCategory.obj X) := by
  obtain ⟨K, e, _⟩ := h
  exact ⟨(F.mapHomologicalComplex _).obj K,
    F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K, inferInstance⟩

/-- An exact functor keeps the complexes in degrees at least `n`. -/
theorem ge_mapDerivedCategory_obj {n : ℤ} {X : DerivedCategory A} (h : TStructure.t.ge n X) :
    TStructure.t.ge n (F.mapDerivedCategory.obj X) := by
  obtain ⟨K, e, _⟩ := h
  exact ⟨(F.mapHomologicalComplex _).obj K,
    F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K, inferInstance⟩

/-- The functor between bounded derived categories induced by an exact functor. -/
def mapBounded : Bounded A ⥤ Bounded B :=
  TStructure.t.bounded.lift (Bounded.ι ⋙ F.mapDerivedCategory) fun X => by
    obtain ⟨⟨a, ha⟩, b, hb⟩ := X.property
    exact ⟨⟨a, ⟨ge_mapDerivedCategory_obj F ha.ge⟩⟩, b, ⟨le_mapDerivedCategory_obj F hb.le⟩⟩

instance : (mapBounded F).CommShift ℤ :=
  inferInstanceAs ((TStructure.t.bounded.lift (Bounded.ι ⋙ F.mapDerivedCategory) _).CommShift ℤ)

instance : (mapBounded F).IsTriangulated :=
  inferInstanceAs (TStructure.t.bounded.lift (Bounded.ι ⋙ F.mapDerivedCategory) _).IsTriangulated

instance (R : Type*) [Ring R] [Linear R A] [Linear R B] [F.Linear R] : (mapBounded F).Linear R where
  map_smul f r :=
    Bounded.ι.map_injective (Functor.Linear.map_smul (F := F.mapDerivedCategory) f.hom r)

/-- The induced functor is the restriction of the one on unbounded derived categories. -/
def mapBoundedCompι : mapBounded F ⋙ Bounded.ι ≅ Bounded.ι ⋙ F.mapDerivedCategory :=
  TStructure.t.bounded.liftCompιIso _ _

end Functor

variable {F F' : A ⥤ B} {G : B ⥤ A} {H : B ⥤ C} [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] [H.Additive]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- An adjunction of exact functors induces one on bounded derived categories. -/
def mapBoundedAdj (adj : F ⊣ G) : mapBounded F ⊣ mapBounded G :=
  adj.mapDerived.restrictFullyFaithful TStructure.t.bounded.fullyFaithfulι
    TStructure.t.bounded.fullyFaithfulι (mapBoundedCompι F).symm (mapBoundedCompι G).symm

/-- Isomorphic exact functors induce isomorphic functors. -/
def mapBoundedIso (e : F ≅ F') : mapBounded F ≅ mapBounded F' :=
  Functor.fullyFaithfulCancelRight Bounded.ι (mapBoundedCompι F ≪≫
    Functor.isoWhiskerLeft _ (NatIso.mapDerived e) ≪≫ (mapBoundedCompι F').symm)

/-- A functor isomorphic to a composite of exact functors induces the composite. -/
def mapBoundedComp {K : A ⥤ C} [K.Additive] [PreservesFiniteLimits K] [PreservesFiniteColimits K]
    (e : K ≅ F ⋙ H) : mapBounded K ≅ mapBounded F ⋙ mapBounded H :=
  have := comp_preservesFiniteLimits F H
  have := comp_preservesFiniteColimits F H
  mapBoundedIso e ≪≫ Functor.fullyFaithfulCancelRight Bounded.ι (mapBoundedCompι (F ⋙ H) ≪≫
    Functor.isoWhiskerLeft _ (Functor.mapDerivedComp F H) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (mapBoundedCompι F).symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (mapBoundedCompι H).symm ≪≫ (Functor.associator _ _ _).symm)

variable (A) in
/-- The identity induces the identity. -/
def mapBoundedId : mapBounded (𝟭 A) ≅ 𝟭 (Bounded A) :=
  Functor.fullyFaithfulCancelRight Bounded.ι (mapBoundedCompι (𝟭 A) ≪≫
    Functor.isoWhiskerLeft Bounded.ι (Localization.liftNatIso Q
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      ((𝟭 A).mapHomologicalComplex _ ⋙ Q) Q (𝟭 A).mapDerivedCategory (𝟭 _)
      (Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso A _) _ ≪≫ Q.leftUnitor)) ≪≫
    Bounded.ι.rightUnitor ≪≫ Bounded.ι.leftUnitor.symm)

end ComplementaryLemmas
