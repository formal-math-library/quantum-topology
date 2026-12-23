import Canon.CategoryTheory.Triangulated.TStructure.Realization
import Canon.Lemmas.ComplementaryLemmas.MixedStratification.Bounded
import Canon.Lemmas.ComplementaryLemmas.MixedStratification.GradedSpaces
import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedDevissage
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# The mixed derived category of a point

The mixed derived category of a point is the bounded derived category of finite-dimensional graded
vector spaces, `ComplementaryLemmas.PointCategory k`, with the shift of the grading as Tate twist. Its
constant sheaf, `k` in bidegree zero, lies in the heart of the canonical t-structure, has only
scalar endomorphisms, has no maps to the other shifts of its twists, and generates the category.
-/

noncomputable section

namespace ComplementaryLemmas

open CategoryTheory Limits DerivedCategory Pretriangulated

universe w v u

section Projective

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- A map from a projective object in degree zero to a complex in negative degrees vanishes. -/
theorem hom_eq_zero_of_projective {P : A} [Projective P] {X : DerivedCategory A} (n : ℤ)
    (hn : n < 0) [X.IsLE n] (φ : (singleFunctor A 0).obj P ⟶ X) : φ = 0 := by
  obtain ⟨L, _, ⟨e⟩⟩ := exists_iso_Q_obj_of_isLE X n
  rw [← cancel_mono e.hom, zero_comp]
  exact from_singleFunctor_obj_eq_zero_of_projective (φ ≫ e.hom) n hn

/-- There are no maps from a projective object in degree zero to an object in another degree. -/
theorem single_hom_eq_zero {P Y : A} [Projective P] {m : ℤ} (h : m ≠ 0 ∨ ∀ f : P ⟶ Y, f = 0)
    (φ : (Bounded.singleFunctor A 0).obj P ⟶ ((Bounded.singleFunctor A 0).obj Y)⟦m⟧) : φ = 0 := by
  refine Bounded.ι.map_injective ?_
  rw [← cancel_mono ((Bounded.ι.commShiftIso m).hom.app _), Functor.map_zero, zero_comp]
  generalize Bounded.ι.map φ ≫ (Bounded.ι.commShiftIso m).hom.app _ = ψ
  change (singleFunctor A 0).obj P ⟶ ((singleFunctor A 0).obj Y)⟦m⟧ at ψ
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have : TStructure.t.IsGE (((singleFunctor A 0).obj Y)⟦m⟧) (-m) :=
      TStructure.t.isGE_shift _ 0 m (-m) (by omega)
    exact TStructure.t.zero ψ 0 (-m) (by omega)
  · obtain ⟨f, hf⟩ := (singleFunctor A 0).map_surjective
      (ψ ≫ (shiftFunctorZero (DerivedCategory A) ℤ).hom.app _)
    rw [(h.resolve_left (· rfl)) f, Functor.map_zero] at hf
    exact (cancel_mono ((shiftFunctorZero (DerivedCategory A) ℤ).hom.app _)).1
      (hf.symm.trans zero_comp.symm)
  · have : TStructure.t.IsLE (((singleFunctor A 0).obj Y)⟦m⟧) (-m) :=
      TStructure.t.isLE_shift _ 0 m (-m) (by omega)
    exact hom_eq_zero_of_projective (-m) (by omega) ψ

end Projective

section Generation

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- A triangulated class of bounded complexes that contains the objects of `A` is everything. -/
theorem prop_of_single (Q : ObjectProperty (Bounded A)) [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] (h : ∀ Y : A, Q ((Bounded.singleFunctor A 0).obj Y))
    (X : Bounded A) : Q X := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := X.property
  obtain ⟨X', hX', ⟨e⟩⟩ := prop_of_homology_mem (Q.map Bounded.ι) ⊤
    (fun n Y _ => ⟨_, Q.le_shift (-n) _ (h Y), ⟨(Bounded.ι.commShiftIso (-n)).app _ ≪≫
      ((singleFunctors A).shiftIso (-n) n 0 (by omega)).app Y⟩⟩) X.obj a b fun _ _ _ => trivial
  exact Q.prop_of_iso (Bounded.ι.preimageIso e) hX'

/-- A triangulated class of bounded complexes contains an extension of objects of `A` that it
contains. -/
theorem prop_single_of_shortExact (Q : ObjectProperty (Bounded A)) [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] {S : ShortComplex A} (hS : S.ShortExact)
    (h₁ : Q ((Bounded.singleFunctor A 0).obj S.X₁))
    (h₃ : Q ((Bounded.singleFunctor A 0).obj S.X₃)) : Q ((Bounded.singleFunctor A 0).obj S.X₂) := by
  obtain ⟨X', hX', ⟨e⟩⟩ := (Q.map Bounded.ι).ext_of_isTriangulatedClosed₂ _
    hS.singleTriangle_distinguished ⟨_, h₁, ⟨Iso.refl _⟩⟩ ⟨_, h₃, ⟨Iso.refl _⟩⟩
  exact Q.prop_of_iso (Bounded.ι.preimageIso e) hX'

end Generation

section Single

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- Objects in degree zero lie in the heart of the canonical t-structure. -/
theorem single_mem_heart (Y : A) :
    (TStructure.t (C := A)).onBounded.heart ((Bounded.singleFunctor A 0).obj Y) :=
  have h : TStructure.t.IsLE ((singleFunctor A 0).obj Y) 0 := inferInstance
  have h' : TStructure.t.IsGE ((singleFunctor A 0).obj Y) 0 := inferInstance
  ⟨h.le, h'.ge⟩

/-- The endomorphisms of an object in degree zero are those of the object. -/
theorem bijective_smul_id_single {k : Type*} [Ring k] [Linear k A] {Y : A}
    (h : Function.Bijective fun c : k => c • 𝟙 Y) :
    Function.Bijective fun c : k => c • 𝟙 ((Bounded.singleFunctor A 0).obj Y) := by
  have h₁ := (Functor.FullyFaithful.ofFullyFaithful (singleFunctor A 0)).map_bijective Y Y
  have h₂ (c : k) : (singleFunctor A 0).map (c • 𝟙 Y) = c • 𝟙 _ :=
    (Functor.Linear.map_smul _ _).trans (congrArg (c • ·) (CategoryTheory.Functor.map_id _ _))
  refine ⟨fun c d hcd => (h₁.comp h).1 ?_, fun f => ?_⟩
  · exact (h₂ c).trans ((congrArg (fun f => f.hom) hcd).trans (h₂ d).symm)
  · obtain ⟨c, hc⟩ := (h₁.comp h).2 f.hom
    exact ⟨c, ObjectProperty.hom_ext _ ((h₂ c).symm.trans hc)⟩

/-- The functor induced by an exact functor on the objects in degree zero. -/
def mapBoundedSingleIso {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B] (F : A ⥤ B)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (Y : A) :
    (mapBounded F).obj ((Bounded.singleFunctor A 0).obj Y) ≅
      (Bounded.singleFunctor B 0).obj (F.obj Y) :=
  TStructure.t.bounded.isoMk ((F.mapDerivedCategorySingleFunctor 0).app Y)

/-- There are no maps from a projective object in degree zero to a shift of its image under an exact
functor, unless there are maps of this kind in degree zero. -/
theorem single_hom_map_eq_zero (F : A ⥤ A) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {P Y : A} [Projective P] {m : ℤ}
    (h : m ≠ 0 ∨ ∀ f : P ⟶ F.obj Y, f = 0) (φ : (Bounded.singleFunctor A 0).obj P ⟶
      ((mapBounded F).obj ((Bounded.singleFunctor A 0).obj Y))⟦m⟧) : φ = 0 := by
  rw [← cancel_mono ((shiftFunctor _ m).map (mapBoundedSingleIso F Y).hom), zero_comp]
  exact single_hom_eq_zero h _

/-- If every object of `A` is built by extensions from the images of `P` under the exact functors
`F n`, then the images of `P` generate the bounded derived category of `A`. -/
theorem isClassicalTriangulatedGenerator_single {ι : Type*} (F : ι → A ⥤ A) [∀ n, (F n).Additive]
    [∀ n, PreservesFiniteLimits (F n)] [∀ n, PreservesFiniteColimits (F n)] {P : A}
    (h : ∀ Q : ObjectProperty A, (∀ Y, IsZero Y → Q Y) → (∀ Y n, (Y ≅ (F n).obj P) → Q Y) →
      (∀ S : ShortComplex A, S.ShortExact → Q S.X₁ → Q S.X₃ → Q S.X₂) → ∀ Y, Q Y) [Nonempty ι] :
    ObjectProperty.IsClassicalTriangulatedGenerator fun X : Bounded A =>
      ∃ n, Nonempty (X ≅ (mapBounded (F n)).obj ((Bounded.singleFunctor A 0).obj P)) := by
  let G : ObjectProperty (Bounded A) := fun X =>
    ∃ n, Nonempty (X ≅ (mapBounded (F n)).obj ((Bounded.singleFunctor A 0).obj P))
  have : G.Nonempty := ⟨⟨_, Classical.arbitrary ι, ⟨Iso.refl _⟩⟩⟩
  refine eq_top_iff.2 fun X _ => prop_of_single G.triangEnvelope (fun Y => ?_) X
  refine h (G.triangEnvelope.inverseImage (Bounded.singleFunctor _ 0))
    (fun Y hY => G.triangEnvelope.prop_of_isZero ?_) (fun Y n e => ?_)
    (fun S hS h₁ h₃ => prop_single_of_shortExact _ hS h₁ h₃) Y
  · exact (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ ((IsZero.iff_id_eq_zero _).1
      ((singleFunctor A 0).map_isZero hY)))
  · exact G.le_triangEnvelope _ ⟨n, ⟨(Bounded.singleFunctor A 0).mapIso e ≪≫
      (mapBoundedSingleIso (F n) P).symm⟩⟩

end Single

section Point

variable (k : Type u) [Field k] [HasDerivedCategory.{w} (GradedSpaces k)]

/-- The mixed derived category of a point: the bounded complexes of finite-dimensional graded vector
spaces. -/
abbrev PointCategory : Type _ := Bounded (GradedSpaces k)

/-- The twist `⟨n⟩` of the mixed derived category of a point: the shift of the grading. -/
abbrev pointTwist (n : ℤ) : PointCategory k ⥤ PointCategory k := mapBounded (gradedTwist k n)

/-- The constant sheaf of a point, the field `k` in bidegree zero, lies in the heart of the
canonical t-structure. -/
theorem pointLine_mem_heart : (TStructure.t (C := GradedSpaces k)).onBounded.heart
    ((Bounded.singleFunctor (GradedSpaces k) 0).obj (gradedLine k 0)) :=
  single_mem_heart _

/-- The endomorphisms of the constant sheaf of a point are the scalars. -/
theorem bijective_smul_id_pointLine : Function.Bijective fun c : k =>
    c • 𝟙 ((Bounded.singleFunctor (GradedSpaces k) 0).obj (gradedLine k 0)) :=
  bijective_smul_id_single (bijective_smul_id_gradedLine k 0)

/-- There are no other maps from the constant sheaf of a point to a shift of one of its twists. -/
theorem pointLine_hom_eq_zero {n m : ℤ} (h : n ≠ 0 ∨ m ≠ 0)
    (f : (Bounded.singleFunctor (GradedSpaces k) 0).obj (gradedLine k 0) ⟶ ((pointTwist k n).obj
      ((Bounded.singleFunctor (GradedSpaces k) 0).obj (gradedLine k 0)))⟦m⟧) : f = 0 :=
  single_hom_map_eq_zero _ (h.symm.imp_right fun hn => gradedLine_hom_twist_eq_zero k hn) f

/-- The shifts of `k` in one degree generate the mixed derived category of a point. -/
theorem gradedLine_generates (m : ℤ) : ObjectProperty.IsClassicalTriangulatedGenerator
    fun X : PointCategory k => ∃ n, Nonempty (X ≅ (pointTwist k n).obj
      ((Bounded.singleFunctor (GradedSpaces k) 0).obj (gradedLine k m))) :=
  isClassicalTriangulatedGenerator_single (gradedTwist k) fun Q h0 hQ hext Y =>
    prop_of_gradedLine Q h0 (fun n => hQ _ (m - n)
      (eqToIso (by rw [sub_sub_cancel]) ≪≫ (gradedTwistLineIso k m (m - n)).symm)) hext Y

/-- The twists of the constant sheaf generate the mixed derived category of a point. -/
theorem pointLine_generates : ObjectProperty.IsClassicalTriangulatedGenerator
    fun X : PointCategory k => ∃ n, Nonempty (X ≅ (pointTwist k n).obj
      ((Bounded.singleFunctor (GradedSpaces k) 0).obj (gradedLine k 0))) :=
  gradedLine_generates k 0

end Point

end ComplementaryLemmas
