import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveAdjunction
import Canon.Lemmas.Algebra.Homology.DerivedCategory.RightDerivedKInjective
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.MicrolocalSheaf.Assembly.DerivedStalk
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Generator.Presheaf

/-!
# Derived categories of functors on small categories

For a field `k` and a small category `X` let `D(X)` be the derived category of functors from `X` to
vector spaces. A functor `φ : X ⥤ Y` induces the restriction `D(Y) ⥤ D(X)`, with a right adjoint,
and, if `φ` is the inclusion of a full subcategory closed under targets, an exact left adjoint, the
extension by zero.
-/

open CategoryTheory Limits

universe w w'

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

variable (k : Type w) [Field k]

/-- The functors from a small category to vector spaces form a Grothendieck abelian category. -/
instance (X : Type w) [SmallCategory X] : IsGrothendieckAbelian.{w} (X ⥤ ModuleCat.{w} k) :=
  have : IsGrothendieckAbelian.{w} (Xᵒᵖᵒᵖ ⥤ ModuleCat.{w} k) :=
    { ab5OfSize := { ofShape := fun _ _ _ => inferInstance } }
  IsGrothendieckAbelian.of_equivalence (opOpEquivalence X).congrLeft

variable {X Y Z : Cat.{w, w}} (φ : X ⥤ Y)

instance : (φ.lan : (X ⥤ ModuleCat.{w} k) ⥤ _).Additive :=
  (φ.lanAdjunction (ModuleCat.{w} k)).left_adjoint_additive

instance : PreservesFiniteColimits (φ.lan : (X ⥤ ModuleCat.{w} k) ⥤ _) :=
  have := (φ.lanAdjunction (ModuleCat.{w} k)).leftAdjoint_preservesColimits
  inferInstance

instance : (φ.ran : (X ⥤ ModuleCat.{w} k) ⥤ _).Additive :=
  (φ.ranAdjunction (ModuleCat.{w} k)).right_adjoint_additive

/-- The left Kan extension along the inclusion of a full subcategory closed under targets is
exact: it is the extension by zero. -/
lemma preservesFiniteLimits_lan [φ.Full] [φ.Faithful]
    (hφ : ∀ {x : X} {y : Y}, (φ.obj x ⟶ y) → φ.essImage y) :
    PreservesFiniteLimits (φ.lan : (X ⥤ ModuleCat.{w} k) ⥤ _) :=
  preservesFiniteLimits_of_evaluation _ fun y => by
    by_cases hy : φ.essImage y
    · obtain ⟨x, ⟨e⟩⟩ := hy
      exact preservesFiniteLimits_of_natIso (Functor.isoWhiskerRight
        (asIso (φ.lanAdjunction (ModuleCat.{w} k)).unit) ((evaluation X _).obj x) ≪≫
          NatIso.ofComponents fun F => (φ.lan.obj F).mapIso e)
    · have : IsEmpty (CostructuredArrow φ y) := ⟨fun f => hy (hφ f.hom)⟩
      have h : IsZero (φ.lan ⋙ (evaluation Y (ModuleCat.{w} k)).obj y) :=
        Functor.isZero _ fun F => ((IsZero.iff_id_eq_zero _).2
          (colimit.hom_ext fun j => isEmptyElim j)).of_iso (φ.leftKanExtensionObjIsoColimit F y)
      exact ⟨fun J _ _ => Functor.preservesLimitsOfShape_of_isZero _ h J⟩

variable [∀ X : Cat.{w, w}, HasDerivedCategory.{w'} (X ⥤ ModuleCat.{w} k)]

instance (X : Cat.{w, w}) : (DerivedCategory.Qh (C := X ⥤ ModuleCat.{w} k)).IsLeftAdjoint := by
  obtain ⟨I, η, h⟩ :=
    CochainComplex.exists_functorial_kInjective_resolution.{w} (X ⥤ ModuleCat.{w} k)
  exact DerivedCategory.isLeftAdjoint_Qh fun K => ⟨I.obj K, η.app K, (h K).2.2.1, (h K).2.1⟩

/-- The derived category of functors from a small category to vector spaces. -/
abbrev Sheaves (X : Cat.{w, w}) := DerivedCategory (X ⥤ ModuleCat.{w} k)

/-- Restriction along a functor. -/
def restrict : Sheaves k Y ⥤ Sheaves k X :=
  ((Functor.whiskeringLeft X Y (ModuleCat.{w} k)).obj φ).mapDerivedCategory

/-- The derived right Kan extension. -/
def lowerStar : Sheaves k X ⥤ Sheaves k Y :=
  DerivedCategory.kInjectiveDerived φ.ran

/-- The derived right Kan extension is right adjoint to restriction. -/
def lowerStarAdj : restrict k φ ⊣ lowerStar k φ :=
  (φ.ranAdjunction _).mapDerivedCategory

/-- Restriction along a functor isomorphic to the identity. -/
def restrictId (ψ : X ⥤ X) (e : ψ ≅ 𝟭 X) : restrict k ψ ≅ 𝟭 _ :=
  NatIso.mapDerived (NatIso.ofComponents fun F => Functor.isoWhiskerRight e F ≪≫ F.leftUnitor) ≪≫
    Functor.mapDerivedId

/-- Restriction along a composite. -/
def restrictComp (ψ : Y ⥤ Z) (χ : X ⥤ Z) (e : φ ⋙ ψ ≅ χ) :
    restrict k χ ≅ restrict k ψ ⋙ restrict k φ :=
  NatIso.mapDerived (NatIso.ofComponents fun F => Functor.isoWhiskerRight e.symm F ≪≫
    Functor.associator _ _ _) ≪≫ Functor.mapDerivedComp _ _

/-- Restriction along an equivalence is an equivalence. -/
lemma isEquivalence_restrict [φ.IsEquivalence] : (restrict k φ).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (restrict k φ) (restrict k φ.inv)
    ((restrictId k _ φ.asEquivalence.counitIso).symm ≪≫ restrictComp k _ _ _ (Iso.refl _))
    ((restrictComp k _ _ _ (Iso.refl _)).symm ≪≫
      restrictId k _ φ.asEquivalence.unitIso.symm)).isEquivalence_functor

section Extension

/-- The extension by zero, if it is exact. -/
def lowerShriek [PreservesFiniteLimits (φ.lan : (X ⥤ ModuleCat.{w} k) ⥤ _)] :
    Sheaves k X ⥤ Sheaves k Y :=
  φ.lan.mapDerivedCategory

/-- The extension by zero is left adjoint to restriction. -/
def lowerShriekAdj [PreservesFiniteLimits (φ.lan : (X ⥤ ModuleCat.{w} k) ⥤ _)] :
    lowerShriek k φ ⊣ restrict k φ :=
  (φ.lanAdjunction _).mapDerived

instance [PreservesFiniteLimits (φ.lan : (X ⥤ ModuleCat.{w} k) ⥤ _)] [φ.Full] [φ.Faithful] :
    IsIso (lowerShriekAdj k φ).unit :=
  (lowerShriekAdj k φ).isIso_unit_of_iso <|
    (Functor.mapDerivedComp _ _).symm ≪≫
      NatIso.mapDerived (asIso (φ.lanAdjunction (ModuleCat.{w} k)).unit).symm ≪≫
        Functor.mapDerivedId

/-- The counit of the extension by zero becomes invertible after restriction along any functor
which factors through it. -/
lemma isIso_restrict_counit (ψ : Y ⥤ Z) [ψ.Full] [ψ.Faithful]
    [PreservesFiniteLimits (ψ.lan : (Y ⥤ ModuleCat.{w} k) ⥤ _)] (χ : X ⥤ Z) (e : φ ⋙ ψ ≅ χ)
    (A : Sheaves k Z) : IsIso ((restrict k χ).map ((lowerShriekAdj k ψ).counit.app A)) := by
  have : IsIso ((restrict k ψ).map ((lowerShriekAdj k ψ).counit.app A)) :=
    IsIso.of_isIso_fac_left ((lowerShriekAdj k ψ).right_triangle_components A)
  rw [NatIso.isIso_map_iff (restrictComp k φ ψ χ e)]
  exact Functor.map_isIso (restrict k φ) ((restrict k ψ).map ((lowerShriekAdj k ψ).counit.app A))

end Extension

end ComplementaryLemmas.DerivedFunctors
