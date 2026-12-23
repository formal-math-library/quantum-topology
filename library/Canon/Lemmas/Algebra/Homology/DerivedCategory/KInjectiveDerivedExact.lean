import Canon.Lemmas.Algebra.Homology.AcyclicAmplitude

/-!
# Derived functors of exact functors

An exact functor keeps quasi-isomorphisms, so its derived functor computed by K-injective
complexes is the functor applied termwise.

## Main results

* `DerivedCategory.isIso_toKInjectiveDerived_app_of_exact`
* `DerivedCategory.kInjectiveDerivedIsoOfExact`
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  [(Qh (C := A)).IsLeftAdjoint] (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

/-- The derived functor of an exact functor is computed on every complex. -/
theorem isIso_toKInjectiveDerived_app_of_exact
    (h : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    (K : CochainComplex A ℤ) : IsIso ((toKInjectiveDerived F).app K) := by
  obtain ⟨I, f, _, _⟩ := h K
  have := isIso_toKInjectiveDerived_app_of_isKInjective F I
  have : IsIso ((F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q).map f) :=
    inferInstanceAs (IsIso (Q.map _))
  have : IsIso ((Q ⋙ kInjectiveDerived F).map f) := by
    dsimp only [Functor.comp_map]
    infer_instance
  exact IsIso.of_isIso_fac_right ((toKInjectiveDerived F).naturality f).symm

/-- The derived functor of an exact functor is the functor on derived categories it induces. -/
def kInjectiveDerivedIsoOfExact
    (h : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) :
    F.mapDerivedCategory ≅ kInjectiveDerived F :=
  haveI : ∀ K, IsIso ((toKInjectiveDerived F).app K) :=
    isIso_toKInjectiveDerived_app_of_exact F h
  haveI : IsIso (toKInjectiveDerived F) := NatIso.isIso_of_isIso_app _
  letI : Localization.Lifting Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q) (kInjectiveDerived F) :=
    ⟨(asIso (toKInjectiveDerived F)).symm⟩
  Localization.liftNatIso Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q) _ _ (Iso.refl _)

end DerivedCategory
