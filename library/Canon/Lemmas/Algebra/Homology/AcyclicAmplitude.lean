import Canon.Lemmas.Algebra.Homology.DerivedCategory.RightDerivedKInjective
import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes

/-!
# Derived functors of finite amplitude on unbounded complexes

Let `P` be a class adapted to an additive functor `F` such that, in every exact sequence
`0 ⟶ X ⟶ P⁰ ⟶ ⋯ ⟶ Pᵈ⁻¹ ⟶ Z ⟶ 0` with all `Pⁱ` in `P`, the object `Z` is in `P`. Then `F` keeps
every acyclic complex with terms in `P` acyclic, so the derived functor computed by K-injective
complexes is computed by all complexes with terms in `P`, bounded or not.

## Main definitions

* `CategoryTheory.ObjectProperty.CosyzygiesIn`: the condition on `X`.
* `DerivedCategory.toKInjectiveDerived`: the map from `F` to its derived functor.

## Main results

* `DerivedCategory.isIso_toKInjectiveDerived_app`
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Every `d`-th cosyzygy of `X` by objects of `P` is in `P`. -/
def CosyzygiesIn (P : ObjectProperty C) : ℕ → ObjectProperty C
  | 0, X => P X
  | d + 1, X => ∀ ⦃Y Z : C⦄ (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact → P Y → CosyzygiesIn P d Z

/-- In an acyclic complex with terms in `P`, the `d`-th cycles after those with cosyzygies in `P`
are in `P`. -/
theorem CosyzygiesIn.cycles {P : ObjectProperty C} {K : CochainComplex C ℤ} (hK : K.Acyclic)
    (hX : ∀ n, P (K.X n)) {d : ℕ} {m n : ℤ} (h : P.CosyzygiesIn d (K.cycles m)) (hmn : m + d = n) :
    P (K.cycles n) := by
  induction d generalizing m with
  | zero =>
    obtain rfl : m = n := by simpa using hmn
    exact h
  | succ d ih =>
    exact ih (h _ _ _ (Functor.IsAcyclicClass.shortExact_cycles hK m) (hX m))
      (by push_cast at hmn ⊢; omega)

end CategoryTheory.ObjectProperty

namespace CategoryTheory.Functor.IsAcyclicClass

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] {P : ObjectProperty C}
  (hP : F.IsAcyclicClass P) {d : ℕ} (hd : ∀ X, P.CosyzygiesIn d X)

include hP hd

/-- The functor keeps every acyclic complex with terms in the class acyclic. -/
theorem acyclic_map_of_cosyzygiesIn {K : CochainComplex C ℤ} (hK : K.Acyclic)
    (hX : ∀ n, P (K.X n)) : ((F.mapHomologicalComplex _).obj K).Acyclic :=
  hP.acyclic_map_of_cycles hK fun n =>
    (hd (K.cycles (n - d))).cycles hK hX (Int.sub_add_cancel n d)

/-- The functor keeps every quasi-isomorphism of complexes with terms in the class. -/
theorem quasiIso_map_of_cosyzygiesIn {K L : CochainComplex C ℤ} (φ : K ⟶ L) [QuasiIso φ]
    (hKX : ∀ n, P (K.X n)) (hLX : ∀ n, P (L.X n)) :
    QuasiIso ((F.mapHomologicalComplex _).map φ) := by
  have hcone := hP.acyclic_map_of_cosyzygiesIn hd
    ((CochainComplex.quasiIso_iff_acyclic_mappingCone φ).1 inferInstance) fun n ↦
      hP.of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod φ n (n + 1) rfl).symm
        (hP.biprod (hKX _) (hLX _))
  exact (CochainComplex.quasiIso_iff_acyclic_mappingCone _).2 fun n ↦
    (hcone n).of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso φ F)

end CategoryTheory.Functor.IsAcyclicClass

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  [(Qh (C := A)).IsLeftAdjoint] (F : A ⥤ B) [F.Additive]

/-- The derived functor of `F` computed by K-injective complexes. -/
abbrev kInjectiveDerived : DerivedCategory A ⥤ DerivedCategory B :=
  (Qh (C := A)).rightAdjoint ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh

/-- `F` of a complex maps to the derived functor. -/
def toKInjectiveDerived :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q ⟶ Q ⋙ kInjectiveDerived F :=
  Functor.whiskerLeft _ (quotientCompQhIso B).inv ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv Qh ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (HomotopyCategory.quotient A (ComplexShape.up ℤ))
        (((Adjunction.ofIsLeftAdjoint (Qh (C := A))).whiskerLeft _).unit.app
          (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh)) ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (quotientCompQhIso A).hom _

/-- On a K-injective complex it is invertible. -/
theorem isIso_toKInjectiveDerived_app_of_isKInjective (I : CochainComplex A ℤ) [I.IsKInjective] :
    IsIso ((toKInjectiveDerived F).app I) := by
  have := isIso_unit_of_isKInjective I
  have : IsIso ((((Adjunction.ofIsLeftAdjoint (Qh (C := A))).whiskerLeft _).unit.app
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh)).app
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)) := by
    rw [Adjunction.whiskerLeft_unit_app_app]
    exact @Functor.map_isIso _ _ _ _ _ _ _ _ (isIso_unit_of_isKInjective I)
  dsimp [toKInjectiveDerived] at this ⊢
  infer_instance

variable {F} [PreservesFiniteLimits F] {P : ObjectProperty A} (hP : F.IsAcyclicClass P)
  {d : ℕ} (hd : ∀ X, P.CosyzygiesIn d X)

include hP hd

/-- It is invertible on every complex with terms in a class adapted to `F` in which cosyzygies
end, provided K-injective resolutions by complexes of injective objects exist. -/
theorem isIso_toKInjectiveDerived_app
    (h : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f ∧ ∀ n, Injective (I.X n))
    (K : CochainComplex A ℤ) (hK : ∀ n, P (K.X n)) : IsIso ((toKInjectiveDerived F).app K) := by
  obtain ⟨I, f, _, _, hI⟩ := h K
  have := isIso_toKInjectiveDerived_app_of_isKInjective F I
  have := hP.quasiIso_map_of_cosyzygiesIn hd f hK fun n => have := hI n; hP.of_injective _
  have : IsIso ((F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q).map f) :=
    inferInstanceAs (IsIso (Q.map _))
  have : IsIso ((Q ⋙ kInjectiveDerived F).map f) := by
    dsimp only [Functor.comp_map]
    infer_instance
  exact IsIso.of_isIso_fac_right ((toKInjectiveDerived F).naturality f).symm

end DerivedCategory
