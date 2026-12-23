import Canon.RepresentationTheory.GeometricLanglands.SpectralDecomposition
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.Single
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Categories on which no representations can act

All representations of `G` act in `GeometricLanglands.BettiAction`, also the trivial ones of
infinite dimension. So there is no action on a category with an object, not zero, whose maps to
every object form a finite-dimensional space. Complexes of finite-dimensional vector spaces are an
example.

## Main results

* `ComplementaryLemmas.FiniteHom.isEmpty_bettiAction`: the criterion.
* `ComplementaryLemmas.FiniteHom.isEmpty_bettiAction_complexes`: complexes of finite-dimensional vector
  spaces.
-/

universe w u v u₂ u₃ u₄

open CategoryTheory MonoidalCategory Limits GeometricLanglands

noncomputable section

namespace ComplementaryLemmas.FiniteHom

section

variable {k : Type u} [Field k] {C : Type u₄} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A linear functor from vector spaces that does not kill the line is faithful on the maps from the
line. -/
theorem injective_map_of_linear (F : ModuleCat.{u} k ⥤ C) [F.Additive] [F.Linear k]
    (h : ¬ IsZero (F.obj (ModuleCat.of k k))) (V : ModuleCat.{u} k) :
    Function.Injective (F.mapLinearMap k (X := ModuleCat.of k k) (Y := V)) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  by_contra hne
  have h1 : f.hom 1 ≠ 0 := fun h1 => hne (by
    ext
    simpa using h1)
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one k h1
  have hfp : f ≫ ModuleCat.ofHom p = 𝟙 (ModuleCat.of k k) := by
    ext
    exact hp
  refine h ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← F.map_id, ← hfp, F.map_comp]
  have hf' : F.map f = 0 := hf
  rw [hf', zero_comp]

/-- The vector spaces on which such a functor has values with finite-dimensional spaces of maps are
finite-dimensional. -/
theorem finite_of_linear (F : ModuleCat.{u} k ⥤ C) [F.Additive] [F.Linear k]
    (h : ¬ IsZero (F.obj (ModuleCat.of k k))) (V : ModuleCat.{u} k)
    [Module.Finite k (F.obj (ModuleCat.of k k) ⟶ F.obj V)] : Module.Finite k V := by
  have h1 := Module.Finite.of_injective _ (injective_map_of_linear F h V)
  have e : (ModuleCat.of k k ⟶ V) ≃ₗ[k] V :=
    ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf k k V)
  exact Module.Finite.equiv e

variable {G : Type u₂} [Group G] {X : Type u₃} [TopologicalSpace X]

/-- **No action on categories with finite-dimensional spaces of maps**: the trivial representation
of countable dimension would give infinitely many linearly independent maps out of `c`. -/
theorem isEmpty_bettiAction {c : C} (hc : ¬ IsZero c) (hfin : ∀ Y : C, Module.Finite k (c ⟶ Y)) :
    IsEmpty (BettiAction.{w} k G X C) := by
  refine ⟨fun A => ?_⟩
  let I : LocallyDiscrete FintypeCat.{w} := ⟨FintypeCat.of PEmpty⟩
  let x : FundamentalGroupoid (I.as → X) := ⟨fun i => i.elim⟩
  let T := LinearCocontinuousEndofunctor k C
  let F : Rep.{u} k (I.as → G) ⥤ FundamentalGroupoid (I.as → X) ⥤ T := A.app I
  have : F.Additive := A.additive I
  have : F.Linear k := A.linear I
  let Φ : ModuleCat.{u} k ⥤ C := Rep.trivialFunctor k (I.as → G) ⋙ F ⋙ (evaluation _ _).obj x ⋙
    ObjectProperty.ι _ ⋙ (evaluation C C).obj c
  have h1 : (Rep.trivialFunctor.{u} k (I.as → G)).Additive := ⟨rfl⟩
  have h2 : (Rep.trivialFunctor.{u} k (I.as → G)).Linear k := ⟨fun _ _ => rfl⟩
  have h3 : ((evaluation (FundamentalGroupoid (I.as → X)) T).obj x).Linear k := ⟨fun _ _ => rfl⟩
  have h4 : ((evaluation C C).obj c).Linear k := ⟨fun _ _ => rfl⟩
  have : Φ.Additive := inferInstance
  have : Φ.Linear k := inferInstance
  have := A.monoidal I
  have e0 := Functor.Monoidal.εIso (A.app I)
  let Ψ : (FundamentalGroupoid (I.as → X) ⥤ T) ⥤ C := (evaluation _ _).obj x ⋙
    ObjectProperty.ι _ ⋙ (evaluation C C).obj c
  have e : c ≅ Φ.obj (ModuleCat.of k k) := Ψ.mapIso e0
  have := hfin (Φ.obj (ModuleCat.of k (ℕ →₀ k)))
  have : Module.Finite k (Φ.obj (ModuleCat.of k k) ⟶ Φ.obj (ModuleCat.of k (ℕ →₀ k))) :=
    Module.Finite.equiv (Linear.homCongr k e (Iso.refl _))
  have h := finite_of_linear Φ (fun h => hc (h.of_iso e)) (ModuleCat.of k (ℕ →₀ k))
  have : Module.Finite k (ℕ →₀ k) := h
  exact not_finite_iff_infinite.2 inferInstance
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ)))

end

section Complexes

variable (k : Type u) [Field k]

open HomologicalComplex

/-- The line in degree zero, as a complex of finite-dimensional vector spaces. -/
abbrev line : HomotopyCategory (FGModuleCat.{u} k) (ComplexShape.up ℤ) :=
  (HomotopyCategory.quotient _ _).obj ((single (FGModuleCat.{u} k) (ComplexShape.up ℤ) 0).obj
    (FGModuleCat.of k k))

/-- The maps from the line form a finite-dimensional space. -/
theorem finite_line_hom (Y : HomotopyCategory (FGModuleCat.{u} k) (ComplexShape.up ℤ)) :
    Module.Finite k (line k ⟶ Y) := by
  obtain ⟨Y, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
  let L := (single (FGModuleCat.{u} k) (ComplexShape.up ℤ) 0).obj (FGModuleCat.of k k)
  let φ : (L ⟶ Y) →ₗ[k] (L.X 0 ⟶ Y.X 0) :=
    { toFun := fun f => f.f 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : Module.Finite k (L ⟶ Y) := Module.Finite.of_injective φ fun f g h => from_single_hom_ext h
  exact Module.Finite.of_surjective ((HomotopyCategory.quotient _ _).mapLinearMap k)
    (HomotopyCategory.quotient _ _).map_surjective

/-- The line is not zero up to homotopy. -/
theorem not_isZero_line : ¬ IsZero (line k) := by
  intro h
  have h1 := (IsZero.iff_id_eq_zero _).1 h
  rw [← CategoryTheory.Functor.map_id] at h1
  obtain ⟨H⟩ := (HomotopyCategory.quotient_map_eq_zero_iff _).1 h1
  have h2 := H.comm 0
  have h3 : IsZero (((single (FGModuleCat.{u} k) (ComplexShape.up ℤ) 0).obj
      (FGModuleCat.of k k)).X 0) := by
    rw [IsZero.iff_id_eq_zero]
    simpa [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by simp),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)] using h2
  have h4 := (IsZero.iff_id_eq_zero _).1 (h3.of_iso (singleObjXSelf _ _ (FGModuleCat.of k k)).symm)
  exact one_ne_zero (α := k) (congrArg (fun f => f.hom.hom (1 : k)) h4)

/-- There is no action of `Rep(G)` on the homotopy category of complexes of finite-dimensional
vector spaces. -/
theorem isEmpty_bettiAction_complexes (G : Type u₂) [Group G] (X : Type u₃) [TopologicalSpace X] :
    IsEmpty (BettiAction.{w} k G X (HomotopyCategory (FGModuleCat.{u} k) (ComplexShape.up ℤ))) :=
  isEmpty_bettiAction (not_isZero_line k) (finite_line_hom k)

end Complexes

end ComplementaryLemmas.FiniteHom
