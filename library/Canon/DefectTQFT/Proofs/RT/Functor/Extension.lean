/-
A functor on all decorated cobordisms from one on admissible ones.
-/
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Basic
import Canon.DefectTQFT.Proofs.RT.Functor.LocalEquivalence
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Extension of a theory of admissible cobordisms to all decorated cobordisms

An admissible theory given by the universal construction of a function of closed cobordisms
extends to all decorated cobordisms, if that function does not change under local equivalence and
every cobordism is locally equivalent to an admissible one.  A cobordism gets the map of any
admissible one equivalent to it, which is independent of the choice because vectors of fillings
span and covectors of cofillings separate.

## Main results

* `DefectTQFT.map_eq_of_locallyEquivalent`: equivalent admissible cobordisms have one map.
* `DefectTQFT.exists_isGraphFunctor_of_admissible`: the extension.
-/

open CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe w v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {k : Type w} [Field k]
  {obj : DecoratedSurface C → ModuleCat.{w} k}
  {mapA : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
    M.IsAdmissible → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

variable (hA : IsAdmissibleTQFT obj mapA μ u)
  (hspan : ∀ S : DecoratedSurface C,
    Submodule.span k {x : obj S | ∃ (M : DecoratedCobordism DecoratedSurface.empty S)
      (h : M.IsAdmissible), x = (u.hom ≫ mapA M h).hom (1 : k)} = ⊤)
  (hsep : ∀ (S : DecoratedSurface C) (x : obj S),
    (∀ (N : DecoratedCobordism S DecoratedSurface.empty) (h : N.IsAdmissible),
      (mapA N h).hom x = 0) → x = 0)
  (hZ : ∀ {X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty}, LocallyEquivalent θ X X' → Z X = Z X')
  (hval : ∀ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty) (h : X.IsAdmissible),
      u.hom ≫ mapA X h ≫ u.inv = Z X • 𝟙 (𝟙_ (ModuleCat.{w} k)))

include hA hspan hsep hZ hval in
/-- Locally equivalent admissible cobordisms have the same map. -/
theorem map_eq_of_locallyEquivalent {S T : DecoratedSurface C} {M M' : DecoratedCobordism S T}
    (h : M.IsAdmissible) (h' : M'.IsAdmissible) (he : LocallyEquivalent θ M M') :
    mapA M h = mapA M' h' := by
  refine ModuleCat.hom_ext (LinearMap.ext_on (hspan S) ?_)
  rintro _ ⟨P, hP, rfl⟩
  rw [← sub_eq_zero]
  refine hsep T _ fun N hN => ?_
  rw [map_sub, sub_eq_zero]
  obtain ⟨Q, hQ⟩ := DecoratedCobordism.exists_isGluing P M
  obtain ⟨Q', hQ'⟩ := DecoratedCobordism.exists_isGluing P M'
  have hQA := hQ.isAdmissible hP h
  have hQA' := hQ'.isAdmissible hP h'
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing Q N
  obtain ⟨X', hX'⟩ := DecoratedCobordism.exists_isGluing Q' N
  have hXA := hX.isAdmissible hQA hN
  have hXA' := hX'.isAdmissible hQA' hN
  have e : mapA X hXA = mapA X' hXA' := by
    have h1 := (hval X hXA).trans ((congrArg (fun z => z • 𝟙 (𝟙_ (ModuleCat.{w} k)))
      (hZ ((he.gluing_right hQ hQ').gluing_left hX hX'))).trans (hval X' hXA').symm)
    exact (cancel_mono u.inv).1 ((cancel_epi u.hom).1 h1)
  rw [hA.map_comp Q N X hQA hN hXA hX, hA.map_comp P M Q hP h hQA hQ,
    hA.map_comp Q' N X' hQA' hN hXA' hX', hA.map_comp P M' Q' hP h' hQA' hQ'] at e
  exact congrArg (fun g => g.hom (u.hom.hom (1 : k))) e

include hA hspan hsep hZ hval in
/-- **The extension to all decorated cobordisms.** It agrees with the given theory on admissible
cobordisms, is a graph functor with the universal construction, and gives a closed cobordism its
value. -/
theorem exists_isGraphFunctor_of_admissible
    (hfill : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
      ∃ M' : DecoratedCobordism S T, M'.IsAdmissible ∧ LocallyEquivalent θ M M') :
    ∃ map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T),
      IsGraphFunctor obj map μ u ∧ ReshetikhinTuraev.IsUniversalConstruction k (fun X => u.inv.hom ((u.hom ≫ map X).hom (1 : k))) obj map u ∧
      (∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty, u.hom ≫ map X ≫ u.inv = Z X • 𝟙 (𝟙_ (ModuleCat.{w} k))) ∧
      ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (h : M.IsAdmissible),
        map M = mapA M h := by
  choose F hFA hFe using @hfill
  let map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T) :=
    fun {S T} M => mapA (F M) (hFA M)
  have key : ∀ {S T : DecoratedSurface C} {M N : DecoratedCobordism S T} (h : N.IsAdmissible),
      LocallyEquivalent θ M N → map M = mapA N h := fun {S T} {M N} h he =>
    map_eq_of_locallyEquivalent hA hspan hsep hZ hval (hFA M) h ((hFe M).symm.trans he)
  have hadm : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (h : M.IsAdmissible),
      map M = mapA M h := fun M h => key h (.refl M)
  suffices hfun : IsGraphFunctor obj map μ u by
    refine ⟨map, hfun, SkeinStructure.GraphBasis.IsUniversalConstruction.intro hfun
      (fun X => SkeinStructure.IsGraphTQFT.map_closed_eq _) (fun S => ?_) (fun S x hx => ?_),
      fun X => ?_, hadm⟩
    · rw [eq_top_iff, ← hspan S, Submodule.span_le]
      rintro _ ⟨M, h, rfl⟩
      exact Submodule.subset_span ⟨M, by simp only [hadm M h]⟩
    · exact hsep S x fun N h => by rw [← hadm N h]; exact hx N
    · refine (hval (F X) (hFA X)).trans ?_
      rw [hZ (hFe X).symm]
  constructor
  case map_comp =>
    intro S T U M₁ M₂ X hX
    obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing (F M₁) (F M₂)
    have hYA := hY.isAdmissible (hFA M₁) (hFA M₂)
    rw [key hYA ((hFe M₁).gluing (hFe M₂) hX hY)]
    exact hA.map_comp _ _ _ (hFA M₁) (hFA M₂) hYA hY
  case μ_natural =>
    intro S T S' T' M M' X hX
    obtain ⟨Y, hYA, hY⟩ := DecoratedCobordism.exists_isDisjointUnion (F M) (F M')
    have hYA := hYA (hFA M) (hFA M')
    rw [key hYA ((hFe M).union (hFe M') hX hY)]
    exact hA.μ_natural _ _ _ (hFA M) (hFA M') hYA hY
  case map_congr =>
    intro S T M M' h
    exact key (hFA M') ((LocallyEquivalent.of_isDiffeomorphic h).trans (hFe M'))
  case map_id =>
    intro S I hI
    rw [hadm I hI.isAdmissible]
    exact hA.map_id S I _ hI
  case associativity =>
    intro S T U A hC
    rw [hadm A hC.isAdmissible]
    exact hA.associativity S T U A _ hC
  case left_unitality =>
    intro S A hC
    rw [hadm A hC.isAdmissible]
    exact hA.left_unitality S A _ hC
  case right_unitality =>
    intro S A hC
    rw [hadm A hC.isAdmissible]
    exact hA.right_unitality S A _ hC
  case braided =>
    intro S T A hC
    rw [hadm A hC.isAdmissible]
    exact hA.braided S T A _ hC

end DefectTQFT

end
