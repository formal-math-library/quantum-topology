import Canon.Lemmas.EtaleDuality.Engine.AcyclicClass
import Canon.Lemmas.EtaleDuality.Engine.DerivedMate
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ExtensionSeries

/-!
# Contractions and full faithfulness on derived categories

Let `a : A ⥤ B` be an exact and fully faithful functor of abelian categories with a right adjoint,
such as the inverse image of sheaves along a map with contractible fibres. A contraction consists of
exact functors `D` and `T` from `B` to `B` and `S` from `B` to `A` and of transformations
`𝟭 ← D → T ← S ⋙ a`. Suppose that on the objects `a X` the first one is an epimorphism and the other
two are isomorphisms. Then `a` is fully faithful on bounded below derived categories.

## Main result

* `CategoryTheory.Adjunction.full_and_faithful_mapDerivedPlus_of_contraction`
-/

universe w₁ w₂

open CategoryTheory Limits Abelian ComparisonTheorems.GeometricCanonicalBasis
open StatementNotions.EtaleCohomology WebsterWilliamson

namespace CategoryTheory

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] {a : A ⥤ B} [a.Additive]
  [PreservesFiniteLimits a] [PreservesFiniteColimits a] [a.Full] [a.Faithful] {D T : B ⥤ B}
  {S : B ⥤ A} [D.Additive] [PreservesFiniteLimits D] [PreservesFiniteColimits D] [T.Additive]
  [PreservesFiniteLimits T] [PreservesFiniteColimits T] [S.Additive] [PreservesFiniteLimits S]
  [PreservesFiniteColimits S] [EnoughInjectives B] (ε : D ⟶ 𝟭 B) (α : D ⟶ T)
  (β : S ⋙ a ⟶ T) (hε : ∀ X, Epi (ε.app (a.obj X))) (hα : ∀ X, IsIso (α.app (a.obj X)))
  (hβ : ∀ X, IsIso (β.app (a.obj X)))

include hε hα hβ

/-- Given a contraction, the objects `a I` for injective objects `I` have no higher images under the
right adjoint of `a`. -/
theorem isPushAcyclic_of_contraction [HasExt.{w₁} A] [HasExt.{w₂} B] (I : A) [Injective I] :
    IsPushAcyclic a ⊤ 0 (a.obj I) := fun X _ n x ↦ by
  let p (Y : A) : S.obj (a.obj Y) ⟶ Y :=
    a.preimage (β.app (a.obj Y) ≫ inv (α.app (a.obj Y)) ≫ ε.app (a.obj Y))
  have hp (Y : A) :
      a.map (p Y) = β.app (a.obj Y) ≫ inv (α.app (a.obj Y)) ≫ ε.app (a.obj Y) :=
    a.map_preimage _
  have : Epi (a.map (p X)) := by
    rw [hp]
    infer_instance
  refine ⟨S.obj (a.obj X), p X, trivial, a.epi_of_epi_map this, ?_⟩
  have h₁ := mapExactFunctor_comp_mk₀_app ε x
  have h₂ := mapExactFunctor_comp_mk₀_app α x
  have h₃ := mapExactFunctor_comp_mk₀_app β x
  have h₄ : (Ext.mk₀ (inv (α.app (a.obj X)))).comp (x.mapExactFunctor D) (zero_add _) =
      (x.mapExactFunctor T).comp (Ext.mk₀ (inv (α.app (a.obj I)))) (add_zero _) := by
    have := congr((Ext.mk₀ (inv (α.app (a.obj X)))).comp
      (($h₂).comp (Ext.mk₀ (inv (α.app (a.obj I)))) (add_zero _)) (zero_add _))
    simpa using this
  have h₅ : (x.mapExactFunctor (S ⋙ a)).comp (Ext.mk₀ (a.map (p I))) (add_zero _) = 0 := by
    rw [mapExactFunctor_functor_comp, ← Ext.mapExactFunctor_mk₀, ← Ext.mapExactFunctor_comp,
      Ext.eq_zero_of_injective (Ext.comp _ _ _), Ext.mapExactFunctor_zero]
  rw [mapExactFunctor_id] at h₁
  rw [hp, ← Ext.mk₀_comp_mk₀_assoc, ← Ext.mk₀_comp_mk₀_assoc, ← h₁,
    ← Ext.comp_assoc_of_third_deg_zero, h₄, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero, ← h₃, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    ← hp, h₅]

/-- An exact and fully faithful functor with a right adjoint and a contraction is fully faithful on
bounded below derived categories. -/
theorem Adjunction.full_and_faithful_mapDerivedPlus_of_contraction [EnoughInjectives A]
    [HasDerivedCategory A] [HasDerivedCategory B] {F : B ⥤ A} (adj : a ⊣ F) :
    a.mapDerivedPlus.Full ∧ a.mapDerivedPlus.Faithful := by
  have := adj.right_adjoint_additive
  let := HasExt.standard A
  let := HasExt.standard B
  have := adj.rightAdjoint_preservesLimits
  have : PreservesFiniteLimits F := inferInstance
  have h : (⊤ : ObjectProperty A).IsSeparating := fun _ _ _ _ h ↦ by simpa using h _ trivial (𝟙 _)
  have := preservesAcyclic_of_isAcyclicClass (isAcyclicClass_isPushAcyclic adj h) fun I _ ↦
    isPushAcyclic_of_contraction ε α β hε hα hβ I
  have (K : DerivedCategory.Plus A) : IsIso (adj.derivedPlus.unit.app K) :=
    EtaleDuality.isIso_derivedPlus_unit_app adj (fun I _ ↦ inferInstance) K
  have := NatIso.isIso_of_isIso_app adj.derivedPlus.unit
  exact ⟨adj.derivedPlus.fullyFaithfulLOfIsIsoUnit.full,
    adj.derivedPlus.fullyFaithfulLOfIsIsoUnit.faithful⟩

end CategoryTheory
