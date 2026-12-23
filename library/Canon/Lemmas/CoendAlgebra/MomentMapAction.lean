/-
Moment maps and functors of module categories.
-/
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# The moment map of an object comes from the annulus

Functors of module categories carry moment maps to moment maps.  Let a tensor category `D`, such as
the category `∫_Ann A` of the annulus, act on a braided module category `M` over `A`.  The right
adjoint of the functor `A ⥤ D`, `a ↦ 𝟙 ⊙ a`, takes internal endomorphisms over `D` to those over `A`
and their unit to a map `End(𝟙) ⟶ End(N)`.  This map carries the moment map of the unit object of
`D` to that of `N`.

* `CategoryTheory.MonoidalCategory.MonoidalRightAction.IsMomentMap.comp_endMap`: functors of module
  categories carry moment maps to moment maps.
* `CategoryTheory.MonoidalCategory.MonoidalRightAction.isIso_restrictEnd`: internal endomorphisms
  over `D` and over `A`.
* `CategoryTheory.MonoidalCategory.MonoidalRightAction.IsMomentMap.of_unit`: the moment map of an
  object comes from the annulus.
-/

universe v u u' u''

open CategoryTheory MonoidalCategory MonoidalRightAction BraidedCategory MonObj
open Functor.LaxRightLinear

noncomputable section

namespace CategoryTheory.MonoidalCategory.MonoidalRightAction

section EndMap

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]
  {M' : Type u''} [Category.{v} M'] [MonoidalRightAction A M']

/-- The map `End(N) ⟶ End(N')` given by a functor `Φ` of module categories that takes `N` to
`N'`. -/
def endMap (Φ : M ⥤ M') [Φ.LaxRightLinear A] {N : M} {N' : M'} (i : Φ.obj N ≅ N')
    [(actionLeft A N).IsLeftAdjoint] [(actionLeft A N').IsLeftAdjoint] :
    (actionLeft A N).rightAdjoint.obj N ⟶ (actionLeft A N').rightAdjoint.obj N' :=
  (Adjunction.ofIsLeftAdjoint (actionLeft A N')).homEquiv _ _
    (i.inv ⊵ᵣ _ ≫ μᵣ Φ N _ ≫ Φ.map (internalHomEv N N) ≫ i.hom)

/-- The map `End(N) ⟶ End(N')` on a map into `End(N)`. -/
theorem comp_endMap_ev (Φ : M ⥤ M') [Φ.LaxRightLinear A] {N : M} {N' : M'} (i : Φ.obj N ≅ N')
    [(actionLeft A N).IsLeftAdjoint] [(actionLeft A N').IsLeftAdjoint] {X : A}
    (f : X ⟶ (actionLeft A N).rightAdjoint.obj N) :
    N' ⊴ᵣ (f ≫ endMap Φ i) ≫ internalHomEv N' N' =
      i.inv ⊵ᵣ X ≫ μᵣ Φ N X ≫ Φ.map (N ⊴ᵣ f ≫ internalHomEv N N) ≫ i.hom := by
  have e : N' ⊴ᵣ endMap (A := A) Φ i ≫ internalHomEv N' N' =
      i.inv ⊵ᵣ _ ≫ μᵣ Φ N _ ≫ Φ.map (internalHomEv N N) ≫ i.hom :=
    ((Adjunction.ofIsLeftAdjoint (actionLeft A N')).homEquiv_counit _ _ _).symm.trans
      (((Adjunction.ofIsLeftAdjoint (actionLeft A N')).homEquiv _ _).symm_apply_apply _)
  rw [actionHomRight_comp, Category.assoc, e, Functor.map_comp, Category.assoc,
    ← μᵣ_naturality_right_assoc, action_exchange_assoc]

end EndMap

section Restriction

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {D : Type u''} [Category.{v} D] [MonoidalCategory D] [MonoidalRightAction A D]
  [(actionLeft A (𝟙_ D)).IsLeftAdjoint]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M] [MonoidalRightAction D M] (N : M)
  [(actionLeft D N).IsLeftAdjoint] [(actionLeft A N).IsLeftAdjoint]

/-- The right adjoint of `A ⥤ D`, `a ↦ 𝟙 ⊙ a`, takes the internal endomorphisms of `N` over `D` to
those over `A`: the map is adjunct to the evaluation. -/
def restrictEnd [(actionLeft D N).LaxRightLinear A] :
    (actionLeft A (𝟙_ D)).rightAdjoint.obj ((actionLeft D N).rightAdjoint.obj N) ⟶
      (actionLeft A N).rightAdjoint.obj N :=
  (Adjunction.ofIsLeftAdjoint (actionLeft A N)).homEquiv _ _
    ((ρᵣ N).inv ⊵ᵣ _ ≫ μᵣ (actionLeft D N) (𝟙_ D) _ ≫
      N ⊴ᵣ internalHomEv (𝟙_ D) ((actionLeft D N).rightAdjoint.obj N) ≫ internalHomEv N N)

/-- A map into the internal endomorphisms over `D`, read over `A`. -/
theorem comp_restrictEnd [(actionLeft D N).LaxRightLinear A] {X : A}
    (x : X ⟶ (actionLeft A (𝟙_ D)).rightAdjoint.obj ((actionLeft D N).rightAdjoint.obj N)) :
    x ≫ restrictEnd N = (Adjunction.ofIsLeftAdjoint (actionLeft A N)).homEquiv X N
      ((ρᵣ N).inv ⊵ᵣ X ≫ μᵣ (actionLeft D N) (𝟙_ D) X ≫
        N ⊴ᵣ (𝟙_ D ⊴ᵣ x ≫ internalHomEv (𝟙_ D) ((actionLeft D N).rightAdjoint.obj N)) ≫
          internalHomEv N N) := by
  have n₁ := μᵣ_naturality_right (C := A) (actionLeft D N) (𝟙_ D) x
  rw [restrictEnd, ← Adjunction.homEquiv_naturality_left]
  refine congrArg _ ((action_exchange_assoc _ _ _).trans
    (congrArg ((ρᵣ N).inv ⊵ᵣ _ ≫ ·) (((reassoc_of% n₁) _).trans (congrArg (_ ≫ ·) ?_))))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (actionHomRight_comp N _ _).symm)

/-- If the action of `D` on `N` is compatible with the actions of `A`, then the internal
endomorphisms over `D`, taken to `A`, are those over `A`. -/
theorem isIso_restrictEnd [(actionLeft D N).RightLinear A] :
    IsIso (restrictEnd (A := A) (D := D) N) := by
  refine isIso_of_yoneda_map_bijective _ fun X => ?_
  let i : N ⊙ᵣ X ≅ N ⊙ᵣ (𝟙_ D ⊙ᵣ X) :=
    ((curriedAction A M).obj X).mapIso (ρᵣ N).symm ≪≫
      Functor.RightLinear.μᵣIso (actionLeft D N) (𝟙_ D) X
  let e₁ := ((Adjunction.ofIsLeftAdjoint (actionLeft A (𝟙_ D))).homEquiv X
    ((actionLeft D N).rightAdjoint.obj N)).symm
  let e₂ := ((Adjunction.ofIsLeftAdjoint (actionLeft D N)).homEquiv (𝟙_ D ⊙ᵣ X) N).symm
  let e₃ := (Adjunction.ofIsLeftAdjoint (actionLeft A N)).homEquiv X N
  have h : (· ≫ restrictEnd (A := A) (D := D) N) = e₃ ∘ (i.hom ≫ ·) ∘ e₂ ∘ e₁ := by
    funext x
    refine (comp_restrictEnd N x).trans (congrArg e₃ ?_)
    simp only [e₁, e₂, Function.comp_apply]
    exact (Category.assoc _ _ _).symm
  rw [h]
  exact e₃.bijective.comp (i.homFromEquiv.symm.bijective.comp (e₂.bijective.comp e₁.bijective))

/-- The map `End(𝟙) ⟶ End(N)` that the action on `N` induces is the one to which the right adjoint
takes the unit of the internal endomorphisms of `N` over `D`. -/
theorem endMap_actionLeft [(actionLeft D N).LaxRightLinear A] :
    endMap (A := A) (actionLeft D N) (ρᵣ N) =
      (actionLeft A (𝟙_ D)).rightAdjoint.map η[(actionLeft D N).rightAdjoint.obj N] ≫
        restrictEnd N := by
  have one : N ⊴ᵣ η[(actionLeft D N).rightAdjoint.obj N] ≫ internalHomEv N N = (ρᵣ N).hom :=
    ((Adjunction.ofIsLeftAdjoint (actionLeft D N)).homEquiv_counit _ _ _).symm.trans
      (((Adjunction.ofIsLeftAdjoint (actionLeft D N)).homEquiv _ _).symm_apply_apply _)
  have n₂ : 𝟙_ D ⊴ᵣ (actionLeft A (𝟙_ D)).rightAdjoint.map η[(actionLeft D N).rightAdjoint.obj N] ≫
      internalHomEv (𝟙_ D) ((actionLeft D N).rightAdjoint.obj N) =
        internalHomEv (𝟙_ D) (𝟙_ D) ≫ η[(actionLeft D N).rightAdjoint.obj N] :=
    (Adjunction.ofIsLeftAdjoint (actionLeft A (𝟙_ D))).counit.naturality _
  rw [comp_restrictEnd, n₂]
  refine congrArg _ (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  exact (congrArg (N ⊴ᵣ internalHomEv (𝟙_ D) (𝟙_ D) ≫ ·) one.symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (actionHomRight_comp N _ _).symm))

end Restriction

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]

/-- **Functors of module categories carry moment maps to moment maps**: if `Φ` takes the
automorphism `Γ` of the action to `Γ'` and the object `N` to `N'`, then the moment map of `N'` is
that of `N`, followed by the map `End(N) ⟶ End(N')` given by `Φ`. -/
theorem IsMomentMap.comp_endMap {F : CoendAlgebra A} {N : M} [(actionLeft A N).IsLeftAdjoint]
    {Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a} {ρ : F.X ⟶ (internalEnd N).X}
    (h : IsMomentMap F N Γ ρ) {M' : Type u''} [Category.{v} M'] [MonoidalRightAction A M']
    (Φ : M ⥤ M') [Φ.LaxRightLinear A] {N' : M'} (i : Φ.obj N ≅ N')
    [(actionLeft A N').IsLeftAdjoint] {Γ' : ∀ (m : M') (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a}
    (hΓ' : ∀ {m m' : M'} {a a' : A} (f : m ⟶ m') (g : a ⟶ a'),
      (f ⊙ᵣₘ g) ≫ (Γ' m' a').hom = (Γ' m a).hom ≫ (f ⊙ᵣₘ g))
    (hΦ : ∀ m a, μᵣ Φ m a ≫ Φ.map (Γ m a).hom = (Γ' (Φ.obj m) a).hom ≫ μᵣ Φ m a) :
    IsMomentMap F N' Γ' (ρ ≫ endMap Φ i) := by
  refine ⟨hΓ', fun V _ => ?_⟩
  have n₁ := hΓ' i.inv (𝟙 (Vᘁ : A))
  rw [actionHom_id] at n₁
  have n₂ : (i.inv ⊵ᵣ (Vᘁ : A)) ⊵ᵣ V ≫ (αᵣ (Φ.obj N) (Vᘁ : A) V).inv =
      (αᵣ N' (Vᘁ : A) V).inv ≫ i.inv ⊵ᵣ ((Vᘁ : A) ⊗ V) := by
    rw [actionHomLeft_tensor, Iso.inv_hom_id_assoc]
  refine (congrArg (fun t => N' ⊴ᵣ t ≫ internalHomEv N' N')
    (Category.assoc (F.ι V) ρ (endMap Φ i)).symm).trans
      ((comp_endMap_ev Φ i (F.ι V ≫ ρ)).trans ?_)
  refine (congrArg (fun t => i.inv ⊵ᵣ _ ≫ μᵣ Φ N _ ≫ Φ.map t ≫ i.hom) (h.2 V)).trans ?_
  simp only [Functor.map_comp, Category.assoc]
  rw [μᵣ_associativity_assoc, ← μᵣ_naturality_left_assoc, ← comp_actionHomLeft_assoc, hΦ,
    comp_actionHomLeft_assoc, μᵣ_associativity_inv_assoc, ← μᵣ_naturality_right_assoc,
    ← μᵣ_unitality_assoc]
  simp only [actionHomLeft_tensor, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← comp_actionHomLeft_assoc, n₁, comp_actionHomLeft_assoc, reassoc_of% n₂,
    ← action_exchange_assoc, ← actionUnitIso_hom_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The moment map of an object comes from the annulus.**  Let the tensor category `D`, with the
loop `ν` of the discs in it, act on the braided module category `(M, E)`, so that for the object `N`
the functor `d ↦ N ⊙ d` respects the discs and takes `ν` to `E`.  The moment map of `N` is that of
the unit object of `D`, followed by the map `End(𝟙) ⟶ End(N)` to which the right adjoint of `A ⥤ D`
takes the unit of the internal endomorphisms of `N` over `D`. -/
theorem IsMomentMap.of_unit {F : CoendAlgebra A} {D : Type u''} [Category.{v} D]
    [MonoidalCategory D] [MonoidalRightAction A D] [(actionLeft A (𝟙_ D)).IsLeftAdjoint]
    {ν : ∀ (d : D) (a : A), d ⊙ᵣ a ≅ d ⊙ᵣ a} {ρ : F.X ⟶ (internalEnd (𝟙_ D)).X}
    (h : IsMomentMap F (𝟙_ D) ν ρ) (E : TensorCat.BraidedModuleCategory A M)
    [MonoidalRightAction D M] (N : M) [(actionLeft D N).IsLeftAdjoint]
    [(actionLeft A N).IsLeftAdjoint] [(actionLeft D N).LaxRightLinear A]
    (hν : ∀ d a, μᵣ (actionLeft D N) d a ≫ N ⊴ᵣ (ν d a).hom =
      (E.aut (N ⊙ᵣ d) a).hom ≫ μᵣ (actionLeft D N) d a) :
    IsMomentMap F N E.aut (ρ ≫ (actionLeft A (𝟙_ D)).rightAdjoint.map
      η[(actionLeft D N).rightAdjoint.obj N] ≫ restrictEnd N) := by
  have h' := h.comp_endMap (actionLeft D N) (ρᵣ N) E.aut_naturality hν
  rwa [endMap_actionLeft] at h'

end CategoryTheory.MonoidalCategory.MonoidalRightAction

end
