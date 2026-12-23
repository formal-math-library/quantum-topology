import Canon.AlgebraicGeometry.DModule.DerivedFunctor
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u
set_option backward.isDefEq.respectTransparency.types false

namespace SheafOfModules

variable {X Y : TopCat.{u}}

section Analytification

variable {𝒪 : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {𝒪an : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {h : Y ⟶ X}
  (φ : 𝒪 ⟶ ((Opens.map h).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj 𝒪an)

/-- The analytification functor `an : M(𝒪) ⥤ M(𝒪^an)`, `F ↦ F^an = 𝒪^an ⊗_{h⁻¹𝒪} h⁻¹F`, for
`h : X^an → X` and `φ : 𝒪 ⟶ h_* 𝒪^an`: Mathlib's pullback of sheaves of modules, left adjoint to
`h_*`. For `𝒪 = 𝒪_X` it is `an : M(O_X) → M(O_X^an)`; for `φ : 𝒟_X ⟶ h_* 𝒟_X^an` it is
`an : M(D_X) → M(D_X^an)` (`F^an = 𝒟^an ⊗_{h⁻¹𝒟} h⁻¹F = 𝒪^an ⊗_{h⁻¹𝒪} h⁻¹F`).
See more: Bernstein, *Algebraic theory of D-modules*, §5.2, unnumbered.
Catalogue: rt-con-analytification-functor. -/
def analytification : SheafOfModules.{u} 𝒪 ⥤ SheafOfModules.{u} 𝒪an :=
  pullback.{u} φ

/-- The analytification `an : D(𝒪) ⥤ D(𝒪^an)` on derived categories, induced degreewise by the
exact functor `an` (exactness, the flatness of `𝒪^an` over `h⁻¹𝒪`, is a hypothesis here).
See more: Bernstein, *Algebraic theory of D-modules*, §5.2, unnumbered.
Catalogue: rt-con-analytification-functor. -/
def derivedAnalytification [HasDerivedCategory (SheafOfModules.{u} 𝒪)]
    [HasDerivedCategory (SheafOfModules.{u} 𝒪an)] [(analytification φ).Additive]
    [PreservesFiniteLimits (analytification φ)] [PreservesFiniteColimits (analytification φ)] :
    DerivedCategory (SheafOfModules.{u} 𝒪) ⥤ DerivedCategory (SheafOfModules.{u} 𝒪an) :=
  (analytification φ).mapDerivedCategory

end Analytification

end SheafOfModules

namespace TopCat.Sheaf

variable {X Y : TopCat.{u}}

/-- The unit `𝒟 ⟶ π_* π⁻¹𝒟` of the inverse image of sheaves of rings along `π : Y → X`; for an
open embedding `π = j`, `j⁻¹𝒟 = 𝒟|_U` and the unit is restriction.
See more: Mebkhout, *Une autre équivalence de catégories*, §1, Notations.
See more: Bernstein, *Algebraic theory of D-modules*, §5.4 (ii), proof.
Catalogue: rt-con-analytic-local-cohomology. -/
abbrev inverseImageRingUnit (π : Y ⟶ X)
    (𝒟 : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :
    𝒟 ⟶ ((Opens.map π).sheafPushforwardContinuous RingCat.{u} (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology Y)).obj ((TopCat.Sheaf.pullback RingCat.{u} π).obj 𝒟) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} π).unit.app 𝒟

end TopCat.Sheaf

namespace SheafOfModules

variable {X Y : TopCat.{u}}

section LocalCohomology

variable (𝒮 : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (Z : Closeds X)

/-- Sections with support in a closed `Z`: `Γ_Z(M) = ker(M → j_* j^* M)`, `j : X ∖ Z → X`, the
sections of `M` whose restriction to `X ∖ Z` vanishes, an `𝒮`-submodule. `Z = ∅` gives `0`,
`Z = X` gives `M`.
See more: Mebkhout, *Une autre équivalence de catégories*, §1, Notations.
Catalogue: rt-con-analytic-local-cohomology. -/
def localSectionsFunctor : SheafOfModules.{u} 𝒮 ⥤ SheafOfModules.{u} 𝒮 where
  obj M := kernel ((pullbackPushforwardAdjunction.{u}
    (TopCat.Sheaf.inverseImageRingUnit (Opens.inclusion' Z.compl) 𝒮)).unit.app M)
  map f := kernel.map _ _ f _ ((pullbackPushforwardAdjunction.{u}
    (TopCat.Sheaf.inverseImageRingUnit (Opens.inclusion' Z.compl) 𝒮)).unit.naturality f).symm
  map_id M := by
    rw [← cancel_mono (kernel.ι _)]
    simp only [Functor.id_obj, Functor.comp_obj, Functor.comp_map, kernel.map_id, Category.id_comp]
  map_comp f g := by
    rw [← cancel_mono (kernel.ι _)]
    simp only [Functor.id_obj, Functor.comp_obj, Functor.comp_map, Functor.map_comp, kernel.lift_ι,
      Category.assoc, kernel.lift_ι_assoc]

/-- `Γ_Z` is additive.
See more: Mebkhout, *Une autre équivalence de catégories*, §1, Notations.
Catalogue: rt-con-analytic-local-cohomology. -/
instance : (localSectionsFunctor 𝒮 Z).Additive where
  map_add := by
    intros; refine (cancel_mono (kernel.ι _)).1 ?_
    refine Eq.trans ?_ (Preadditive.add_comp _ _ _ _ _ _).symm
    simp only [localSectionsFunctor, Functor.id_obj, Functor.comp_obj, Functor.comp_map,
      kernel.lift_ι, Preadditive.comp_add]
    rfl

/-- Analytic local cohomology `RΓ_Z : D⁺(𝒮) ⥤ D⁺(𝒮)`, the right derived functor of `Γ_Z`
(Mathlib's `Functor.rightDerivedFunctorPlus`, by injective resolutions); for `𝒮 = 𝒟_X^∞` it is
`RΓ_Y(M^∞)` on `D(𝒟^∞)_h ⊆ D⁺(𝒟^∞)`.
See more: Mebkhout, *Une autre équivalence de catégories*, §1, Notations.
Catalogue: rt-con-analytic-local-cohomology. -/
def analyticLocalCohomology [HasDerivedCategory (SheafOfModules.{u} 𝒮)]
    [EnoughInjectives (SheafOfModules.{u} 𝒮)] :
    DerivedCategory.Plus (SheafOfModules.{u} 𝒮) ⥤ DerivedCategory.Plus (SheafOfModules.{u} 𝒮) :=
  (localSectionsFunctor 𝒮 Z).rightDerivedFunctorPlus

end LocalCohomology

end SheafOfModules

namespace TopCat.Sheaf

variable {X : TopCat.{u}}
  (𝒪 : CategoryTheory.Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
  (J : ∀ U : (Opens X)ᵒᵖ, Ideal (𝒪.obj.obj U))
  (hJ : ∀ {U V : (Opens X)ᵒᵖ} (i : U ⟶ V), (J U).map (𝒪.obj.map i).hom ≤ J V)

/-- The presheaf of rings `U ↦ 𝒪(U)/J(U)^k`, for a presheaf of ideals `J` of `𝒪` (stable under
restriction); its sheafification is `𝒪/J^k`. For `k = 0` it is `0`.
See more: Mebkhout, *Une autre équivalence de catégories*, §1, Notations.
Catalogue: rt-con-formal-completion-sheaf-along-closed-subspace. -/
def powerQuotient (k : ℕ) : (Opens X)ᵒᵖ ⥤ CommRingCat.{u} where
  obj U := .of (𝒪.obj.obj U ⧸ J U ^ k)
  map {U V} i := CommRingCat.ofHom (Ideal.quotientMap (J V ^ k) (𝒪.obj.map i).hom (by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]; exact Ideal.pow_right_mono (hJ i) k))
  map_id U := by
    ext x
    simp only [CategoryTheory.Functor.map_id, CommRingCat.hom_id, ConcreteCategory.hom_ofHom,
      RingHom.coe_comp, Function.comp_apply, Ideal.quotientMap_mk, RingHom.id_apply,
      RingHomCompTriple.comp_eq]
  map_comp i j := by
    ext x
    simp only [Functor.map_comp, CommRingCat.hom_comp, ConcreteCategory.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply, Ideal.quotientMap_mk]

/-- The projection `𝒪/J^{k+1} ⟶ 𝒪/J^k`.
See more: Mebkhout, *Une autre équivalence de catégories*, §1, Notations.
Catalogue: rt-con-formal-completion-sheaf-along-closed-subspace. -/
def powerQuotientSucc (k : ℕ) : powerQuotient 𝒪 J hJ (k + 1) ⟶ powerQuotient 𝒪 J hJ k where
  app U := CommRingCat.ofHom (Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega)))
  naturality U V i := by
    ext x; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := J U ^ (k + 1)) x; rfl

/-- The formal completion `𝒪_{X|Y} = lim_k 𝒪/J^k` of `𝒪` along the closed subspace `Y` cut out
by the ideal sheaf presented by `J`: the limit, in sheaves of rings, of the sheafified quotients.
`J = 𝒪` (`Y = ∅`) gives `0`.
See more: Mebkhout, *Une autre équivalence de catégories*, §1, Notations.
Catalogue: rt-con-formal-completion-sheaf-along-closed-subspace. -/
def formalCompletion : CategoryTheory.Sheaf (Opens.grothendieckTopology X) CommRingCat.{u} :=
  limit (Functor.ofOpSequence (powerQuotientSucc 𝒪 J hJ) ⋙ presheafToSheaf _ _)

end TopCat.Sheaf
