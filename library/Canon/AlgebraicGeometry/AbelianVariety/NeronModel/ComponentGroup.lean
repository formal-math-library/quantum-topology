import Canon.AlgebraicGeometry.AbelianVariety.Biextension
import Canon.AlgebraicGeometry.Group.Reductive.QuasiSplit
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.CategoryTheory.Sites.Over

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite

namespace AlgebraicGeometry.GroupScheme

variable {S : Scheme.{u}} (𝒜 : Over S) [GrpObj 𝒜] [IsCommMonObj 𝒜]

/-- The identity component `𝒜°` of `𝒜` as a set: the `x` in the component of `e(s)` of `𝒜_s`;
the library's `Scheme.fiberwiseIdentityComponent`, under the name of this module.
See more: milne-adt, p.320 (pdf p.328), prose, after the definition of the Néron model.
Catalogue: nt-def-component-group-scheme. -/
abbrev neutralComponent : Set 𝒜.left :=
  Scheme.fiberwiseIdentityComponent 𝒜

/-- See more: milne-adt, p.320 (pdf p.328), prose, after the definition of the Néron model.
Catalogue: nt-def-component-group-scheme. -/
noncomputable def neutralPoints (T : Over S) : AddSubgroup (Additive (T ⟶ 𝒜)) :=
  AddSubgroup.closure {σ | Set.range (Additive.toMul σ).left ⊆ neutralComponent 𝒜}

/-- The presheaf `T ↦ 𝒜(T)/𝒜°(T)` on `S`-schemes, restriction being precomposition.
See more: milne-adt, p.320 (pdf p.328), prose, after the definition of the Néron model.
Catalogue: nt-def-component-group-scheme. -/
noncomputable def componentPresheaf : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj T := AddCommGrpCat.of (Additive (T.unop ⟶ 𝒜) ⧸ neutralPoints 𝒜 T.unop)
  map {T T'} f := AddCommGrpCat.ofHom <| QuotientAddGroup.map _ _
    { toFun := fun σ => Additive.ofMul (f.unop ≫ Additive.toMul σ)
      map_zero' := congrArg Additive.ofMul (MonObj.comp_one f.unop)
      map_add' := fun σ τ => congrArg Additive.ofMul (MonObj.comp_mul f.unop _ _) }
    ((AddSubgroup.closure_le _).mpr fun σ hσ => AddSubgroup.subset_closure <| by
      rintro _ ⟨t, rfl⟩
      exact hσ ⟨f.unop.left t, (Scheme.Hom.comp_apply f.unop.left (Additive.toMul σ).left t).symm⟩)
  map_id T := AddCommGrpCat.hom_ext <| QuotientAddGroup.addMonoidHom_ext _ <| AddMonoidHom.ext
    fun x => congrArg (fun y : T.unop ⟶ 𝒜 =>
      (QuotientAddGroup.mk (Additive.ofMul y) : Additive _ ⧸ neutralPoints 𝒜 T.unop))
      (Category.id_comp (Additive.toMul x))
  map_comp {T T' T''} f g := AddCommGrpCat.hom_ext <| QuotientAddGroup.addMonoidHom_ext _ <|
    AddMonoidHom.ext fun x => congrArg (fun y : T''.unop ⟶ 𝒜 =>
      (QuotientAddGroup.mk (Additive.ofMul y) : Additive _ ⧸ neutralPoints 𝒜 T''.unop))
      (Category.assoc _ _ (Additive.toMul x))

variable [HasSheafify (Scheme.etaleTopology.over S) AddCommGrpCat.{u}]

/-- The component group `Φ = 𝒜/𝒜°` of `𝒜`: the sheafification of `T ↦ 𝒜(T)/𝒜°(T)` on the big
étale site of `S`, the cokernel of `𝒜° → 𝒜` (Milne: on `X_sm`; `Φ = ⊕_v i_{v*}Φ_v`).
See more: milne-adt, p.320 (pdf p.328), prose, after the definition of the Néron model.
Catalogue: nt-def-component-group-scheme. -/
noncomputable def componentGroup : Sheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u} :=
  (presheafToSheaf _ _).obj (componentPresheaf 𝒜)

/-- The subscheme `𝒜_Γ` of `𝒜` attached to a subgroup `Γ ⊆ Φ` (given by `Γ(T) ⊆ Φ(T)`): an open
subgroup scheme `𝒜_Γ ⊆ 𝒜` whose `T`-points are the `σ ∈ 𝒜(T)` with class in `Γ(T)`; at a closed
point `v` its fibre is the preimage of `Γ_v` in `𝒜_v`. With `ℬ, Φ'` it gives `ℬ_Γ'`.
See more: milne-adt, §3, p.256 (pdf p.264), prose, before Proposition 3.6.
Catalogue: nt-con-n-ron-model-subscheme-corresponding-to-a-subgroup-of-the-com. -/
structure ComponentSubscheme (Γ : ∀ T : Over S, AddSubgroup ((componentGroup 𝒜).obj.obj (op T)))
    where
  /-- The scheme `𝒜_Γ`. -/ obj : Over S
  /-- Its group law. -/ [grpObj : GrpObj obj]
  /-- It is commutative. -/ [isCommMonObj : IsCommMonObj obj]
  /-- The inclusion `𝒜_Γ ⟶ 𝒜`. -/ incl : obj ⟶ 𝒜
  /-- The inclusion is a homomorphism. -/ [isMonHom : IsMonHom incl]
  /-- The inclusion is an open immersion: `𝒜_Γ` is an open subscheme of `𝒜`. -/
  isOpenImmersion : IsOpenImmersion incl.left
  /-- `σ` factors through `𝒜_Γ` iff its class in `Φ(T)` lies in `Γ(T)`. -/
  exists_lift_iff (T : Over S) (σ : T ⟶ 𝒜) : (∃ τ : T ⟶ obj, τ ≫ incl = σ) ↔
    ((toSheafify _ (componentPresheaf 𝒜)).app (op T)).hom
      (QuotientAddGroup.mk (Additive.ofMul σ)) ∈ Γ T

attribute [instance] ComponentSubscheme.grpObj ComponentSubscheme.isCommMonObj
  ComponentSubscheme.isMonHom

variable {𝒜} {ℬ : Over S} [GrpObj ℬ] [IsCommMonObj ℬ]

/-- `(Ker φ°)(T) = {σ ∈ 𝒜°(T) | φ ∘ σ = 0}`, for `φ : 𝒜 ⟶ ℬ` and `φ° : 𝒜° → ℬ°` its restriction.
See more: milne-adt, p.320 (pdf p.328), prose, before Proposition C.8.
Catalogue: nt-con-kernel-n-of-the-restriction-to-identity-components-of-the-n. -/
noncomputable def neutralKernelPoints (φ : 𝒜 ⟶ ℬ) [IsMonHom φ] (T : Over S) :
    AddSubgroup (Additive (T ⟶ 𝒜)) :=
  neutralPoints 𝒜 T ⊓ (IsMonHom.monoidHom φ T).toAdditive.ker

/-- The kernel `N = Ker(φ°)` of the restriction `φ° : 𝒜° → ℬ°` of `φ : 𝒜 ⟶ ℬ` (the extension to
Néron models of an isogeny `A → B`), a sheaf on the big étale site of `S`.
See more: milne-adt, p.320 (pdf p.328), prose, before Proposition C.8.
Catalogue: nt-con-kernel-n-of-the-restriction-to-identity-components-of-the-n. -/
noncomputable def neutralKernel (φ : 𝒜 ⟶ ℬ) [IsMonHom φ] :
    Sheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u} :=
  (presheafToSheaf _ _).obj
    { obj := fun T => AddCommGrpCat.of (neutralKernelPoints φ T.unop)
      map := fun {T T'} f =>
        let ψ : Additive (T.unop ⟶ 𝒜) →+ Additive (T'.unop ⟶ 𝒜) :=
          { toFun := fun σ => Additive.ofMul (f.unop ≫ Additive.toMul σ)
            map_zero' := congrArg Additive.ofMul (MonObj.comp_one f.unop)
            map_add' := fun σ τ => congrArg Additive.ofMul (MonObj.comp_mul f.unop _ _) }
        AddCommGrpCat.ofHom <| ((ψ.comp (neutralKernelPoints φ T.unop).subtype).codRestrict
          (neutralKernelPoints φ T'.unop)) fun σ => by
          obtain ⟨h₁, h₂⟩ := AddSubgroup.mem_inf.mp σ.2
          refine AddSubgroup.mem_inf.mpr ⟨AddSubgroup.mem_comap.mp ((AddSubgroup.closure_le
            ((neutralPoints 𝒜 T'.unop).comap ψ)).mpr (fun τ hτ => AddSubgroup.subset_closure ?_)
              h₁),
            AddMonoidHom.mem_ker.mpr ?_⟩
          · rintro _ ⟨t, rfl⟩
            exact hτ ⟨f.unop.left t,
              (Scheme.Hom.comp_apply f.unop.left (Additive.toMul τ).left t).symm⟩
          · replace h₂ : Additive.toMul σ.1 ≫ φ = 1 := AddMonoidHom.mem_ker.mp h₂
            change Additive.ofMul ((f.unop ≫ Additive.toMul σ.1) ≫ φ) = Additive.ofMul 1
            rw [Category.assoc, h₂, MonObj.comp_one]
      map_id := fun T => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
        Subtype.ext (congrArg Additive.ofMul (Category.id_comp (Additive.toMul x.1)))
      map_comp := fun f g => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
        Subtype.ext (congrArg Additive.ofMul (Category.assoc _ _ (Additive.toMul x.1))) }

end AlgebraicGeometry.GroupScheme

namespace AlgebraicGeometry

variable {K : Type u} [Field K] {S : Scheme.{u}} (j : Spec (.of K) ⟶ S)
  {B A : Over (Spec (.of K))} [GrpObj B] [IsCommMonObj B] [IsAbelianVariety B] [GrpObj A]
  [IsCommMonObj A] [IsAbelianVariety A]
  [EnoughInjectives (SheafOfModules.{u} (B ⊗ A).left.ringCatSheaf)]
  {L : (B ⊗ A).left.Modules} {ℬ 𝒜 : Over S} [GrpObj ℬ] [IsCommMonObj ℬ] [GrpObj 𝒜] [IsCommMonObj 𝒜]
  [HasSheafify (Scheme.etaleTopology.over S) AddCommGrpCat.{u}]

/-- See more: milne-adt, §3, p.256 (pdf p.264), prose, before Theorem 3.7.
Catalogue: nt-con-extension-of-the-poincar-biextension-to-component-subschemes. -/
structure PoincareBiextension.ComponentExtension (P : PoincareBiextension B A L)
    (eB : (Over.pullback j).obj ℬ ≅ B) (eA : (Over.pullback j).obj 𝒜 ≅ A)
    {Γ' : ∀ T : Over S, AddSubgroup ((GroupScheme.componentGroup ℬ).obj.obj (op T))}
    {Γ : ∀ T : Over S, AddSubgroup ((GroupScheme.componentGroup 𝒜).obj.obj (op T))}
    (H' : GroupScheme.ComponentSubscheme ℬ Γ') (H : GroupScheme.ComponentSubscheme 𝒜 Γ) where
  /-- The biextension `E` of `(ℬ_Γ', 𝒜_Γ)` by `𝔾_m` over `S`. -/
  biext : Biextension (Scheme.flatCover S) H'.obj H.obj (GroupScheme.mu S 0).X
  /-- `E_K ≅ W`. -/
  genericIso : (Over.pullback j).obj biext.W ≅ P.biext.W
  /-- `E_K ≅ W` lies over `ℬ_Γ',K × 𝒜_Γ,K ⟶ ℬ_K × 𝒜_K ≅ B × A`. -/
  genericIso_π : genericIso.hom ≫ P.biext.π =
    (Over.pullback j).map (biext.π ≫ (H'.incl ⊗ₘ H.incl)) ≫
      (Functor.Monoidal.μIso (Over.pullback j) ℬ 𝒜).inv ≫ (eB.hom ⊗ₘ eA.hom)
  /-- `E_K ≅ W` is `𝔾_m`-equivariant on `T`-points, `T` over `K`. -/
  genericIso_act (T : Over (Spec (.of K))) (w : (Over.map j).obj T ⟶ biext.W)
      (g : (Over.map j).obj T ⟶ (GroupScheme.mu S 0).X) :
    (Over.mapPullbackAdj j).homEquiv _ _ (lift w g ≫ RightActObj.act) ≫ genericIso.hom =
      lift ((Over.mapPullbackAdj j).homEquiv _ _ w ≫ genericIso.hom)
        ((GroupScheme.muZeroEquiv T).symm (GroupScheme.muZeroEquiv ((Over.map j).obj T) g)) ≫
          RightActObj.act

end AlgebraicGeometry
