import Canon.AlgebraicGeometry.FormalLieVariety.Infinitesimal
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.RingTheory.Ideal.Quotient.Operations

universe u

open CategoryTheory Limits Opposite MonoidalCategory TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- `s : S → T` with retraction `π` has local coordinates of order `n`: every point of `S` has an
affine neighbourhood `U` over which `Γ(π⁻¹U) ≅ Γ(U)[x₁, …, x_t]/(x)^{n+1}` as `Γ(U)`-algebras,
`s` being the augmentation `x ↦ 0`. This is condition (3) of a formal Lie variety at `Xₙ`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 1.29.
Catalogue: ht-def-formal-lie-variety. -/
def Hom.HasLocalCoordinates {T : Scheme.{u}} (s : S ⟶ T) (π : T ⟶ S) (n : ℕ) : Prop :=
  ∀ x : S, ∃ (U : S.affineOpens) (_ : x ∈ (U : S.Opens)) (t : ℕ)
    (ψ : CommRingCat.of (MvPolynomial (Fin t) Γ(S, U) ⧸
      Ideal.span (Set.range (MvPolynomial.X (R := Γ(S, U)) (σ := Fin t))) ^ (n + 1)) ≅
        Γ(T, π ⁻¹ᵁ (U : S.Opens)))
    (h : (U : S.Opens) ≤ s ⁻¹ᵁ π ⁻¹ᵁ (U : S.Opens)),
    CommRingCat.ofHom (algebraMap Γ(S, U) _) ≫ ψ.hom = π.app U ∧
    CommRingCat.ofHom (Ideal.Quotient.mk _) ≫ ψ.hom ≫ s.appLE _ _ h =
      CommRingCat.ofHom MvPolynomial.constantCoeff

/-- `(X, e)` is a formal Lie variety over `S`: (1) `X` is ind-infinitesimal and every
`Xₙ = Inf^n_S(X)` is represented by a scheme `Tₙ` affine over `S`; (2) `ω_e` is locally free of
finite rank; (3) `Sym(ω_e) ≅ gr_*(X)`, as local coordinates on each `Xₙ`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 1.29.
Catalogue: ht-def-formal-lie-variety. -/
structure IsFormalLieVariety {Y : (Over S)ᵒᵖ ⥤ Type u} (e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y) :
    Prop where
  isIndInfinitesimal : IsIndInfinitesimal e
  exists_rep : ∃ (T : ℕ → Over S)
      (r : ∀ n, ((Subfunctor.range e).infinitesimalNeighborhood n).toFunctor.RepresentableBy (T n))
      (s : ∀ n, Over.mk (𝟙 S) ⟶ T n) (hs : ∀ n, ((r n).homEquiv (s n)).1 = e.app _ (𝟙 _)),
    (∀ n, IsAffineHom (T n).hom) ∧
    SheafOfModules.IsLocallyFree (conormalSheafOfSection e (r 1) (s 1) (hs 1)) ∧
    SheafOfModules.IsFiniteType (conormalSheafOfSection e (r 1) (s 1) (hs 1)) ∧
    ∀ n, (s n).left.HasLocalCoordinates (T n).hom n

/-- The section `e : S → X` of a presheaf of pointed sets `X` over `S`: the base points.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 1.29.
Catalogue: ht-def-formal-lie-variety. -/
def pointedSection (X : (Over S)ᵒᵖ ⥤ Pointed.{u}) :
    yoneda.obj (Over.mk (𝟙 S)) ⟶ X ⋙ CategoryTheory.forget Pointed where
  app U := TypeCat.ofHom fun _ => (X.obj U).point
  naturality U V f := by
    ext
    exact ((X.map f).map_point).symm

variable (S) in
/-- The category of formal Lie varieties over `S`: fpqc sheaves of pointed sets `(X, e)` over `S`
satisfying `IsFormalLieVariety`, with the morphisms of sheaves preserving the sections.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 1.29.
Catalogue: ht-def-formal-lie-variety. -/
abbrev FormalLieVariety : Type _ :=
  ObjectProperty.FullSubcategory fun X : Sheaf (Scheme.fpqcTopology.over S) Pointed.{u} =>
    IsFormalLieVariety (pointedSection X.obj)

attribute [local instance] Over.cartesianMonoidalCategory

/-- `S[ε] = S × Spec ℤ[ε]` over `S`, the dual numbers over `S`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.32.
Catalogue: ht-def-lie-algebra-of-a-formal-lie-variety. -/
noncomputable def dualNumbers (S : Scheme.{u}) : Over S :=
  Over.mk (prod.fst : S ⨯ Spec (CommRingCat.of (DualNumber (ULift.{u} ℤ))) ⟶ S)

/-- The zero section `U → U[ε] = U ⊗ S[ε]` (`ε ↦ 0`) of a scheme `U` over `S`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.32.
Catalogue: ht-def-lie-algebra-of-a-formal-lie-variety. -/
noncomputable def dualNumbersι (U : Over S) : U ⟶ U ⊗ dualNumbers S :=
  (ρ_ U).inv ≫ U ◁ (Over.homMk (U := Over.mk (𝟙 S)) (V := dualNumbers S)
    (prod.lift (𝟙 S) (specULiftZIsTerminal.from S ≫ Spec.map (CommRingCat.ofHom
      (TrivSqZeroExt.fstHom (ULift.{u} ℤ) (ULift.{u} ℤ) (ULift.{u} ℤ)).toRingHom)))
    (prod.lift_fst _ _) : 𝟙_ (Over S) ⟶ dualNumbers S)

/-- The relative tangent functor `Tan_{X/S}(U) = X(U[ε])` of a presheaf `X` over `S`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.32.
Catalogue: ht-con-relative-tangent-functor. -/
noncomputable def relTangent (Y : (Over S)ᵒᵖ ⥤ Type u) : (Over S)ᵒᵖ ⥤ Type u :=
  (tensorRight (dualNumbers S)).op ⋙ Y

/-- The projection `Tan_{X/S} → X`, restriction along the zero section `U → U[ε]`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.32.
Catalogue: ht-con-relative-tangent-functor. -/
noncomputable def relTangent.proj (Y : (Over S)ᵒᵖ ⥤ Type u) : relTangent Y ⟶ Y where
  app U := Y.map (dualNumbersι U.unop).op
  naturality U V f := by
    have h : dualNumbersι V.unop ≫ f.unop ▷ dualNumbers S = f.unop ≫ dualNumbersι U.unop := by
      rw [dualNumbersι, dualNumbersι, Category.assoc, whisker_exchange,
        ← rightUnitor_inv_naturality_assoc]
    have h' : (f.unop ▷ dualNumbers S).op ≫ (dualNumbersι V.unop).op =
        (dualNumbersι U.unop).op ≫ f := by rw [← op_comp, h, op_comp]; rfl
    ext t
    have := congrArg (fun g => Y.map g t) h'
    simp only [Functor.map_comp] at this
    exact this

/-- `Lie(X/S)`, the pullback of `Tan_{X/S} → X` along `e : S → X`: the `t ∈ X(U[ε])` restricting
to `e` on `U`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.32.
Catalogue: ht-def-lie-algebra-of-a-formal-lie-variety. -/
noncomputable def lieAlgebra {Y : (Over S)ᵒᵖ ⥤ Type u} (e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y) :
    Subfunctor (relTangent Y) :=
  (Subfunctor.range e).preimage (relTangent.proj Y)

/-- `(Tan_{X/S})ₙ`, the pullback of `Tan_{X/S} → X` along `Xₙ = Inf^n_S(X) ⊆ X`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.32.
Catalogue: ht-def-nth-infinitesimal-part-of-the-tangent-scheme. -/
noncomputable def tangentInfinitesimalPart {Y : (Over S)ᵒᵖ ⥤ Type u}
    (e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y) (n : ℕ) : Subfunctor (relTangent Y) :=
  ((Subfunctor.range e).infinitesimalNeighborhood n).preimage (relTangent.proj Y)

/-- For `j : T' → T`, `π : T → S` and `p = j ≫ π`, the morphism `π_* O_T → p_* O_{T'}` of
presheaves of rings on `S` induced by `j`: on `U`, `Γ(T, π⁻¹U) → Γ(T', p⁻¹U)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.32.
Catalogue: ht-con-locally-free-sheaf-x-s-n-approximating-xn-s. -/
noncomputable def Hom.pushforwardRingMap {T T' : Scheme.{u}} (j : T' ⟶ T) (π : T ⟶ S)
    (p : T' ⟶ S) (h : j ≫ π = p) :
    (Opens.map π.base).op ⋙ T.presheaf ⟶ (Opens.map p.base).op ⋙ T'.presheaf where
  app U := j.appLE (π ⁻¹ᵁ U.unop) (p ⁻¹ᵁ U.unop) (by subst h; exact le_rfl)
  naturality U V i := by
    simp only [Functor.comp_map, Functor.op_map, Hom.map_appLE, Hom.appLE_map]

/-- `j^* Ω_{T/S}` for `j : T' → T`, `π : T → S` and `p = j ≫ π`, as a presheaf of
`p_* O_{T'}`-modules on `S`: `U ↦ Γ(T', p⁻¹U) ⊗ Ω_{Γ(T, π⁻¹U)/Γ(S, U)}`. It is not a sheaf; its
sheafification is `Hom.restrictedDifferentialsSheaf`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.32.
Catalogue: ht-con-locally-free-sheaf-x-s-n-approximating-xn-s. -/
noncomputable def Hom.restrictedDifferentials {T T' : Scheme.{u}} (j : T' ⟶ T) (π : T ⟶ S)
    (p : T' ⟶ S) (h : j ≫ π = p) :=
  (PresheafOfModules.pullback.{u} (F := 𝟭 _)
    (R := ((Opens.map p.base).op ⋙ T'.presheaf) ⋙ forget₂ CommRingCat RingCat)
    (Functor.whiskerRight (j.pushforwardRingMap π p h) (forget₂ CommRingCat RingCat))).obj
      (PresheafOfModules.DifferentialsConstruction.relativeDifferentials' π.c)

/-- `j^* Ω_{T/S}` for `j : T' → T`, `π : T → S` and `p = j ≫ π`, as a sheaf of
`p_* O_{T'}`-modules on `S`: the sheafification of `Hom.restrictedDifferentials j π p h`. For
`j : Xₙ → X_{n+1}` it is `(Ω_{X/S})ₙ`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.32.
Catalogue: ht-con-locally-free-sheaf-x-s-n-approximating-xn-s. -/
noncomputable def Hom.restrictedDifferentialsSheaf {T T' : Scheme.{u}} (j : T' ⟶ T)
    (π : T ⟶ S) (p : T' ⟶ S) (h : j ≫ π = p) :
    SheafOfModules.{u} (((Opens.map p.base).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology S) (Opens.grothendieckTopology T')).obj T'.ringCatSheaf) :=
  (PresheafOfModules.sheafification (𝟙 _)).obj (j.restrictedDifferentials π p h)

/-- The inclusion `Xₙ → X_{n+1}` of the infinitesimal neighbourhoods of a section `e` of a presheaf
`X` over `S`, on the schemes `T n` representing them: `Inf^n_S(X) ⊆ Inf^{n+1}_S(X)`, since an
ideal with `J^{n+1} = 0` has `J^{n+2} = 0`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.32.
Catalogue: ht-con-locally-free-sheaf-x-s-n-approximating-xn-s. -/
noncomputable def infinitesimalInclusionOfSection {Y : (Over S)ᵒᵖ ⥤ Type u}
    (e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y) {T : ℕ → Over S}
    (r : ∀ n, ((Subfunctor.range e).infinitesimalNeighborhood n).toFunctor.RepresentableBy (T n))
    (n : ℕ) : T n ⟶ T (n + 1) :=
  (r (n + 1)).homEquiv.symm ⟨((r n).homEquiv (𝟙 (T n))).1,
    (iSup_mono fun _ => iSup_mono fun _ => iSup_mono' fun h =>
      ⟨GrothendieckTopology.superset_covering _ (Sieve.generate_mono fun _ _ ⟨J, hJ, hJa⟩ =>
        ⟨J, by rw [pow_succ, hJ, bot_eq_zero, zero_mul], hJa⟩) h, le_rfl⟩ :
      (Subfunctor.range e).infinitesimalNeighborhood n ≤
        (Subfunctor.range e).infinitesimalNeighborhood (n + 1)) _
      ((r n).homEquiv (𝟙 (T n))).2⟩

/-- `(Ω_{X/S})ₙ = j^* Ω_{X_{n+1}/S}` of a sheaf `X` over `S` with section `e`, each
`Xₙ = Inf^n_S(X)` represented by `T n` with `s n ↔ e`, `j : Tₙ → T_{n+1}` the inclusion: a sheaf of
`(Tₙ → S)_* O_{Tₙ}`-modules on `S`, over the ring of `(T n).hom` itself (transported along
`Over.w j`). With `X₀ = S`, `(Ω_{X/S})₀ = ω_e` (source: `(Ω_{X/S})₁`). Fixing `k = 1` in the
source's `j_k^* Ω_{X_{n+k}/S}` picks one representative of the system, stable for `k > 0`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.32.
Catalogue: ht-con-locally-free-sheaf-x-s-n-approximating-xn-s. -/
noncomputable def restrictedDifferentialsOfSection {Y : (Over S)ᵒᵖ ⥤ Type u}
    (e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y) {T : ℕ → Over S}
    (r : ∀ n, ((Subfunctor.range e).infinitesimalNeighborhood n).toFunctor.RepresentableBy (T n))
    (_s : ∀ n, Over.mk (𝟙 S) ⟶ T n) (_hs : ∀ n, ((r n).homEquiv (_s n)).1 = e.app _ (𝟙 _))
    (n : ℕ) :=
  (infinitesimalInclusionOfSection e r n).left.restrictedDifferentialsSheaf (T (n + 1)).hom
    (T n).hom (Over.w (infinitesimalInclusionOfSection e r n))

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

open Scheme

/-- The morphisms `(f, φ)` of `∫ᶜ` (pointed fpqc sheaves over schemes) with `φ : Y → f^* X`
invertible.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 29, prose.
Catalogue: ht-con-the-category-of-formal-lie-varieties-fibered-in-groupoids-ov. -/
def ModuliFormalLieVariety.fiberIsIso : MorphismProperty
    (Pseudofunctor.CoGrothendieck (Scheme.fpqcTopology.{u}.pseudofunctorOver Pointed.{u})) :=
  fun _ _ f => IsIso f.fiber

/-- `fiberIsIso` is multiplicative (it contains identities and is closed under composition), as
`WideSubcategory` requires: the fibre of a composite is `φ ≫ f^*ψ ≫ (mapComp)⁻¹`, a composite of
isomorphisms.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 29.
Catalogue: ht-con-the-category-of-formal-lie-varieties-fibered-in-groupoids-ov. -/
instance ModuliFormalLieVariety.fiberIsIso.isMultiplicative :
    ModuliFormalLieVariety.fiberIsIso.{u}.IsMultiplicative where
  id_mem _ := by
    dsimp only [ModuliFormalLieVariety.fiberIsIso,
      Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber]
    exact Iso.isIso_inv ((Cat.Hom.toNatIso
      ((Scheme.fpqcTopology.pseudofunctorOver Pointed.{u}).mapId _)).app _)
  comp_mem {_ _ Z} f g hf hg :=
    have h₁ : IsIso f.fiber := hf
    have h₂ : IsIso g.fiber := hg
    have h₃ : IsIso (((Scheme.fpqcTopology.pseudofunctorOver Pointed.{u}).map
        f.base.op.toLoc).toFunctor.map g.fiber) := Functor.map_isIso _ _
    have h₄ : IsIso (((Scheme.fpqcTopology.pseudofunctorOver Pointed.{u}).mapComp g.base.op.toLoc
        f.base.op.toLoc).inv.toNatTrans.app Z.fiber) := Iso.isIso_inv ((Cat.Hom.toNatIso
          ((Scheme.fpqcTopology.pseudofunctorOver Pointed.{u}).mapComp g.base.op.toLoc
            f.base.op.toLoc)).app Z.fiber)
    IsIso.comp_isIso' h₁ (IsIso.comp_isIso' h₃ h₄)

/-- `M_flv`: pairs `(S, X)` of a scheme and a formal Lie variety over it; a morphism
`(T, Y) → (S, X)` is `f : T → S` with an isomorphism `φ : Y ≅ f^* X` of pointed sheaves over `T`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 29, prose.
Catalogue: ht-con-the-category-of-formal-lie-varieties-fibered-in-groupoids-ov. -/
abbrev ModuliFormalLieVariety : Type _ :=
  ObjectProperty.FullSubcategory fun X : WideSubcategory ModuliFormalLieVariety.fiberIsIso.{u} =>
    IsFormalLieVariety (pointedSection
      (X.obj.fiber : Sheaf (Scheme.fpqcTopology.over X.obj.base) Pointed.{u}).obj)

/-- The structure functor `M_flv → Sch`, `(S, X) ↦ S`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 29, prose.
Catalogue: ht-con-the-category-of-formal-lie-varieties-fibered-in-groupoids-ov. -/
noncomputable def ModuliFormalLieVariety.toScheme : ModuliFormalLieVariety.{u} ⥤ Scheme.{u} :=
  ObjectProperty.ι _ ⋙ wideSubcategoryInclusion _ ⋙ Pseudofunctor.CoGrothendieck.forget _

end AlgebraicGeometry
