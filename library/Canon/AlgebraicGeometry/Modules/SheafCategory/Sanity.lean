import Canon.AlgebraicGeometry.Modules.SheafCategory
import Canon.Algebra.Homology.DerivedCategory.SheafCohomology.Sanity
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.CategoryTheory.PUnit
import Mathlib.AlgebraicGeometry.Modules.Tilde

universe w u v₁ v₂ u₁ u₂

open CategoryTheory Limits TopologicalSpace Opposite Simplicial

namespace AugmentedSemiSimplexCategory

/-- `Hom(Δ_1, Δ_0)` is empty: the morphisms of `(Δ)` are injective.
Catalogue: rt-con-fibered-cofibered-category-adjoint-transition-functors. -/
theorem isEmpty_hom_two_one :
    IsEmpty ((WithInitial.of ⦋1⦌ₛ : AugmentedSemiSimplexCategory) ⟶ WithInitial.of ⦋0⦌ₛ) :=
  ⟨fun f ↦ absurd ((SemiSimplexCategory.homEquiv (WithInitial.down f)).injective
    (Subsingleton.elim (α := Fin 1) _ _ : SemiSimplexCategory.homEquiv (WithInitial.down f) 0 =
      SemiSimplexCategory.homEquiv (WithInitial.down f) 1)) (by decide)⟩

/-- `Δ_{-1} = ∅` is an initial object of `(Δ)`.
Catalogue: rt-con-fibered-cofibered-category-adjoint-transition-functors. -/
theorem nonempty_isInitial_empty :
    Nonempty (IsInitial (WithInitial.star : AugmentedSemiSimplexCategory)) :=
  ⟨WithInitial.starInitial⟩

/-- The face map `Δ_0 ⟶ Δ_1` with image `i`. -/
def face (i : Fin 2) : (WithInitial.of ⦋0⦌ₛ : AugmentedSemiSimplexCategory) ⟶ WithInitial.of ⦋1⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm
    (OrderEmbedding.ofStrictMono (fun _ ↦ i) fun a b h ↦
      absurd h (Subsingleton.elim (α := Fin 1) a b ▸ lt_irrefl b))

/-- There are two distinct morphisms `Δ_0 ⟶ Δ_1` (the two face maps).
Catalogue: rt-con-fibered-cofibered-category-adjoint-transition-functors. -/
theorem exists_ne_hom_one_two :
    ∃ f g : (WithInitial.of ⦋0⦌ₛ : AugmentedSemiSimplexCategory) ⟶ WithInitial.of ⦋1⦌ₛ, f ≠ g :=
  ⟨face 0, face 1, fun h ↦ absurd (congrArg (fun f ↦ SemiSimplexCategory.homEquiv
    (WithInitial.down f) 0) h)
    (by simp only [Nat.reduceAdd, WithInitial.down, face, Fin.isValue, Equiv.apply_symm_apply]
        decide)⟩

/-- The object `Δ_1 = [0, 1]` of `(Δ)` (two elements, `n = 1`), the target of the two face
maps `Δ_0 ⟶ Δ_1`. See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.2.6.
Catalogue: rt-con-fibered-cofibered-category-adjoint-transition-functors. -/
def deltaOne : AugmentedSemiSimplexCategory := WithInitial.of ⦋1⦌ₛ

end AugmentedSemiSimplexCategory

namespace CategoryTheory.Functor

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] (p : 𝒳 ⥤ 𝒮)

/-- In a cofibred category every arrow `f : R ⟶ S` has, at every `a` over `R`, a lift `a ⟶ b`
that is cocartesian in Mathlib's sense (`Functor.IsCocartesian`).
Catalogue: rt-con-fibered-cofibered-category-adjoint-transition-functors. -/
theorem IsCofibered.exists_isCocartesian [p.IsCofibered] {a : 𝒳} {R S : 𝒮} (ha : p.obj a = R)
    (f : R ⟶ S) : ∃ (b : 𝒳) (φ : a ⟶ b), p.IsCocartesian f φ := by
  subst ha; exact IsPreCofibered.exists_isCocartesian' f

/-- In a cofibred category cocartesian arrows compose.
Catalogue: rt-con-fibered-cofibered-category-adjoint-transition-functors. -/
theorem IsCofibered.cocartesian_comp [p.IsCofibered] {R S T : 𝒮} (f : R ⟶ S) (g : S ⟶ T)
    {a b c : 𝒳} (φ : a ⟶ b) (ψ : b ⟶ c) [p.IsCocartesian f φ] [p.IsCocartesian g ψ] :
    p.IsCocartesian (f ≫ g) (φ ≫ ψ) :=
  IsCofibered.comp f g φ ψ

/-- A non-example: the one-object category sitting over `Δ_0` is not cofibred over `(Δ)`, since a
face map `Δ_0 ⟶ Δ_1` has no lift at all.
Catalogue: rt-con-fibered-cofibered-category-adjoint-transition-functors. -/
theorem not_isPreCofibered_fromPUnit :
    ¬ (Functor.fromPUnit (WithInitial.of ⦋0⦌ₛ : AugmentedSemiSimplexCategory)).IsPreCofibered :=
  fun h ↦ by
    obtain ⟨b, φ, hφ⟩ := h.exists_isCocartesian' (a := ⟨⟨⟩⟩) (S := WithInitial.of ⦋1⦌ₛ)
      (AugmentedSemiSimplexCategory.face 0)
    have := IsHomLift.codomain_eq (Functor.fromPUnit (WithInitial.of ⦋0⦌ₛ :
      AugmentedSemiSimplexCategory)) (AugmentedSemiSimplexCategory.face 0) φ
    simp only [const_obj_obj, WithInitial.of.injEq, SemiSimplexCategory.mk.injEq,
      zero_ne_one] at this

open IsPreFibered IsPreCofibered in
/-- For `p` fibred and cofibred, the transition functors along `f : R ⟶ S` are adjoint,
`p(f)^* ⊣ p(f)_*`: `Hom(p(f)^* F, G) ≃ Hom(F, p(f)_* G)`, both being the arrows `F ⟶ G` over `f`.
Catalogue: rt-con-fibered-cofibered-category-adjoint-transition-functors. -/
theorem nonempty_pushforwardFunctor_adjunction [p.IsPreFibered] [p.IsPreCofibered] {R S : 𝒮}
    (f : R ⟶ S) : Nonempty (pushforwardFunctor p f ⊣ pullbackFunctor p f) :=
  ⟨Adjunction.mkOfHomEquiv
    { homEquiv F G :=
        { toFun χ := have : p.IsHomLift (𝟙 S) (χ.1 : pushforwardObj F.2 f ⟶ G.1) := χ.2
            Fiber.homMk p R
              (IsCartesian.map p f (pullbackMap G.2 f) (pushforwardMap F.2 f ≫ χ.1))
          invFun ψ := have : p.IsHomLift (𝟙 R) (ψ.1 : F.1 ⟶ pullbackObj G.2 f) := ψ.2
            Fiber.homMk p S
              (IsCocartesian.map p f (pushforwardMap F.2 f) (ψ.1 ≫ pullbackMap G.2 f))
          left_inv χ := by
            have : p.IsHomLift (𝟙 S) (χ.1 : pushforwardObj F.2 f ⟶ G.1) := χ.2
            exact Subtype.ext (IsCocartesian.map_uniq p f (pushforwardMap F.2 f)
              (IsCartesian.map p f (pullbackMap G.2 f) (pushforwardMap F.2 f ≫ χ.1) ≫
                pullbackMap G.2 f) χ.1 (by simp only [IsCartesian.fac])).symm
          right_inv ψ := by
            have : p.IsHomLift (𝟙 R) (ψ.1 : F.1 ⟶ pullbackObj G.2 f) := ψ.2
            exact Subtype.ext (IsCartesian.map_uniq p f (pullbackMap G.2 f)
              (pushforwardMap F.2 f ≫
                IsCocartesian.map p f (pushforwardMap F.2 f) (ψ.1 ≫ pullbackMap G.2 f))
              ψ.1 (by simp only [IsCocartesian.fac])).symm }
      homEquiv_naturality_left_symm {F' F G} φ ψ := by
        have := φ.2
        have : p.IsHomLift (𝟙 R) (ψ.1 : F.1 ⟶ pullbackObj G.2 f) := ψ.2
        exact Subtype.ext (IsCocartesian.map_uniq p f (pushforwardMap F'.2 f)
          ((φ.1 ≫ ψ.1) ≫ pullbackMap G.2 f)
          (IsCocartesian.map p f (pushforwardMap F'.2 f) (φ.1 ≫ pushforwardMap F.2 f) ≫
            IsCocartesian.map p f (pushforwardMap F.2 f) (ψ.1 ≫ pullbackMap G.2 f))
          (by simp only [IsCocartesian.fac_assoc, Category.assoc, IsCocartesian.fac])).symm
      homEquiv_naturality_right {F G G'} χ ψ := by
        have : p.IsHomLift (𝟙 S) (χ.1 : pushforwardObj F.2 f ⟶ G.1) := χ.2
        have := ψ.2
        exact Subtype.ext (IsCartesian.map_uniq p f (pullbackMap G'.2 f)
          (pushforwardMap F.2 f ≫ χ.1 ≫ ψ.1)
          (IsCartesian.map p f (pullbackMap G.2 f) (pushforwardMap F.2 f ≫ χ.1) ≫
            IsCartesian.map p f (pullbackMap G'.2 f) (pullbackMap G.2 f ≫ ψ.1))
          (by simp only [Category.assoc, IsCartesian.fac, IsCartesian.fac_assoc])).symm }⟩

end CategoryTheory.Functor

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- Every free `𝒪_X`-module `𝒪_X^{(I)}`, on an arbitrary (possibly infinite) index type, is
quasicoherent.
Catalogue: rt-not-category-o-x-modules-quasicoherent-subcategory. -/
theorem exists_qCoh_free (I : Type u) :
    ∃ M : X.QCoh, Nonempty (M.obj ≅ SheafOfModules.free I) :=
  ⟨⟨SheafOfModules.free I, inferInstance⟩, ⟨Iso.refl _⟩⟩

/-- On `Spec A`, the sheaf `M~` of an arbitrary `A`-module `M` is quasicoherent.
Catalogue: rt-not-category-o-x-modules-quasicoherent-subcategory. -/
theorem exists_qCoh_tilde {A : CommRingCat.{u}} (M : ModuleCat.{u} A) :
    ∃ N : (Spec A).QCoh, Nonempty (N.obj ≅ tilde M) :=
  ⟨⟨tilde M, inferInstance⟩, ⟨Iso.refl _⟩⟩

variable [(ObjectProperty.ι _ : X.QCoh ⥤ X.Modules).IsLeftAdjoint]

/-- Miličić, Proposition 4.2(iii): `Q_X ∘ For ≅ id` on `M_qc(𝒪_X)`.
Catalogue: rt-def-coherentor. -/
theorem nonempty_ι_comp_coherentor_iso :
    Nonempty ((ObjectProperty.ι _ : X.QCoh ⥤ X.Modules) ⋙ X.coherentor ≅ 𝟭 X.QCoh) :=
  ⟨(asIso (Adjunction.ofIsLeftAdjoint _).unit).symm⟩

/-- The coherentor is right adjoint to `For : M_qc(𝒪_X) ⥤ M(𝒪_X)`.
Catalogue: rt-def-coherentor. -/
theorem nonempty_adjunction_coherentor :
    Nonempty ((ObjectProperty.ι _ : X.QCoh ⥤ X.Modules) ⊣ X.coherentor) :=
  ⟨Adjunction.ofIsLeftAdjoint _⟩

/-- Degenerate case: the coherentor sends a zero `𝒪_X`-module to a zero quasicoherent module.
Catalogue: rt-def-coherentor. -/
theorem isZero_coherentor_obj {F : X.Modules} (hF : IsZero F) : IsZero (X.coherentor.obj F) :=
  have : X.coherentor.IsRightAdjoint :=
    ⟨_, ⟨Adjunction.ofIsLeftAdjoint (ObjectProperty.ι _ : X.QCoh ⥤ X.Modules)⟩⟩
  Functor.map_isZero _ hF

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

variable {X Y S : Scheme.{u}} (φ : X ⟶ S) (ψ : Y ⟶ S)

/-- The square of the reduced fibre product commutes: `φ ∘ ψ' = ψ ∘ φ'`.
Catalogue: rt-con-fiber-product. -/
theorem reducedPullback.condition :
    reducedPullback.fst φ ψ ≫ φ = reducedPullback.snd φ ψ ≫ ψ := by
  simp only [reducedPullback.fst, reducedPullback.snd, Category.assoc, pullback.condition]

/-- The reduced fibre product has every point of the scheme fibre product: its underlying set is
`{(x, y) | φ(x) = ψ(y)}`.
Catalogue: rt-con-fiber-product. -/
theorem reducedPullback.surjective_ι : Function.Surjective (reducedPullback.ι φ ψ) := by
  intro z
  have h : z ∈ Set.range (pullback φ ψ).nilradical.subschemeι := by
    rw [IdealSheafData.range_subschemeι, support_nilradical]
    exact Set.mem_univ z
  exact h

/-- The reduced fibre product is a reduced scheme: on the affine cover by
`Spec (Γ(X ×_S Y, U) ⧸ nil(U))` every ring is reduced. (Fails for the scheme fibre product, e.g.
the fibre of `Spec k[y] ⟶ Spec k[x]`, `x ↦ y²`, over `0` is `Spec k[y]/(y²)`.)
Catalogue: rt-con-fiber-product. -/
theorem reducedPullback.isReduced : IsReduced (reducedPullback φ ψ) := by
  have (U : (pullback φ ψ).affineOpens) :
      IsReduced ((pullback φ ψ).nilradical.subschemeCover.openCover.X U) := by
    have : _root_.IsReduced (Γ(pullback φ ψ, U) ⧸ (pullback φ ψ).nilradical.ideal U) :=
      (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
    exact (inferInstance : IsReduced (Spec (.of (Γ(pullback φ ψ, U) ⧸
      (pullback φ ψ).nilradical.ideal U))))
  exact (IsReduced.iff_of_openCover
    (𝒰 := (pullback φ ψ).nilradical.subschemeCover.openCover)).2 this

/-- When the scheme fibre product is reduced, the reduced fibre product is that fibre product.
Catalogue: rt-con-fiber-product. -/
theorem reducedPullback.isIso_ι [IsReduced (pullback φ ψ)] : IsIso (reducedPullback.ι φ ψ) :=
  (isIso_subschemeι_iff_eq_bot _).2 nilradical_eq_bot

/-- Degenerate case: over an empty factor `X = ∅` the reduced fibre product is empty.
Catalogue: rt-con-fiber-product. -/
theorem reducedPullback.isEmpty [IsEmpty X] : IsEmpty (reducedPullback φ ψ) :=
  ⟨fun z ↦ isEmptyElim (reducedPullback.fst φ ψ z)⟩

end AlgebraicGeometry.Scheme

namespace SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
  [HasPullbacks C] {U V : C} (f : V ⟶ U) [(overMap.{u} R f).Additive]
  [PreservesFiniteLimits (overMap.{u} R f)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (R.over U))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (R.over V))]

/-- `f`-morphisms out of a complex `K` are the morphisms out of its termwise restriction: there is
an equivalence `FMorphism R f (Q K) L ≃ (Q (f^* K) ⟶ L)` given by composition with the
comparison `f^* (Q K) ≅ Q (f^* K)` of the derived restriction (`mapDerivedCategoryFactors`).
Catalogue: rt-def-f-morphism-between-objects-different-objects-site. -/
theorem exists_fMorphism_Q_equiv (K : CochainComplex (SheafOfModules.{u} (R.over U)) ℤ)
    (L : DerivedCategory (SheafOfModules.{u} (R.over V))) :
    ∃ e : FMorphism.{w} R f (DerivedCategory.Q.obj K) L ≃
      (DerivedCategory.Q.obj (((overMap.{u} R f).mapHomologicalComplex _).obj K) ⟶ L),
      ∀ φ, e.symm φ = (overMap.{u} R f).mapDerivedCategoryFactors.hom.app K ≫ φ :=
  ⟨{ toFun φ := (overMap.{u} R f).mapDerivedCategoryFactors.inv.app K ≫ φ
     invFun φ := (overMap.{u} R f).mapDerivedCategoryFactors.hom.app K ≫ φ
     left_inv φ := by
       dsimp only
       exact Iso.hom_inv_id_app_assoc (overMap.{u} R f).mapDerivedCategoryFactors K
         (φ : (overMap.{u} R f).mapDerivedCategory.obj (DerivedCategory.Q.obj K) ⟶ L)
     right_inv φ := by
       dsimp only
       exact Iso.inv_hom_id_app_assoc (overMap.{u} R f).mapDerivedCategoryFactors K φ },
    fun _ ↦ rfl⟩

/-- Degenerate case: out of a zero object `K` of `D(U)` there is at most one `f`-morphism (`f^*`
is additive, so `f^* K` is zero).
Catalogue: rt-def-f-morphism-between-objects-different-objects-site. -/
theorem subsingleton_fMorphism_of_isZero {K : DerivedCategory (SheafOfModules.{u} (R.over U))}
    (hK : IsZero K) (L : DerivedCategory (SheafOfModules.{u} (R.over V))) :
    Subsingleton (FMorphism.{w} R f K L) :=
  ⟨fun a b ↦ (Functor.map_isZero (overMap.{u} R f).mapDerivedCategory hK).eq_of_src a b⟩

end SheafOfModules

namespace TopCat.Sheaf

variable {R : Type u} [Ring R] {X : TopCat.{u}}

section HigherDirectImage

variable {Y : TopCat.{u}} (f : X ⟶ Y)

/-- `R^0 f_* ≅ f_*`.
Catalogue: rt-con-higher-direct-image-sheaves. -/
theorem nonempty_higherDirectImage_zero_iso :
    Nonempty (higherDirectImage (R := R) f 0 ≅ pushforward (ModuleCat.{u} R) f) :=
  ⟨Functor.rightDerivedZeroIsoSelf _⟩

/-- `R^{n+1} f_* I = 0` for an injective sheaf `I`.
Catalogue: rt-con-higher-direct-image-sheaves. -/
theorem isZero_higherDirectImage_succ_obj_injective (n : ℕ) (I : X.Sheaf (ModuleCat.{u} R))
    [Injective I] : IsZero ((higherDirectImage f (n + 1)).obj I) :=
  Functor.isZero_rightDerived_obj_injective_succ _ n I

/-- `R^0 f_! ≅ f_!`, for `f_!` left exact.
Catalogue: rt-con-higher-direct-image-sheaves. -/
theorem nonempty_higherProperDirectImage_zero_iso [PreservesFiniteLimits (properPushforward f)] :
    Nonempty (higherProperDirectImage f 0 ≅ properPushforward f) :=
  ⟨Functor.rightDerivedZeroIsoSelf _⟩

/-- `R^{n+1} f_! I = 0` for an injective sheaf of abelian groups `I`.
Catalogue: rt-con-higher-direct-image-sheaves. -/
theorem isZero_higherProperDirectImage_succ_obj_injective (n : ℕ) (I : X.Sheaf AddCommGrpCat.{u})
    [Injective I] : IsZero ((higherProperDirectImage f (n + 1)).obj I) :=
  Functor.isZero_rightDerived_obj_injective_succ _ n I

end HigherDirectImage

section Costalk

variable (x : X)

/-- The inclusion `i : closure {x} ⟶ X`. -/
abbrev closureι : TopCat.of (closure ({x} : Set X)) ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The point `x` of `closure {x}`. -/
abbrev closurePt : TopCat.of (closure ({x} : Set X)) :=
  ⟨x, subset_closure (Set.mem_singleton x)⟩

variable [(pushforward (ModuleCat.{u} R) (closureι x)).IsLeftAdjoint]
  [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The costalk is the right derived functor on `D⁺` of the underived `j^* i^!`, i.e. of
`F ↦ (i^! F)_x` with `i^!` the right adjoint of `i_*`.
Catalogue: rt-def-costalk. -/
theorem costalk_isRightDerivedFunctor :
    (costalk.{w} (R := R) x).IsRightDerivedFunctor
      ((pushforward (ModuleCat.{u} R) (closureι x)).rightAdjoint ⋙ forget _ _ ⋙
        Presheaf.stalkFunctor _ (closurePt x)).rightDerivedFunctorPlusUnit
      (HomotopyCategory.Plus.quasiIso _) := by
  unfold costalk; infer_instance

/-- On a bounded-below complex of injective sheaves `I`, the costalk is `j^* i^!` applied termwise:
there is a comparison map `(i^! I)_x ⟶ i_x^! I`, natural in `I`, which is an isomorphism on
complexes of injectives.
Catalogue: rt-def-costalk. -/
theorem exists_costalk_comparison_isIso_injective :
    ∃ θ : ((pushforward (ModuleCat.{u} R) (closureι x)).rightAdjoint ⋙ forget _ _ ⋙
        Presheaf.stalkFunctor _ (closurePt x)).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶
          DerivedCategory.Plus.Qh ⋙ costalk.{w} (R := R) x,
      ∀ K : HomotopyCategory.Plus (InjectiveObject (X.Sheaf (ModuleCat.{u} R))),
        IsIso (θ.app ((InjectiveObject.ι _).mapHomotopyCategoryPlus.obj K)) := by
  unfold costalk
  exact ⟨Functor.rightDerivedFunctorPlusUnit _, fun K ↦ inferInstance⟩

/-- Degree-zero recovery: for a sheaf `F` placed in degree `0`, `H⁰(i_x^! F) ≅ (i^! F)_x`, the
stalk at `x` of the sections of `F` supported in `closure {x}` (`j^* i^!` is left exact). Fails
for the stalk `F_x` of `F` itself: on the Sierpiński space with closed point `x` and open point
`u`, `F = u_* R` has `F_x = R` but `i^! F = 0`.
Catalogue: rt-def-costalk. -/
theorem nonempty_homology_costalk_single_zero_iso (F : X.Sheaf (ModuleCat.{u} R)) :
    Nonempty ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} R) 0).obj
      ((costalk.{w} (R := R) x).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≅
        (Presheaf.stalkFunctor _ (closurePt x)).obj
          ((pushforward (ModuleCat.{u} R) (closureι x)).rightAdjoint.obj F).1) :=
  Functor.nonempty_homology_rightDerivedFunctorPlus_singleFunctor_obj_zero_iso _ F

/-- Vanishing: if no sheaf on `closure {x}` maps nonzero to `F` under `i_*` (`F` has no nonzero
section supported in `closure {x}`), then `H⁰(i_x^! F) = 0`. Fails for the stalk `F_x`: on the
Sierpiński space, `F = u_* R` admits no nonzero map from `i_* A` but has `F_x = R`.
Catalogue: rt-def-costalk. -/
theorem isZero_homology_costalk_single_zero (F : X.Sheaf (ModuleCat.{u} R))
    (hF : ∀ (A : (TopCat.of (closure ({x} : Set X))).Sheaf (ModuleCat.{u} R))
      (f : (pushforward (ModuleCat.{u} R) (closureι x)).obj A ⟶ F), f = 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} R) 0).obj
      ((costalk.{w} (R := R) x).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) := by
  let adj := Adjunction.ofIsLeftAdjoint (pushforward (ModuleCat.{u} R) (closureι x))
  have h : IsZero ((pushforward (ModuleCat.{u} R) (closureι x)).rightAdjoint.obj F) := by
    rw [IsZero.iff_id_eq_zero, ← (adj.homEquiv _ _).apply_symm_apply (𝟙 _),
      hF _ ((adj.homEquiv _ _).symm (𝟙 _)), adj.homEquiv_unit, Functor.map_zero, comp_zero]
  obtain ⟨e⟩ := Functor.nonempty_homology_rightDerivedFunctorPlus_singleFunctor_obj_zero_iso
    ((pushforward (ModuleCat.{u} R) (closureι x)).rightAdjoint ⋙ forget _ _ ⋙
      Presheaf.stalkFunctor _ (closurePt x)) F
  exact IsZero.of_iso
    (Functor.map_isZero (forget _ _ ⋙ Presheaf.stalkFunctor _ (closurePt x)) h) e

end Costalk

end TopCat.Sheaf
