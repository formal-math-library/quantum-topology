import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveDerivedExact
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.BoundedAboveAssociator
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDerivedExchange
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Restriction
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageBimodule
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageModulesDerived

/-!
# Tensoring after a direct image along a closed embedding

For a closed embedding `g : X ⟶ Z`, a bimodule `T` on `Z` and a bimodule `U` on `X` from the left
over `g⁻¹R`, moving `T` inside gives a natural map
`T ⊗^L Rg_* (U ⊗^L K) ⟶ Rg_* ((g⁻¹T ⊗ U) ⊗^L K)`, invertible on complexes bounded above as soon
as the stalks of `U` have no higher Tor with those of `g⁻¹T`. A map of bimodules over a change of
the left ring that is bijective on stalks similarly identifies derived tensor products.

## Main results

* `ClassicalLanglands.RelativeBimodule.tensorPushforwardHom`, with
  `ClassicalLanglands.RelativeBimodule.isIso_tensorPushforwardHom_app`.
* `ClassicalLanglands.RelativeBimodule.changeLeftRingHom`, with
  `ClassicalLanglands.RelativeBimodule.isIso_changeLeftRingHom_app`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex₂

universe w₁ w₂ w₃ w₄ w₅ u

namespace ClassicalLanglands

/-- For an exact functor the map to the derived functor is an isomorphism of functors. -/
theorem isIso_toKInjectiveDerived_of_exact {A B : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory.{w₁} A] [Category* B] [Abelian B] [HasDerivedCategory.{w₂} B]
    [(DerivedCategory.Qh (C := A)).IsLeftAdjoint] (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (h : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) :
    IsIso (DerivedCategory.toKInjectiveDerived F) :=
  have := DerivedCategory.isIso_toKInjectiveDerived_app_of_exact F h
  NatIso.isIso_of_isIso_app _

section NatTrans

variable {A B B' C D : Type*} [Category* A] [Category* B] [Category* B'] [Category* C] [Category* D]

/-- Equal transformations are invertible at the same objects. -/
theorem isIso_app_of_eq {F G : A ⥤ B} {η η' : F ⟶ G} (e : η = η') {X : A}
    (h : IsIso (η.app X)) : IsIso (η'.app X) :=
  e ▸ h

/-- An exchange after a functor, followed by the image of a transformation, is invertible where
both are. -/
theorem isIso_exchange_comp_app {F : A ⥤ B} {P : B ⥤ C} {T : C ⥤ D} {T' : B ⥤ B'} {P' : B' ⥤ D}
    {V : A ⥤ B'} (θ : P ⋙ T ⟶ T' ⋙ P') (ψ : F ⋙ T' ⟶ V) {τ : F ⋙ P ⋙ T ⟶ V ⋙ P'}
    (hτ : τ = Functor.whiskerLeft F θ ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight ψ P') {X : A} (h : IsIso (θ.app (F.obj X))) (h' : IsIso (ψ.app X)) :
    IsIso (τ.app X) := by
  subst hτ
  exact inferInstanceAs (IsIso (θ.app (F.obj X) ≫ 𝟙 _ ≫ P'.map (ψ.app X)))

end NatTrans

variable {X Z : TopCat.{u}} (g : X ⟶ Z) {k : Type u} [Field k]
  {R : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}

/-- The constants in `g⁻¹R`: germs of constants of `R`. -/
def inverseImageConstants (α : constRing Z k ⟶ R.obj) :
    constRing X k ⟶ (inverseImageRing g R.obj).obj where
  app U := RingCat.ofHom ((toGerms (f := g) (P := R.obj) (U := U.unop) (V := ⊤) le_top).comp
    (α.app (op ⊤)).hom)
  naturality _ _ _ := RingCat.hom_ext (RingHom.ext fun _ => Subtype.ext (funext fun _ => rfl))

/-- The unit takes constants to constants. -/
theorem inverseImageRingHom_constants (α : constRing Z k ⟶ R.obj) (V : Opens Z) (c : k) :
    ((inverseImageRingHom g R).hom.app (op V)).hom ((α.app (op V)).hom c) =
      ((inverseImageConstants g α).app (op ((Opens.map g).obj V))).hom c := by
  refine Subtype.ext (funext fun x => ?_)
  change germHom R.obj (g x.1) x.2 ((α.app (op V)).hom c) =
    germHom R.obj (g x.1) (Opens.mem_top (g x.1)) ((α.app (op ⊤)).hom c)
  refine Eq.trans ?_ (TopCat.Presheaf.germ_res_apply (C := RingCat.{u}) R.obj
    (homOfLE (le_top : V ≤ ⊤)) (g x.1) x.2 ((α.app (op ⊤)).hom c))
  exact congrArg _ (ConcreteCategory.congr_hom (α.naturality (homOfLE (le_top : V ≤ ⊤)).op) c)

namespace RelativeBimodule

variable {S : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  {Q : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (α : constRing Z k ⟶ R.obj) (β : constRing X k ⟶ Q.obj)
  (T : RelativeBimodule (𝟙 Z) S.obj R.obj) (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf)
  (U : RelativeBimodule (𝟙 X) (inverseImageRing g R.obj).obj Q.obj)
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (inverseImageRing g R.obj))]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} S)]
  [HasDerivedCategory.{w₄} (SheafOfModules.{u} (inverseImageRing g S.obj))]
  [HasDerivedCategory.{w₅} (SheafOfModules.{u} Q)]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (inverseImageRing g R.obj))).IsLeftAdjoint]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (inverseImageRing g S.obj))).IsLeftAdjoint]

/-- The composite bimodule `g⁻¹T ⊗ U`, along the identity. -/
abbrev inverseImageComp : RelativeBimodule (𝟙 X) (inverseImageRing g S.obj).obj Q.obj :=
  (T.inverseImage g hT).comp U

variable (R) in
/-- The map from the direct image of complexes to the derived direct image. -/
def toDerivedPushforward :
    complexDirectImage (inverseImageRingHom g R) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ DerivedCategory.kInjectiveDerived (inverseImagePushforward g R) :=
  DerivedCategory.toKInjectiveDerived (inverseImagePushforward g R)

variable (R) in
/-- On K-injective complexes it is invertible. -/
theorem isIso_toDerivedPushforward_app
    (I : CochainComplex (SheafOfModules.{u} (inverseImageRing g R.obj)) ℤ) [I.IsKInjective] :
    IsIso ((toDerivedPushforward g R).app I) :=
  isIso_app_of_eq (show DerivedCategory.toKInjectiveDerived (inverseImagePushforward g R) =
    toDerivedPushforward g R from rfl)
    (DerivedCategory.isIso_toKInjectiveDerived_app_of_isKInjective (inverseImagePushforward g R) I)

/-- The exchange `T ⊗^L Rg_* ⟶ Rg_* (g⁻¹T ⊗^L -)`. -/
def inverseImageExchange :
    DerivedCategory.kInjectiveDerived (inverseImagePushforward g R) ⋙ derivedTensor α T ⟶
      derivedTensor (inverseImageConstants g α) (T.inverseImage g hT) ⋙
        DerivedCategory.kInjectiveDerived (inverseImagePushforward g S) :=
  derivedTensorExchange (T.inverseImageUnit g hT) (inverseImageRingHom_constants g α)
    (toDerivedPushforward g R) (toDerivedPushforward g S)
    fun I _ => isIso_toDerivedPushforward_app g R I

/-- The map `T ⊗^L Rg_* (U ⊗^L K) ⟶ Rg_* ((g⁻¹T ⊗ U) ⊗^L K)`. -/
def tensorPushforwardHom :
    derivedTensor β U ⋙ DerivedCategory.kInjectiveDerived (inverseImagePushforward g R) ⋙
        derivedTensor α T ⟶
      derivedTensor β (inverseImageComp g T hT U) ⋙
        DerivedCategory.kInjectiveDerived (inverseImagePushforward g S) :=
  Functor.whiskerLeft (derivedTensor β U) (inverseImageExchange g α T hT) ≫
    (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight
        (derivedAssociator (inverseImageConstants g α) β (T.inverseImage g hT) U)
        (DerivedCategory.kInjectiveDerived (inverseImagePushforward g S))

variable {g}

/-- The exchange along a closed embedding is invertible on complexes bounded above. -/
theorem isIso_inverseImageExchange_app (hg : Topology.IsClosedEmbedding g)
    (K : CochainComplex (SheafOfModules.{u} (inverseImageRing g R.obj)) ℤ) {b : ℤ}
    (hK : ∀ p, b < p → IsZero (K.X p)) :
    IsIso ((inverseImageExchange g α T hT).app (DerivedCategory.Q.obj K)) := by
  obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_inverseImagePushforward R hg
  obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_inverseImagePushforward S hg
  have : IsIso (toDerivedPushforward g R) := isIso_toKInjectiveDerived_of_exact
    (inverseImagePushforward g R) (exists_kInjective_resolution_sheafOfModules (X := X) _)
  have : IsIso (toDerivedPushforward g S) := isIso_toKInjectiveDerived_of_exact
    (inverseImagePushforward g S) (exists_kInjective_resolution_sheafOfModules (X := X) _)
  exact isIso_derivedTensorExchange_app_of_isClosedEmbedding (T.inverseImageUnit g hT) α
    (inverseImageConstants g α) _ _ _ (inverseImageRingHom_constants g α) hg
    (bijective_scalarStalk_inverseImageRingHom g) (bijective_stalkMap_inverseImageUnit g T hT)
    K hK

/-- The map is invertible on complexes bounded above if the stalks of `U` have no higher Tor with
those of `g⁻¹T`. -/
theorem isIso_tensorPushforwardHom_app (hg : Topology.IsClosedEmbedding g)
    (hTor : ∀ x, (T.inverseImage g hT).IsTorAcyclicAt x
      (DerivedTensor.stalkObj U.carrier ((𝟙 X : X ⟶ X) x)))
    (K : CochainComplex (SheafOfModules.{u} Q) ℤ) {b : ℤ} (hK : ∀ p, b < p → IsZero (K.X p)) :
    IsIso ((tensorPushforwardHom g α β T hT U).app (DerivedCategory.Q.obj K)) := by
  have h₁ : IsIso ((inverseImageExchange g α T hT).app
      ((derivedTensor β U).obj (DerivedCategory.Q.obj K))) :=
    (NatTrans.isIso_app_iff_of_iso _ ((derivedTensorFactors β U).app K)).2
      (isIso_inverseImageExchange_app α T hT hg _ (isZero_tensorComplex_X β U K hK))
  have h₂ := isIso_derivedAssociator_app_of_boundedAbove (inverseImageConstants g α) β
    (T.inverseImage g hT) U hTor K hK
  exact isIso_exchange_comp_app (τ := tensorPushforwardHom g α β T hT U)
    (inverseImageExchange g α T hT)
    (derivedAssociator (inverseImageConstants g α) β (T.inverseImage g hT) U) rfl h₁ h₂

section ChangeLeftRing

variable {X : TopCat.{u}} {k : Type u} [Field k]
  {Q S' S'' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

variable (Q) in
/-- The identity of a sheaf of rings, over the identity map. -/
def idRingHom : Q ⟶ ((Opens.map (𝟙 X)).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology X)).obj Q :=
  ⟨{ app := fun U => RingCat.ofHom (RingHom.id (Q.obj.obj U))
     naturality := fun _ _ _ => rfl }⟩

local instance pushforward_idRingHom_additive :
    (SheafOfModules.pushforward.{u} (idRingHom Q)).Additive where
  map_add := rfl

variable (Q) in
/-- Direct image along the identity does nothing. -/
def pushforwardIdRingHomIso : SheafOfModules.pushforward.{u} (idRingHom Q) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M =>
    { hom := ⟨PresheafOfModules.homMk
          { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.id (M.val.obj V))
            naturality := fun _ _ _ => rfl }
        fun _ _ _ => rfl⟩
      inv := ⟨PresheafOfModules.homMk
          { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.id (M.val.obj V))
            naturality := fun _ _ _ => rfl }
        fun _ _ _ => rfl⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl

variable {ψ : S' ⟶ ((Opens.map (𝟙 X)).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology X)).obj S''}
  {U : RelativeBimodule (𝟙 X) S'.obj Q.obj} {U' : RelativeBimodule (𝟙 X) S''.obj Q.obj}
  (θ : SquareHom (idRingHom Q).hom ψ.hom (rfl : 𝟙 X ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X) U U')
  (β : constRing X k ⟶ Q.obj)
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} Q)]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} S')]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} S'')]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} S'')).IsLeftAdjoint]
  [(SheafOfModules.pushforward.{u} ψ).Additive]

variable (Q) in
/-- Termwise direct image along the identity, on derived categories. -/
def idPushforwardFactors :
    complexDirectImage (idRingHom Q) ⋙ DerivedCategory.Q ≅
      DerivedCategory.Q ⋙ 𝟭 (DerivedCategory (SheafOfModules.{u} Q)) :=
  Functor.isoWhiskerRight (NatIso.mapHomologicalComplex (pushforwardIdRingHomIso Q) _ ≪≫
    Functor.mapHomologicalComplexIdIso _ _) _ ≪≫ Functor.leftUnitor _ ≪≫
    (Functor.rightUnitor _).symm

/-- Over a map of the left rings, the map `U ⊗^L K ⟶ Rψ_* (U' ⊗^L K)`. -/
def changeLeftRingHom :
    derivedTensor β U ⟶
      derivedTensor β U' ⋙
        DerivedCategory.kInjectiveDerived (SheafOfModules.pushforward.{u} ψ) :=
  (Functor.leftUnitor _).inv ≫ derivedTensorExchange θ (α := β) (α' := β) (fun _ _ => rfl)
    (idPushforwardFactors Q).hom
    (DerivedCategory.toKInjectiveDerived (SheafOfModules.pushforward.{u} ψ))
    fun _ _ => inferInstance

/-- It is invertible on complexes bounded above if the map of bimodules is bijective on stalks and
the change of rings is exact. -/
theorem isIso_changeLeftRingHom_app [PreservesFiniteLimits (SheafOfModules.pushforward.{u} ψ)]
    [PreservesFiniteColimits (SheafOfModules.pushforward.{u} ψ)]
    (hθ : ∀ x, Function.Bijective (θ.stalkMap x))
    (K : CochainComplex (SheafOfModules.{u} Q) ℤ) {b : ℤ} (hK : ∀ p, b < p → IsZero (K.X p)) :
    IsIso ((changeLeftRingHom θ β).app (DerivedCategory.Q.obj K)) := by
  have : ∀ K, IsIso ((idPushforwardFactors Q).hom.app K) := fun _ => inferInstance
  have : ∀ K, IsIso ((DerivedCategory.toKInjectiveDerived
      (SheafOfModules.pushforward.{u} ψ)).app K) :=
    fun K => DerivedCategory.isIso_toKInjectiveDerived_app_of_exact
      (SheafOfModules.pushforward.{u} ψ) (exists_kInjective_resolution_sheafOfModules (X := X) _) K
  have hR : ∀ x, Function.Bijective (scalarStalk (idRingHom Q).hom x) := fun x => by
    have e : ∀ a, scalarStalk (idRingHom Q).hom x a = a := fun a => by
      obtain ⟨V, hV, r, rfl⟩ := DerivedTensor.exists_ringGerm_eq a
      exact scalarStalk_germ (idRingHom Q).hom hV r
    exact (congrArg Function.Bijective (funext e)).mpr Function.bijective_id
  have h := isIso_derivedTensorExchange_app_of_isClosedEmbedding θ β β (idPushforwardFactors Q).hom
    (DerivedCategory.toKInjectiveDerived (SheafOfModules.pushforward.{u} ψ))
    (fun _ _ => inferInstance) (fun _ _ => rfl) Topology.IsClosedEmbedding.id hR hθ K hK
  exact @IsIso.comp_isIso _ _ _ _ _ _ _
    ((Functor.leftUnitor (derivedTensor β U)).app _).isIso_inv h

end ChangeLeftRing

end RelativeBimodule

end ClassicalLanglands
