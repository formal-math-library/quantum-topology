import Canon.AlgebraicGeometry.DModule.InverseImage
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

noncomputable section

open CategoryTheory MulOpposite TensorProduct

universe u w

attribute [local instance 2000] AddCommGroup.toIntModule

namespace ModuleCat

/-- The class of `t ⊗ m` in `T ⊗_D M` (auxiliary). -/
abbrev balancedTensorMk {D E : Type u} [Ring D] [Ring E] {T : Type u} [AddCommGroup T]
    [Module E T] [Module Dᵐᵒᵖ T] [SMulCommClass E Dᵐᵒᵖ T] {M : ModuleCat.{u} D} (t : T) (m : M) :
    (balancedTensor (E := E) T).obj M :=
  Submodule.Quotient.mk (p := balancedRel (D := D) (E := E) T M) (t ⊗ₜ[ℤ] m)

/-- `Q · (t ⊗ m) = Q t ⊗ m` in `T ⊗_D M` (auxiliary). -/
theorem balancedTensorMk_smul {D E : Type u} [Ring D] [Ring E] {T : Type u} [AddCommGroup T]
    [Module E T] [Module Dᵐᵒᵖ T] [SMulCommClass E Dᵐᵒᵖ T] {M : ModuleCat.{u} D} (Q : E) (t : T)
    (m : M) : balancedTensorMk (D := D) (E := E) (Q • t) m = Q • balancedTensorMk (E := E) t m :=
  rfl

section

variable {E : Type u} [Ring E] {T : Type u} [AddCommGroup T] [Module E T] [Module Eᵐᵒᵖ T]
  [SMulCommClass E Eᵐᵒᵖ T]

/-- In `T ⊗_E M`, `t·R ⊗ m = t ⊗ R·m`.
Catalogue: rt-con-inverse-image-functor-d-modules. -/
theorem balancedTensorMk_balanced (M : ModuleCat.{u} E) (R : E) (t : T) (m : M) :
    (balancedTensorMk (E := E) (op R • t) m : (balancedTensor (D := E) (E := E) T).obj M) =
      balancedTensorMk t (R • m) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨⟨R, t, m⟩, rfl⟩)

variable (one : T) (ι : T →+ E) (hι : ∀ (Q : E) (t : T), ι (Q • t) = Q * ι t)
  (hιop : ∀ (R : E) (t : T), ι (op R • t) = ι t * R) (hone : ι one = 1)
  (hsurj : ∀ t : T, op (ι t) • one = t)

/-- `T ⊗_E M ≅ M`, `t ⊗ m ↦ ι(t) m`, when `T` is the bimodule `E` through an additive
`ι : T → E` with `ι(Q t) = Q ι(t)`, `ι(t R) = ι(t) R`, `ι(1) = 1` and `t = 1 · ι(t)` (auxiliary). -/
def balancedTensorIsoOfUnit (M : ModuleCat.{u} E) :
    (balancedTensor (D := E) (E := E) T).obj M ≅ M :=
  let G : T ⊗[ℤ] M →ₗ[E] M := AlgebraTensorModule.lift
    { toFun := fun t =>
        { toFun := fun m => ι t • m
          map_add' := fun _ _ => smul_add _ _ _
          map_smul' := fun z m => by rw [RingHom.id_apply]; exact (smul_comm z _ m).symm }
      map_add' := fun t t' => LinearMap.ext fun m => by
        show ι (t + t') • m = ι t • m + ι t' • m
        rw [map_add, add_smul]
      map_smul' := fun Q t => LinearMap.ext fun m => by
        show ι (Q • t) • m = Q • ι t • m
        rw [hι, mul_smul] }
  have hG : balancedRel (D := E) (E := E) T M ≤ LinearMap.ker G := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨d, t, m⟩, rfl⟩
    change G ((op d • t) ⊗ₜ[ℤ] m - t ⊗ₜ[ℤ] (d • m)) = 0
    rw [map_sub]
    change ι (op d • t) • m - ι t • (d • m) = 0
    rw [hιop, mul_smul, sub_self]
  have hcomm (Q : E) : op Q • one = Q • one := by
    have h := hsurj (Q • one)
    rwa [hι, hone, mul_one] at h
  let H : M →ₗ[E] (balancedTensor (D := E) (E := E) T).obj M :=
    { toFun := fun m => balancedTensorMk one m
      map_add' := fun m n => by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [tmul_add, Submodule.Quotient.mk_add]
        exact rfl
      map_smul' := fun Q m => by
        rw [RingHom.id_apply]
        change balancedTensorMk one (Q • m) = Q • balancedTensorMk one m
        rw [← balancedTensorMk_balanced, hcomm]
        rfl }
  (LinearEquiv.ofLinearMap ((balancedRel (D := E) (E := E) T M).liftQ G hG) H
    (LinearMap.ext fun m => by
      change ι one • m = m
      rw [hone, one_smul])
    (Submodule.linearMap_qext _ (AlgebraTensorModule.ext fun t m => by
      change balancedTensorMk one (ι t • m) = balancedTensorMk t m
      rw [← balancedTensorMk_balanced, hsurj]))).toModuleIso

include one ι hι hιop hone hsurj in
/-- `T ⊗_E M ≅ M` for `T` the bimodule `E` through `ι` as in `balancedTensorIsoOfUnit`.
Catalogue: rt-con-inverse-image-functor-d-modules. -/
theorem balancedTensor_iso_of_unit (M : ModuleCat.{u} E) :
    Nonempty ((balancedTensor (D := E) (E := E) T).obj M ≅ M) :=
  ⟨balancedTensorIsoOfUnit one ι hι hιop hone hsurj M⟩

/-- `T ⊗_E - ≅ 𝟭`, naturally, for `T` the bimodule `E` through `ι` as in
`balancedTensorIsoOfUnit` (auxiliary). -/
def balancedTensorNatIsoOfUnit : balancedTensor (D := E) (E := E) T ≅ 𝟭 _ :=
  NatIso.ofComponents (balancedTensorIsoOfUnit one ι hι hιop hone hsurj) fun {M N} g => by
    ext1
    refine Submodule.linearMap_qext _ (AlgebraTensorModule.ext fun t m => ?_)
    change ι t • g.hom m = g.hom (ι t • m)
    exact (g.hom.map_smul _ _).symm

end

end ModuleCat

namespace Algebra

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- In `φ⁺ M = D_{X→Y} ⊗_{D_Y} M`, `P·R ⊗ m = P ⊗ R·m`.
Catalogue: rt-con-inverse-image-functor-d-modules. -/
theorem inverseImage_balanced (φ : B →ₐ[k] A) (M : ModuleCat.{u} (diffOp k B)) (R : diffOp k B)
    (P : diffOpAlong φ) (m : M) :
    (ModuleCat.balancedTensorMk (op R • P) m : (inverseImage φ).obj M) =
      ModuleCat.balancedTensorMk P (R • m) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨⟨R, P, m⟩, rfl⟩)

/-- For `φ = id_X`, `φ⁺` is the identity functor, naturally (`P ⊗ m ↦ P m`, inverse
`m ↦ 1 ⊗ m`).
Catalogue: rt-con-inverse-image-functor-d-modules. -/
theorem nonempty_inverseImage_id_iso_id :
    Nonempty (inverseImage (AlgHom.id k A) ≅ 𝟭 (ModuleCat.{u} (diffOp k A))) :=
  ⟨ModuleCat.balancedTensorNatIsoOfUnit
    (⟨(1 : diffOp k A).1, (1 : diffOp k A).2⟩ : diffOpAlong (AlgHom.id k A))
    { toFun := fun P => (⟨P.1, P.2⟩ : diffOp k A), map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun _ => Subtype.ext (LinearMap.ext fun _ => rfl))⟩

variable (k A) in
/-- `id⁺ ≅ 𝟭`, the isomorphism of `nonempty_inverseImage_id_iso_id` (auxiliary). -/
def inverseImageIdIso : inverseImage (AlgHom.id k A) ≅ 𝟭 _ :=
  nonempty_inverseImage_id_iso_id.some

/-- For `φ = id_X`, `φ⁺ M ≅ M` (`P ⊗ m ↦ P m`, inverse `m ↦ 1 ⊗ m`).
Catalogue: rt-con-inverse-image-functor-d-modules. -/
theorem inverseImage_id_iso (M : ModuleCat.{u} (diffOp k A)) :
    Nonempty ((inverseImage (AlgHom.id k A)).obj M ≅ M) :=
  ⟨(ModuleCat.balancedTensorIsoOfUnit
    (⟨(1 : diffOp k A).1, (1 : diffOp k A).2⟩ : diffOpAlong (AlgHom.id k A))
    { toFun := fun P => (⟨P.1, P.2⟩ : diffOp k A), map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun _ => Subtype.ext (LinearMap.ext fun _ => rfl)) M)⟩

/-- The `D(f)` case at the `O`-module level (stated, not proved): for `A` of finite type over a
noetherian `k` (the source's varieties) and the open immersion `D(f) ↪ Spec A`, i.e. `A → A_f`,
the underlying `A_f`-module of `φ⁺ M` is `M_f`.
Catalogue: rt-con-d-module-pullback. -/
def InverseImageLocalizationAway [IsNoetherianRing k] [Algebra.FiniteType k A] (f : A)
    (M : ModuleCat.{u} (diffOp k A)) : Prop :=
  Nonempty ((ModuleCat.restrictScalars (diffOpOfFun k (Localization.Away f)).toRingHom).obj
      ((inverseImage (IsScalarTower.toAlgHom k A (Localization.Away f))).obj M) ≅
    ModuleCat.of (Localization.Away f) (LocalizedModule (Submonoid.powers f)
      ((ModuleCat.restrictScalars (diffOpOfFun k A).toRingHom).obj M)))

variable (k A) in
/-- `K(id⁺) ≅ 𝟭` on `K(D_X)` (auxiliary). -/
def inverseImageIdHomotopyIso :
    (inverseImage (AlgHom.id k A)).mapHomotopyCategory (.up ℤ) ≅
      𝟭 (HomotopyCategory (ModuleCat.{u} (diffOp k A)) (.up ℤ)) :=
  Quotient.natIsoLift _ ((inverseImage (AlgHom.id k A)).mapHomotopyCategoryFactors (.up ℤ) ≪≫
    Functor.isoWhiskerRight (NatIso.mapHomologicalComplex (inverseImageIdIso k A) (.up ℤ) ≪≫
      Functor.mapHomologicalComplexIdIso _ (.up ℤ)) _ ≪≫
    Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm)

end Algebra

namespace HomotopyCategory

variable (C : Type*) [Category C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The comparison `D⁻(C) = K⁻(C)[qis⁻¹] ⥤ D(C)` induced by `K⁻(C) ⊆ K(C)` (auxiliary). -/
def minusToDerived : (minusQuasiIso C).Localization ⥤ DerivedCategory C :=
  Localization.Construction.lift ((minus C).ι ⋙ DerivedCategory.Qh) fun _ _ _ hf =>
    Localization.inverts DerivedCategory.Qh (quasiIso C (.up ℤ)) _ hf

end HomotopyCategory

namespace Algebra

section

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  [HasDerivedCategory.{u} (ModuleCat.{u} (diffOp k A))]

/-- For `φ = id_X`, `Lφ⁺` on `D⁻` is the comparison `D⁻ ⥤ D` (`L id⁺ = id` on `D⁻`).
Catalogue: rt-con-left-derived-inverse-image-functor. -/
theorem leftDerivedInverseImageMinus_id
    [((HomotopyCategory.minus _).ι ⋙
      (inverseImage (AlgHom.id k A)).mapHomotopyCategory (.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.minusQuasiIso (ModuleCat.{u} (diffOp k A)))] :
    Nonempty (leftDerivedInverseImageMinus (AlgHom.id k A) ≅
      HomotopyCategory.minusToDerived (ModuleCat.{u} (diffOp k A))) := by
  let e : (HomotopyCategory.minusQuasiIso _).Q ⋙
      HomotopyCategory.minusToDerived (ModuleCat.{u} (diffOp k A)) ≅
      (HomotopyCategory.minus _).ι ⋙
        (inverseImage (AlgHom.id k A)).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh :=
    eqToIso (Localization.Construction.fac _ _) ≪≫ Functor.isoWhiskerLeft _
      ((Functor.leftUnitor _).symm ≪≫
        Functor.isoWhiskerRight (inverseImageIdHomotopyIso k A).symm _)
  have := Functor.isLeftDerivedFunctor_of_inverts (HomotopyCategory.minusQuasiIso _) _ e
  unfold leftDerivedInverseImageMinus
  exact ⟨Functor.leftDerivedUnique _ _ (Functor.totalLeftDerivedCounit _ _ _) e.hom
    (HomotopyCategory.minusQuasiIso _)⟩

variable (k A) in
/-- The existence hypothesis of the unbounded `Lφ⁺` is satisfiable: `K(id⁺) ⋙ Qh` has a left
derived functor for the quasi-isomorphisms (`Qh` itself, as `K(id⁺) ≅ 𝟭`).
Catalogue: rt-con-unbounded-left-derived-inverse-image-functor. -/
theorem hasLeftDerivedFunctor_inverseImage_id :
    ((inverseImage (AlgHom.id k A)).mapHomotopyCategory (.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (ModuleCat.{u} (diffOp k A)) (.up ℤ)) := by
  let e : DerivedCategory.Qh ⋙ 𝟭 (DerivedCategory (ModuleCat.{u} (diffOp k A))) ≅
      (inverseImage (AlgHom.id k A)).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh :=
    Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (inverseImageIdHomotopyIso k A).symm _
  have := Functor.isLeftDerivedFunctor_of_inverts
    (HomotopyCategory.quasiIso (ModuleCat.{u} (diffOp k A)) (.up ℤ)) _ e
  exact Functor.HasLeftDerivedFunctor.mk' _ e.hom

attribute [local instance] hasLeftDerivedFunctor_inverseImage_id

/-- For `φ = id_X`, the unbounded `Lφ⁺` is the identity of `D(D_X)`.
Catalogue: rt-con-unbounded-left-derived-inverse-image-functor. -/
theorem leftDerivedInverseImage_id :
    Nonempty (leftDerivedInverseImage (AlgHom.id k A) ≅ 𝟭 _) := by
  let e : DerivedCategory.Qh ⋙ 𝟭 (DerivedCategory (ModuleCat.{u} (diffOp k A))) ≅
      (inverseImage (AlgHom.id k A)).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh :=
    Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (inverseImageIdHomotopyIso k A).symm _
  have := Functor.isLeftDerivedFunctor_of_inverts
    (HomotopyCategory.quasiIso (ModuleCat.{u} (diffOp k A)) (.up ℤ)) _ e
  unfold leftDerivedInverseImage
  exact ⟨Functor.leftDerivedUnique _ _ (Functor.totalLeftDerivedCounit _ _ _) e.hom
    (HomotopyCategory.quasiIso (ModuleCat.{u} (diffOp k A)) (.up ℤ))⟩

end

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
variable (φ : B →ₐ[k] A) [HasDerivedCategory.{u} (ModuleCat.{u} (diffOp k A))]

/-- `Lφ⁺` on `D⁻` is a left derived functor of `K⁻(φ⁺)` for the quasi-isomorphisms.
Catalogue: rt-con-left-derived-inverse-image-functor. -/
theorem leftDerivedInverseImageMinus_isLeftDerivedFunctor
    [((HomotopyCategory.minus _).ι ⋙ (inverseImage φ).mapHomotopyCategory (.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.minusQuasiIso (ModuleCat.{u} (diffOp k B)))] :
    ∃ α : (HomotopyCategory.minusQuasiIso _).Q ⋙ leftDerivedInverseImageMinus φ ⟶
        (HomotopyCategory.minus _).ι ⋙ (inverseImage φ).mapHomotopyCategory (.up ℤ) ⋙
          DerivedCategory.Qh,
      (leftDerivedInverseImageMinus φ).IsLeftDerivedFunctor α
        (HomotopyCategory.minusQuasiIso (ModuleCat.{u} (diffOp k B))) := by
  unfold leftDerivedInverseImageMinus
  exact ⟨Functor.totalLeftDerivedCounit _ _ _, inferInstance⟩

variable [HasDerivedCategory.{u} (ModuleCat.{u} (diffOp k B))]

/-- On `D⁻` the unbounded `Lφ⁺` agrees with the bounded-above one (stated, not proved):
`(D⁻ ⥤ D) ⋙ Lφ⁺ ≅ Lφ⁺|_{D⁻}`.
Catalogue: rt-con-unbounded-left-derived-inverse-image-functor. -/
def LeftDerivedInverseImageMinusAgreement
    [((HomotopyCategory.minus _).ι ⋙ (inverseImage φ).mapHomotopyCategory (.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.minusQuasiIso (ModuleCat.{u} (diffOp k B)))]
    [((inverseImage φ).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{u} (diffOp k B)) (.up ℤ))] : Prop :=
  Nonempty (HomotopyCategory.minusToDerived _ ⋙ leftDerivedInverseImage φ ≅
    leftDerivedInverseImageMinus φ)

section

attribute [local instance] hasLeftDerivedFunctor_inverseImage_id

/-- For `φ = id_X`, the unbounded `Lφ⁺` agrees with the bounded-above one on `D⁻`.
Catalogue: rt-con-unbounded-left-derived-inverse-image-functor. -/
theorem leftDerivedInverseImageMinusAgreement_id
    [((HomotopyCategory.minus _).ι ⋙
      (inverseImage (AlgHom.id k A)).mapHomotopyCategory (.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.minusQuasiIso (ModuleCat.{u} (diffOp k A)))] :
    LeftDerivedInverseImageMinusAgreement (AlgHom.id k A) :=
  ⟨Functor.isoWhiskerLeft _ leftDerivedInverseImage_id.some ≪≫
    Functor.rightUnitor _ ≪≫ leftDerivedInverseImageMinus_id.some.symm⟩

end

variable [((inverseImage φ).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
    (HomotopyCategory.quasiIso (ModuleCat.{u} (diffOp k B)) (.up ℤ))]

/-- The unbounded `Lφ⁺` is a left derived functor of `K(φ⁺)` for the quasi-isomorphisms.
Catalogue: rt-con-unbounded-left-derived-inverse-image-functor. -/
theorem leftDerivedInverseImage_isLeftDerivedFunctor :
    ∃ α : DerivedCategory.Qh ⋙ leftDerivedInverseImage φ ⟶
        (inverseImage φ).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh,
      (leftDerivedInverseImage φ).IsLeftDerivedFunctor α
        (HomotopyCategory.quasiIso (ModuleCat.{u} (diffOp k B)) (.up ℤ)) := by
  unfold leftDerivedInverseImage
  refine ⟨Functor.totalLeftDerivedCounit _ _ _, ?_⟩
  infer_instance

/-- Any left derived functor of `K(φ⁺)` is isomorphic to the unbounded `Lφ⁺`.
Catalogue: rt-con-unbounded-left-derived-inverse-image-functor. -/
theorem leftDerivedInverseImage_unique
    (G : DerivedCategory (ModuleCat.{u} (diffOp k B)) ⥤
      DerivedCategory (ModuleCat.{u} (diffOp k A)))
    (β : DerivedCategory.Qh ⋙ G ⟶
      (inverseImage φ).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
    [G.IsLeftDerivedFunctor β (HomotopyCategory.quasiIso (ModuleCat.{u} (diffOp k B)) (.up ℤ))] :
    Nonempty (G ≅ leftDerivedInverseImage φ) := by
  unfold leftDerivedInverseImage
  exact ⟨Functor.leftDerivedUnique _ G β (Functor.totalLeftDerivedCounit _ _
    (HomotopyCategory.quasiIso (ModuleCat.{u} (diffOp k B)) (.up ℤ)))
    (HomotopyCategory.quasiIso (ModuleCat.{u} (diffOp k B)) (.up ℤ))⟩

end Algebra

namespace HomotopyCategory

/-- `ℤ` in each degree `≤ 0`, zero above, zero differentials (auxiliary). -/
def boundedAboveExample : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X i := ModuleCat.of ℤ (Fin (if i ≤ 0 then 1 else 0) → ℤ)
  d _ _ := 0

/-- `ℤ` in each degree `≥ 0`, zero below, zero differentials (auxiliary). -/
def boundedBelowExample : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X i := ModuleCat.of ℤ (Fin (if 0 ≤ i then 1 else 0) → ℤ)
  d _ _ := 0

/-- A complex nonzero in every degree `≤ 0` and zero above is bounded above.
Catalogue: rt-con-left-derived-inverse-image-functor. -/
theorem minus_boundedAboveExample :
    minus (ModuleCat.{0} ℤ) ((quotient _ (.up ℤ)).obj boundedAboveExample) := by
  show ∃ n : ℤ, CochainComplex.IsStrictlyLE boundedAboveExample n
  refine ⟨0, (CochainComplex.isStrictlyLE_iff boundedAboveExample 0).2 fun i hi => ?_⟩
  have hs : Subsingleton (Fin (if i ≤ 0 then 1 else 0) → ℤ) := by
    rw [if_neg (not_le.2 hi)]; infer_instance
  have : Subsingleton (boundedAboveExample.X i) := hs
  exact ModuleCat.isZero_of_subsingleton _

/-- A complex nonzero in every degree `≥ 0` is not bounded above.
Catalogue: rt-con-left-derived-inverse-image-functor. -/
theorem not_minus_boundedBelowExample :
    ¬ minus (ModuleCat.{0} ℤ) ((quotient _ (.up ℤ)).obj boundedBelowExample) := by
  rintro ⟨n, hn⟩
  have hi : n < max n 0 + 1 := Int.lt_add_one_iff.2 (le_max_left n 0)
  have hi0 : 0 ≤ max n 0 + 1 := add_nonneg (le_max_right n 0) zero_le_one
  have h := (CochainComplex.isStrictlyLE_iff boundedBelowExample n).1 hn _ hi
  have hs : Subsingleton (Fin (if 0 ≤ max n 0 + 1 then 1 else 0) → ℤ) :=
    ModuleCat.isZero_iff_subsingleton.1 h
  rw [if_pos hi0] at hs
  exact zero_ne_one (congrFun (Subsingleton.elim (fun _ : Fin 1 => (0 : ℤ)) fun _ => 1) 0)

end HomotopyCategory

namespace MvPolynomial

open ChangeOfRings Algebra

variable {k σ τ : Type u} [CommRing k]

/-- In `F* N = R(X) ⊗_{R(Y)} N`, `1 ⊗ y_j v = F_j (1 ⊗ v)`.
Catalogue: rt-def-inverse-image-functor-modules-polynomial-map. -/
theorem moduleInverseImage_tmul_X_smul (F : τ → MvPolynomial σ k)
    (N : ModuleCat.{u} (MvPolynomial τ k)) (j : τ) (v : N) :
    (show (moduleInverseImage F).obj N from (1 : MvPolynomial σ k) ⊗ₜ[MvPolynomial τ k,
      (aeval F).toRingHom] ((X j : MvPolynomial τ k) • v)) =
      F j • (show (moduleInverseImage F).obj N from
        (1 : MvPolynomial σ k) ⊗ₜ[MvPolynomial τ k, (aeval F).toRingHom] v) := by
  have h := TensorProduct.smul_tmul (R := MvPolynomial τ k) (X j : MvPolynomial τ k)
    (show (ModuleCat.restrictScalars (aeval (R := k) F).toRingHom).obj
      (ModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)) from (1 : MvPolynomial σ k)) v
  refine h.symm.trans ?_
  change ((aeval F) (X j) * 1 : MvPolynomial σ k) ⊗ₜ[MvPolynomial τ k, (aeval F).toRingHom] v =
    (F j * 1 : MvPolynomial σ k) ⊗ₜ[MvPolynomial τ k, (aeval F).toRingHom] v
  rw [aeval_X]

/-- `F*(R(Y)) ≠ 0` for `k ≠ 0`: `1 ⊗ 1 ↦ 1` under `R(X) ⊗_{R(Y)} R(Y) ≅ R(X)`.
Catalogue: rt-def-inverse-image-functor-modules-polynomial-map. -/
theorem moduleInverseImage_one_tmul_one_ne_zero [Nontrivial k] (F : τ → MvPolynomial σ k) :
    (show (moduleInverseImage F).obj (ModuleCat.of _ (MvPolynomial τ k)) from
      (1 : MvPolynomial σ k) ⊗ₜ[MvPolynomial τ k, (aeval F).toRingHom] (1 : MvPolynomial τ k)) ≠
      0 := by
  intro h
  let e := TensorProduct.rid (MvPolynomial τ k)
    ((ModuleCat.restrictScalars (aeval (R := k) F).toRingHom).obj
      (ModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)))
  have h1 : e ((1 : MvPolynomial σ k) ⊗ₜ[MvPolynomial τ k, (aeval F).toRingHom]
      (1 : MvPolynomial τ k)) = (1 : MvPolynomial σ k) :=
    (TensorProduct.rid_tmul _ _).trans (one_smul _ _)
  exact (one_ne_zero : (1 : MvPolynomial σ k) ≠ 0)
    (h1.symm.trans ((congrArg e h).trans (map_zero e)))

/-- For the identity polynomial map `F = (x_i)`, `F*` is the identity functor: `φ_F = id`, and
extension of scalars along `id` is `𝟭` (Mathlib's `ModuleCat.extendScalarsId`).
Catalogue: rt-def-inverse-image-functor-modules-polynomial-map. -/
theorem moduleInverseImage_X_iso :
    Nonempty (moduleInverseImage (X : σ → MvPolynomial σ k) ≅ 𝟭 _) := by
  unfold moduleInverseImage
  rw [aeval_X_left]
  exact ⟨ModuleCat.extendScalarsId (MvPolynomial σ k)⟩

/-- The chain rule `∂_i(P ∘ F) = Σ_j ∂F_j/∂x_i · (∂_j P) ∘ F` (auxiliary).
Catalogue: rt-def-transfer-bimodule-inverse-image-d-modules. -/
theorem pderiv_aeval_eq_sum [Fintype τ] (F : τ → MvPolynomial σ k) (i : σ)
    (P : MvPolynomial τ k) :
    pderiv i (aeval F P) = ∑ j, pderiv i (F j) * aeval F (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, Derivation.map_algebraMap, pderiv_C, map_zero, mul_zero,
      Finset.sum_const_zero]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hp, mul_add,
      Finset.sum_add_distrib, pderiv_X]
    congr 1
    · rw [Finset.sum_eq_single n (fun b _ hb => by simp [Ne.symm hb])
        (fun h => absurd (Finset.mem_univ n) h), Pi.single_eq_same, map_one, mul_one, mul_comm]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

/-- The generator `1 ⊗ 1` of `D_{X→Y}` is `P ↦ P ∘ F`: it sends `y_j` to `F_j`.
Catalogue: rt-def-transfer-bimodule-inverse-image-d-modules. -/
theorem transferBimoduleOne_apply_X (F : τ → MvPolynomial σ k) (j : τ) :
    (transferBimoduleOne F).1 (X j) = F j :=
  aeval_X F j

/-- For the identity polynomial map `F = (x_i)`, the generator `1 ⊗ 1` of `D_{X→X} = D_X` is the
identity operator.
Catalogue: rt-def-transfer-bimodule-inverse-image-d-modules. -/
theorem transferBimoduleOne_X :
    (transferBimoduleOne (X : σ → MvPolynomial σ k)).1 = LinearMap.id :=
  LinearMap.ext fun P => aeval_X_left_apply P

/-- The left `D_X`-action on `D_{X→Y} = R(X) ⊗_{R(Y)} D_Y`:
`∂/∂x_i · (1 ⊗ 1) = Σ_j ∂F_j/∂x_i ⊗ ∂/∂y_j`.
Catalogue: rt-def-transfer-bimodule-inverse-image-d-modules. -/
theorem transferBimodule_pderiv_smul_one [Fintype τ] (F : τ → MvPolynomial σ k) (i : σ) :
    (pderiv (R := k) i).toDiffOp • transferBimoduleOne F =
      ∑ j, pderiv i (F j) • (op (pderiv (R := k) j).toDiffOp • transferBimoduleOne F) := by
  refine Subtype.ext (LinearMap.ext fun P => ?_)
  rw [Submodule.coe_sum, LinearMap.sum_apply]
  exact pderiv_aeval_eq_sum F i P

/-- The `D_X`-action on `F⁺ N`: `∂/∂x_i (1 ⊗ v) = Σ_j ∂F_j/∂x_i ⊗ ∂/∂y_j v`.
Catalogue: rt-def-inverse-image-functor-d-modules. -/
theorem dModuleInverseImage_pderiv_smul [Fintype τ] (F : τ → MvPolynomial σ k) (i : σ)
    (N : ModuleCat.{u} (diffOp k (MvPolynomial τ k))) (v : N) :
    ((pderiv (R := k) i).toDiffOp • (ModuleCat.balancedTensorMk (transferBimoduleOne F) v :
      (dModuleInverseImage F).obj N)) =
      ∑ j, (ModuleCat.balancedTensorMk (pderiv i (F j) • transferBimoduleOne F)
        ((pderiv (R := k) j).toDiffOp • v) : (dModuleInverseImage F).obj N) := by
  have key (j : τ) : (ModuleCat.balancedTensorMk (pderiv i (F j) •
      (op (pderiv (R := k) j).toDiffOp • transferBimoduleOne F)) v :
        (dModuleInverseImage F).obj N) =
      ModuleCat.balancedTensorMk (pderiv i (F j) • transferBimoduleOne F)
        ((pderiv (R := k) j).toDiffOp • v) := by
    rw [← inverseImage_balanced]
    exact congrArg (fun t => (ModuleCat.balancedTensorMk t v : (dModuleInverseImage F).obj N))
      (Subtype.ext (LinearMap.ext fun _ => rfl))
  change (Submodule.Quotient.mk
    (((pderiv (R := k) i).toDiffOp • transferBimoduleOne F) ⊗ₜ[ℤ] v) :
      (dModuleInverseImage F).obj N) = _
  rw [transferBimodule_pderiv_smul_one, TensorProduct.sum_tmul, ← Submodule.mkQ_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => key j

/-- For the identity polynomial map `F = (x_i)`, `F⁺ N ≅ N`.
Catalogue: rt-def-inverse-image-functor-d-modules. -/
theorem dModuleInverseImage_X_iso (N : ModuleCat.{u} (diffOp k (MvPolynomial σ k))) :
    Nonempty ((dModuleInverseImage (X : σ → MvPolynomial σ k)).obj N ≅ N) := by
  show Nonempty ((inverseImage (aeval (X : σ → MvPolynomial σ k))).obj N ≅ N)
  rw [aeval_X_left]
  exact inverseImage_id_iso N

end MvPolynomial
