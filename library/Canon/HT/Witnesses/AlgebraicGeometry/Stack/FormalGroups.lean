import Canon.AlgebraicGeometry.Stack.FormalGroups
import Canon.AlgebraicGeometry.Stack.FormalGroups.Sanity
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

noncomputable section

universe u

open CategoryTheory Limits TensorProduct ChangeOfRings AlgebraicGeometry Opposite

namespace HT.Witnesses.AlgebraicGeometry.Stack.FormalGroups

section Diag

variable (A : CommRingCat.{u}) (G : Type u) [CommGroup G]

/-- The ring `A[G]` of functions on `D(G)`. -/
abbrev diagΛ : CommRingCat.{u} := CommRingCat.of (MonoidAlgebra A G)

/-- The ring `A[G] ⊗_A A[G]`. -/
abbrev diagT : CommRingCat.{u} :=
  CommRingCat.of (MonoidAlgebra A G ⊗[A] MonoidAlgebra A G)

/-- The unit `A → A[G]` (both units of a Hopf algebra). -/
abbrev diagη : A ⟶ diagΛ A G := CommRingCat.ofHom (algebraMap A (MonoidAlgebra A G))

/-- The coproduct `g ↦ g ⊗ g`. -/
abbrev diagΔ : diagΛ A G ⟶ diagT A G :=
  CommRingCat.ofHom (MonoidAlgebra.lift A (MonoidAlgebra A G ⊗[A] MonoidAlgebra A G) G
    { toFun := fun g ↦ MonoidAlgebra.of A G g ⊗ₜ MonoidAlgebra.of A G g
      map_one' := by rw [map_one, Algebra.TensorProduct.one_def]
      map_mul' := fun g h ↦ by simp }).toRingHom

/-- The counit `g ↦ 1`. -/
abbrev diagε : diagΛ A G ⟶ A :=
  CommRingCat.ofHom (MonoidAlgebra.lift A A G 1).toRingHom

/-- The conjugation `g ↦ g⁻¹`. -/
abbrev diagc : diagΛ A G ⟶ diagΛ A G :=
  CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom A (invMonoidHom : G →* G))

theorem diag_pushout : IsPushout (diagη A G) (diagη A G)
    (CommRingCat.ofHom (S := MonoidAlgebra A G ⊗[A] MonoidAlgebra A G)
      Algebra.TensorProduct.includeLeftRingHom)
    (CommRingCat.ofHom (S := MonoidAlgebra A G ⊗[A] MonoidAlgebra A G)
      Algebra.TensorProduct.includeRight.toRingHom) :=
  CommRingCat.isPushout_tensorProduct A _ _

/-- Ring maps out of `A[G]` agree if they agree on `A` and on the group elements. -/
theorem diag_ext {R : CommRingCat.{u}} {φ ψ : diagΛ A G ⟶ R} (h₁ : diagη A G ≫ φ = diagη A G ≫ ψ)
    (h₂ : ∀ g : G, φ (MonoidAlgebra.of A G g) = ψ (MonoidAlgebra.of A G g)) : φ = ψ := by
  ext1
  refine MonoidAlgebra.ringHom_ext (fun r ↦ ?_) h₂
  have := congrArg (fun χ : A ⟶ R ↦ χ r) h₁
  simpa [MonoidAlgebra.coe_algebraMap] using this

theorem diagΔ_of (g : G) : diagΔ A G (MonoidAlgebra.of A G g) =
    MonoidAlgebra.of A G g ⊗ₜ MonoidAlgebra.of A G g := by
  simp

theorem diag_desc_tmul {R : CommRingCat.{u}} (f g : diagΛ A G ⟶ R)
    (w : diagη A G ≫ f = diagη A G ≫ g) (x y : MonoidAlgebra A G) :
    (diag_pushout A G).desc f g w (x ⊗ₜ y) = f x * g y := by
  have h₁ := congrArg (fun χ : diagΛ A G ⟶ R ↦ χ x) ((diag_pushout A G).inl_desc f g w)
  have h₂ := congrArg (fun χ : diagΛ A G ⟶ R ↦ χ y) ((diag_pushout A G).inr_desc f g w)
  rw [← h₁, ← h₂]
  have e : x ⊗ₜ[A] y = (x ⊗ₜ 1) * (1 ⊗ₜ y) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact (congrArg _ e).trans (map_mul _ _ _)

theorem diagη_Δ : diagη A G ≫ diagΔ A G = diagη A G ≫ CommRingCat.ofHom
    (S := MonoidAlgebra A G ⊗[A] MonoidAlgebra A G) Algebra.TensorProduct.includeLeftRingHom := by
  ext a
  simp [Algebra.TensorProduct.algebraMap_apply]

theorem diagη_Δ' : diagη A G ≫ diagΔ A G = diagη A G ≫ CommRingCat.ofHom
    (S := MonoidAlgebra A G ⊗[A] MonoidAlgebra A G)
      Algebra.TensorProduct.includeRight.toRingHom := by
  rw [diagη_Δ]
  exact (diag_pushout A G).w

theorem diagη_ε : diagη A G ≫ diagε A G = 𝟙 A := by
  ext a
  simp

theorem diagη_c : diagη A G ≫ diagc A G = diagη A G := by
  ext a
  simp [MonoidAlgebra.coe_algebraMap]

/-- The Hopf algebroid `(A, A[G])` of the diagonalizable group scheme `D(G) = Spec A[G]` over
`Spec A`: a Hopf algebra, so `ηL = ηR`; `Δ g = g ⊗ g`, `ε g = 1`, `c g = g⁻¹`. -/
def diagHopfAlgebroid : HopfAlgebroid A where
  Λ := diagΛ A G
  ηL := diagη A G
  ηR := diagη A G
  ε := diagε A G
  c := diagc A G
  T := diagT A G
  inl := CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  inr := CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  isPushout := diag_pushout A G
  Δ := diagΔ A G
  ηL_ε := diagη_ε A G
  ηR_ε := diagη_ε A G
  ηL_c := diagη_c A G
  ηR_c := diagη_c A G
  ηL_Δ := diagη_Δ A G
  ηR_Δ := diagη_Δ' A G
  counit_left := by
    refine diag_ext A G ?_ fun g ↦ ?_
    · rw [reassoc_of% diagη_Δ, (diag_pushout A G).inl_desc, reassoc_of% diagη_ε]
      rfl
    · rw [CommRingCat.comp_apply, diagΔ_of, diag_desc_tmul]
      simp
  counit_right := by
    refine diag_ext A G ?_ fun g ↦ ?_
    · rw [reassoc_of% diagη_Δ, (diag_pushout A G).inl_desc]
    · rw [CommRingCat.comp_apply, diagΔ_of, diag_desc_tmul]
      simp
  antipode_left := by
    refine diag_ext A G ?_ fun g ↦ ?_
    · rw [reassoc_of% diagη_Δ, (diag_pushout A G).inl_desc, diagη_c, reassoc_of% diagη_ε]
    · rw [CommRingCat.comp_apply, diagΔ_of, diag_desc_tmul]
      simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]
  antipode_right := by
    refine diag_ext A G ?_ fun g ↦ ?_
    · rw [reassoc_of% diagη_Δ, (diag_pushout A G).inl_desc, reassoc_of% diagη_ε]
      rfl
    · rw [CommRingCat.comp_apply, diagΔ_of, diag_desc_tmul]
      simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]
  coassoc R f g h w₁ w₂ := by
    refine diag_ext A G ?_ fun x ↦ ?_
    · rw [reassoc_of% diagη_Δ, (diag_pushout A G).inl_desc, reassoc_of% diagη_Δ,
        (diag_pushout A G).inl_desc, reassoc_of% diagη_Δ, (diag_pushout A G).inl_desc]
    · rw [CommRingCat.comp_apply, diagΔ_of, diag_desc_tmul, CommRingCat.comp_apply, diagΔ_of,
        diag_desc_tmul, CommRingCat.comp_apply, diagΔ_of, diag_desc_tmul, CommRingCat.comp_apply,
        diagΔ_of, diag_desc_tmul, mul_assoc]

end Diag

section Adams

open HopfAlgebroid

variable {A : CommRingCat.{u}} (H : HopfAlgebroid A)

/-- The counit `ε : Λ → A` as an `A`-linear functional on `Λ` (with `A` acting through `ηL`). -/
def counitLinear : H.leftModule →ₗ[A] ModuleCat.of A A where
  toFun m := H.ε (show H.Λ from m)
  map_add' m m' := map_add H.ε.hom (show H.Λ from m) m'
  map_smul' a m := by
    change H.ε (H.ηL a * (show H.Λ from m)) = a * H.ε (show H.Λ from m)
    rw [map_mul, ← CommRingCat.comp_apply, H.ηL_ε]
    rfl

/-- The counit `ε : Λ → A` as a morphism of `A`-modules. -/
def counitFunctional : H.leftModule ⟶ ModuleCat.of A A :=
  ConcreteCategory.ofHom (C := ModuleCat A) (X := H.leftModule) (Y := ModuleCat.of A A)
    (counitLinear H)

/-- The `Λ`-linear map `Λ ⊗_{ηR} A → Λ`, `λ ⊗ a ↦ λ ηR(a)`, through which `cofreeMap` factors. -/
abbrev evalR : (ModuleCat.extendScalars H.ηR.hom).obj (ModuleCat.of A A) ⟶
    ModuleCat.of H.Λ H.Λ :=
  letI : Module A H.Λ := Module.compHom H.Λ H.ηR.hom
  ((ModuleCat.extendRestrictScalarsAdj H.ηR.hom).homEquiv _ _).symm
    (ModuleCat.ofHom (LinearMap.toSpanSingleton A H.Λ 1))

theorem evalR_tmul (b : H.Λ) (a : A) :
    (evalR H).hom (b ⊗ₜ[A, H.ηR.hom] (show ModuleCat.of A A from a)) = b * H.ηR a := by
  change b * (H.ηR a * 1) = _
  rw [mul_one]

theorem evalR_counit (x : (tensorCocone H.ηR H.ηL).pt) :
    (evalR H).hom (((ModuleCat.extendScalars H.ηR.hom).map (counitFunctional H)).hom
      (toExtendScalars H.ηR H.ηL x)) = tensorDesc H.ηR H.ηL (𝟙 H.Λ) (H.ε ≫ H.ηR)
        (by rw [Category.comp_id, reassoc_of% H.ηL_ε]) x := by
  refine tensorCocone_induction H.ηR H.ηL x ?_ ?_ ?_
  · rw [toExtendScalars_zero, map_zero, map_zero, map_zero]
  · intro b y
    rw [toExtendScalars_inl_mul_inr]
    change (evalR H).hom (b ⊗ₜ[A, H.ηR.hom] (show ModuleCat.of A A from H.ε y)) = _
    refine (evalR_tmul H b _).trans ?_
    rw [map_mul, ← CommRingCat.comp_apply (tensorCocone H.ηR H.ηL).inl,
      ← CommRingCat.comp_apply (tensorCocone H.ηR H.ηL).inr, inl_tensorDesc, inr_tensorDesc]
    rfl
  · intro x y hx hy
    rw [toExtendScalars_add, map_add, map_add, hx, hy, map_add]

theorem toTensor_tensorDesc :
    H.toTensor ≫ tensorDesc H.ηR H.ηL (𝟙 H.Λ) (H.ε ≫ H.ηR)
        (by rw [Category.comp_id, reassoc_of% H.ηL_ε]) =
      H.isPushout.desc (𝟙 H.Λ) (H.ε ≫ H.ηR) (by rw [Category.comp_id, reassoc_of% H.ηL_ε]) := by
  refine H.isPushout.hom_ext ?_ ?_
  · rw [toTensor, IsPushout.inl_desc_assoc, inl_tensorDesc, IsPushout.inl_desc]
  · rw [toTensor, IsPushout.inr_desc_assoc, inr_tensorDesc, IsPushout.inr_desc]

/-- The leg `Λ → Λ` classified by the counit is the identity: `m ↦ (id ⊗ ε)(Δ m) = m`. -/
theorem cofreeMap_counit (m : H.leftModule) :
    (H.comoduleSelf.cofreeMap (counitFunctional H)).hom m = m := by
  rw [Comodule.cofreeMap, ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  change (evalR H).hom (((ModuleCat.extendScalars H.ηR.hom).map (counitFunctional H)).hom
    (H.selfψ.hom ((1 : H.Λ) ⊗ₜ[A, H.ηL.hom] m))) = m
  refine (congrArg (fun z ↦ (evalR H).hom
    (((ModuleCat.extendScalars H.ηR.hom).map (counitFunctional H)).hom z))
      (H.selfψ_apply m)).trans ?_
  rw [evalR_counit]
  exact congrArg (fun χ : H.Λ ⟶ H.Λ ↦ χ (show H.Λ from m))
    ((congrArg (H.Δ ≫ ·) (toTensor_tensorDesc H)).trans H.counit_right)

/-- A Hopf algebroid whose `Λ` is finitely generated projective over `A` (through `ηL`) has the
one-term Adams presentation: `Λ` itself, as the comodule `Λ`, with leg the cofree map of `ε`,
which is the identity. -/
def selfAdamsPresentation (hfin : Module.Finite A H.leftModule)
    (hproj : Module.Projective A H.leftModule) : H.AdamsPresentation where
  I := Discrete PUnit.{u + 1}
  D := (Functor.const _).obj H.leftModule
  comodule _ := H.comoduleSelf
  isHom _ := by
    rw [Comodule.IsHom, Functor.const_obj_map]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
  functional _ := counitFunctional H
  ι := 𝟙 _
  ι_app _ := ModuleCat.hom_ext (LinearMap.ext fun m ↦ (cofreeMap_counit H m).symm)
  isColimit := {
    desc := fun s ↦ s.ι.app ⟨⟨⟩⟩
    fac := fun s j ↦ by rcases j with ⟨⟨⟩⟩; exact Category.id_comp _
    uniq := fun s m hm ↦ (Category.id_comp m).symm.trans (hm ⟨⟨⟩⟩) }
  finite _ := hfin
  projective _ := hproj

end Adams

section DiagAdams

variable (A : CommRingCat.{u}) (G : Type u) [CommGroup G]

/-- `A[G]` with its algebra module structure is the `A`-module `Λ` (`A` acting through `ηL`). -/
def diagLeftModuleEquiv : MonoidAlgebra A G ≃ₗ[A] (diagHopfAlgebroid A G).leftModule where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' a x := (Algebra.smul_def a x).trans rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem diag_projective : Module.Projective A (diagHopfAlgebroid A G).leftModule :=
  Module.Projective.of_equiv' (diagLeftModuleEquiv A G)

variable [Finite G]

theorem diag_finite : Module.Finite A (diagHopfAlgebroid A G).leftModule :=
  Module.Finite.equiv (diagLeftModuleEquiv A G)

/-- The Adams presentation of the Hopf algebroid `(A, A[G])` of a finite diagonalizable group
scheme `D(G)` (e.g. `μ_n` for `G = ℤ/n`): `A[G]` is free of rank `|G|` over `A`, so `Λ` is its
own one-term presentation. -/
def diagAdamsPresentation : (diagHopfAlgebroid A G).AdamsPresentation :=
  selfAdamsPresentation _ (diag_finite A G) (diag_projective A G)

/-- `(A, A[G])` is an Adams Hopf algebroid for a finite commutative group `G`. -/
theorem diag_isAdams : (diagHopfAlgebroid A G).IsAdams :=
  ⟨Module.Flat.of_linearEquiv (diagLeftModuleEquiv A G).symm, ⟨diagAdamsPresentation A G⟩⟩

end DiagAdams

/-- The multiplicative group `𝔾_m = Spec ℤ[t, t⁻¹]` over `Spec ℤ` as a Hopf algebroid
`(ℤ, ℤ[t, t⁻¹]) = (ℤ, ℤ[ℤ])`: `Δ t = t ⊗ t`, `ε t = 1`, `c t = t⁻¹`. -/
def gmHopfAlgebroid : HopfAlgebroid (CommRingCat.of ℤ) :=
  diagHopfAlgebroid (CommRingCat.of ℤ) (Multiplicative ℤ)

/-- The group scheme `μ₂ = Spec ℤ[t]/(t² - 1) = Spec ℤ[ℤ/2]` over `Spec ℤ` as a Hopf algebroid
`(ℤ, ℤ[ℤ/2])`: `Δ t = t ⊗ t`, `ε t = 1`, `c t = t⁻¹ = t`. -/
def muTwoHopfAlgebroid : HopfAlgebroid (CommRingCat.of ℤ) :=
  diagHopfAlgebroid (CommRingCat.of ℤ) (Multiplicative (ZMod 2))

/-- The regular comodule `ℤ[t, t⁻¹]` of `𝔾_m` (the comodule `Λ` of the Hopf algebroid of `𝔾_m`),
with coaction `Δ`, i.e. `t ^ n ↦ t ^ n ⊗ t ^ n`: the `ℤ`-grading of `ℤ[t, t⁻¹]` by degree. -/
def gmRegularComodule : gmHopfAlgebroid.Comodule gmHopfAlgebroid.leftModule :=
  gmHopfAlgebroid.comoduleSelf

/-- The Adams presentation of the Hopf algebroid `(ℤ, ℤ[ℤ/2])` of `μ₂`: `ℤ[ℤ/2]` is free of rank
`2` over `ℤ`, so the comodule `Λ` is its own one-term presentation. -/
def muTwoAdamsPresentation : muTwoHopfAlgebroid.AdamsPresentation :=
  diagAdamsPresentation (CommRingCat.of ℤ) (Multiplicative (ZMod 2))

section Cech

variable {A B Λ : CommRingCat.{u}} {φ : A ⟶ B} {jL jR : B ⟶ Λ} (hΛ : IsPushout φ φ jL jR)

/-- The Čech Hopf algebroid `(B, B ⊗_A B)` of a ring map `φ : A → B` (the groupoid
`Spec B ×_{Spec A} Spec B ⇉ Spec B` of the cover `Spec B → Spec A`), for any pushout `Λ` of
`φ, φ`: `ηL, ηR` the two legs, `ε` the multiplication, `c` the swap,
`Δ (b ⊗ b') = b ⊗ 1 ⊗ b'`. -/
noncomputable def cechHopfAlgebroid : HopfAlgebroid B where
  Λ := Λ
  ηL := jL
  ηR := jR
  ε := hΛ.desc (𝟙 B) (𝟙 B) rfl
  c := hΛ.desc jR jL hΛ.w.symm
  T := pushout jR jL
  inl := pushout.inl jR jL
  inr := pushout.inr jR jL
  isPushout := IsPushout.of_hasPushout jR jL
  Δ := hΛ.desc (jL ≫ pushout.inl jR jL) (jR ≫ pushout.inr jR jL)
    (by rw [reassoc_of% hΛ.w, pushout.condition, reassoc_of% hΛ.w])
  ηL_ε := hΛ.inl_desc _ _ _
  ηR_ε := hΛ.inr_desc _ _ _
  ηL_c := hΛ.inl_desc _ _ _
  ηR_c := hΛ.inr_desc _ _ _
  ηL_Δ := hΛ.inl_desc _ _ _
  ηR_Δ := hΛ.inr_desc _ _ _
  counit_left := hΛ.hom_ext (by simp) (by simp)
  counit_right := hΛ.hom_ext (by simp) (by simp)
  antipode_left := hΛ.hom_ext (by simp) (by simp)
  antipode_right := hΛ.hom_ext (by simp) (by simp)
  coassoc _ _ _ _ _ _ := hΛ.hom_ext (by simp) (by simp)

end Cech

section CechTwo

open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.StackSanity

/-- `ℤ → ℤ × ℤ`: the cover of `Spec ℤ` by two copies of itself. -/
abbrev twoφ : CommRingCat.of ℤ ⟶ CommRingCat.of (ℤ × ℤ) := CommRingCat.ofHom (algebraMap ℤ (ℤ × ℤ))

theorem two_pushout : IsPushout twoφ twoφ
    (CommRingCat.ofHom (S := (ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ)) Algebra.TensorProduct.includeLeftRingHom)
    (CommRingCat.ofHom (S := (ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ)) Algebra.TensorProduct.includeRight.toRingHom) :=
  CommRingCat.isPushout_tensorProduct ℤ (ℤ × ℤ) (ℤ × ℤ)

/-- The Čech Hopf algebroid `(ℤ × ℤ, (ℤ × ℤ) ⊗ (ℤ × ℤ))` of the two-sheeted cover of `Spec ℤ`:
the pair groupoid on two points over `Spec ℤ`. -/
noncomputable def twoHopfAlgebroid : HopfAlgebroid (CommRingCat.of (ℤ × ℤ)) :=
  cechHopfAlgebroid two_pushout

/-- `(ℤ × ℤ) ⊗ (ℤ × ℤ)` with its left algebra module structure is the `ℤ × ℤ`-module `Λ`. -/
def twoLeftModuleEquiv :
    ((ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ)) ≃ₗ[ℤ × ℤ] twoHopfAlgebroid.leftModule where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' a x := (Algebra.smul_def a x).trans rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The one-term Adams presentation of the Čech Hopf algebroid of `Spec (ℤ × ℤ) → Spec ℤ`:
`Λ = (ℤ × ℤ) ⊗ (ℤ × ℤ)` is free of rank `2` over `ℤ × ℤ`. -/
noncomputable def twoAdamsPresentation : twoHopfAlgebroid.AdamsPresentation :=
  selfAdamsPresentation _ (Module.Finite.equiv twoLeftModuleEquiv)
    (Module.Projective.of_equiv' twoLeftModuleEquiv)

theorem two_isAdams : twoHopfAlgebroid.IsAdams :=
  ⟨Module.Flat.of_linearEquiv twoLeftModuleEquiv.symm, ⟨twoAdamsPresentation⟩⟩

/-- The cover `Spec (ℤ × ℤ) → Spec ℤ` as an object over `Spec ℤ`. -/
noncomputable abbrev twoX : Over (Spec (CommRingCat.of ℤ)) := Over.mk (Spec.map twoφ)

theorem twoφ_retract : twoφ ≫ CommRingCat.ofHom (RingHom.fst ℤ ℤ) = 𝟙 _ := by
  ext x
  simp

theorem twoX_fpqc :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0}) (Spec.map twoφ) := by
  have h : Spec.map (CommRingCat.ofHom (RingHom.fst ℤ ℤ)) ≫ Spec.map twoφ = 𝟙 _ := by
    rw [← Spec.map_comp, twoφ_retract, Spec.map_id]
  refine ⟨⟨⟨fun y ↦ ⟨(Spec.map (CommRingCat.ofHom (RingHom.fst ℤ ℤ))).base y, ?_⟩⟩, ?_⟩, ?_⟩
  · rw [← Scheme.Hom.comp_apply, h]
    rfl
  · exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (RingHom.flat_algebraMap_iff.mpr
      inferInstance)
  · infer_instance

/-- The Čech presentation of the point stack over `Spec ℤ` by `Spec (ℤ × ℤ) → Spec ℤ`. -/
noncomputable def twoPresentation : (pointStack (Spec (CommRingCat.of ℤ))).Presentation where
  X := twoX
  x := pointStackPt _
  isRepresentableWith T _ := by
    refine ⟨Over.mk (𝟙 _), pointStackRepresentableBy _ _, ?_⟩
    have hp := Over.isPullback_of_binaryFan_isLimit _ (prodIsProd twoX T)
    have key : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0})
        (𝟙 _ ≫ (prod.snd : twoX ⨯ T ⟶ T).left) := by
      rw [Category.id_comp]
      exact ⟨⟨MorphismProperty.of_isPullback hp twoX_fpqc.1.1,
        MorphismProperty.of_isPullback hp twoX_fpqc.1.2⟩,
        MorphismProperty.of_isPullback hp twoX_fpqc.2⟩
    exact key

theorem two_isPullback_Spec : IsPullback (Spec.map twoHopfAlgebroid.ηL)
    (Spec.map twoHopfAlgebroid.ηR) (Spec.map twoφ) (Spec.map twoφ) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ two_pushout

theorem two_isPullback_prod : IsPullback (prod.fst : twoX ⨯ twoX ⟶ twoX).left
    (prod.snd : twoX ⨯ twoX ⟶ twoX).left (Spec.map twoφ) (Spec.map twoφ) :=
  Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk prod.fst prod.snd) (prodIsProd twoX twoX)

/-- `Spec ((ℤ × ℤ) ⊗ (ℤ × ℤ)) ≅ Spec (ℤ × ℤ) ×_{Spec ℤ} Spec (ℤ × ℤ)`. -/
noncomputable def twoEΛ : Spec twoHopfAlgebroid.Λ ≅ (twoX ⨯ twoX).left :=
  two_isPullback_Spec.isoIsPullback _ _ two_isPullback_prod

theorem twoEΛ_fst :
    twoEΛ.hom ≫ (prod.fst : twoX ⨯ twoX ⟶ twoX).left = Spec.map twoHopfAlgebroid.ηL :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

theorem twoEΛ_snd :
    twoEΛ.hom ≫ (prod.snd : twoX ⨯ twoX ⟶ twoX).left = Spec.map twoHopfAlgebroid.ηR :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

/-- The Adams presentation of the point stack over `Spec ℤ` by the two-sheeted cover
`Spec (ℤ × ℤ) → Spec ℤ`: `X ×_M X = Spec (ℤ × ℤ) ×_{Spec ℤ} Spec (ℤ × ℤ)`, with the Čech Hopf
algebroid `(ℤ × ℤ, (ℤ × ℤ) ⊗ (ℤ × ℤ))` (the pair groupoid on two points), which is Adams. -/
noncomputable def twoStackAdamsPresentation :
    (pointStack (Spec (CommRingCat.of ℤ))).AdamsPresentation where
  toPresentation := twoPresentation
  W := Over.mk (𝟙 (twoX ⨯ twoX))
  rep := pointStackRepresentableBy _ _
  A := CommRingCat.of (ℤ × ℤ)
  H := twoHopfAlgebroid
  eA := Iso.refl _
  eΛ := twoEΛ
  fst := by
    change twoEΛ.hom ≫ 𝟙 _ ≫ (prod.fst : twoX ⨯ twoX ⟶ twoX).left =
      Spec.map twoHopfAlgebroid.ηL ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, twoEΛ_fst]
  snd := by
    change twoEΛ.hom ≫ 𝟙 _ ≫ (prod.snd : twoX ⨯ twoX ⟶ twoX).left =
      Spec.map twoHopfAlgebroid.ηR ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, twoEΛ_snd]
  ε_classifies := ⟨prod.lift (𝟙 twoX) (𝟙 twoX), Category.comp_id _, by
    change (prod.lift (𝟙 twoX) (𝟙 twoX)).left =
      𝟙 _ ≫ Spec.map twoHopfAlgebroid.ε ≫ twoEΛ.hom
    rw [Category.id_comp]
    refine two_isPullback_prod.hom_ext ?_ ?_
    · rw [← Over.comp_left, prod.lift_fst, Over.id_left, Category.assoc, twoEΛ_fst,
        ← Spec.map_comp, twoHopfAlgebroid.ηL_ε, Spec.map_id]
      rfl
    · rw [← Over.comp_left, prod.lift_snd, Over.id_left, Category.assoc, twoEΛ_snd,
        ← Spec.map_comp, twoHopfAlgebroid.ηR_ε, Spec.map_id]
      rfl,
    pointStackHom_ext _ _⟩
  Δ_classifies := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ pointStackHom_ext _ _
  isAdams := two_isAdams

end CechTwo

section Nested

open Bialgebra Coalgebra

variable (G : Type) [CommGroup G]

/-- The algebra `ℤ[G]` as a bialgebra over `ℤ`. -/
abbrev ZG : Type := MonoidAlgebra ℤ G

/-- On the module `ℤ[G]` itself, the action of `ℤ[G] ⊗ ℤ[G]` on `ℤ[G] ⊗ ℤ[G]` is multiplication. -/
theorem tensorAct_self (x y : ZG G ⊗[ℤ] ZG G) :
    tensorAct ℤ (ZG G) (ZG G) (ZG G) (x ⊗ₜ y) = x * y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => rw [TensorProduct.add_tmul, map_add, hx, hx', add_mul]
  | tmul a κ =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => rw [TensorProduct.tmul_add, map_add, hy, hy', mul_add]
    | tmul m κ' =>
      simp [tensorAct, Algebra.TensorProduct.tmul_mul_tmul]

omit [CommGroup G] in
/-- The counit law of the comultiplication of `ℤ[G]`, in the form of `IsCoaction`. -/
theorem isCoaction_comul : IsCoaction (comul (R := ℤ) (A := ZG G)) := by
  refine ⟨Coalgebra.coassoc, ?_⟩
  rw [Coalgebra.lTensor_counit_comp_comul]
  ext x
  simp

/-- The nested comodule `ℤ[G]`: `X = Spec ℤ[G] = D(G)` with `H = D(G)` and `Λ₀ = D(G)` both
acting by translation (`ρA = σA = Δ`), `H` acting trivially on `Λ₀` (`ρΓ γ = γ ⊗ 1`); the module
is the ring `ℤ[G]` of functions on `X` with both coactions the comultiplication `g ↦ g ⊗ g`. -/
abbrev regularNested : NestedComodule ℤ (ZG G) (ZG G) (ZG G) (comulAlgHom ℤ (ZG G))
    (comulAlgHom ℤ (ZG G)) Algebra.TensorProduct.includeLeft where
  carrier := ZG G
  ρ := comul
  ψ := comul
  isCoaction_ρ := isCoaction_comul G
  isCoaction_ψ := isCoaction_comul G
  ρ_smul a m := by
    rw [tensorAct_self, smul_eq_mul, ← toLinearMap_comulAlgHom, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, map_mul]
  ψ_smul a m := by
    rw [tensorAct_self, smul_eq_mul, ← toLinearMap_comulAlgHom, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, map_mul]
  ψ_colinear := by
    ext g
    simp

/-- The automorphism `m ↦ -m` of the nested comodule `ℤ[G]`: an `ℤ[G]`-linear map commuting with
both coactions (which are additive). -/
def regularNestedNeg : NestedComodule.Hom (regularNested G) (regularNested G) where
  f := -LinearMap.id
  comm_ρ m := by
    change comul (R := ℤ) (A := ZG G) (-m) = ((-LinearMap.id : ZG G →ₗ[ZG G] ZG G).restrictScalars
      ℤ).rTensor (ZG G) (comul (R := ℤ) (A := ZG G) m)
    rw [LinearMap.restrictScalars_neg, LinearMap.rTensor_neg, LinearMap.neg_apply, map_neg]
    exact congrArg Neg.neg (LinearMap.rTensor_id_apply _ _ _).symm
  comm_ψ m := by
    change comul (R := ℤ) (A := ZG G) (-m) = ((-LinearMap.id : ZG G →ₗ[ZG G] ZG G).restrictScalars
      ℤ).rTensor (ZG G) (comul (R := ℤ) (A := ZG G) m)
    rw [LinearMap.restrictScalars_neg, LinearMap.rTensor_neg, LinearMap.neg_apply, map_neg]
    exact congrArg Neg.neg (LinearMap.rTensor_id_apply _ _ _).symm

/-- The nested comodule `ℤ[ℤ/2]` (`X = H = Λ₀ = μ₂`, acting on `X` by translation). -/
def muTwoNested := regularNested (Multiplicative (ZMod 2))

/-- The automorphism `-1` of the nested comodule `ℤ[ℤ/2]`. -/
def muTwoNestedNeg : NestedComodule.Hom (regularNested (Multiplicative (ZMod 2)))
    (regularNested (Multiplicative (ZMod 2))) :=
  regularNestedNeg (Multiplicative (ZMod 2))

end Nested

end HT.Witnesses.AlgebraicGeometry.Stack.FormalGroups

