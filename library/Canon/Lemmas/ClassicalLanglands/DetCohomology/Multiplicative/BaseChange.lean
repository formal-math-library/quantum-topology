import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Line

/-!
# Multiplicativity commutes with base change

For base change maps of the three determinants of a sequence along `φ : S' → S`, the
multiplicativity maps of the sequence and of its pullback form a commutative square.

## Main statements

* `AlgebraicGeometry.DetCohomology.exists_resolution_pullback`.
* `AlgebraicGeometry.DetCohomology.productHom_baseChange`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory TensorProduct

namespace AlgebraicGeometry

namespace Scheme.Modules

variable {Y : Scheme.{u}}

/-- A tensor product of maps on the tensor of two sections. -/
theorem tensorMap_app_tmul {M M' N N' : Y.Modules} (φ : M ⟶ M') (ψ : N ⟶ N') {U : Y.Opens}
    (m : Γ(M, U)) (n : Γ(N, U)) :
    (tensorMap φ ψ).app U (tmul m n) = tmul (φ.app U m) (ψ.app U n) := by
  let adj := _root_.PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
  have h := adj.unit.naturality (MonoidalCategory.tensorHom (C := Presheaves Y) φ.val ψ.val)
  exact (ConcreteCategory.congr_hom (congrArg (fun θ : MonoidalCategory.tensorObj
      (C := Presheaves Y) M.val N.val ⟶ (Modules.tensorObj M' N').val => θ.app (op U)) h)
    (m ⊗ₜ[Γ(Y, U)] n)).symm

/-- The comparison of tensor products with pullback, on the tensor of two sections. -/
theorem homEquiv_tensorPullback_app_tmul {Y' : Scheme.{u}} (g : Y' ⟶ Y) (M N : Y.Modules)
    {U : Y.Opens} (m : Γ(M, U)) (n : Γ(N, U)) :
    ((pullbackPushforwardAdjunction g).homEquiv _ _ (tensorPullback g M N)).app U (tmul m n) =
      tmul (pullbackSec g M U m) (pullbackSec g N U n) := by
  rw [tensorPullback, Equiv.apply_symm_apply]
  exact sheafifyLift_app_toSheafify
    (P := MonoidalCategory.tensorObj (C := Presheaves Y) M.val N.val) _ (op U)
    (m ⊗ₜ[Γ(Y, U)] n)

end Scheme.Modules

namespace DetCohomology

open _root_.DetCohomology Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))} {E : (Total f S).Modules} (φ : S' ⟶ S)

/-- If resolutions exist near every point and pull back to resolutions, the pullback has
resolutions near every point. -/
theorem exists_resolution_pullback
    (h : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E V))
    (hp : ∀ (V : S.left.affineOpens) (a : Resolution E V) (V' : S'.left.affineOpens)
      (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1), (a.toFrame.pullback φ h).IsQuasiIso) (y : S'.left) :
    ∃ V' : S'.left.affineOpens, y ∈ V'.1 ∧
      Nonempty (Resolution ((Scheme.Modules.pullback (totalMap f φ)).obj E) V') := by
  obtain ⟨V, hV, ⟨a⟩⟩ := h (φ.left y)
  obtain ⟨W, hW, hyW, hle⟩ := Opens.isBasis_iff_nbhd.1 S'.left.isBasis_affineOpens
    (show y ∈ φ.left ⁻¹ᵁ V.1 from hV)
  exact ⟨⟨W, hW⟩, hyW, ⟨a.pullback φ (hp V a) ⟨W, hW⟩ hle⟩⟩

variable [(Scheme.Modules.pullback (totalMap f φ)).PreservesZeroMorphisms]
  {T : ShortComplex (Total f S).Modules}
  (hT : ∀ V : S.left.affineOpens, IsShortExact (cechMap V.1 T.f) (cechMap V.1 T.g))
  (hT' : ∀ V : S'.left.affineOpens,
    IsShortExact (cechMap V.1 (T.map (Scheme.Modules.pullback (totalMap f φ))).f)
      (cechMap V.1 (T.map (Scheme.Modules.pullback (totalMap f φ))).g))
  (h' : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution T.X₁ V))
  (h'' : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution T.X₃ V))
  (hp' : ∀ (V : S.left.affineOpens) (a : Resolution T.X₁ V) (V' : S'.left.affineOpens)
    (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1), (a.toFrame.pullback φ h).IsQuasiIso)
  (hp'' : ∀ (V : S.left.affineOpens) (a : Resolution T.X₃ V) (V' : S'.left.affineOpens)
    (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1), (a.toFrame.pullback φ h).IsQuasiIso)

/-- Multiplicativity commutes with base change maps. -/
theorem productHom_baseChange
    {β₁ : (Scheme.Modules.pullback φ.left).obj (detCohomology f S T.X₁) ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj T.X₁)}
    {β₂ : (Scheme.Modules.pullback φ.left).obj (detCohomology f S T.X₂) ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj T.X₂)}
    {β₃ : (Scheme.Modules.pullback φ.left).obj (detCohomology f S T.X₃) ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj T.X₃)}
    (hβ₁ : IsDetBaseChange φ T.X₁ β₁) (hβ₂ : IsDetBaseChange φ T.X₂ β₂)
    (hβ₃ : IsDetBaseChange φ T.X₃ β₃) :
    (Scheme.Modules.pullback φ.left).map (productHom hT h' h'') ≫ β₂ =
      tensorPullback φ.left _ _ ≫ tensorMap β₁ β₃ ≫
        productHom (T := T.map (Scheme.Modules.pullback (totalMap f φ))) hT'
          (exists_resolution_pullback φ h' hp') (exists_resolution_pullback φ h'' hp'') := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction φ.left
  let shf := _root_.PresheafOfModules.sheafificationAdjunction (𝟙 S.left.ringCatSheaf.obj)
  apply (adj.homEquiv _ _).injective
  refine ((adj.homEquiv_naturality_left _ _).trans ?_).trans
    (adj.homEquiv_naturality_right _ _).symm
  apply (shf.homEquiv _ _).injective
  refine ((shf.homEquiv_naturality_right _ _).trans ?_).trans
    (shf.homEquiv_naturality_right _ _).symm
  refine _root_.PresheafOfModules.hom_ext fun U => ?_
  refine ModuleCat.MonoidalCategory.tensor_ext (R := Γ(S.left, U.unop)) fun ω' ω'' => ?_
  have h₀ := productHom_app_tmul hT h' h'' ω' ω''
  have hprod := IsProductSection.baseChange φ hT'
    (isProductSection_productPairing hT ω' ω'' h' h'') h' h'' hp' hp''
    (η' := β₁.app (φ.left ⁻¹ᵁ U.unop) (pullbackSec φ.left _ U.unop ω'))
    (η'' := β₃.app (φ.left ⁻¹ᵁ U.unop) (pullbackSec φ.left _ U.unop ω''))
    (η := β₂.app (φ.left ⁻¹ᵁ U.unop)
      (pullbackSec φ.left _ U.unop (productPairing hT U.unop h' h'' ω' ω'')))
    (hβ₁ U.unop ω') (hβ₃ U.unop ω'') (hβ₂ U.unop _)
  have h₁ := productHom_app_tmul (T := T.map (Scheme.Modules.pullback (totalMap f φ))) hT'
    (exists_resolution_pullback φ h' hp') (exists_resolution_pullback φ h'' hp'')
    (β₁.app (φ.left ⁻¹ᵁ U.unop) (pullbackSec φ.left _ U.unop ω'))
    (β₃.app (φ.left ⁻¹ᵁ U.unop) (pullbackSec φ.left _ U.unop ω''))
  refine (congrArg (fun z => β₂.app (φ.left ⁻¹ᵁ U.unop) (pullbackSec φ.left _ U.unop z))
    h₀).trans ?_
  refine ((hprod.eq_productPairing hT' _ _ (exists_resolution_pullback φ h' hp')
    (exists_resolution_pullback φ h'' hp'')).trans h₁.symm).trans ?_
  exact congrArg ((productHom (T := T.map (Scheme.Modules.pullback (totalMap f φ))) hT' _ _).app _)
    ((tensorMap_app_tmul β₁ β₃ _ _).symm.trans (congrArg ((tensorMap β₁ β₃).app _)
      (homEquiv_tensorPullback_app_tmul φ.left (detCohomology f S T.X₁)
        (detCohomology f S T.X₃) (U := U.unop) ω' ω'').symm))

end DetCohomology

end AlgebraicGeometry
