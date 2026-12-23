import Canon.AlgebraicGeometry.Group.Torsor.Connection
import Canon.CategoryTheory.Monoidal.Tannakian.FiberFunctor
import Canon.RepresentationTheory.GeometricLanglands.Oper.Stack
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Basic

universe u

open TensorProduct CategoryTheory

namespace AlgebraicGeometry.PrincipalBundle

section Associated

variable {k G A B V : Type u} [CommRing k] [Group G] [CommRing A] [Algebra k A] [CommRing B]
  [Algebra A B] [Algebra k B] [IsScalarTower k A B] [AddCommGroup V] [Module k V]

/-- The associated vector bundle `V_P = P ×^G V` of the `G`-space `P = Spec B → Spec A` and a
representation `ρ` of `G` on `V`, by its `A`-module of sections: the `G`-equivariant maps
`P → V`, i.e. the elements of `B ⊗_k V` fixed by every `σ g ⊗ ρ g`. Here `ρ` is any
representation of the abstract group `G`; it gives the source's object under the source's
hypotheses on `P`, when `G` acts through dense points and `ρ` comes from the group scheme.
See more: frenkel-langlands-loop-groups, §1.2.4, unnumbered, p. 29.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-con-associated-vector-bundle-2. -/
def associatedModule (σ : G →* (B ≃ₐ[A] B)) (ρ : Representation k G V) :
    Submodule A (B ⊗[k] V) where
  carrier := {x | ∀ g : G, AlgebraTensorModule.map (σ g).toLinearMap (ρ g) x = x}
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  zero_mem' g := map_zero _
  smul_mem' a x hx g := by rw [map_smul, hx g]

/-- Membership in `associatedModule`, unfolded.
See more: frenkel-langlands-loop-groups, §1.2.4, unnumbered, p. 29.
Catalogue: rt-con-associated-vector-bundle-2. -/
@[simp]
theorem mem_associatedModule (σ : G →* (B ≃ₐ[A] B)) (ρ : Representation k G V) (x : B ⊗[k] V) :
    x ∈ associatedModule σ ρ ↔ ∀ g : G, AlgebraTensorModule.map (σ g).toLinearMap (ρ g) x = x :=
  Iff.rfl

end Associated

section Functor

variable {k G A B : Type u} [CommRing k] [Group G] [CommRing A] [Algebra k A] [CommRing B]
  [Algebra A B] [Algebra k B] [IsScalarTower k A B]

variable (k) in
/-- The associated-bundle functor `ρ_P : Rep(G) ⥤ Vect(X)`, `V ↦ P ×^G V`, on finite-dimensional
representations; an equivariant `f : V → W` acts as `1 ⊗ f` on equivariant maps `P → V`. Its
domain is `FDRep k G` of the abstract group `G`, wider than the source's `Rep(G)`; it takes values
in all `A`-modules (`associatedBundleFunctor` lifts it to vector bundles).
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-con-associated-vector-bundle-construction. -/
noncomputable def associatedFunctor (σ : G →* (B ≃ₐ[A] B)) : FDRep k G ⥤ ModuleCat.{u} A where
  obj V := ModuleCat.of A (associatedModule σ V.ρ)
  map {V W} f := ModuleCat.ofHom <|
    (AlgebraTensorModule.map LinearMap.id f.hom.hom.hom).restrict fun x hx g => by
      have hf : W.ρ g ∘ₗ f.hom.hom.hom = f.hom.hom.hom ∘ₗ V.ρ g := by
        simpa only [FGModuleCat.obj_carrier, ObjectProperty.FullSubcategory.comp_hom,
          ModuleCat.hom_comp, FDRep.hom_hom_action_ρ] using
          (congrArg (fun h => h.hom.hom) (f.comm g)).symm
      have key : AlgebraTensorModule.map (σ g).toLinearMap (W.ρ g) ∘ₗ
          AlgebraTensorModule.map LinearMap.id f.hom.hom.hom =
          AlgebraTensorModule.map LinearMap.id f.hom.hom.hom ∘ₗ
            AlgebraTensorModule.map (σ g).toLinearMap (V.ρ g) := by
        rw [← AlgebraTensorModule.map_comp, ← AlgebraTensorModule.map_comp, LinearMap.comp_id,
          LinearMap.id_comp, hf]
      exact (LinearMap.congr_fun key x).trans (congrArg _ (hx g))
  map_id V := by
    ext ⟨x, hx⟩
    simp only [FGModuleCat.obj_carrier, Action.id_hom, ObjectProperty.FullSubcategory.id_hom,
      ModuleCat.hom_id, AlgebraTensorModule.map_id, ConcreteCategory.hom_ofHom,
      LinearMap.coe_restrict_apply, LinearMap.id_coe, id_eq]
  map_comp {U V W} f f' := by
    have e (y : B ⊗[k] U.V) :
        AlgebraTensorModule.map (LinearMap.id : B →ₗ[A] B) (f ≫ f').hom.hom.hom y =
          AlgebraTensorModule.map (LinearMap.id : B →ₗ[A] B) f'.hom.hom.hom
            (AlgebraTensorModule.map (LinearMap.id : B →ₗ[A] B) f.hom.hom.hom y) := by
      induction y using TensorProduct.induction_on with
      | zero => simp only [FGModuleCat.obj_carrier, Action.comp_hom,
          ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp, map_zero]
      | tmul b v => simp only [FGModuleCat.obj_carrier, Action.comp_hom,
          ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp, AlgebraTensorModule.map_tmul,
          LinearMap.id_coe, id_eq, LinearMap.coe_comp, Function.comp_apply]
      | add y y' hy hy' => rw [map_add, map_add, map_add, hy, hy']
    ext ⟨x, hx⟩
    exact e x

end Functor

section Monoidal

open MonoidalCategory

variable {k G A B : Type u} [CommRing k] [Group G] [CommRing A] [Algebra k A] [CommRing B]
  [Algebra A B] [Algebra k B] [IsScalarTower k A B]

variable (k A B) in
/-- The multiplication `(B ⊗_k V) ⊗_A (B ⊗_k W) → B ⊗_k (V ⊗_k W)`,
`(b ⊗ v) ⊗ (b' ⊗ w) ↦ b b' ⊗ (v ⊗ w)`, of maps `P → V` and `P → W` into maps `P → V ⊗ W`
(through `(B ⊗_k V) ⊗_B (B ⊗_k W) ≅ B ⊗_k (V ⊗_k W)`; plumbing for the tensor structure of
`associatedFunctor`).
See more: frenkel-langlands-loop-groups, §1.2.4, unnumbered, p. 29.
Catalogue: rt-con-associated-vector-bundle-construction. -/
noncomputable def baseChangeMul (V W : Type u) [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] : (B ⊗[k] V) ⊗[A] (B ⊗[k] W) →ₗ[A] B ⊗[k] (V ⊗[k] W) :=
  TensorProduct.lift <| ((TensorProduct.mk B (B ⊗[k] V) (B ⊗[k] W)).restrictScalars₁₂ A A).compr₂
    ((AlgebraTensorModule.distribBaseChange k B V W).symm.toLinearMap.restrictScalars A)

/-- `baseChangeMul` on pure tensors.
See more: frenkel-langlands-loop-groups, §1.2.4, unnumbered, p. 29.
Catalogue: rt-con-associated-vector-bundle-construction. -/
@[simp]
theorem baseChangeMul_tmul {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (b b' : B) (v : V) (w : W) :
    baseChangeMul k A B V W ((b ⊗ₜ[k] v) ⊗ₜ[A] (b' ⊗ₜ[k] w)) = (b * b') ⊗ₜ (v ⊗ₜ w) :=
  AlgebraTensorModule.distribBaseChange_symm_tmul _ _ _ _ b b'

/-- The multiplication `μ : P ×^G V ⊗_A P ×^G W → P ×^G (V ⊗ W)` of the tensor structure of
`associatedFunctor`: `baseChangeMul` on equivariant maps, `(b ⊗ v) ⊗ (b' ⊗ w) ↦ b b' ⊗ (v ⊗ w)`.
See more: frenkel-langlands-loop-groups, §1.2.4, unnumbered, p. 29.
Catalogue: rt-con-associated-vector-bundle-construction. -/
noncomputable def associatedMul (σ : G →* (B ≃ₐ[A] B)) (V W : FDRep k G) :
    (associatedFunctor k σ).obj V ⊗ (associatedFunctor k σ).obj W ⟶
      (associatedFunctor k σ).obj (V ⊗ W) :=
  ModuleCat.ofHom <| LinearMap.codRestrict (associatedModule σ (V ⊗ W).ρ)
    (baseChangeMul k A B V W ∘ₗ
      TensorProduct.map (associatedModule σ V.ρ).subtype (associatedModule σ W.ρ).subtype)
    fun z => by
      have key (g : G) (x : B ⊗[k] V) (y : B ⊗[k] W) :
          AlgebraTensorModule.map (σ g).toLinearMap (TensorProduct.map (V.ρ g) (W.ρ g))
              (baseChangeMul k A B V W (x ⊗ₜ y)) =
            baseChangeMul k A B V W (AlgebraTensorModule.map (σ g).toLinearMap (V.ρ g) x ⊗ₜ
              AlgebraTensorModule.map (σ g).toLinearMap (W.ρ g) y) := by
        induction x using TensorProduct.induction_on with
        | zero => simp only [TensorProduct.zero_tmul, map_zero]
        | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
        | tmul b v =>
          induction y using TensorProduct.induction_on with
          | zero => simp only [TensorProduct.tmul_zero, map_zero]
          | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
          | tmul b' w =>
            simp only [baseChangeMul_tmul, AlgebraTensorModule.map_tmul,
              AlgEquiv.toLinearMap_apply, map_mul, TensorProduct.map_tmul]
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | add z z' hz hz' => rw [map_add]; exact add_mem hz hz'
      | tmul x y => exact fun g => (key g x.1 y.1).trans (by rw [x.2 g, y.2 g]; rfl)

/-- The unit `ε : A → P ×^G k = (B ⊗_k k)^G`, `a ↦ a ⊗ 1`, of the tensor structure of
`associatedFunctor`.
See more: frenkel-langlands-loop-groups, §1.2.4, unnumbered, p. 29.
Catalogue: rt-con-associated-vector-bundle-construction. -/
noncomputable def associatedUnit (σ : G →* (B ≃ₐ[A] B)) :
    𝟙_ (ModuleCat.{u} A) ⟶ (associatedFunctor k σ).obj (𝟙_ (FDRep k G)) :=
  ModuleCat.ofHom <| LinearMap.codRestrict (associatedModule σ (𝟙_ (FDRep k G)).ρ)
    ((AlgebraTensorModule.rid k A B).symm.toLinearMap ∘ₗ Algebra.linearMap A B) fun a g => by
      change AlgebraTensorModule.map (σ g).toLinearMap LinearMap.id
        (algebraMap A B a ⊗ₜ[k] (1 : k)) = algebraMap A B a ⊗ₜ[k] (1 : k)
      rw [AlgebraTensorModule.map_tmul, AlgEquiv.toLinearMap_apply, AlgEquiv.commutes,
        LinearMap.id_apply]

/-- `associatedFunctor` on morphisms, unfolded (plumbing for `associatedFunctor`).
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-con-associated-vector-bundle-construction. -/
theorem associatedFunctor_map_val (σ : G →* (B ≃ₐ[A] B)) {X Y : FDRep k G} (f : X ⟶ Y)
    (x : (associatedFunctor k σ).obj X) :
    (((associatedFunctor k σ).map f).hom x).1 =
      AlgebraTensorModule.map (LinearMap.id : B →ₗ[A] B) f.hom.hom.hom x.1 := rfl

/-- `associatedMul` on pure tensors, unfolded.
See more: frenkel-langlands-loop-groups, §1.2.4, unnumbered, p. 29.
Catalogue: rt-con-associated-vector-bundle-construction. -/
theorem associatedMul_tmul_val (σ : G →* (B ≃ₐ[A] B)) (X Y : FDRep k G)
    (x : (associatedFunctor k σ).obj X) (y : (associatedFunctor k σ).obj Y) :
    ((associatedMul σ X Y).hom (x ⊗ₜ y)).1 = baseChangeMul k A B X Y (x.1 ⊗ₜ y.1) := rfl

/-- `associatedUnit`, unfolded.
See more: frenkel-langlands-loop-groups, §1.2.4, unnumbered, p. 29.
Catalogue: rt-con-associated-vector-bundle-construction. -/
theorem associatedUnit_val (σ : G →* (B ≃ₐ[A] B)) (a : A) :
    ((associatedUnit (k := k) σ).hom a).1 = algebraMap A B a ⊗ₜ[k] (1 : k) := rfl

/-- The tensor structure of `P ×^G -`: `associatedFunctor` is lax monoidal, with unit
`associatedUnit` (`a ↦ a ⊗ 1`) and multiplication `associatedMul`
(`(b ⊗ v) ⊗ (b' ⊗ w) ↦ b b' ⊗ (v ⊗ w)`), natural, associative and unital for the associator and
unitors of `FDRep k G` and `ModuleCat A`. Under the source's hypotheses on `P`, when `G` acts
through dense points and `ρ` comes from the group scheme, it is expected to be strong and
braided (not built here).
See more: frenkel-langlands-loop-groups, §1.2.4, unnumbered, p. 29.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-con-associated-vector-bundle-construction. -/
noncomputable instance (σ : G →* (B ≃ₐ[A] B)) : (associatedFunctor k σ).LaxMonoidal where
  ε := associatedUnit σ
  μ := associatedMul σ
  μ_natural_left {X X'} f Y := ModuleCat.MonoidalCategory.tensor_ext fun x y => Subtype.ext <| by
    change baseChangeMul k A B X' Y
        (AlgebraTensorModule.map LinearMap.id f.hom.hom.hom x.1 ⊗ₜ y.1) =
      AlgebraTensorModule.map LinearMap.id (TensorProduct.map f.hom.hom.hom LinearMap.id)
        (baseChangeMul k A B X Y (x.1 ⊗ₜ y.1))
    induction x.1 using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
    | tmul b v =>
      induction y.1 using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
      | tmul b' w =>
        simp only [baseChangeMul_tmul, AlgebraTensorModule.map_tmul, LinearMap.id_apply,
          TensorProduct.map_tmul]
  μ_natural_right {X X'} Y f := ModuleCat.MonoidalCategory.tensor_ext fun x y => Subtype.ext <| by
    change baseChangeMul k A B Y X'
        (x.1 ⊗ₜ AlgebraTensorModule.map LinearMap.id f.hom.hom.hom y.1) =
      AlgebraTensorModule.map LinearMap.id (TensorProduct.map LinearMap.id f.hom.hom.hom)
        (baseChangeMul k A B Y X (x.1 ⊗ₜ y.1))
    induction x.1 using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
    | tmul b v =>
      induction y.1 using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
      | tmul b' w =>
        simp only [baseChangeMul_tmul, AlgebraTensorModule.map_tmul, LinearMap.id_apply,
          TensorProduct.map_tmul]
  associativity X Y Z := ModuleCat.MonoidalCategory.tensor_ext₃' fun x y z => Subtype.ext <| by
    dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply]
    rw [associatedFunctor_map_val, associatedMul_tmul_val, associatedMul_tmul_val,
      ModuleCat.MonoidalCategory.associator_hom_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply, associatedMul_tmul_val,
      associatedMul_tmul_val, Action.associator_hom_hom]
    change AlgebraTensorModule.map LinearMap.id (TensorProduct.assoc k X Y Z).toLinearMap
        (baseChangeMul k A B (X ⊗[k] Y) Z (baseChangeMul k A B X Y (x.1 ⊗ₜ y.1) ⊗ₜ z.1)) =
      baseChangeMul k A B X (Y ⊗[k] Z) (x.1 ⊗ₜ baseChangeMul k A B Y Z (y.1 ⊗ₜ z.1))
    induction x.1 using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
    | tmul b u =>
      induction y.1 using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero]
      | add y y' hy hy' =>
        simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hy, hy']
      | tmul b' v =>
        induction z.1 using TensorProduct.induction_on with
        | zero => simp only [TensorProduct.tmul_zero, map_zero]
        | add z z' hz hz' => simp only [TensorProduct.tmul_add, map_add, hz, hz']
        | tmul b'' w =>
          simp only [baseChangeMul_tmul, AlgebraTensorModule.map_tmul, LinearMap.id_apply,
            LinearEquiv.coe_coe, TensorProduct.assoc_tmul, mul_assoc]
  left_unitality X := ModuleCat.MonoidalCategory.tensor_ext fun a x => Subtype.ext <| by
    dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply]
    rw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply, associatedFunctor_map_val,
      associatedMul_tmul_val, associatedUnit_val, Action.leftUnitor_hom_hom]
    change a • x.1 = AlgebraTensorModule.map LinearMap.id (TensorProduct.lid k X).toLinearMap
      (baseChangeMul k A B k X ((algebraMap A B a ⊗ₜ (1 : k)) ⊗ₜ x.1))
    rw [← algebraMap_smul B a x.1]
    induction x.1 using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero, smul_zero]
    | add x x' hx hx' => simp only [TensorProduct.tmul_add, map_add, hx, hx', smul_add]
    | tmul b v =>
      simp only [baseChangeMul_tmul, AlgebraTensorModule.map_tmul, LinearMap.id_apply,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, one_smul, TensorProduct.smul_tmul',
        smul_eq_mul]
      rfl
  right_unitality X := ModuleCat.MonoidalCategory.tensor_ext fun x a => Subtype.ext <| by
    dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply]
    rw [ModuleCat.MonoidalCategory.rightUnitor_hom_apply, associatedFunctor_map_val,
      associatedMul_tmul_val, associatedUnit_val, Action.rightUnitor_hom_hom]
    change a • x.1 = AlgebraTensorModule.map LinearMap.id (TensorProduct.rid k X).toLinearMap
      (baseChangeMul k A B X k (x.1 ⊗ₜ (algebraMap A B a ⊗ₜ (1 : k))))
    rw [← algebraMap_smul B a x.1]
    induction x.1 using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero, smul_zero]
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx', smul_add]
    | tmul b v =>
      simp only [baseChangeMul_tmul, AlgebraTensorModule.map_tmul, LinearMap.id_apply,
        LinearEquiv.coe_coe, TensorProduct.rid_tmul, one_smul, TensorProduct.smul_tmul',
        smul_eq_mul]
      exact congrArg (· ⊗ₜ[k] v) (mul_comm _ _)

end Monoidal

section Bundles

variable (A : Type u) [CommRing A]

/-- The vector bundles on `Spec A`: the finitely generated projective `A`-modules.
See more: simpson-1992-higgs-local-systems, p.83, prose.
Catalogue: rt-con-associated-bundle-construction-2. -/
def isVectorBundle : ObjectProperty (ModuleCat.{u} A) :=
  fun M => Module.Finite A M ∧ Module.Projective A M

/-- Vector bundles are closed under `⊗_A` and contain `A` (plumbing for `VectorBundleCat`).
See more: simpson-1992-higgs-local-systems, p.83, prose.
Catalogue: rt-con-associated-bundle-construction-2. -/
instance : (isVectorBundle A).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (Module.Finite A A), inferInstanceAs (Module.Projective A A)⟩
  prop_tensor M N hM hN := by
    obtain ⟨hM₁, hM₂⟩ := hM
    obtain ⟨hN₁, hN₂⟩ := hN
    exact ⟨inferInstanceAs (Module.Finite A (M ⊗[A] N)),
      inferInstanceAs (Module.Projective A (M ⊗[A] N))⟩

/-- The category `Vect(Spec A)` of vector bundles on `Spec A`, a braided monoidal full
subcategory of `ModuleCat A` (`k`-linear for a `k`-algebra `A` over a field `k`, by Mathlib's
`Linear.fullSubcategory` over `ModuleCat.linearOverField`).
See more: simpson-1992-higgs-local-systems, p.83, prose.
Catalogue: rt-con-associated-bundle-construction-2. -/
abbrev VectorBundleCat : Type (u + 1) := (isVectorBundle A).FullSubcategory

variable {A} {k : Type u} [CommRing k]

/-- Extension of scalars along a map of commutative rings is braided (plumbing for
`bundleFiber`).
See more: simpson-1992-higgs-local-systems, p.83, prose.
Catalogue: rt-con-associated-bundle-construction-2. -/
@[instance_reducible]
noncomputable def extendScalarsBraided (f : A →+* k) : (ModuleCat.extendScalars f).Braided where
  braided M N := by
    let : Algebra A k := f.toAlgebra
    rw [← Functor.Monoidal.μIso_hom, ← Functor.Monoidal.μIso_hom, ← Iso.eq_inv_comp]
    apply ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).injective
    refine ModuleCat.MonoidalCategory.tensor_ext fun m n => ?_
    change (1 : k) ⊗ₜ[A] (n ⊗ₜ[A] m) = (AlgebraTensorModule.distribBaseChange A k N M).symm
      (((1 : k) ⊗ₜ[A] n) ⊗ₜ[k] ((1 : k) ⊗ₜ[A] m))
    rw [AlgebraTensorModule.distribBaseChange_symm_tmul, mul_one]

/-- Extension of scalars is additive.
See more: simpson-1992-higgs-local-systems, p.83, prose.
Catalogue: rt-con-associated-bundle-construction-2. -/
instance (f : A →+* k) : (ModuleCat.extendScalars f).Additive where
  map_add {M N g h} := by
    let : Algebra A k := f.toAlgebra
    ext x
    exact TensorProduct.tmul_add (1 : k) (g x) (h x)

variable [Algebra k A]

/-- The fibre `ω_y : M ↦ M_y = k ⊗_{A, y} M` of vector bundles on `Spec A` at a `k`-point `y`,
with values in `FGModuleCat k`. It is braided monoidal, additive and (`k` a field) `k`-linear, so
the family
`(bundleFiber y)_y` is the `fib` of a `CategoryTheory.FiberFunctorFamily` on `VectorBundleCat A`.
See more: simpson-1992-higgs-local-systems, p.83, prose.
Catalogue: rt-con-associated-bundle-construction-2. -/
noncomputable def bundleFiber (y : A →ₐ[k] k) : VectorBundleCat A ⥤ FGModuleCat.{u} k :=
  (ModuleCat.isFG k).lift ((isVectorBundle A).ι ⋙ ModuleCat.extendScalars y.toRingHom)
    fun M => by
      let : Algebra A k := y.toRingHom.toAlgebra
      obtain ⟨h₁, -⟩ := M.property
      exact inferInstanceAs (Module.Finite k (k ⊗[A] M.obj))

variable (y : A →ₐ[k] k)

/-- `ω_y` is monoidal, from extension of scalars (plumbing for `bundleFiber`).
See more: simpson-1992-higgs-local-systems, p.83, prose.
Catalogue: rt-con-associated-bundle-construction-2. -/
noncomputable instance : (bundleFiber y).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (ObjectProperty.fullyFaithfulι _).preimageIso
        (Functor.Monoidal.εIso (ModuleCat.extendScalars y.toRingHom))
      μIso M N := (ObjectProperty.fullyFaithfulι _).preimageIso
        (Functor.Monoidal.μIso (ModuleCat.extendScalars y.toRingHom) M.obj N.obj)
      μIso_hom_natural_left f X := (ModuleCat.isFG k).hom_ext
        (Functor.LaxMonoidal.μ_natural_left (ModuleCat.extendScalars y.toRingHom) f.hom X.obj)
      μIso_hom_natural_right X f := (ModuleCat.isFG k).hom_ext
        (Functor.LaxMonoidal.μ_natural_right (ModuleCat.extendScalars y.toRingHom) X.obj f.hom)
      associativity X Y Z := (ModuleCat.isFG k).hom_ext
        (Functor.LaxMonoidal.associativity (ModuleCat.extendScalars y.toRingHom) X.obj Y.obj Z.obj)
      left_unitality X := (ModuleCat.isFG k).hom_ext
        (Functor.LaxMonoidal.left_unitality (ModuleCat.extendScalars y.toRingHom) X.obj)
      right_unitality X := (ModuleCat.isFG k).hom_ext
        (Functor.LaxMonoidal.right_unitality (ModuleCat.extendScalars y.toRingHom) X.obj) }

/-- `ω_y` is braided.
See more: simpson-1992-higgs-local-systems, p.83, prose.
Catalogue: rt-con-associated-bundle-construction-2. -/
noncomputable instance : (bundleFiber y).Braided where
  braided M N := (ModuleCat.isFG k).hom_ext
    ((extendScalarsBraided y.toRingHom).braided M.obj N.obj)

/-- `ω_y` is additive (plumbing for `bundleFiber`).
See more: simpson-1992-higgs-local-systems, p.83, prose.
Catalogue: rt-con-associated-bundle-construction-2. -/
instance : (bundleFiber y).Additive where
  map_add := (ModuleCat.isFG k).hom_ext (Functor.map_add (ModuleCat.extendScalars y.toRingHom))

end Bundles

section Linear

variable {A : Type u} [CommRing A] {k : Type u} [Field k] [Algebra k A]

/-- `ω_y` is `k`-linear, for a field `k` (plumbing for `bundleFiber`; `Vect(Spec A)` is
`k`-linear by Mathlib's `Linear.fullSubcategory` over `ModuleCat.linearOverField`).
See more: simpson-1992-higgs-local-systems, p.83, prose.
Catalogue: rt-con-associated-bundle-construction-2. -/
instance (y : A →ₐ[k] k) : (bundleFiber y).Linear k where
  map_smul {M N} f c := by
    let : Algebra A k := y.toRingHom.toAlgebra
    ext1
    ext x
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul d m =>
      change ((show k from d) ⊗ₜ[A] (algebraMap k A c • f.hom.hom m) : k ⊗[A] N.obj) =
        c • ((show k from d) ⊗ₜ[A] f.hom.hom m : k ⊗[A] N.obj)
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
      congr 1
      change y (algebraMap k A c) * (show k from d) = c * (show k from d)
      rw [y.commutes, Algebra.algebraMap_self_apply]
    | add x x' hx hx' =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hx').trans (map_add _ _ _).symm)

end Linear

section Fiber

variable {k G A B : Type u} [CommRing k] [Group G] [CommRing A] [Algebra k A] [CommRing B]
  [Algebra A B] [Algebra k B] [IsScalarTower k A B]

/-- Simpson's bundle-valued `ω_Y : V ↦ P ×_G V`: `associatedFunctor k σ` with values in
`VectorBundleCat A`, given that every `P ×^G V` is a vector bundle (`h`; under the source's
hypotheses on `P`, when `G` acts through dense points, this holds for `ρ` from the group
scheme, not for every `ρ`).
See more: simpson-1992-higgs-local-systems, p.83, prose.
Catalogue: rt-con-associated-bundle-construction-2. -/
noncomputable def associatedBundleFunctor (σ : G →* (B ≃ₐ[A] B))
    (h : ∀ V : FDRep k G, isVectorBundle A ((associatedFunctor k σ).obj V)) :
    FDRep k G ⥤ VectorBundleCat A :=
  (isVectorBundle A).lift (associatedFunctor k σ) h

/-- The tensor structure of `ω_Y`: the lax monoidal structure of `associatedFunctor`
(`a ↦ a ⊗ 1`, `(b ⊗ v) ⊗ (b' ⊗ w) ↦ b b' ⊗ (v ⊗ w)`) carried through the lift to
`VectorBundleCat A`, whose tensor product is that of `ModuleCat A`.
See more: simpson-1992-higgs-local-systems, p.83, prose.
Catalogue: rt-con-associated-bundle-construction-2. -/
noncomputable instance (σ : G →* (B ≃ₐ[A] B))
    (h : ∀ V : FDRep k G, isVectorBundle A ((associatedFunctor k σ).obj V)) :
    (associatedBundleFunctor σ h).LaxMonoidal where
  ε := ObjectProperty.homMk (Functor.LaxMonoidal.ε (associatedFunctor k σ))
  μ V W := ObjectProperty.homMk (Functor.LaxMonoidal.μ (associatedFunctor k σ) V W)
  μ_natural_left f Y := (isVectorBundle A).hom_ext
    (Functor.LaxMonoidal.μ_natural_left (associatedFunctor k σ) f Y)
  μ_natural_right X f := (isVectorBundle A).hom_ext
    (Functor.LaxMonoidal.μ_natural_right (associatedFunctor k σ) X f)
  associativity X Y Z := (isVectorBundle A).hom_ext
    (Functor.LaxMonoidal.associativity (associatedFunctor k σ) X Y Z)
  left_unitality X := (isVectorBundle A).hom_ext
    (Functor.LaxMonoidal.left_unitality (associatedFunctor k σ) X)
  right_unitality X := (isVectorBundle A).hom_ext
    (Functor.LaxMonoidal.right_unitality (associatedFunctor k σ) X)

/-- The fibre functor `ω_y : Rep(G) ⥤ Vect_k`, `V ↦ (P ×^G V)_y = k ⊗_{A, y} (P ×^G V)`, at a
`k`-point `y` of `Spec A`: by definition `ω_Y` (`associatedBundleFunctor`) followed by the fibre
`bundleFiber y`. Its domain is all of `FDRep k G` (wider than `Rep(G)`).
See more: simpson-1992-higgs-local-systems, p.83, prose.
Catalogue: rt-con-associated-bundle-construction-2. -/
noncomputable def fiberFunctor (σ : G →* (B ≃ₐ[A] B))
    (h : ∀ V : FDRep k G, isVectorBundle A ((associatedFunctor k σ).obj V)) (y : A →ₐ[k] k) :
    FDRep k G ⥤ FGModuleCat.{u} k :=
  associatedBundleFunctor σ h ⋙ bundleFiber y

end Fiber

section Opers

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra (PowerSeries R) B] {G : Type u}
  [Group G] [Algebra R B] [IsScalarTower R (PowerSeries R) B]

/-- The canonical principal `ᴸG`-bundle `P` on the base `Spec R` of a family of `ᴸG`-torsors `F`
on `D × Spec R` (`σ` the action on `O(F)`): `P = F|_{t = 0}` with the induced action on
`O(P) = O(F)/t O(F) = closedPointRestriction R O(F)` (`…Oper.Stack`), so `P_χ = F_0`. For `F` the
torsor of the universal oper, `Spec R = Op_{ᴸG}(D)`. This is the action of the `k`-points; its
group-scheme form is the `O(ᴸG)`-coaction `closedPointCoaction` of `…Oper.Stack`.
See more: frenkel-langlands-loop-groups, §10.3.6, unnumbered, p. 330.
Catalogue: rt-con-canonical-principal-lg-bundle-p-op-lg. -/
noncomputable def restrictZero (σ : G →* (B ≃ₐ[PowerSeries R] B)) :
    G →* (closedPointRestriction R B ≃ₐ[R] closedPointRestriction R B) where
  toFun g := Ideal.quotientEquivAlg _ _ ((σ g).restrictScalars R) <| by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun b => Ideal.span {b}) ((σ g).commutes _).symm
  map_one' := by
    ext x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [map_one, Ideal.quotientEquivAlg_mk, AlgEquiv.coe_restrictScalars,
      AlgEquiv.one_apply]
  map_mul' g h := by
    ext x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [map_mul, Ideal.quotientEquivAlg_mk, AlgEquiv.coe_restrictScalars,
      AlgEquiv.mul_apply]

variable {k V : Type u} [CommRing k] [Algebra k R] [Algebra k B] [IsScalarTower k R B]
  [AddCommGroup V] [Module k V]

/-- The vector bundle `V = P ×_{ᴸG} V` on `Op_{ᴸG}(D)` associated to the canonical bundle
`P = F|_{t = 0}` and `V ∈ Rep(ᴸG)`, by its `Fun(Op)`-module of sections. Here `F` is any input
family over any base `Spec R` (the universal oper is not constructed) and `ρ` any representation
of the abstract group.
See more: frenkel-langlands-loop-groups, §10.3.6, unnumbered, p. 330.
Catalogue: rt-con-associated-vector-bundle. -/
noncomputable def restrictZeroAssociated (σ : G →* (B ≃ₐ[PowerSeries R] B))
    (ρ : Representation k G V) : Submodule R (closedPointRestriction R B ⊗[k] V) :=
  associatedModule (restrictZero σ) ρ

variable {Z : Type u} [CommRing Z]

/-- The module `V_{Op^reg}` over `Fun(Op^reg)` associated to `P` via `V ∈ Rep(Ǧ)`, transferred to
`Spec Z^reg` along an isomorphism `e : Z^reg ≃ Fun(Op^reg)` (Theorem 5.1.1): `V_{Z^reg}`, the same
module with `z` acting as `e z`. `ρ` is any representation of the abstract group.
See more: frenkel-gaitsgory-local-geometric-langlands, §8.3, prose.
Catalogue: rt-con-module-v-op-reg-v-rep-transfer-spec. -/
noncomputable def transferAssociated (e : Z ≃+* R) (σ : G →* (B ≃ₐ[PowerSeries R] B))
    (ρ : Representation k G V) : ModuleCat.{u} Z :=
  (ModuleCat.restrictScalars e.toRingHom).obj (ModuleCat.of R (restrictZeroAssociated σ ρ))

variable (B) in
/-- `O(P_{Ǧ,Z^reg})`: the ring `O(F)/t O(F)` of the canonical bundle, a `Z`-algebra through
`e : Z^reg ≃ Fun(Op^reg)`.
See more: frenkel-gaitsgory-local-geometric-langlands, §8.3, prose.
Catalogue: rt-con-module-v-op-reg-v-rep-transfer-spec. -/
def TransferFibre (_e : Z ≃+* R) : Type u := closedPointRestriction R B

/-- The ring structure of `TransferFibre` (plumbing).
See more: frenkel-gaitsgory-local-geometric-langlands, §8.3, prose.
Catalogue: rt-con-module-v-op-reg-v-rep-transfer-spec. -/
instance (e : Z ≃+* R) : CommRing (TransferFibre B e) :=
  inferInstanceAs (CommRing (closedPointRestriction R B))

/-- The `Z`-algebra structure of `TransferFibre` through `e`.
See more: frenkel-gaitsgory-local-geometric-langlands, §8.3, prose.
Catalogue: rt-con-module-v-op-reg-v-rep-transfer-spec. -/
instance (e : Z ≃+* R) : Algebra Z (TransferFibre B e) :=
  ((algebraMap R (closedPointRestriction R B)).comp e.toRingHom).toAlgebra

/-- The principal bundle `P_{Ǧ,Z^reg}`: `P = F|_{t = 0}` with the action `restrictZero σ`, viewed
over `Spec Z^reg` through `e` (`g` acts `Z`-linearly, as it acts `R`-linearly).
See more: frenkel-gaitsgory-local-geometric-langlands, §8.3, prose.
Catalogue: rt-con-module-v-op-reg-v-rep-transfer-spec. -/
noncomputable def transferTorsor (e : Z ≃+* R) (σ : G →* (B ≃ₐ[PowerSeries R] B)) :
    G →* (TransferFibre B e ≃ₐ[Z] TransferFibre B e) where
  toFun g := { (restrictZero σ g).toRingEquiv with
    commutes' := fun z => (restrictZero σ g).commutes (e z) }
  map_one' := AlgEquiv.ext fun x => DFunLike.congr_fun (map_one (restrictZero σ)) x
  map_mul' g h := AlgEquiv.ext fun x => DFunLike.congr_fun (map_mul (restrictZero σ) g h) x

variable (k) in
/-- The Lie algebra of the Lie algebroid `isom_{Z^reg}`: the Atiyah pairs `(D, δ)` of
`P = F|_{t = 0}` with the action `restrictZero σ` (the carrier of `atiyahAlgebra` of
`…Torsor.Connection`: `D` a `G`-equivariant `k`-derivation of `O(P)` lifting the `k`-derivation
`δ` of `Fun(Op^reg)`) as a Lie subalgebra of `Derivation k O(P) O(P) × Derivation k R R` under
the componentwise commutator `⁅(D, δ), (D', δ')⁆ = (⁅D, D'⁆, ⁅δ, δ'⁆)`, which preserves the
`G`-equivariance of `D` and `D ∘ π^* = π^* ∘ δ`. With the `R`-module structure of `atiyahAlgebra`
and the anchor action `⁅(D, δ), r⁆ = δ r` it is a `LieRinehartAlgebra k R` (below). It is the
source's object when `G` acts through dense points.
See more: frenkel-gaitsgory-local-geometric-langlands, §8.3, prose.
Catalogue: rt-con-module-v-op-reg-v-rep-transfer-spec. -/
noncomputable def transferAtiyahLie (σ : G →* (B ≃ₐ[PowerSeries R] B)) :
    LieSubalgebra k (Derivation k (closedPointRestriction R B) (closedPointRestriction R B) ×
      Derivation k R R) :=
  letI : MulSemiringAction G (closedPointRestriction R B) :=
    MulSemiringAction.compHom _ (restrictZero σ)
  haveI : SMulCommClass G R (closedPointRestriction R B) :=
    ⟨fun g r x => (restrictZero σ g).toLinearMap.map_smul r x⟩
  { (atiyahAlgebra G k R (closedPointRestriction R B)).restrictScalars k with
    lie_mem' := by
      rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
      refine ⟨fun g b => ?_, fun a => ?_⟩
      · rw [LieAlgebra.Prod.bracket_apply, Derivation.commutator_apply,
          Derivation.commutator_apply, hq g b, hp g, hp g b, hq g]
        exact (smul_sub g _ _).symm
      · rw [LieAlgebra.Prod.bracket_apply, Derivation.commutator_apply,
          Derivation.commutator_apply, hq' a, hp', hp' a, hq', map_sub] }

/-- The `Fun(Op^reg)`-module structure of `isom_{Z^reg}`: that of `atiyahAlgebra`,
`r • (D, δ) = (r D, r δ)`.
See more: frenkel-gaitsgory-local-geometric-langlands, §8.3, prose.
Catalogue: rt-con-module-v-op-reg-v-rep-transfer-spec. -/
noncomputable instance (σ : G →* (B ≃ₐ[PowerSeries R] B)) : Module R (transferAtiyahLie k σ) :=
  letI : MulSemiringAction G (closedPointRestriction R B) :=
    MulSemiringAction.compHom _ (restrictZero σ)
  haveI : SMulCommClass G R (closedPointRestriction R B) :=
    ⟨fun g r x => (restrictZero σ g).toLinearMap.map_smul r x⟩
  inferInstanceAs (Module R (atiyahAlgebra G k R (closedPointRestriction R B)))

/-- The anchor action of `isom_{Z^reg}` on functions on the base, `⁅(D, δ), r⁆ = δ r`.
See more: frenkel-gaitsgory-local-geometric-langlands, §8.3, prose.
Catalogue: rt-con-module-v-op-reg-v-rep-transfer-spec. -/
instance (σ : G →* (B ≃ₐ[PowerSeries R] B)) : LieRingModule (transferAtiyahLie k σ) R where
  bracket x r := x.1.2 r
  add_lie _ _ _ := rfl
  lie_add x r s := x.1.2.map_add r s
  leibniz_lie x y r := by
    change x.1.2 (y.1.2 r) = ⁅x.1.2, y.1.2⁆ r + y.1.2 (x.1.2 r)
    rw [Derivation.commutator_apply, sub_add_cancel]

/-- `isom_{Z^reg}` is a Lie–Rinehart ring over `Fun(Op^reg)`: the Leibniz rule
`⁅x, r • y⁆ = r • ⁅x, y⁆ + ⁅x, r⁆ • y` holds on the first component because `D` lifts `δ`,
`D (π^* r) = π^* (δ r)`.
See more: frenkel-gaitsgory-local-geometric-langlands, §8.3, prose.
Catalogue: rt-con-module-v-op-reg-v-rep-transfer-spec. -/
instance (σ : G →* (B ≃ₐ[PowerSeries R] B)) : LieRinehartRing R (transferAtiyahLie k σ) where
  lie_smul_eq_mul' _ _ _ := rfl
  leibniz_mul_right' x a b := by
    change x.1.2 (a * b) = a • x.1.2 b + x.1.2 a * b
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
  leibniz_smul_right' x y a := by
    refine Subtype.ext (Prod.ext (Derivation.ext fun b => ?_) ?_)
    · change x.1.1 (a • y.1.1 b) - a • y.1.1 (x.1.1 b) =
        a • (x.1.1 (y.1.1 b) - y.1.1 (x.1.1 b)) + x.1.2 a • y.1.1 b
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
        Derivation.leibniz, x.2.2 a, smul_eq_mul, smul_eq_mul, mul_sub]
      ring
    · exact LieRinehartRing.leibniz_smul_right x.1.2 y.1.2 a

/-- The Lie algebroid `isom_{Z^reg}` on `Spec Fun(Op^reg)`: `transferAtiyahLie k σ` is a
Lie–Rinehart `k`-algebra over `R = Fun(Op^reg)` (Mathlib's `LieRinehartAlgebra`), with anchor
`LieRinehartAlgebra.anchor k R (transferAtiyahLie k σ)`, `(D, δ) ↦ δ`.
See more: frenkel-gaitsgory-local-geometric-langlands, §8.3, prose.
Catalogue: rt-con-module-v-op-reg-v-rep-transfer-spec. -/
instance (σ : G →* (B ≃ₐ[PowerSeries R] B)) : LieRinehartAlgebra k R (transferAtiyahLie k σ) where
  smul_assoc c r x := Subtype.ext (Prod.ext (smul_assoc c r x.1.1) (smul_assoc c r x.1.2))
  smul_lie _ _ _ := rfl
  lie_smul c x r := x.1.2.map_smul c r

variable (k) in
/-- The underlying `Z^reg`-module of the Lie algebroid `isom_{Z^reg}`: the Lie–Rinehart algebra
`transferAtiyahLie k σ` over `Fun(Op^reg)`, transferred to a `Z^reg`-module by restriction of
scalars along `e` (`z` acts as `e z`). Its anchor is `transferAnchor`, its bracket that of
`transferAtiyahLie k σ` (`k`-bilinear, not `Z`-bilinear).
See more: frenkel-gaitsgory-local-geometric-langlands, §8.3, prose.
Catalogue: rt-con-module-v-op-reg-v-rep-transfer-spec. -/
noncomputable def transferAtiyah (e : Z ≃+* R) (σ : G →* (B ≃ₐ[PowerSeries R] B)) :
    ModuleCat.{u} Z :=
  (ModuleCat.restrictScalars e.toRingHom).obj (ModuleCat.of R (transferAtiyahLie k σ))

variable (k) in
/-- The anchor of the Lie algebroid `isom_{Z^reg}`, `(D, δ) ↦ δ`: Mathlib's
`LieRinehartAlgebra.anchor k R (transferAtiyahLie k σ)` read through `e`, a `Z`-linear map from
`transferAtiyah k e σ` to the derivations `Derivation k R R` of `Fun(Op^reg)`, viewed as a
`Z^reg`-module through `e`.
See more: frenkel-gaitsgory-local-geometric-langlands, §8.3, prose.
Catalogue: rt-con-module-v-op-reg-v-rep-transfer-spec. -/
noncomputable def transferAnchor (e : Z ≃+* R) (σ : G →* (B ≃ₐ[PowerSeries R] B)) :
    transferAtiyah k e σ ⟶
      (ModuleCat.restrictScalars e.toRingHom).obj (ModuleCat.of R (Derivation k R R)) :=
  (ModuleCat.restrictScalars e.toRingHom).map
    (ModuleCat.ofHom (LieRinehartAlgebra.anchor k R (transferAtiyahLie k σ)).toLinearMap')

end Opers

end AlgebraicGeometry.PrincipalBundle

namespace Subgroup

variable {G Γ : Type*} [Group G] [Group Γ]

/-- Associated pairs `(P₁, σ_{M₁})`, `(P₂, σ_{M₂})`: parabolics `P_i` with unipotent radicals
`U_i` and local systems `σ_i : Γ →* M_i = P_i/U_i`. They are associated if for some `g` (the
orbit of `(P₁, g P₂ g⁻¹)`) the relation `x ↦ (x U₁, (g⁻¹ x g) U₂)` on `P₁ ∩ g P₂ g⁻¹` is the graph
of a bijection `φ : M₁ ≃ M₂` (both maps onto `M_i`, with equal kernels) and `φ ∘ σ₁` is
conjugate to `σ₂`.
See more: agkrrv-restricted-variation, §3.6.2, unnumbered.
Catalogue: rt-def-associated-pairs. -/
def IsAssociatedPair (P₁ P₂ : Subgroup G) (U₁ : Subgroup P₁) (U₂ : Subgroup P₂) [U₁.Normal]
    [U₂.Normal] (σ₁ : Γ →* P₁ ⧸ U₁) (σ₂ : Γ →* P₂ ⧸ U₂) : Prop :=
  ∃ g : G, (∀ a, ∃! b, ∃ (x : P₁) (y : P₂), (x : G) = g * y * g⁻¹ ∧ (x : P₁ ⧸ U₁) = a ∧
      (y : P₂ ⧸ U₂) = b) ∧
    (∀ b, ∃! a, ∃ (x : P₁) (y : P₂), (x : G) = g * y * g⁻¹ ∧ (x : P₁ ⧸ U₁) = a ∧
      (y : P₂ ⧸ U₂) = b) ∧
    ∃ m : P₂ ⧸ U₂, ∀ γ : Γ, ∃ (x : P₁) (y : P₂), (x : G) = g * y * g⁻¹ ∧
      (x : P₁ ⧸ U₁) = σ₁ γ ∧ (y : P₂ ⧸ U₂) = m * σ₂ γ * m⁻¹

end Subgroup
