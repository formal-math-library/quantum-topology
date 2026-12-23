import Canon.CategoryTheory.Monoidal.Fusion.Instances
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

universe u u' v

namespace CategoryTheory.FusionInstancesSanity

open MonoidalCategory Limits

attribute [local instance] Abelian.hasFiniteBiproducts

section Vec

variable (k : Type u) [Field k]

/-- `Vec_k` is rigid: right duals, and left duals through the braiding. -/
noncomputable instance rigidVec : RigidCategory (FGModuleCat.{u} k) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

variable {k}

/-- `Hom(𝟙, W) ≃ W` in `Vec`, `f ↦ f 1`. -/
def homUnitEquiv (W : FGModuleCat.{u} k) :
    (𝟙_ (FGModuleCat.{u} k) ⟶ W) ≃ₗ[k] W where
  toFun f := f.hom.hom 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := FGModuleCat.ofHom (LinearMap.toSpanSingleton k W w)
  left_inv _ := FGModuleCat.hom_ext (LinearMap.ext_ring (one_smul k _))
  right_inv w := one_smul k w

/-- `Hom(X, ⨁ S) ≃ Π i, Hom(X, S i)` as `k`-modules. -/
noncomputable def homBiproductEquiv {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [HasFiniteBiproducts C] {n : ℕ} (X : C) (S : Fin n → C) :
    (X ⟶ ⨁ S) ≃ₗ[k] ((i : Fin n) → (X ⟶ S i)) where
  toFun g i := g ≫ biproduct.π S i
  map_add' f g := by funext i; exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' c f := by funext i; exact Linear.smul_comp _ _ _ _ _ _
  invFun h := biproduct.lift h
  left_inv g := biproduct.hom_ext _ _ fun i => by simp only [biproduct.lift_π]
  right_inv h := by funext i; simp only [biproduct.lift_π]

/-- A monomorphism of `Vec` is injective. -/
theorem injective_of_mono' {X Y : FGModuleCat.{u} k} (f : Y ⟶ X) [Mono f] :
    Function.Injective f.hom.hom := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro y hy
  let ι : FGModuleCat.of k (LinearMap.ker f.hom.hom) ⟶ Y :=
    FGModuleCat.ofHom (LinearMap.ker f.hom.hom).subtype
  have h : ι ≫ f = 0 ≫ f := by
    ext z
    simp only [ι, Limits.zero_comp]
    exact z.2
  exact congrArg (fun g => g.hom.hom ⟨y, hy⟩) ((cancel_mono f).1 h)

/-- The unit `k` of `Vec` is simple. -/
instance simple_unit : Simple (𝟙_ (FGModuleCat.{u} k)) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h
      subst h
      have h1 := IsIso.inv_hom_id (0 : Y ⟶ 𝟙_ (FGModuleCat.{u} k))
      rw [Limits.comp_zero] at h1
      exact one_ne_zero (α := k) (congrArg (fun g => g.hom.hom (1 : k)) h1.symm)
    · intro hf
      have hs : Function.Surjective f.hom.hom := by
        obtain ⟨y, hy⟩ : ∃ y, f.hom.hom y ≠ 0 := by
          by_contra! h
          exact hf (by ext y; exact h y)
        intro c
        refine ⟨(f.hom.hom y)⁻¹ • c • y, ?_⟩
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm c, ← mul_assoc,
          inv_mul_cancel₀ hy, one_mul]
      let e := LinearEquiv.ofBijective f.hom.hom ⟨injective_of_mono' f, hs⟩
      exact (e.toFGModuleCatIso).isIso_hom

/-- Every simple object of `Vec` is isomorphic to the unit `k`. -/
theorem nonempty_iso_unit_of_simple (X : FGModuleCat.{u} k) [Simple X] :
    Nonempty (X ≅ 𝟙_ (FGModuleCat.{u} k)) := by
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra! h
    exact id_nonzero X (by ext x; exact h x)
  let f : 𝟙_ (FGModuleCat.{u} k) ⟶ X := FGModuleCat.ofHom (LinearMap.toSpanSingleton k X x)
  have : Mono f := ⟨fun g h hgh => by
    ext y
    exact smul_left_injective k hx (congrArg (fun u => u.hom.hom y) hgh)⟩
  have hf : f ≠ 0 := fun h =>
    hx ((one_smul k x).symm.trans (congrArg (fun u => u.hom.hom (1 : k)) h))
  have := (Simple.mono_isIso_iff_nonzero f).2 hf
  exact ⟨(asIso f).symm⟩

/-- `End(𝟙) ≃ k` in `Vec`. -/
def endUnitEquiv : (𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) ≃ₗ[k] k :=
  homUnitEquiv (𝟙_ (FGModuleCat.{u} k))

/-- `dim ⨁_{i < n} k = n` in `Vec`. -/
theorem finrank_biproduct_unit (n : ℕ) :
    Module.finrank k (⨁ fun _ : Fin n => 𝟙_ (FGModuleCat.{u} k) : FGModuleCat.{u} k) = n := by
  rw [← (homUnitEquiv _).finrank_eq, (homBiproductEquiv (k := k) _ _).finrank_eq,
    (LinearEquiv.piCongrRight fun _ => endUnitEquiv).finrank_eq, Module.finrank_fin_fun]

variable (k) in
/-- `dim k = 1` for the unit of `Vec`. -/
theorem finrank_unit : Module.finrank k (𝟙_ (FGModuleCat.{u} k)) = 1 :=
  (homUnitEquiv (𝟙_ (FGModuleCat.{u} k))).finrank_eq.symm.trans
    (endUnitEquiv.finrank_eq.trans (Module.finrank_self k))

/-- `Vec_k` is a fusion category. -/
instance isFusionVec : IsFusionCategory k (FGModuleCat.{u} k) where
  finiteDimensional_hom _ _ := inferInstance
  exists_iso_biproduct_simple X := by
    refine ⟨Module.finrank k X, fun _ => 𝟙_ _, fun _ => inferInstance, ⟨?_⟩⟩
    exact (LinearEquiv.ofFinrankEq X _
      (finrank_biproduct_unit (Module.finrank k X)).symm).toFGModuleCatIso
  exists_simple_representatives :=
    ⟨1, fun _ => 𝟙_ _, fun X _ => ⟨0, nonempty_iso_unit_of_simple X⟩⟩
  finrank_end_tensorUnit := endUnitEquiv.finrank_eq.trans (Module.finrank_self k)

variable (k) in
/-- The identity of `𝟙_ Vec` is a primitive idempotent of `End(𝟙) ≅ k` (a field has no zero
divisors). -/
theorem one_isPrimitiveIdempotentElem :
    IsPrimitiveIdempotentElem (1 : End (𝟙_ (FGModuleCat.{u} k))) where
  isIdempotentElem := IsIdempotentElem.one
  ne_zero h := by
    have h1 : endUnitEquiv (1 : End (𝟙_ (FGModuleCat.{u} k))) = 1 := rfl
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  eq_zero_or_eq_zero f g _ _ hfg _ _ := by
    have hmul : endUnitEquiv (f * g) = endUnitEquiv g * endUnitEquiv f := by
      calc endUnitEquiv (f * g) = f.hom.hom (endUnitEquiv g • (1 : k)) := by
            rw [smul_eq_mul, mul_one]; rfl
        _ = endUnitEquiv g * endUnitEquiv f := by rw [map_smul, smul_eq_mul]; rfl
    rw [hfg, map_zero] at hmul
    rcases mul_eq_zero.1 hmul.symm with h | h
    · exact Or.inr (endUnitEquiv.map_eq_zero_iff.1 h)
    · exact Or.inl (endUnitEquiv.map_eq_zero_iff.1 h)

variable (k) in
/-- The objects of `Vec` of dimension at most one. -/
def rankLeOne : ObjectProperty (FGModuleCat.{u} k) := fun V => Module.finrank k V ≤ 1

/-- `Vec_{≤1}` contains `k` and is closed under `⊗` (`dim (V ⊗ W) = dim V · dim W`). -/
instance : (rankLeOne k).IsMonoidal where
  prop_unit := (finrank_unit k).le
  prop_tensor V W hV hW :=
    (Module.finrank_tensorProduct (R := k) (S := k) (M := V) (M' := W)).trans_le
      ((Nat.mul_le_mul hV hW).trans_eq (one_mul 1))

end Vec

section FusionModel

variable (k : Type u) [Field k]

/-- A fusion category is a fusion model of itself through the identity functor. -/
theorem nonempty_fusionModel_self (C : Type u') [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    [IsFusionCategory k C] : Nonempty (FusionModel.{u', u, v, u'} k C) :=
  ⟨{ carrier := C
     functor := 𝟭 C
     exists_iso_biproduct := fun Y =>
       ⟨1, fun _ => Y, ⟨(biproductUniqueIso (fun _ : Fin 1 => Y)).symm⟩⟩ }⟩

/-- `Vec_ℚ` is a fusion model of itself. -/
theorem nonempty_fusionModel_vec :
    Nonempty (FusionModel.{1, 0, 0, 1} ℚ (FGModuleCat.{0} ℚ)) :=
  nonempty_fusionModel_self ℚ (FGModuleCat.{0} ℚ)

/-- Test (nondegenerate, `D ≠ A`): `Vec_ℚ` is a fusion model of `Vec_{≤1}` (closed under `⊗`,
not under `⊕`) through the inclusion, although `ℚ²` is not in its image: every vector space is a
sum of copies of `ℚ`. -/
theorem nonempty_fusionModel_rankLeOne :
    Nonempty (FusionModel.{1, 0, 0, 1} ℚ (rankLeOne.{0} ℚ).FullSubcategory) :=
  ⟨{ carrier := FGModuleCat.{0} ℚ
     functor := (rankLeOne ℚ).ι
     exists_iso_biproduct := fun Y => ⟨Module.finrank ℚ Y, fun _ => ⟨𝟙_ _, (finrank_unit ℚ).le⟩,
       ⟨(LinearEquiv.ofFinrankEq Y _
         (finrank_biproduct_unit (Module.finrank ℚ Y)).symm).toFGModuleCatIso⟩⟩ }⟩

/-- Degenerate case: if the unit of `A` is a zero object (the zero category), `A` has no fusion
model, since `𝟙_D ≅ F 𝟙_A = 0` while `End(𝟙_D) = k`. -/
theorem isEmpty_fusionModel_of_isZero_tensorUnit {A : Type u'} [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] (h : IsZero (𝟙_ A)) :
    IsEmpty (FusionModel.{u', u, v, u'} k A) :=
  ⟨fun M => by
    have hD : IsZero (𝟙_ M.carrier) :=
      (M.functor.map_isZero h).of_iso (Functor.Monoidal.εIso M.functor)
    have hr := IsFusionCategory.finrank_end_tensorUnit (k := k) (C := M.carrier)
    have : Subsingleton (𝟙_ M.carrier ⟶ 𝟙_ M.carrier) := ⟨fun a b => hD.eq_of_src a b⟩
    rw [Module.finrank_zero_of_subsingleton] at hr
    exact zero_ne_one hr⟩

/-- Degenerate case: the zero category `ModuleCat PUnit` has no fusion model over `ℚ`. -/
theorem isEmpty_fusionModel_zero :
    IsEmpty (FusionModel.{1, 0, 0, 1} ℚ (ModuleCat.{0} PUnit.{1})) :=
  isEmpty_fusionModel_of_isZero_tensorUnit ℚ
    (ModuleCat.isZero_iff_subsingleton.2 ⟨fun a b => Subsingleton.elim (α := PUnit.{1}) a b⟩)

/-- Characterisation (`D` is the additive completion): if `A` already has finite biproducts, the
embedding of any fusion model is essentially surjective. -/
theorem essSurj_functor {A : Type u'} [Category.{v} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [HasFiniteBiproducts A] (M : FusionModel.{u', u, v, u'} k A) :
    M.functor.EssSurj where
  mem_essImage Y := by
    obtain ⟨n, a, ⟨e⟩⟩ := M.exists_iso_biproduct Y
    exact ⟨⨁ a, ⟨M.functor.mapBiproduct a ≪≫ e.symm⟩⟩

/-- The definition asks no bilinearity of the tensor product of `A`, and needs none: in a category
with a fusion model the tensor product of morphisms is additive in each argument, because the
embedding into the fusion category is monoidal, additive and faithful. -/
theorem monoidalPreadditive_of_fusionModel {A : Type u'} [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] (M : FusionModel.{u', u, v, u'} k A) :
    MonoidalPreadditive A :=
  monoidalPreadditive_of_faithful M.functor

/-- In a category with a fusion model the tensor product of morphisms is `k`-linear in each
argument: with `monoidalPreadditive_of_fusionModel`, a category with a fusion model is a
`k`-linear monoidal category in the sense of the source. -/
theorem monoidalLinear_of_fusionModel {A : Type u'} [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
    (M : FusionModel.{u', u, v, u'} k A) : MonoidalLinear k A :=
  MonoidalLinear.ofFaithful k M.functor

end FusionModel

section GradedObject

/-- Agreement with `Fusion.Examples`: at `β : Type` its `GradedObject.instPreadditive` is
`GradedObject.preadditiveOfComponents`. -/
theorem instPreadditive_eq_preadditiveOfComponents {β : Type} {D : Type u'} [Category.{v} D]
    [Preadditive D] :
    GradedObject.instPreadditive (C := D) β = GradedObject.preadditiveOfComponents :=
  rfl

/-- Agreement with `Fusion.Examples`: at `β : Type` its `GradedObject.instLinear` is
`GradedObject.linearOfComponents`, for a scalar ring `R` in any universe. -/
theorem instLinear_eq_linearOfComponents {β : Type} {D : Type u'} [Category.{v} D]
    [Preadditive D] {R : Type u} [Semiring R] [Linear R D] :
    GradedObject.instLinear (C := D) β R = GradedObject.linearOfComponents :=
  rfl

/-- Sums of graded maps are degreewise, also for a grading type in a larger universe than the
morphisms (`β : Type 1` over `ModuleCat.{0} ℚ`), where the instance of `Fusion.Examples` does not
apply. -/
theorem gradedObject_add_apply_ulift {X Y : GradedObject (ULift.{1} ℤ) (ModuleCat.{0} ℚ)}
    (f g : X ⟶ Y) (b : ULift.{1} ℤ) : (f + g) b = f b + g b :=
  rfl

/-- Scalar multiples of graded maps are degreewise, with the scalars `ℚ : Type` in another
universe than the grading type `β : Type 1`. -/
theorem gradedObject_smul_apply_ulift {X Y : GradedObject (ULift.{1} ℤ) (ModuleCat.{0} ℚ)}
    (r : ℚ) (f : X ⟶ Y) (b : ULift.{1} ℤ) : (r • f) b = r • f b :=
  rfl

end GradedObject

end CategoryTheory.FusionInstancesSanity
