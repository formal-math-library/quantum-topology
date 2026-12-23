import Canon.CategoryTheory.Monoidal.Fusion.Examples.Bimodule
import Canon.CategoryTheory.Monoidal.Fusion.Examples.Sanity
import Mathlib.Algebra.DualNumber

universe u

open CategoryTheory Limits MonoidalCategory

namespace AlgCat

variable (k A : Type) [Field k] [Ring A] [Algebra k A] in
/-- Agreement with the carrier: the abelian structure on `AlgCat.FDBimodules k A` built here has
the hub's additive structure on the full subcategory of finite-dimensional bimodules. -/
theorem abelian_agree : (FDBimodules.abelian k A).toPreadditive =
    (inferInstance : Preadditive (FDBimodules k A)) := rfl

/-- No finiteness hypothesis on `A`: the finite-dimensional bimodules over the
infinite-dimensional algebra `k[X]` form an abelian category. -/
theorem nonempty_abelian_polynomial (k : Type) [Field k] :
    Nonempty (Abelian (FDBimodules k (Polynomial k))) :=
  ⟨inferInstance⟩

/-- A finite-dimensional bimodule is a zero object exactly when its underlying space is zero. -/
theorem FDBimodules.isZero_iff_isZero_X (k A : Type) [Field k] [Ring A] [Algebra k A]
    (X : FDBimodules k A) : IsZero X ↔ IsZero X.obj.X := by
  refine ⟨fun h => (IsZero.iff_id_eq_zero _).2
    (congrArg (fun f => f.hom.hom) ((IsZero.iff_id_eq_zero _).1 h)), fun hX => ?_⟩
  rw [IsZero.iff_id_eq_zero]
  exact ObjectProperty.hom_ext _ (Bimod.hom_ext _ _ (hX.eq_of_src _ _))

section OneBlock

variable (k : Type u) [Field k]

open scoped TensorProduct in
/-- On `k`-`k`-bimodules the two maps coequalized by `⊗_k` agree (both actions are scalar
multiplication), so `X ⊗_k Y ⟶ X ⊗_A Y` is an isomorphism. -/
theorem FDBimodules.whiskerRight_actRight_self (X Y : FDBimodules k k) :
    X.obj.actRight ▷ Y.obj.X = (α_ _ _ _).hom ≫ X.obj.X ◁ Y.obj.actLeft :=
  ModuleCat.MonoidalCategory.tensor_ext₃' fun (x : X.obj.X) (c : k) (y : Y.obj.X) => by
    change X.obj.actRight.hom (x ⊗ₜ c) ⊗ₜ y = x ⊗ₜ Y.obj.actLeft.hom (c ⊗ₜ y)
    rw [Bimodules.actRight_apply_self, Bimodules.actLeft_apply_self, TensorProduct.smul_tmul]

/-- The forgetful functor `AlgCat.FDBimodules k k ⥤ FGModuleCat k` is lax monoidal, with
`ε` the unit of `k` and `μ` the projection `X ⊗_k Y ⟶ X ⊗_A Y` onto the coequalizer. -/
noncomputable instance : (FDBimodules.forgetSelf k).LaxMonoidal where
  ε := ObjectProperty.homMk
    (MonObj.one (X := (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k k)).X))
  μ X Y := ObjectProperty.homMk (coequalizer.π _ _)
  μ_natural_left {X Y} f Z := ObjectProperty.hom_ext _ <| by
    change f.hom.hom ▷ Z.obj.X ≫ coequalizer.π _ _ = coequalizer.π _ _ ≫ colimMap _
    erw [ι_colimMap, parallelPairHom_app_one]
  μ_natural_right {X Y} Z f := ObjectProperty.hom_ext _ <| by
    change Z.obj.X ◁ f.hom.hom ≫ coequalizer.π _ _ = coequalizer.π _ _ ≫ colimMap _
    erw [ι_colimMap, parallelPairHom_app_one]
  associativity X Y Z := ObjectProperty.hom_ext _ <| by
    change (coequalizer.π _ _ ▷ Z.obj.X) ≫ coequalizer.π _ _ ≫ Bimod.AssociatorBimod.hom _ _ _ =
      (α_ _ _ _).hom ≫ X.obj.X ◁ coequalizer.π _ _ ≫ coequalizer.π _ _
    exact (whisker_eq _ (coequalizer.π_desc _ _)).trans
      (π_tensor_id_preserves_coequalizer_inv_desc _ _ _ _)
  left_unitality X := ObjectProperty.hom_ext _
    ((whisker_eq _ (coequalizer.π_desc _ _)).trans X.obj.one_actLeft).symm
  right_unitality X := ObjectProperty.hom_ext _
    ((whisker_eq _ (coequalizer.π_desc _ _)).trans X.obj.actRight_one).symm

/-- The tensorator of `AlgCat.FDBimodules.forgetSelf` is an isomorphism. -/
instance (X Y : FDBimodules k k) :
    IsIso (Functor.LaxMonoidal.μ (FDBimodules.forgetSelf k) X Y) := by
  have : ∀ {P Q : ModuleCat.{u} k} (f g : P ⟶ Q), f = g → IsIso (coequalizer.π f g) := by
    rintro _ _ f _ rfl; infer_instance
  have : IsIso ((ModuleCat.isFG k).ι.map (Functor.LaxMonoidal.μ (FDBimodules.forgetSelf k) X Y)) :=
    this _ _ (FDBimodules.whiskerRight_actRight_self k X Y)
  exact isIso_of_reflects_iso _ (ModuleCat.isFG k).ι

/-- The unit map of `AlgCat.FDBimodules.forgetSelf` is an isomorphism. -/
instance : IsIso (Functor.LaxMonoidal.ε (FDBimodules.forgetSelf k)) := by
  have : IsIso (MonObj.one (X := (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj
      (AlgCat.of k k)).X)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun a b h => h, fun a => ⟨a, rfl⟩⟩
  have : IsIso ((ModuleCat.isFG k).ι.map (Functor.LaxMonoidal.ε (FDBimodules.forgetSelf k))) :=
    this
  exact isIso_of_reflects_iso _ (ModuleCat.isFG k).ι

/-- Test (a single simple block, `A = k`): finite-dimensional `k`-`k`-bimodules with `⊗_A` are
finite-dimensional vector spaces with `⊗_k`, as monoidal categories: there is an equivalence
`AlgCat.FDBimodules k k ⥤ FGModuleCat k` carrying a (strong) monoidal structure. -/
theorem FDBimodules.exists_monoidal_equivalence_self :
    ∃ F : FDBimodules k k ⥤ FGModuleCat.{u} k, F.IsEquivalence ∧ Nonempty F.Monoidal :=
  ⟨FDBimodules.forgetSelf k, { }, ⟨Functor.Monoidal.ofLaxMonoidal _⟩⟩

end OneBlock

section Rigid

open AlgCat.Bimodules

/-- Generality (non-commutative `A`): the finite-dimensional bimodules over the semisimple,
non-commutative matrix algebra `M₂(k)` form a rigid category. -/
theorem FDBimodules.nonempty_rigidCategory_matrix (k : Type u) [Field k] [IsAlgClosed k] :
    Nonempty (RigidCategory (FDBimodules k (Matrix (Fin 2) (Fin 2) k))) :=
  ⟨FDBimodules.rigidCategory k _⟩

/-- The dual (at `A = k`): the right dual of a finite-dimensional `k`-`k`-bimodule `X` is the
dual space `Hom_k(X, k)`, each element being its underlying functional. -/
theorem FDBimodules.exists_linearEquiv_dual_rightDual_self (k : Type u) [Field k]
    [IsAlgClosed k] (X : FDBimodules k k) :
    ∃ e : (Xᘁ).obj.X ≃ₗ[k] Module.Dual k X.obj.X, ∀ f m, e f m = f.1 m := by
  refine ⟨{ toFun := fun f => f.1
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun g => ⟨g, fun m a => ?_⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }, fun _ _ => rfl⟩
  have h : rsmul X.obj m a = a • m := by
    conv_lhs => rw [← mul_one a, ← smul_eq_mul, smul_rsmul, rsmul_one]
  rw [h, map_smul, smul_eq_mul, mul_comm]

end Rigid

end AlgCat

namespace Bimod

variable {k : Type u} [Field k]

/-- `A`-`B` bimodules over two different monoids in `k`-vector spaces form an abelian category. -/
theorem nonempty_abelian (A B : Mon (ModuleCat.{u} k)) : Nonempty (Abelian (Bimod A B)) :=
  ⟨inferInstance⟩

/-- Degenerate case: the zero bimodule is a zero object of `Bimod A B`. -/
theorem isZero_zeroBimod (A B : Mon (ModuleCat.{u} k)) : IsZero (zeroBimod A B) :=
  (IsZero.iff_id_eq_zero _).2 (Bimod.hom_ext _ _ ((isZero_zero _).eq_of_src _ _))

/-- A monomorphism of bimodules is injective on underlying vector spaces: kernels are computed
in `k`-vector spaces. -/
theorem injective_of_mono {A B : Mon (ModuleCat.{u} k)} {M N : Bimod A B} (f : M ⟶ N) [Mono f] :
    Function.Injective f.hom.hom := by
  have h0 : kernelι f = 0 := zero_of_comp_mono f (Bimod.hom_ext _ _ (kernel.condition f.hom))
  have hm : Mono f.hom := Preadditive.mono_of_kernel_zero (congrArg Hom.hom h0)
  exact (ModuleCat.mono_iff_injective _).1 hm

end Bimod

section DualNumber

open scoped TensorProduct DualNumber

namespace AlgCat.Bimodules

open TrivSqZeroExt

variable (k : Type u) [Field k]

/-- `k` as a `k[ε]`-bimodule, `ε` acting by `0` on both sides. -/
noncomputable def dualNumberResidue : AlgCat.Bimodules k k[ε] where
  X := ModuleCat.of k k
  actLeft := ModuleCat.ofHom <| TensorProduct.lift <|
    LinearMap.mul k k ∘ₗ (fstHom k k k).toLinearMap
  actRight := ModuleCat.ofHom <| TensorProduct.lift <|
    ((LinearMap.mul k k).flip ∘ₗ (fstHom k k k).toLinearMap).flip
  one_actLeft := ModuleCat.MonoidalCategory.tensor_ext fun (c : k) (d : k) => by
    change fst (algebraMap k k[ε] c) * d = c * d
    rfl
  left_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun (a b : k[ε]) (d : k) => by
    change fst (a * b) * d = fst a * (fst b * d)
    simp only [fst_mul, mul_assoc]
  actRight_one := ModuleCat.MonoidalCategory.tensor_ext fun (d : k) (c : k) => by
    change d * fst (algebraMap k k[ε] c) = c * d
    exact mul_comm d c
  right_assoc := ModuleCat.MonoidalCategory.tensor_ext₃ fun (d : k) (a b : k[ε]) => by
    change d * fst (a * b) = d * fst a * fst b
    simp only [fst_mul, mul_assoc]
  middle_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun (a : k[ε]) (d : k) (b : k[ε]) => by
    change fst a * d * fst b = fst a * (d * fst b)
    simp only [mul_assoc]

/-- The inclusion `k ≅ (ε) ↪ k[ε]`, `c ↦ c ε`, a map of bimodules. -/
noncomputable def dualNumberResidueι : dualNumberResidue k ⟶ 𝟙_ (AlgCat.Bimodules k k[ε]) :=
  homMk ((LinearMap.id : k →ₗ[k] k).smulRight (ofA (ε : k[ε])))
    (fun a (d : k) => by
      change (fst a * d) • (ε : k[ε]) = a * (d • ε)
      ext <;> simp only [mul_comm, fst_smul, snd_smul, DualNumber.fst_eps, DualNumber.snd_eps,
        smul_eq_mul, zero_mul, one_mul, Algebra.mul_smul_comm, fst_mul, snd_mul, mul_zero,
        MulOpposite.op_zero, zero_smul, add_zero])
    (fun a (d : k) => by
      change (d * fst a) • (ε : k[ε]) = (d • ε) * a
      ext <;> simp only [mul_comm, fst_smul, snd_smul, DualNumber.fst_eps, DualNumber.snd_eps,
        smul_eq_mul, zero_mul, one_mul, Algebra.mul_smul_comm, fst_mul, snd_mul, mul_zero,
        MulOpposite.op_zero, zero_smul, add_zero])

/-- Multiplication on `k`, as a bilinear map on the residue bimodule. -/
noncomputable def dualNumberResidueMulₗ :
    (dualNumberResidue k).X →ₗ[k] (dualNumberResidue k).X →ₗ[k] (dualNumberResidue k).X :=
  LinearMap.mul k k

/-- Multiplication on `k` is balanced over `k[ε]`. -/
theorem dualNumberResidueMulₗ_balanced (m : (dualNumberResidue k).X) (a : k[ε])
    (n : (dualNumberResidue k).X) :
    dualNumberResidueMulₗ k (rsmul _ m a) n = dualNumberResidueMulₗ k m (lsmul _ a n) :=
  mul_assoc (show k from m) (fst a) (show k from n)

/-- Multiplication `k ⊗_{k[ε]} k → k`, a map of bimodules. -/
noncomputable def dualNumberResidueMul :
    dualNumberResidue k ⊗ dualNumberResidue k ⟶ dualNumberResidue k :=
  tensorHomMk (tensorDesc (dualNumberResidueMulₗ k) (dualNumberResidueMulₗ_balanced k))
    (fun a c d => by
      rw [tensorDesc_tmul, tensorDesc_tmul]
      exact mul_assoc (fst a) (show k from c) (show k from d))
    (fun a c d => by
      rw [tensorDesc_tmul, tensorDesc_tmul]
      exact (mul_assoc (show k from c) (show k from d) (fst a)).symm)

/-- The multiplication map `k ⊗_{k[ε]} k → k` sends `c ⊗ d` to `c d`. -/
theorem dualNumberResidueMul_tmul (c d : k) :
    (dualNumberResidueMul k).hom.hom (tmul _ _ (c : (dualNumberResidue k).X) d) = c * d :=
  tensorDesc_tmul _ (dualNumberResidueMulₗ_balanced k) c d

end AlgCat.Bimodules

namespace AlgCat.FDBimodules

open AlgCat.Bimodules TrivSqZeroExt

/-- Exclusion (semisimplicity is needed): over the dual numbers `k[ε] = k[x]/(x²)`, which are
finite-dimensional but not semisimple, finite-dimensional bimodules are not right rigid: if
`M = k` (with `ε` acting by `0`) had a right dual, `M ⊗_{k[ε]} -` would be a right adjoint and
preserve the mono `M ≅ (ε) ↪ k[ε]`, but `M ⊗ (M ↪ k[ε])` is zero while `M ⊗ M ≅ k ≠ 0`. -/
theorem isEmpty_rightRigidCategory_dualNumber (k : Type u) [Field k]
    [FiniteDimensional k k[ε]] : IsEmpty (RightRigidCategory (FDBimodules k k[ε])) := by
  refine ⟨fun R => ?_⟩
  let K : FDBimodules k k[ε] := ⟨dualNumberResidue k, inferInstanceAs (Module.Finite k k)⟩
  let ι : K ⟶ 𝟙_ (FDBimodules k k[ε]) := ObjectProperty.homMk (dualNumberResidueι k)
  have hι : Mono ι := ⟨fun {Z} g h H => by
    refine ObjectProperty.hom_ext _ (AlgCat.Bimodules.hom_ext fun z => ?_)
    have e := congrArg (fun φ => snd (toA (φ.hom.hom.hom z))) H
    have e' : (show k from g.hom.hom.hom z) * 1 = (show k from h.hom.hom.hom z) * 1 := e
    rwa [mul_one, mul_one] at e'⟩
  let _ := R
  have : (tensorLeft K).IsRightAdjoint := (tensorLeftAdjunction K Kᘁ).isRightAdjoint
  have hm : Mono (K ◁ ι) := (tensorLeft K).map_mono ι
  have h0 : K ◁ ι = 0 := by
    refine ObjectProperty.hom_ext _ (tensor_bimod_hom_ext fun c d => ?_)
    refine Eq.trans (b := (0 : ↑(K.obj ⊗ 𝟙_ (AlgCat.Bimodules k k[ε])).X)) ?_ rfl
    change (dualNumberResidue k ◁ dualNumberResidueι k).hom.hom (tmul _ _ c d) = 0
    rw [whiskerLeft_tmul]
    have e : (dualNumberResidueι k).hom.hom d =
        lsmul (𝟙_ _) (ε : k[ε]) (ofA (algebraMap k k[ε] (show k from d))) := by
      rw [lsmul_unit, toA_ofA, ← Algebra.commutes, ← Algebra.smul_def]
      rfl
    have e2 : rsmul (dualNumberResidue k) c (ε : k[ε]) = 0 := by
      change (show k from c) * fst (ε : k[ε]) = 0
      rw [DualNumber.fst_eps]
      exact mul_zero (show k from c)
    rw [e, ← rsmul_tmul, e2]
    exact LinearMap.map_zero₂ (tmulₗ _ _) _
  rw [h0] at hm
  have hZ : IsZero (K ⊗ K) := IsZero.of_mono_zero (K ⊗ K) (K ⊗ 𝟙_ (FDBimodules k k[ε]))
  have hμ := hZ.eq_of_src (ObjectProperty.homMk (dualNumberResidueMul k) : K ⊗ K ⟶ K) 0
  have h1 : (dualNumberResidueMul k).hom.hom (tmul _ _ (1 : k) (1 : k)) = 0 :=
    congrArg (fun φ : K ⊗ K ⟶ K => φ.hom.hom.hom
      (tmul (dualNumberResidue k) (dualNumberResidue k) (1 : k) (1 : k))) hμ
  have h2 : (1 : k) = 0 :=
    (one_mul (1 : k)).symm.trans ((dualNumberResidueMul_tmul k 1 1).symm.trans h1)
  exact one_ne_zero h2

end AlgCat.FDBimodules

end DualNumber
