/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Preadditive/Mat.lean
  Copyright (c) 2021 Kim Morrison. Authors: Kim Morrison
-/
import Canon.AlgebraicTopology.TQFT.ModularObject.ModularStructure
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.Contraction
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for modular structures in `2Vect_k` and anomaly-freeness

The tensor functor `Z(pants)` on pure objects, the twist, the handle and the comparisons of a
modular structure are computed; a modular structure is anomaly-free exactly when the anomaly
`ε† θ ε`, a natural transformation of the sphere functor `Z(cap) ∘ Z(cup)`, is the identity at
every vector space.

Examples: the modular structures `vect p` on `Vect_k`, for `p * p = 1`, over any field `k`; the
modular structure `vect p` is anomaly-free exactly when `p = 1`, so `vect (-1)` is not when
`2 ≠ 0`; the modular structure on the zero category. Non-examples: the data `vect p` for
`p * p ≠ 1`, which extend to no modular structure. No example has more than one simple object, so
every twist in them is the identity.
-/

noncomputable section

universe w u

namespace Bordism.ModularStructureSanity

open CategoryTheory MonoidalCategory Idempotents

section Plumbing

open Limits Idempotents

section General

variable {C : Type*} [Category.{w} C] [Preadditive C] {D : Type*} [Category.{w} D]
  [Preadditive D] [HasFiniteBiproducts D]

attribute [local simp] biproduct.lift_desc in
/-- `Mat_.lift` without the constraint that the target live in the universe of the source. -/
@[simps]
def matLift (F : C ⥤ D) [F.Additive] : Mat_ C ⥤ D where
  obj X := ⨁ fun i => F.obj (X.X i)
  map f := biproduct.matrix fun i j => F.map (f i j)
  map_id X := by
    ext i j
    by_cases h : j = i
    · subst h; simp
    · simp [h]

/-- `matLift F` is additive. -/
instance matLift_additive (F : C ⥤ D) [F.Additive] : (matLift F).Additive where
  map_add {X Y f g} := by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    change (biproduct.ι _ i ≫ biproduct.matrix (fun i j => F.map (f i j + g i j))) ≫
      biproduct.π _ j =
      (biproduct.ι _ i ≫ (biproduct.matrix (fun i j => F.map (f i j)) +
        biproduct.matrix (fun i j => F.map (g i j)))) ≫ biproduct.π _ j
    rw [Category.assoc, Category.assoc, Preadditive.add_comp, Preadditive.comp_add,
      biproduct.matrix_π, biproduct.ι_desc, biproduct.matrix_π, biproduct.ι_desc,
      biproduct.matrix_π, biproduct.ι_desc, F.map_add]

/-- The biproduct over a one-point type. -/
def punitBiprodIso (Z : D) : (⨁ fun _ : PUnit.{1} => Z) ≅ Z where
  hom := biproduct.desc fun _ => 𝟙 Z
  inv := biproduct.lift fun _ => 𝟙 Z
  hom_inv_id := by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    cases i; cases j; simp
  inv_hom_id := by rw [biproduct.lift_desc]; simp

/-- `matLift F` restricts to `F` along the embedding. -/
def matLiftEmbeddingIso (F : C ⥤ D) [F.Additive] : Mat_.embedding C ⋙ matLift F ≅ F :=
  NatIso.ofComponents (fun X => punitBiprodIso (F.obj X)) (fun {X Y} f => by
    change biproduct.matrix (fun _ _ => F.map f) ≫ biproduct.desc (fun _ => 𝟙 (F.obj Y)) =
      biproduct.desc (fun _ => 𝟙 (F.obj X)) ≫ F.map f
    refine biproduct.hom_ext' _ _ fun i => ?_
    cases i
    simp only [biproduct.matrix_desc]
    erw [biproduct.ι_desc, biproduct.ι_desc_assoc, Category.id_comp]
    simp)

/-- `matLift F` is fully faithful when `F` is. -/
def matLiftFullyFaithful (F : C ⥤ D) [F.Additive] (hF : F.FullyFaithful) :
    (matLift F).FullyFaithful where
  preimage {X Y} g := fun i j => hF.preimage
    (biproduct.ι (fun i => F.obj (X.X i)) i ≫ g ≫ biproduct.π (fun j => F.obj (Y.X j)) j)
  map_preimage {X Y} g := by
    change biproduct.matrix _ = _
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    simp only [Category.assoc, biproduct.matrix_π, biproduct.ι_desc,
      Functor.FullyFaithful.map_preimage]
    exact (Category.assoc _ _ _).symm
  preimage_map {X Y} f := by
    funext i j
    apply hF.map_injective
    rw [hF.map_preimage]
    change biproduct.ι _ i ≫ biproduct.matrix (fun i j => F.map (f i j)) ≫ biproduct.π _ j = _
    rw [biproduct.matrix_π, biproduct.ι_desc]

variable (k : Type*) [Field k] [Linear k C] [Linear k D]

/-- `matLift F` is `k`-linear when `F` is. -/
instance matLift_linear (F : C ⥤ D) [F.Additive] [F.Linear k] : (matLift F).Linear k where
  map_smul {X Y} f r := by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    change (biproduct.ι _ i ≫ biproduct.matrix (fun i j => F.map (r • f i j))) ≫
      biproduct.π _ j =
      (biproduct.ι _ i ≫ (r • biproduct.matrix (fun i j => F.map (f i j)))) ≫ biproduct.π _ j
    rw [Category.assoc, Category.assoc, Linear.smul_comp, Linear.comp_smul, biproduct.matrix_π,
      biproduct.ι_desc, biproduct.matrix_π, biproduct.ι_desc, F.map_smul]

end General

section Karoubi

variable {C : Type*} [Category.{w} C] [Preadditive C] {D : Type*} [Category.{w} D]
  [Preadditive D] [IsIdempotentComplete D]

/-- `functorExtension₂` of a fully faithful functor is fully faithful. -/
def ext₂FullyFaithful (G : C ⥤ D) (hG : G.FullyFaithful) :
    ((functorExtension₂ C D).obj G).FullyFaithful where
  preimage {P Q} g := ⟨hG.preimage g.f, hG.map_injective (by
    rw [G.map_comp, G.map_comp]; erw [hG.map_preimage]; exact g.comm)⟩
  map_preimage {P Q} g := Karoubi.hom_ext _ _ (hG.map_preimage g.f)
  preimage_map {P Q} f := Karoubi.hom_ext _ _ (hG.preimage_map f.f)

/-- `functorExtension` of a fully faithful functor is fully faithful. -/
def extFullyFaithful (G : C ⥤ D) (hG : G.FullyFaithful) :
    ((functorExtension C D).obj G).FullyFaithful :=
  (ext₂FullyFaithful G hG).comp (toKaroubiEquivalence D).fullyFaithfulInverse

/-- The extension restricts to `G` along `toKaroubi`. -/
def extIso (G : C ⥤ D) : toKaroubi C ⋙ (functorExtension C D).obj G ≅ G :=
  Functor.isoWhiskerRight ((functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app G)
      (toKaroubiEquivalence D).inverse ≪≫
    Functor.isoWhiskerLeft G (toKaroubiEquivalence D).unitIso.symm ≪≫ Functor.rightUnitor _

/-- `functorExtension` of an additive functor is additive. -/
instance ext_additive (G : C ⥤ D) [G.Additive] : ((functorExtension C D).obj G).Additive := by
  have : ((functorExtension₂ C D).obj G).Additive :=
    ⟨fun {_ _ f g} => Karoubi.hom_ext _ _ (G.map_add (f := f.f) (g := g.f))⟩
  show ((functorExtension₂ C D).obj G ⋙ (toKaroubiEquivalence D).inverse).Additive
  infer_instance

variable (k : Type*) [Field k] [Linear k C] [Linear k D]

open scoped CategoryTheory.Idempotents.Karoubi

/-- `toKaroubi` is `k`-linear. -/
instance toKaroubi_linear : (toKaroubi D).Linear k where
  map_smul _ _ := Karoubi.hom_ext _ _ rfl

/-- `functorExtension₂` of a `k`-linear functor is `k`-linear. -/
instance ext₂_linear (G : C ⥤ D) [G.Linear k] : ((functorExtension₂ C D).obj G).Linear k where
  map_smul f r := Karoubi.hom_ext _ _ (Functor.Linear.map_smul f.f r)

/-- `functorExtension` of a `k`-linear functor is `k`-linear. -/
instance ext_linear (G : C ⥤ D) [G.Linear k] : ((functorExtension C D).obj G).Linear k := by
  have : (toKaroubiEquivalence D).functor.Linear k := toKaroubi_linear k
  show ((functorExtension₂ C D).obj G ⋙ (toKaroubiEquivalence D).inverse).Linear k
  infer_instance

end Karoubi

section VectPure

variable (k : Type w) [Field k]

/-- The trivial twist on `FGModuleCat k`, a balanced structure since the braiding is symmetric. -/
instance balancedFG : BalancedCategory (FGModuleCat.{w} k) where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := by simp

/-- `FGModuleCat k` is Cauchy complete: it is abelian. -/
instance cauchyFG : IsCauchyComplete (FGModuleCat.{w} k) :=
  { toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
    toIsIdempotentComplete := inferInstance }

omit [Field k] in
/-- Scalars act on `End (𝟙_ (FGModuleCat k))` by multiplication. -/
theorem smul_id_unit_apply [Field k] (c x : k) :
    (c • 𝟙 (𝟙_ (FGModuleCat.{w} k))).hom.hom x = c * x := rfl

/-- `Z(cup)` on the point, `c ↦ c • 𝟙`, is fully faithful on `FGModuleCat k`. -/
def unitFunctorFullyFaithful : (tensorUnitFunctor k (FGModuleCat.{w} k)).FullyFaithful where
  preimage {X Y} g := (g.hom.hom (1 : k) : k)
  map_preimage {X Y} g := by
    ext
    change ((show k from g.hom.hom (1 : k)) • 𝟙 (𝟙_ (FGModuleCat.{w} k))).hom.hom 1 = _
    rw [smul_id_unit_apply]; exact mul_one _
  preimage_map {X Y} c := by
    change ((c : k) • 𝟙 (𝟙_ (FGModuleCat.{w} k))).hom.hom 1 = c
    rw [smul_id_unit_apply]; exact mul_one _

open scoped CategoryTheory.Idempotents.Karoubi


/-- `Z(cup) : Vect_k ⥤ FGModuleCat k`, the extension of `c ↦ c • 𝟙` to the Cauchy completion. -/
def unitL : (unitCategory k).carrier ⥤ FGModuleCat.{w} k :=
  (functorExtension (Mat_ (SingleObj k)) (FGModuleCat.{w} k)).obj
    (matLift (tensorUnitFunctor k (FGModuleCat.{w} k)))

/-- `Z(cup)` is additive. -/
instance : (unitL k).Additive := ext_additive _

/-- `Z(cup)` is `k`-linear. -/
instance : (unitL k).Linear k := by
  show ((functorExtension (Mat_ (SingleObj k)) (FGModuleCat.{w} k)).obj
    (matLift (tensorUnitFunctor k (FGModuleCat.{w} k)))).Linear k
  infer_instance

/-- `Z(cup)` is fully faithful. -/
def unitLFullyFaithful : (unitL k).FullyFaithful :=
  extFullyFaithful _ (matLiftFullyFaithful _ (unitFunctorFullyFaithful k))

omit [Field k] in
/-- Evaluation of a finite sum of morphisms of `FGModuleCat k`. -/
theorem fg_sum_apply [Field k] {V W : FGModuleCat.{w} k} {ι : Type*} (s : Finset ι)
    (f : ι → (V ⟶ W)) (v : V) : (∑ j ∈ s, f j).hom.hom v = ∑ j ∈ s, (f j).hom.hom v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- A basis of `V` exhibits `V` as the biproduct of `dim V` copies of `𝟙_`. -/
def basisBicone (V : FGModuleCat.{w} k) :
    Bicone (fun _ : Fin (Module.finrank k V) => 𝟙_ (FGModuleCat.{w} k)) where
  pt := V
  π i := ObjectProperty.homMk (ModuleCat.ofHom ((Module.finBasis k V).coord i))
  ι i := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton k V
    (Module.finBasis k V i)))
  ι_π i j := by
    ext
    by_cases h : i = j
    · subst h
      simp
    · rw [dif_neg h]
      simp [h]

/-- The basis bicone is a biproduct. -/
def basisBiconeIsBilimit (V : FGModuleCat.{w} k) : (basisBicone k V).IsBilimit :=
  isBilimitOfTotal _ (by
    ext v
    refine (fg_sum_apply k (V := V) (W := V) Finset.univ
      (fun j => (basisBicone k V).π j ≫ (basisBicone k V).ι j) v).trans ?_
    change ∑ x, (Module.finBasis k V).repr v x • Module.finBasis k V x = v
    exact (Module.finBasis k V).sum_repr v)

instance : (unitL k).EssSurj where
  mem_essImage V := ⟨(toKaroubi _).obj ⟨Fin (Module.finrank k V), fun _ => SingleObj.star k⟩,
    ⟨(extIso _).app _ ≪≫ (biproduct.uniqueUpToIso _ (basisBiconeIsBilimit k V)).symm⟩⟩

/-- `Z(cup)` agrees with `c ↦ c • 𝟙` on the point. -/
def unitInclIso : cauchyCompletion.incl k (SingleObj k) ⋙ unitL k ≅
    tensorUnitFunctor k (FGModuleCat.{w} k) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (Mat_.embedding _) (extIso _) ≪≫
    matLiftEmbeddingIso _

/-- `Z(cup)` is an equivalence. -/
instance : (unitL k).IsEquivalence where
  faithful := (unitLFullyFaithful k).faithful
  full := (unitLFullyFaithful k).full

/-- Morphisms of `FGModuleCat k` are linear maps. -/
def homEquiv (V W : FGModuleCat.{w} k) : (V ⟶ W) ≃ₗ[k] (V →ₗ[k] W) where
  toFun f := f.hom.hom
  invFun g := ObjectProperty.homMk (ModuleCat.ofHom g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end VectPure

section Rescale

variable {k : Type w} [Field k] {C : Type*} [Category.{w} C] [Preadditive C] [Linear k C]
  {D : Type*} [Category.{w} D] [Preadditive D] [Linear k D]

/-- An adjunction between `k`-linear functors, unit rescaled by `c`, counit by `c'`,
`c * c' = 1`. -/
def rescaleAdj {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]
    (adj : F ⊣ G) (c c' : k) (h : c * c' = 1) : F ⊣ G :=
  Adjunction.mkOfUnitCounit
    { unit := c • adj.unit
      counit := c' • adj.counit
      left_triangle := by
        ext X
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, NatTrans.app_smul,
          Functor.map_smul, Functor.associator_hom_app, Functor.whiskerLeft_app,
          Linear.smul_comp, Linear.comp_smul, smul_smul, Category.id_comp,
          Adjunction.left_triangle_components, Functor.id_obj, Functor.comp_obj]
        rw [mul_comm, h, one_smul]; rfl
      right_triangle := by
        ext Y
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, NatTrans.app_smul,
          Functor.map_smul, Functor.associator_inv_app, Functor.whiskerLeft_app,
          Linear.smul_comp, Linear.comp_smul, smul_smul, Category.id_comp,
          Adjunction.right_triangle_components, Functor.id_obj, Functor.comp_obj]
        rw [mul_comm, h, one_smul]; rfl }

end Rescale

section EndoSmul

variable {k : Type w} [Field k]

/-- `functorExtension₂` of a rescaled transformation of `𝟭 (Mat_ A)`, on each `f`. -/
theorem ext₂_app_smul {A : Type*} [Category.{w} A] [Preadditive A] [Linear k A]
    (φ ψ : 𝟭 (Mat_ A) ⟶ 𝟭 (Mat_ A)) (c : k) (h : ∀ X, φ.app X = c • ψ.app X)
    (P : Idempotents.Karoubi (Mat_ A)) :
    (((Idempotents.functorExtension₂ _ _).map φ).app P).f =
      c • (((Idempotents.functorExtension₂ _ _).map ψ).app P).f := by
  rw [Idempotents.functorExtension₂_map_app_f, Idempotents.functorExtension₂_map_app_f, h,
    Linear.smul_comp]
  rfl

/-- `τ ⊗̂ σ'` is `c • (τ ⊗̂ σ)` when `σ' = c • σ` pointwise. -/
theorem endo_app_smul_right {C : Type*} [Category.{w} C] [Preadditive C] [Linear k C]
    {D : Type*} [Category.{w} D] [Preadditive D] [Linear k D] (τ : 𝟭 C ⟶ 𝟭 C)
    (σ σ' : 𝟭 D ⟶ 𝟭 D) (c : k) (h : ∀ X, σ'.app X = c • σ.app X)
    (P : (cauchyTensor k C D).carrier) :
    (cauchyTensor.endo k τ σ').app P = c • (cauchyTensor.endo k τ σ).app P :=
  Idempotents.Karoubi.hom_ext _ _ (ext₂_app_smul _ _ c (fun M => by
    ext i j
    change 𝟙 M i j ≫ τ.app (M.X j).fst ⊗ₜ[k] σ'.app (M.X j).snd =
      c • (𝟙 M i j ≫ τ.app (M.X j).fst ⊗ₜ[k] σ.app (M.X j).snd)
    rw [h, TensorProduct.tmul_smul, Linear.comp_smul]) P)

/-- `τ' ⊗̂ σ` is `c • (τ ⊗̂ σ)` when `τ' = c • τ` pointwise. -/
theorem endo_app_smul_left {C : Type*} [Category.{w} C] [Preadditive C] [Linear k C]
    {D : Type*} [Category.{w} D] [Preadditive D] [Linear k D] (τ : 𝟭 C ⟶ 𝟭 C)
    (τ' : 𝟭 C ⟶ 𝟭 C) (σ : 𝟭 D ⟶ 𝟭 D) (c : k) (h : ∀ X, τ'.app X = c • τ.app X)
    (P : (cauchyTensor k C D).carrier) :
    (cauchyTensor.endo k τ' σ).app P = c • (cauchyTensor.endo k τ σ).app P :=
  Idempotents.Karoubi.hom_ext _ _ (ext₂_app_smul _ _ c (fun M => by
    ext i j
    change 𝟙 M i j ≫ τ'.app (M.X j).fst ⊗ₜ[k] σ.app (M.X j).snd =
      c • (𝟙 M i j ≫ τ.app (M.X j).fst ⊗ₜ[k] σ.app (M.X j).snd)
    rw [h, ← TensorProduct.smul_tmul', Linear.comp_smul]) P)

end EndoSmul

section Zero

variable (k : Type w) [Field k]

open Limits ZeroObject

/-- The zero category: one object, every hom-space the zero module. -/
def ZeroCat : Type w := PUnit.{w + 1}

/-- The one object of the zero category. -/
def ZeroCat.pt : ZeroCat.{w} := PUnit.unit

/-- The zero category's hom-types are `PUnit`. -/
instance zeroCatCategory : Category.{w} ZeroCat.{w} where
  Hom _ _ := PUnit.{w + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- Every hom-type of the zero category is a subsingleton. -/
instance zeroCat_subsingleton (X Y : ZeroCat.{w}) : Subsingleton (X ⟶ Y) :=
  inferInstanceAs (Subsingleton PUnit)

/-- The zero category is preadditive, every hom-group zero. -/
instance zeroCatPreadditive : Preadditive.{w} ZeroCat.{w} where
  homGroup _ _ := inferInstanceAs (AddCommGroup PUnit)
  add_comp _ _ _ _ _ _ := rfl
  comp_add _ _ _ _ _ _ := rfl

/-- The zero category is `k`-linear, every hom-space zero. -/
instance zeroCatLinear : Linear.{w} k ZeroCat.{w} where
  homModule _ _ := inferInstanceAs (Module k PUnit)
  smul_comp _ _ _ _ _ _ := rfl
  comp_smul _ _ _ _ _ _ := rfl

/-- The (unique) monoidal structure on the zero category. -/
instance zeroCatMonoidal : MonoidalCategory.{w} ZeroCat.{w} where
  tensorObj _ _ := ZeroCat.pt
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  tensorHom _ _ := PUnit.unit
  tensorUnit := ZeroCat.pt
  associator _ _ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  leftUnitor _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  rightUnitor _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- `⊗` on the zero category is additive. -/
instance zeroCatMonoidalPreadditive : MonoidalPreadditive.{w} ZeroCat.{w} where
  whiskerLeft_zero := rfl
  zero_whiskerRight := rfl
  whiskerLeft_add _ _ := rfl
  add_whiskerRight _ _ := rfl

/-- `⊗` on the zero category is `k`-linear. -/
instance zeroCatMonoidalLinear : MonoidalLinear.{w} k ZeroCat.{w} where
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight _ _ _ _ _ := rfl

/-- The (unique) braiding on the zero category. -/
instance zeroCatBraided : BraidedCategory.{w} ZeroCat.{w} where
  braiding _ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  braiding_naturality_right _ _ _ _ := rfl
  braiding_naturality_left _ _ := rfl
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl

/-- The (unique) twist on the zero category. -/
instance zeroCatBalanced : BalancedCategory.{w} ZeroCat.{w} where
  twist _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  twist_naturality _ := rfl
  twist_tensor _ _ := rfl

/-- The zero category is Cauchy complete. -/
instance zeroCatCauchy : IsCauchyComplete.{w} ZeroCat.{w} :=
  { toHasFiniteBiproducts := ⟨fun _ => ⟨fun F => HasBiproduct.mk (F := F)
      { bicone :=
          { pt := ZeroCat.pt
            π := fun _ => PUnit.unit
            ι := fun _ => PUnit.unit
            ι_π := fun _ _ => Subsingleton.elim _ _ }
        isBilimit :=
          { isLimit := { lift := fun _ => PUnit.unit, fac := fun _ _ => rfl,
                         uniq := fun _ _ _ => rfl }
            isColimit := { desc := fun _ => PUnit.unit, fac := fun _ _ => rfl,
                           uniq := fun _ _ _ => rfl } } }⟩⟩
    toIsIdempotentComplete := ⟨fun X _ _ => ⟨X, 𝟙 X, 𝟙 X, rfl, rfl⟩⟩ }

/-- The zero category as an object of `2Vect_k`. -/
def zeroS : CauchyCompleteLinCat.{w, w, w} k where
  carrier := ZeroCat.{w}

/-- `0 ⊗ 0` is a subsingleton. -/
theorem tensor_punit_subsingleton :
    Subsingleton (TensorProduct k PUnit.{w + 1} PUnit.{w + 1}) :=
  ⟨fun x y => by
    have h : ∀ z : TensorProduct k PUnit.{w + 1} PUnit.{w + 1}, z = 0 := fun z =>
      TensorProduct.induction_on z rfl
        (fun a b => by rw [show a = 0 from Subsingleton.elim _ _, TensorProduct.zero_tmul])
        (fun _ _ h₁ h₂ => by rw [h₁, h₂, add_zero])
    rw [h x, h y]⟩

/-- Every hom-type of `0 ⊗̂ 0` is a subsingleton. -/
instance zeroTensor_subsingleton (P Q : (cauchyTensor k ZeroCat.{w} ZeroCat.{w}).carrier) :
    Subsingleton (P ⟶ Q) :=
  ⟨fun f g => Idempotents.Karoubi.hom_ext _ _ (funext fun i => funext fun j =>
    (tensor_punit_subsingleton k).elim _ _)⟩

/-- The constant functor at a zero object. -/
def constZero (C : Type*) [Category C] (D : Type*) [Category D] [Preadditive D]
    [HasZeroObject D] : C ⥤ D := (Functor.const C).obj 0

/-- The constant functor at `0` is additive. -/
instance constZero_additive (C : Type*) [Category C] [Preadditive C] (D : Type*) [Category D]
    [Preadditive D] [HasZeroObject D] : (constZero C D).Additive where
  map_add := (isZero_zero D).eq_of_src _ _

/-- The constant functor at `0` is `k`-linear. -/
instance constZero_linear (C : Type*) [Category C] [Preadditive C] [Linear k C] (D : Type*)
    [Category D] [Preadditive D] [Linear k D] [HasZeroObject D] : (constZero C D).Linear k where
  map_smul _ _ := (isZero_zero D).eq_of_src _ _

variable {k} in
/-- The constant functor to the object of the zero category. -/
def constPt (C : Type*) [Category C] : C ⥤ ZeroCat.{w} := (Functor.const C).obj ZeroCat.pt

/-- The constant functor to the zero category is additive. -/
instance constPt_additive (C : Type*) [Category C] [Preadditive C] :
    (constPt.{w} C).Additive where
  map_add := rfl

/-- The constant functor to the zero category is `k`-linear. -/
instance constPt_linear (C : Type*) [Category C] [Preadditive C] [Linear k C] :
    (constPt.{w} C).Linear k where
  map_smul _ _ := rfl

/-- An adjunction `F ⊣ G` into a zero object: `F` lands in `ZeroCat`, `G` is constantly zero. -/
def adjPtZero {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] (F : C ⥤ ZeroCat.{w}) :
    F ⊣ constZero ZeroCat.{w} C :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun _ => 0, naturality := fun _ _ _ => (isZero_zero C).eq_of_tgt _ _ }
      counit := { app := fun _ => PUnit.unit }
      left_triangle := by ext; rfl
      right_triangle := by ext; exact (isZero_zero C).eq_of_src _ _ }

/-- An adjunction `G ⊣ F` out of a zero object: `G` is constantly zero, `F` lands in `ZeroCat`. -/
def adjZeroPt {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] (F : C ⥤ ZeroCat.{w}) :
    constZero ZeroCat.{w} C ⊣ F :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun _ => PUnit.unit }
      counit := { app := fun _ => 0, naturality := fun _ _ _ => (isZero_zero C).eq_of_src _ _ }
      left_triangle := by ext; exact (isZero_zero C).eq_of_src _ _
      right_triangle := by ext; rfl }
end Zero

end Plumbing

section FixtureData

open Limits Idempotents

section Phi

variable {k : Type w} [Field k] (M : ModularData.{w, w + 1} k)
  {F : (cauchyTensor k M.S.carrier M.S.carrier).carrier ⥤
    (cauchyTensor k M.S.carrier M.S.carrier).carrier} {G : M.S.carrier ⥤ M.S.carrier}

/-- (25) then (31) is the identity when the two adjunctions of `Z(pants) ⊣ Z(copants)` have
mutually inverse units and counits. -/
theorem phi_comp_phiInv (e : F ⋙ tensorLift k _ ≅ tensorLift k _ ⋙ G)
    (h₁ : ∀ X, M.mulCopants.counit.app X ≫ M.copantsMul.unit.app X = 𝟙 _)
    (h₂ : ∀ X, M.mulCopants.unit.app X ≫ M.copantsMul.counit.app X = 𝟙 _) :
    M.phi e ≫ M.phiInv e = 𝟙 _ := by
  ext X
  simp only [ModularData.phi, ModularData.phiInv, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.comp_map, NatTrans.id_app, Category.assoc]
  have a : M.copants.map (G.map (M.mulCopants.counit.app X)) ≫
      M.copants.map (G.map (M.copantsMul.unit.app X)) = 𝟙 _ := by
    rw [← M.copants.map_comp, ← G.map_comp, h₁]; simp
  have b : M.copants.map (e.hom.app (M.copants.obj X)) ≫
      M.copants.map (e.inv.app (M.copants.obj X)) = 𝟙 _ := by
    rw [← M.copants.map_comp, Iso.hom_inv_id_app]; simp
  rw [reassoc_of% a, reassoc_of% b, h₂]
  rfl

/-- (31) then (25) is the identity under the same hypotheses, read the other way round. -/
theorem phiInv_comp_phi (e : F ⋙ tensorLift k _ ≅ tensorLift k _ ⋙ G)
    (h₁ : ∀ X, M.copantsMul.unit.app X ≫ M.mulCopants.counit.app X = 𝟙 _)
    (h₂ : ∀ X, M.copantsMul.counit.app X ≫ M.mulCopants.unit.app X = 𝟙 _) :
    M.phiInv e ≫ M.phi e = 𝟙 _ := by
  ext X
  simp only [ModularData.phi, ModularData.phiInv, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.comp_map, NatTrans.id_app, Category.assoc]
  have c := h₂ ((M.copants ⋙ F).obj X)
  have d : M.copants.map (e.inv.app (M.copants.obj X)) ≫
      M.copants.map (e.hom.app (M.copants.obj X)) = 𝟙 _ := by
    rw [← M.copants.map_comp, Iso.inv_hom_id_app]; simp
  rw [← Category.assoc (M.copantsMul.counit.app ((M.copants ⋙ F).obj X)), c, Category.id_comp,
    reassoc_of% d, ← M.copants.map_comp, ← G.map_comp, h₁]
  simp

end Phi

section VectData

variable (k : Type w) [Field k]

open scoped CategoryTheory.Idempotents.Karoubi


/-- The map of `tensorPure` on `FGModuleCat k`, as a linear equivalence
`Hom(V, V') ⊗ Hom(W, W') ≃ Hom(V ⊗ W, V' ⊗ W')`. -/
def tensorPureEquiv (X Y : LinearTensor k (FGModuleCat.{w} k) (FGModuleCat.{w} k)) :
    (X ⟶ Y) ≃ₗ[k] ((tensorPure k (FGModuleCat.{w} k)).obj X ⟶
      (tensorPure k (FGModuleCat.{w} k)).obj Y) :=
  TensorProduct.congr (homEquiv k _ _) (homEquiv k _ _) ≪≫ₗ
    homTensorHomEquiv k X.fst X.snd Y.fst Y.snd ≪≫ₗ
      (homEquiv k (X.fst ⊗ X.snd) (Y.fst ⊗ Y.snd)).symm

theorem tensorPure_map_eq (X Y : LinearTensor k (FGModuleCat.{w} k) (FGModuleCat.{w} k))
    (f : X ⟶ Y) : (tensorPure k (FGModuleCat.{w} k)).map f = tensorPureEquiv k X Y f := by
  induction f using TensorProduct.induction_on with
  | zero => exact (Functor.map_zero _ _ _).trans (map_zero _).symm
  | add f g hf hg => rw [Functor.map_add, hf, hg, map_add]
  | tmul a b =>
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change (a.hom ⊗ₘ b.hom).hom (x ⊗ₜ y) =
      (homTensorHomEquiv k X.fst X.snd Y.fst Y.snd (a.hom.hom ⊗ₜ b.hom.hom)) (x ⊗ₜ y)
    rw [homTensorHomEquiv_apply, ModuleCat.hom_tensorHom]
    simp
    exact TensorProduct.map_tmul _ _ _ _

/-- `Z(pants)` on pure objects is fully faithful on `FGModuleCat k`. -/
def tensorPureFullyFaithful : (tensorPure k (FGModuleCat.{w} k)).FullyFaithful where
  preimage {X Y} g := (tensorPureEquiv k X Y).symm g
  map_preimage {X Y} g := by rw [tensorPure_map_eq, LinearEquiv.apply_symm_apply]
  preimage_map {X Y} f := by rw [tensorPure_map_eq, LinearEquiv.symm_apply_apply]

/-- `Z(pants)` on pure objects is `k`-linear. -/
instance : (tensorPure k (FGModuleCat.{w} k)).Linear k where
  map_smul {X Y} f r := by
    rw [tensorPure_map_eq, tensorPure_map_eq, map_smul]

/-- `Z(pants)` is `k`-linear. -/
instance : (tensorLift k (FGModuleCat.{w} k)).Linear k := by
  show ((functorExtension (Mat_ (LinearTensor k (FGModuleCat.{w} k) (FGModuleCat.{w} k)))
    (FGModuleCat.{w} k)).obj (matLift (tensorPure k (FGModuleCat.{w} k)))).Linear k
  infer_instance

/-- `Z(pants)` is fully faithful. -/
def tensorLiftFullyFaithful : (tensorLift k (FGModuleCat.{w} k)).FullyFaithful :=
  extFullyFaithful _ (matLiftFullyFaithful _ (tensorPureFullyFaithful k))

/-- `Z(pants)` is an equivalence. -/
instance : (tensorLift k (FGModuleCat.{w} k)).IsEquivalence where
  faithful := (tensorLiftFullyFaithful k).faithful
  full := (tensorLiftFullyFaithful k).full
  essSurj := ⟨fun V => ⟨cauchyTensor.pure k V (𝟙_ _),
    ⟨(cauchyCompletion.liftIso k _ (tensorPure k _)).app ⟨V, 𝟙_ _⟩ ≪≫ ρ_ V⟩⟩⟩

/-- The equivalence `Z(pants)` is additive. -/
instance : (tensorLift k (FGModuleCat.{w} k)).asEquivalence.functor.Additive :=
  inferInstanceAs (tensorLift k (FGModuleCat.{w} k)).Additive

/-- The equivalence `Z(pants)` is `k`-linear. -/
instance : (tensorLift k (FGModuleCat.{w} k)).asEquivalence.functor.Linear k :=
  inferInstanceAs ((tensorLift k (FGModuleCat.{w} k)).Linear k)

/-- The equivalence `Z(cup)` is additive. -/
instance : (unitL k).asEquivalence.functor.Additive := inferInstanceAs (unitL k).Additive

/-- The equivalence `Z(cup)` is `k`-linear. -/
instance : (unitL k).asEquivalence.functor.Linear k := inferInstanceAs ((unitL k).Linear k)

/-- `S = FGModuleCat k` as an object of `2Vect_k`. -/
def vectS : CauchyCompleteLinCat.{w, w, w + 1} k where
  carrier := FGModuleCat.{w} k

/-- The modular data of `Vect_k`: `Z(point) = FGModuleCat k` with the trivial twist,
`Z(copants)`, `Z(cap)` the inverses of the equivalences `Z(pants)`, `Z(cup)`. -/
def vectData : ModularData.{w, w + 1} k where
  S := vectS k
  monoidal := inferInstanceAs (MonoidalCategory (FGModuleCat.{w} k))
  monoidalPreadditive := inferInstanceAs (MonoidalPreadditive (FGModuleCat.{w} k))
  monoidalLinear := inferInstanceAs (MonoidalLinear k (FGModuleCat.{w} k))
  braided := inferInstanceAs (BraidedCategory (FGModuleCat.{w} k))
  balanced := balancedFG k
  copants := (tensorLift k (FGModuleCat.{w} k)).asEquivalence.inverse
  cap := (unitL k).asEquivalence.inverse
  unit := unitL k
  unitIso := unitInclIso k
  copantsAdditive :=
    (inferInstance : (tensorLift k (FGModuleCat.{w} k)).asEquivalence.inverse.Additive)
  copantsLinear :=
    (inferInstance : (tensorLift k (FGModuleCat.{w} k)).asEquivalence.inverse.Linear k)
  capAdditive := (inferInstance : (unitL k).asEquivalence.inverse.Additive)
  capLinear := (inferInstance : (unitL k).asEquivalence.inverse.Linear k)
  unitAdditive := (inferInstance : (unitL k).Additive)
  unitLinear := (inferInstance : (unitL k).Linear k)
  mulCopants := (tensorLift k (FGModuleCat.{w} k)).asEquivalence.toAdjunction
  copantsMul := (tensorLift k (FGModuleCat.{w} k)).asEquivalence.symm.toAdjunction
  unitCap := (unitL k).asEquivalence.toAdjunction
  capUnit := (unitL k).asEquivalence.symm.toAdjunction


/-- The twist of `Vect_k` is trivial. -/
theorem vectData_twist_hom : (vectData k).twist.hom = 𝟙 _ := by
  ext X; exact Category.id_comp (𝟙 (show FGModuleCat.{w} k from X))

/-- The inverse twist of `Vect_k` is trivial. -/
theorem vectData_twist_inv : (vectData k).twist.inv = 𝟙 _ := by
  ext X; exact Category.id_comp (𝟙 (show FGModuleCat.{w} k from X))

/-- `µ† ; µ = 1` for `Vect_k`. -/
theorem vectData_pmu : (vectData k).pmu = 𝟙 _ := by
  ext X
  exact (unitL k).asEquivalence.counitIso.inv_hom_id_app (show FGModuleCat.{w} k from X)

/-- `𝟙 ⊗̂ 𝟙 = 𝟙` on `C ⊗̂ D`. -/
theorem endo_id {C : Type*} [Category.{w} C] [Preadditive C] [Linear k C] {D : Type*}
    [Category.{w} D] [Preadditive D] [Linear k D] :
    cauchyTensor.endo k (𝟙 (𝟭 C)) (𝟙 (𝟭 D)) = 𝟙 _ := by
  unfold cauchyTensor.endo cauchyCompletion.centralExt
  refine Eq.trans (congrArg (functorExtension₂ (Mat_ (LinearTensor k C D))
    (Mat_ (LinearTensor k C D))).map ?_) ((functorExtension₂ _ _).map_id (𝟭 _))
  ext M i j
  dsimp only [NatTrans.id_app, Functor.id_obj]
  exact Category.comp_id (𝟙 M i j)

/-- The handle with `𝟙` on both legs is the identity for `Vect_k`. -/
theorem vectData_handle_id (A : (vectData k).S.carrier) :
    (vectData k).handle (𝟙 _) (𝟙 _) A = 𝟙 A := by
  unfold ModularData.handle
  rw [endo_id, NatTrans.id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact (tensorLift k (FGModuleCat.{w} k)).asEquivalence.counitIso.inv_hom_id_app
    (show FGModuleCat.{w} k from A)

end VectData

variable {k : Type w} [Field k]

variable (k) in
/-- `(tensorLift k _).Linear k` on the carrier of `vectData k`. -/
instance vectData_tensorLift_linear :
    (tensorLift k (vectData k).S.carrier).Linear k :=
  inferInstanceAs ((tensorLift k (FGModuleCat.{w} k)).Linear k)

/-- Scalars are faithful on `End (𝟙_ (FGModuleCat k))`. -/
theorem smul_id_tensorUnit_eq_iff (a b : k) :
    a • 𝟙 (𝟙_ (vectData k).S.carrier) = b • 𝟙 (𝟙_ (vectData k).S.carrier) ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h' := congrArg (fun f : 𝟙_ (FGModuleCat.{w} k) ⟶ 𝟙_ (FGModuleCat.{w} k) =>
    f.hom.hom (1 : k)) h
  change (a • 𝟙 (𝟙_ (FGModuleCat.{w} k))).hom.hom 1 =
    (b • 𝟙 (𝟙_ (FGModuleCat.{w} k))).hom.hom 1 at h'
  rwa [smul_id_unit_apply, smul_id_unit_apply, mul_one, mul_one] at h'

variable (k) in
/-- BDSV's data `vect p` (§5): `vectData` with `ε†, η†` rescaled by `p⁻¹, p` and `µ†, ν†` by
`p, p⁻¹`. -/
abbrev vectDataP (p : k) (hp : p ≠ 0) : ModularData.{w, w + 1} k where
  S := (vectData k).S
  monoidal := (vectData k).monoidal
  monoidalPreadditive := (vectData k).monoidalPreadditive
  monoidalLinear := (vectData k).monoidalLinear
  braided := (vectData k).braided
  balanced := (vectData k).balanced
  copants := (vectData k).copants
  cap := (vectData k).cap
  unit := (vectData k).unit
  unitIso := (vectData k).unitIso
  copantsAdditive := (vectData k).copantsAdditive
  copantsLinear := (vectData k).copantsLinear
  capAdditive := (vectData k).capAdditive
  capLinear := (vectData k).capLinear
  unitAdditive := (vectData k).unitAdditive
  unitLinear := (vectData k).unitLinear
  mulCopants := (vectData k).mulCopants
  copantsMul := rescaleAdj (vectData k).copantsMul p⁻¹ p (inv_mul_cancel₀ hp)
  unitCap := (vectData k).unitCap
  capUnit := rescaleAdj (vectData k).capUnit p p⁻¹ (mul_inv_cancel₀ hp)

/-- On `vect p` the handle is `p⁻¹` times the handle of `vect 1`. -/
theorem vectDataP_handle (p : k) (hp : p ≠ 0)
    (τ σ : 𝟭 (vectData k).S.carrier ⟶ 𝟭 (vectData k).S.carrier) (A : (vectData k).S.carrier) :
    (vectDataP k p hp).handle τ σ A = p⁻¹ • (vectData k).handle τ σ A := by
  unfold ModularData.handle
  simp only [rescaleAdj, Adjunction.mkOfUnitCounit_unit, NatTrans.app_smul]
  rw [Linear.smul_comp]

/-- On `vect p`, `µ†µ = p`. -/
theorem vectDataP_pmu_app (p : k) (hp : p ≠ 0) (A : (vectData k).S.carrier) :
    (vectDataP k p hp).pmu.app A = p • 𝟙 A := by
  have h := congrArg (fun t => t.app A) (vectData_pmu k)
  simp only [ModularData.pmu, NatTrans.comp_app, NatTrans.id_app] at h ⊢
  simp only [rescaleAdj, Adjunction.mkOfUnitCounit_unit, NatTrans.app_smul]
  exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg (p • ·) h)

variable (k) in
/-- The handle of `vect 1` is linear in the right leg. -/
theorem vectData_handle_smul_right (c : k)
    (τ σ σ' : 𝟭 (vectData k).S.carrier ⟶ 𝟭 (vectData k).S.carrier)
    (h : ∀ X, σ'.app X = c • σ.app X) (A : (vectData k).S.carrier) :
    (vectData k).handle τ σ' A = c • (vectData k).handle τ σ A := by
  unfold ModularData.handle
  rw [endo_app_smul_right τ σ σ' c h, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

variable (k) in
/-- The handle of `vect 1` is linear in the left leg. -/
theorem vectData_handle_smul_left (c : k)
    (τ τ' σ : 𝟭 (vectData k).S.carrier ⟶ 𝟭 (vectData k).S.carrier)
    (h : ∀ X, τ'.app X = c • τ.app X) (A : (vectData k).S.carrier) :
    (vectData k).handle τ' σ A = c • (vectData k).handle τ σ A := by
  unfold ModularData.handle
  rw [endo_app_smul_left τ τ' σ c h, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

/-- On `vect p`, (31)/(32) agree with those of `vect 1`: the scalars of `ε†`, `η†` cancel. -/
theorem vectDataP_phiInv (p : k) (hp : p ≠ 0)
    {F : (cauchyTensor k (vectData k).S.carrier (vectData k).S.carrier).carrier ⥤
      (cauchyTensor k (vectData k).S.carrier (vectData k).S.carrier).carrier}
    {G : (vectData k).S.carrier ⥤ (vectData k).S.carrier} [G.Additive] [G.Linear k]
    (e : F ⋙ tensorLift k _ ≅ tensorLift k _ ⋙ G) :
    (vectDataP k p hp).phiInv e = (vectData k).phiInv e := by
  ext X
  simp only [ModularData.phiInv, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, rescaleAdj, Adjunction.mkOfUnitCounit_unit,
    Adjunction.mkOfUnitCounit_counit, NatTrans.app_smul, Functor.comp_map, Functor.map_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hp, one_smul]

end FixtureData

section FixtureStructure

open Limits Idempotents

variable (k : Type w) [Field k]

/-- The modular structure of `Vect_k` (`vect 1`): the modular data `vectData` with the relations
(25)–(26)/(31)–(32), (27), (35), (36), all following from `Z(pants)`, `Z(cup)` being equivalences
and the twist being trivial. -/
def vect : ModularStructure.{w, w + 1} k where
  toModularData := vectData k
  phiL_phiInv A := phi_comp_phiInv _ _
    (fun X => (tensorLift k (FGModuleCat.{w} k)).asEquivalence.counitIso.hom_inv_id_app
      (show FGModuleCat.{w} k from X))
    (fun X => (tensorLift k (FGModuleCat.{w} k)).asEquivalence.unitIso.hom_inv_id_app X)
  phiInv_phiL A := phiInv_comp_phi _ _
    (fun X => (tensorLift k (FGModuleCat.{w} k)).asEquivalence.counitIso.inv_hom_id_app
      (show FGModuleCat.{w} k from X))
    (fun X => (tensorLift k (FGModuleCat.{w} k)).asEquivalence.unitIso.inv_hom_id_app X)
  phiR_phiInv B := phi_comp_phiInv _ _
    (fun X => (tensorLift k (FGModuleCat.{w} k)).asEquivalence.counitIso.hom_inv_id_app
      (show FGModuleCat.{w} k from X))
    (fun X => (tensorLift k (FGModuleCat.{w} k)).asEquivalence.unitIso.hom_inv_id_app X)
  phiInv_phiR B := phiInv_comp_phi _ _
    (fun X => (tensorLift k (FGModuleCat.{w} k)).asEquivalence.counitIso.inv_hom_id_app
      (show FGModuleCat.{w} k from X))
    (fun X => (tensorLift k (FGModuleCat.{w} k)).asEquivalence.unitIso.inv_hom_id_app X)
  ribbon A B := by
    change (vectData k).cap.map (𝟙 A ▷ B) = (vectData k).cap.map (A ◁ 𝟙 B)
    rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id]
  pivotal := by
    rw [vectData_pmu, vectData_handle_id]; exact (vectData k).cap.map_id _
  pivotal' := by
    rw [vectData_pmu, vectData_handle_id]; exact (vectData k).cap.map_id _
  modular A := by
    rw [vectData_twist_hom, vectData_twist_inv, vectData_handle_id, vectData_pmu]; rfl
  modular' A := by
    rw [vectData_twist_hom, vectData_twist_inv, vectData_handle_id, vectData_pmu]; rfl

/-- `Vect_k` is anomaly-free: `vect` is BDSV's `vect 1`. -/
theorem vect_isAnomalyFree : (vect k).IsAnomalyFree := by
  intro V
  rw [show (vect k).twist = (vectData k).twist from rfl, vectData_twist_hom]
  erw [vectData_handle_id]
  exact (vectData k).cap.map_id _

variable {k} in
variable (k) in
/-- BDSV's `vect p` (§5, Lemma 5.19), `p * p = 1`. -/
def vectP (p : k) (hp : p ≠ 0) (hp2 : p * p = 1) : ModularStructure.{w, w + 1} k where
  toModularData := vectDataP k p hp
  phiL_phiInv A := by rw [vectDataP_phiInv]; exact (vect k).phiL_phiInv A
  phiInv_phiL A := by rw [vectDataP_phiInv]; exact (vect k).phiInv_phiL A
  phiR_phiInv B := by rw [vectDataP_phiInv]; exact (vect k).phiR_phiInv B
  phiInv_phiR B := by rw [vectDataP_phiInv]; exact (vect k).phiInv_phiR B
  ribbon A B := (vect k).ribbon A B
  pivotal := by
    rw [vectDataP_handle, vectData_handle_smul_right k p (𝟙 _) (𝟙 _) _
      (fun X => vectDataP_pmu_app p hp X), vectData_handle_id, smul_smul,
      inv_mul_cancel₀ hp, one_smul]
    exact (vectData k).cap.map_id _
  pivotal' := by
    rw [vectDataP_handle, vectData_handle_smul_left k p (𝟙 _) _ (𝟙 _)
      (fun X => vectDataP_pmu_app p hp X), vectData_handle_id, smul_smul,
      inv_mul_cancel₀ hp, one_smul]
    exact (vectData k).cap.map_id _
  modular A := by
    rw [vectDataP_handle, vectDataP_pmu_app, inv_eq_of_mul_eq_one_right hp2]
    change p • (vectData k).handle (vectData k).twist.hom (vectData k).twist.inv A = _
    rw [vectData_twist_hom, vectData_twist_inv, vectData_handle_id]
  modular' A := by
    rw [vectDataP_handle, vectDataP_pmu_app, inv_eq_of_mul_eq_one_right hp2]
    change p • (vectData k).handle (vectData k).twist.inv (vectData k).twist.hom A = _
    rw [vectData_twist_hom, vectData_twist_inv, vectData_handle_id]

end FixtureStructure

/-- The modular data of `Vect_ℂ` (BDSV's `vect 1`): `S = FGModuleCat ℂ`, trivial twist,
`Z(copants)`, `Z(cap)` the inverses of the equivalences `Z(pants) : S ⊗̂ S ≌ S`,
`Z(cup) : Vect_ℂ ≌ S`.
See more: BDSV, Proposition 6.1 (pdf p. 41), specialised to `C = Vect_ℂ`, `p⁺ = p⁻ = 1`, `p = 1`.
Catalogue: qt-def-modular-structure-in-2vect-k -/
def vectDataComplex : ModularData.{0, 1} ℂ := vectData ℂ

/-- The modular structure of `Vect_ℂ` (BDSV's `vect 1`), anomaly-free by `vect_one_isAnomalyFree`.
See more: BDSV, Proposition 6.1 (pdf p. 41), specialised to `C = Vect_ℂ`, `p⁺ = p⁻ = 1`, `p = 1`.
Catalogue: qt-def-modular-structure-in-2vect-k -/
def vectComplex : ModularStructure.{0, 1} ℂ := vect ℂ

section MatExt

open Limits

/-- The extension to `Mat_ C` of an isomorphism given on `C` is that isomorphism on the
objects of `C`. -/
theorem mat_ext_app_embedding {C : Type u} [Category.{w} C] [Preadditive C] {D : Type u}
    [Category.{w} D] [Preadditive D] [HasFiniteBiproducts D] {F G : Mat_ C ⥤ D}
    [F.Additive] [G.Additive]
    (α : Mat_.embedding C ⋙ F ≅ Mat_.embedding C ⋙ G) (X : C) :
    (Mat_.ext α).hom.app ((Mat_.embedding C).obj X) = α.hom.app X := by
  simp only [Mat_.ext, Mat_.liftUnique, Iso.trans_hom, Iso.symm_hom, 
    NatTrans.comp_app, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app]
  simp only [Category.assoc, Iso.trans_inv, Iso.symm_inv,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  simp only [biproduct.mapIso_hom, biproduct.mapIso_inv, Iso.app_inv, Iso.refl_inv,
    NatTrans.id_app, Iso.app_hom]
  rw [← Category.assoc, Category.assoc, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq]
  refine biproduct.hom_ext _ _ fun i => ?_
  obtain ⟨⟩ := i
  simp only [Category.assoc]
  have hπ : ((Mat_.embedding C).obj X).isoBiproductEmbedding.hom ≫
      biproduct.π (fun i => (Mat_.embedding C).obj (((Mat_.embedding C).obj X).X i))
        PUnit.unit = 𝟙 ((Mat_.embedding C).obj X) := by
    rw [Mat_.isoBiproductEmbedding_hom]
    erw [biproduct.lift_π]
    funext i j
    obtain ⟨⟩ := i
    obtain ⟨⟩ := j
    simp [Mat_.id_def]
    erw [dif_pos rfl, if_pos rfl]
    rfl
  erw [biproduct.map_π]
  rw [Category.comp_id]
  erw [biproduct.map_π, Mat_.additiveObjIsoBiproduct_hom_π_assoc,
    Mat_.additiveObjIsoBiproduct_hom_π, hπ]
  erw [F.map_id, G.map_id]
  erw [Category.id_comp, Category.comp_id]
  rfl

end MatExt

section Tensor

variable (k : Type w) [Field k]

/-- On `ModuleCat k`, `tensorPure` sends `(c • 𝟙) ⊗ (d • 𝟙)` to `(c * d) • 𝟙`. -/
theorem tensorPure_map_smul (V W : ModuleCat.{w} k) (c d : k) :
    (tensorPure k (ModuleCat.{w} k)).map (X := ⟨V, W⟩) (Y := ⟨V, W⟩)
      ((c • 𝟙 V) ⊗ₜ[k] (d • 𝟙 W)) = (c * d) • 𝟙 (V ⊗ W) := by
  simp [tensorPure, MonoidalCategory.tensorHom_def, smul_smul, mul_comm]

variable (S : Type u) [Category.{w} S] [Preadditive S] [Linear k S] [MonoidalCategory S]
  [MonoidalPreadditive S] [MonoidalLinear k S] [IsCauchyComplete S]

omit [IsCauchyComplete S] in
/-- `Z(pants)` on pure objects is `k`-linear for every `S`. -/
theorem tensorPure_linear : (tensorPure k S).Linear k where
  map_smul {_ _ f r} := by dsimp only [tensorPure]; exact map_smul _ _ _

open scoped CategoryTheory.Idempotents.Karoubi in
/-- `Z(pants)` is `k`-linear for every `S`. -/
theorem tensorLift_linear : (tensorLift k S).Linear k := by
  have := tensorPure_linear k S
  show ((functorExtension (Mat_ (LinearTensor k S S)) S).obj
    (cauchyCompletion.matLift S (tensorPure k S))).Linear k
  have : (cauchyCompletion.matLift S (tensorPure k S)).Linear k := matLift_linear k _
  infer_instance

/-- Characterisation (Lemma 3.4 / Def. 2.1): `Z(pants)` on the pure object `A ⊠ B` is `A ⊗ B`. -/
theorem tensorLift_pure (A B : S) :
    Nonempty ((tensorLift k S).obj (cauchyTensor.pure k A B) ≅ A ⊗ B) :=
  ⟨(cauchyCompletion.liftIso k S (tensorPure k S)).app ⟨A, B⟩⟩

/-- `Z(pants)` is the tensor product on pure objects, so on a pure object the functor
`F ⊗̂ G` followed by `Z(pants)` is `F A ⊗ G B`. -/
def pureTensorMapIso (F G : S ⥤ S) [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]
    (X : LinearTensor k S S) :
    (tensorLift k S).obj ((cauchyTensor.map k F G).obj ((cauchyCompletion.incl k _).obj X)) ≅
      F.obj X.fst ⊗ G.obj X.snd :=
  (tensorLift k S).mapIso (((functorExtension₂CompWhiskeringLeftToKaroubiIso _ _).app
      ((LinearTensor.prodMap k F G).mapMat_)).app ((Mat_.embedding _).obj X)) ≪≫
    (cauchyCompletion.liftIso k S (tensorPure k S)).app ⟨F.obj X.fst, G.obj X.snd⟩

/-- Value: the extension of `e` to `S ⊗̂ S` is `e` itself on pure objects. So it is the extension
of the given isomorphism and of no other. -/
theorem liftActIso_app_incl (F G H : S ⥤ S) [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]
    [H.Additive] (e : LinearTensor.prodMap k F G ⋙ tensorPure k S ≅ tensorPure k S ⋙ H)
    (X : LinearTensor k S S) :
    (liftActIso k S F G H e).hom.app ((cauchyCompletion.incl k _).obj X) =
      (pureTensorMapIso k S F G X).hom ≫ e.hom.app X ≫
        H.map ((cauchyCompletion.liftIso k S (tensorPure k S)).inv.app X) := by
  unfold liftActIso
  dsimp only [Functor.FullyFaithful.preimageIso]
  refine (NatTrans.congr_app (Functor.FullyFaithful.map_preimage
    (whiskeringLeftObjToKaroubiFullyFaithful (C := Mat_ (LinearTensor k S S)) (D := S)) _)
    ((Mat_.embedding _).obj X)).trans ?_
  erw [@mat_ext_app_embedding _ _ _ _ _ _ _
    (toKaroubi (Mat_ (LinearTensor k S S)) ⋙ cauchyTensor.map k F G ⋙ tensorLift k S)
    (toKaroubi (Mat_ (LinearTensor k S S)) ⋙ tensorLift k S ⋙ H)
    ⟨fun {_ _ f g} => (cauchyTensor.map k F G ⋙ tensorLift k S).map_add
      (f := (toKaroubi _).map f) (g := (toKaroubi _).map g)⟩
    ⟨fun {_ _ f g} => (tensorLift k S ⋙ H).map_add
      (f := (toKaroubi _).map f) (g := (toKaroubi _).map g)⟩]
  simp only [Iso.trans_hom, NatTrans.comp_app]
  erw [Category.id_comp, Category.id_comp, Iso.trans_hom, NatTrans.comp_app]
  erw [Category.comp_id]
  exact (Category.assoc _ _ _).symm

end Tensor

variable {k : Type w} [Field k]

section Data

variable (M : ModularData.{w, u} k)

/-- Agreement: the twist 2-cell is Mathlib's `NatIso.ofComponents` of the balanced twist. -/
theorem twist_hom_app_eq_ofComponents (X : M.S.carrier) :
    M.twist.hom.app X = (NatIso.ofComponents BalancedCategory.twist
      fun f => BalancedCategory.twist_naturality f).hom.app X := by
  rfl

/-- Characterisation (the `B`-part): the twist 2-cell satisfies the balance relation
`θ_{X ⊗ Y} = c_{Y,X} c_{X,Y} (θ_X ⊗ θ_Y)`. -/
theorem twist_hom_app_tensor (X Y : M.S.carrier) :
    M.twist.hom.app (X ⊗ Y) =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ (M.twist.hom.app X ⊗ₘ M.twist.hom.app Y) := by
  exact BalancedCategory.twist_tensor X Y

/-- Characterisation: `Z(copants)` and `Z(cap)` are two-sided adjoints (of `Z(pants)`, `Z(cup)`). -/
theorem copants_cap_biadjoint :
    M.copants.IsLeftAdjoint ∧ M.copants.IsRightAdjoint ∧ M.cap.IsLeftAdjoint ∧
      M.cap.IsRightAdjoint := by
  exact ⟨⟨_, ⟨M.copantsMul⟩⟩, ⟨_, ⟨M.mulCopants⟩⟩, ⟨_, ⟨M.capUnit⟩⟩, ⟨_, ⟨M.unitCap⟩⟩⟩

/-- Characterisation (Def. 4.1): `Z(cup)` sends the point of `Vect_k` to the unit `𝟙_ S`. -/
theorem unit_obj_point :
    Nonempty (M.unit.obj ((cauchyCompletion.incl k (SingleObj k)).obj (SingleObj.star k)) ≅
      𝟙_ M.S.carrier) := by
  exact ⟨M.unitIso.app _⟩

/-- Degenerate case (the `B`-part): the twist is trivial on the unit, `θ_𝟙 = 𝟙`. -/
theorem twist_hom_app_tensorUnit : M.twist.hom.app (𝟙_ _) = 𝟙 _ := by
  change (BalancedCategory.twist (𝟙_ M.S.carrier)).hom = 𝟙 _
  set t := (BalancedCategory.twist (𝟙_ M.S.carrier)).hom
  have hn := BalancedCategory.twist_naturality (λ_ (𝟙_ M.S.carrier)).hom
  rw [BalancedCategory.twist_tensor, braiding_tensorUnit_left, MonoidalCategory.tensorHom_def,
    id_whiskerLeft, whiskerRight_id, ← unitors_equal, ← unitors_inv_equal] at hn
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at hn
  have h2 : t ≫ t = t ≫ 𝟙 _ := by
    rw [Category.comp_id]; exact ((cancel_epi (λ_ (𝟙_ M.S.carrier)).hom).1 hn).symm
  exact (cancel_epi t).1 h2

/-- Degenerate case: the handle with `𝟙` on both legs is `ε†_A ≫ ε_A`. -/
theorem handle_id_id (A : M.S.carrier) :
    M.handle (𝟙 _) (𝟙 _) A = M.copantsMul.unit.app A ≫ M.mulCopants.counit.app A := by
  unfold ModularData.handle
  rw [endo_id, NatTrans.id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

end Data

section Sphere

open Limits Idempotents

/-- An endomorphism of an additive functor on `Mat_ C` that is the identity on the
objects of `C` is the identity. -/
theorem natTrans_app_mat_eq_id {C : Type*} [Category C] [Preadditive C] {D : Type*}
    [Category D] [Preadditive D] (G : Mat_ C ⥤ D) [G.Additive] (η : G ⟶ G)
    (h : ∀ c : C, η.app ((Mat_.embedding C).obj c) = 𝟙 _) (X : Mat_ C) : η.app X = 𝟙 _ := by
  have hb : η.app (⨁ fun i => (Mat_.embedding C).obj (X.X i)) = 𝟙 _ := by
    have h1 : 𝟙 (G.obj (⨁ fun i => (Mat_.embedding C).obj (X.X i))) =
        ∑ i, G.map (biproduct.π _ i) ≫ G.map (biproduct.ι _ i) := by
      rw [← G.map_id, ← biproduct.total, G.map_sum]
      simp only [G.map_comp]
    calc η.app _ = (∑ i, G.map (biproduct.π _ i) ≫ G.map (biproduct.ι _ i)) ≫ η.app _ := by
          rw [← h1, Category.id_comp]
      _ = ∑ i, G.map (biproduct.π _ i) ≫ G.map (biproduct.ι _ i) := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Category.assoc, η.naturality, h, Category.id_comp]
      _ = 𝟙 _ := h1.symm
  have hn := η.naturality (Mat_.isoBiproductEmbedding X).hom
  rw [hb, Category.comp_id] at hn
  have h2 : G.map (Mat_.isoBiproductEmbedding X).inv ≫ G.map (Mat_.isoBiproductEmbedding X).hom =
      𝟙 _ := by rw [← G.map_comp, Iso.inv_hom_id, G.map_id]
  calc η.app X = η.app X ≫ G.map (Mat_.isoBiproductEmbedding X).hom ≫
        G.map (Mat_.isoBiproductEmbedding X).inv := by
        rw [← G.map_comp, Iso.hom_inv_id, G.map_id, Category.comp_id]
    _ = 𝟙 _ := by
        rw [← Category.assoc, ← hn, ← G.map_comp, Iso.hom_inv_id, G.map_id]

/-- An endomorphism of an additive functor on `Karoubi (Mat_ C)`, the Cauchy completion
of `C`, that is the identity on the objects of `C` is the identity. -/
theorem natTrans_app_karoubi_mat_eq_id {C : Type*} [Category C] [Preadditive C] {D : Type*}
    [Category D] [Preadditive D] (F : Karoubi (Mat_ C) ⥤ D) (hF : F.Additive) (η : F ⟶ F)
    (h : ∀ c : C, η.app ((toKaroubi (Mat_ C)).obj ((Mat_.embedding C).obj c)) = 𝟙 _)
    (P : Karoubi (Mat_ C)) : η.app P = 𝟙 _ := by
  have hm : ∀ X : Mat_ C, η.app ((toKaroubi (Mat_ C)).obj X) = 𝟙 _ := fun X =>
    natTrans_app_mat_eq_id (toKaroubi (Mat_ C) ⋙ F)
      (Functor.whiskerLeft (toKaroubi (Mat_ C)) η) h X
  have hn : F.map (Karoubi.decompId_i P) ≫ η.app ((toKaroubi (Mat_ C)).obj P.X) =
      η.app P ≫ F.map (Karoubi.decompId_i P) := η.naturality (Karoubi.decompId_i P)
  rw [hm] at hn
  have hn' : F.map (Karoubi.decompId_i P) = η.app P ≫ F.map (Karoubi.decompId_i P) :=
    (Category.comp_id _).symm.trans hn
  calc η.app P = η.app P ≫ F.map (Karoubi.decompId_i P) ≫ F.map (Karoubi.decompId_p P) := by
        rw [← F.map_comp, ← Karoubi.decompId, F.map_id, Category.comp_id]
    _ = 𝟙 _ := by
        rw [← Category.assoc, ← hn', ← F.map_comp, ← Karoubi.decompId, F.map_id]

variable {k : Type w} [Field k]

/-- Characterisation: the handle is natural in its object. -/
theorem handle_naturality (M : ModularData.{w, u} k) (τ σ : 𝟭 M.S.carrier ⟶ 𝟭 M.S.carrier)
    {A B : M.S.carrier} (f : A ⟶ B) : f ≫ M.handle τ σ B = M.handle τ σ A ≫ f := by
  unfold ModularData.handle
  have h1 := M.copantsMul.unit.naturality f
  have h2 := (cauchyTensor.endo k τ σ).naturality (M.copants.map f)
  have h3 := M.mulCopants.counit.naturality f
  simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at h1 h2 h3
  rw [← Category.assoc, h1, Category.assoc, ← Functor.map_comp_assoc, h2,
    Functor.map_comp_assoc, h3, Category.assoc, Category.assoc]

/-- Characterisation: the anomaly `ε† θ ε` is a 2-endomorphism of the sphere, so it is the
identity exactly when its component at the unit object is. -/
theorem isAnomalyFree_iff_unit (M : ModularStructure.{w, u} k) :
    M.IsAnomalyFree ↔ M.cap.map (M.handle M.twist.hom (𝟙 _) (𝟙_ _)) = 𝟙 _ := by
  have hconj : ∀ {A B : M.S.carrier} (i : A ≅ B),
      M.cap.map (M.handle M.twist.hom (𝟙 _) A) = 𝟙 _ →
        M.cap.map (M.handle M.twist.hom (𝟙 _) B) = 𝟙 _ := by
    intro A B i h
    have hn := handle_naturality M.toModularData M.twist.hom (𝟙 _) i.hom
    have h' : M.handle M.twist.hom (𝟙 _) B = i.inv ≫ M.handle M.twist.hom (𝟙 _) A ≫ i.hom := by
      rw [← hn, Iso.inv_hom_id_assoc]
    rw [h', M.cap.map_comp, M.cap.map_comp, h, Category.id_comp, ← M.cap.map_comp,
      Iso.inv_hom_id, M.cap.map_id]
  refine Iff.symm ⟨?_, ?_⟩
  · intro h V
    let η : M.unit ⋙ M.cap ⟶ M.unit ⋙ M.cap :=
      { app := fun V => M.cap.map (M.handle M.twist.hom (𝟙 _) (M.unit.obj V))
        naturality := fun V W f => by
          simp only [Functor.comp_map]
          rw [← Functor.map_comp, ← Functor.map_comp, handle_naturality] }
    have hA : (M.unit ⋙ M.cap).Additive := inferInstance
    exact natTrans_app_karoubi_mat_eq_id (M.unit ⋙ M.cap) hA η
      (fun c => hconj (M.unitIso.app c).symm h) V
  · intro h
    exact hconj (M.unitIso.app (SingleObj.star k)) (h _)

end Sphere

section Structure

variable (M : ModularStructure.{w, u} k)

/-- Characterisation: the comparisons (25), (26) are invertible, with inverses (31), (32). -/
theorem isIso_phi (A B : M.S.carrier) :
    IsIso (M.phi (M.mulLeft A)) ∧ IsIso (M.phi (M.mulRight B)) :=
  ⟨⟨M.phiInv _, M.phiL_phiInv A, M.phiInv_phiL A⟩, ⟨M.phiInv _, M.phiR_phiInv B, M.phiInv_phiR B⟩⟩

/-- Characterisation: the two modularity relations (36), (36)z give the same handle,
`θ ⊗ θ⁻¹` and `θ⁻¹ ⊗ θ`. -/
theorem handle_twist_inv_comm (A : M.S.carrier) :
    M.handle M.twist.hom M.twist.inv A = M.handle M.twist.inv M.twist.hom A := by
  rw [M.modular A, M.modular' A]

/-- Characterisation: anomaly-freeness (37) compares the `θ`-sphere, `θ` on the left leg, with
the `µ†µ`-sphere on the right leg, which is the identity by pivotality (35). -/
theorem isAnomalyFree_iff_pivotal : M.IsAnomalyFree ↔
    M.cap.map (M.handle M.twist.hom (𝟙 _) (𝟙_ _)) = M.cap.map (M.handle (𝟙 _) M.pmu (𝟙_ _)) := by
  rw [M.pivotal, isAnomalyFree_iff_unit]

/-- Characterisation: the same with the `µ†µ`-sphere on the left leg, by (35)z. -/
theorem isAnomalyFree_iff_pivotal' : M.IsAnomalyFree ↔
    M.cap.map (M.handle M.twist.hom (𝟙 _) (𝟙_ _)) = M.cap.map (M.handle M.pmu (𝟙 _) (𝟙_ _)) := by
  rw [M.pivotal', isAnomalyFree_iff_unit]

end Structure

section VectP

variable {k : Type w} [Field k]

/-- Exclusion (BDSV §5, Lemma 5.19): for `p * p ≠ 1` the data `vect p` extend to no modular
structure; modularity (36) at `𝟙_` forces `p⁻¹ = p`. -/
theorem vectDataP_not_extends (p : k) (hp : p ≠ 0) (hp2 : p * p ≠ 1)
    (M : ModularStructure.{w, w + 1} k) : M.toModularData ≠ vectDataP k p hp := by
  obtain ⟨D, _, _, _, _, _, _, _, modular, _⟩ := M
  rintro rfl
  have h := modular (𝟙_ _)
  rw [vectDataP_handle, vectDataP_pmu_app] at h
  change p⁻¹ • (vectData k).handle (vectData k).twist.hom (vectData k).twist.inv _ = _ at h
  rw [vectData_twist_hom, vectData_twist_inv, vectData_handle_id,
    smul_id_tensorUnit_eq_iff] at h
  exact hp2 ((show p * p = p⁻¹ * p by rw [h]).trans (inv_mul_cancel₀ hp))

/-- BDSV Lemma 5.19, Remark 5.20: `vect (−1)` is not anomaly-free when
`2 ≠ 0`; its anomaly is `p⁻¹ = −1`. -/
theorem vectP_not_isAnomalyFree (h2 : (2 : k) ≠ 0) :
    ¬ (vectP k (-1) (neg_ne_zero.2 one_ne_zero) (by rw [neg_mul_neg, one_mul])).IsAnomalyFree := by
  intro h
  rw [isAnomalyFree_iff_unit] at h
  change (vectDataP k (-1) (neg_ne_zero.2 one_ne_zero)).cap.map
    ((vectDataP k (-1) (neg_ne_zero.2 one_ne_zero)).handle
      (vectData k).twist.hom (𝟙 _) (𝟙_ _)) = 𝟙 _ at h
  rw [vectDataP_handle] at h
  change (vectData k).cap.map ((-1)⁻¹ • (vectData k).handle (vectData k).twist.hom (𝟙 _) _) =
    𝟙 _ at h
  rw [vectData_twist_hom, vectData_handle_id] at h
  have : (vectData k).cap.Faithful :=
    inferInstanceAs (unitL k).asEquivalence.inverse.Faithful
  have h' := (vectData k).cap.map_injective (h.trans ((vectData k).cap.map_id _).symm)
  rw [← one_smul k (𝟙 (𝟙_ (vectData k).S.carrier)), smul_smul, mul_one,
    smul_id_tensorUnit_eq_iff] at h'
  exact h2 (by linear_combination -h')

/-- Value (BDSV Lemma 5.19, Remark 5.20): the anomaly of `vect p` is `p⁻¹`, so that `vect p` is
anomaly-free exactly when `p = 1`. -/
theorem vectP_isAnomalyFree_iff (p : k) (hp : p ≠ 0) (hp2 : p * p = 1) :
    (vectP k p hp hp2).IsAnomalyFree ↔ p = 1 := by
  have : (vectData k).cap.Faithful :=
    inferInstanceAs (unitL k).asEquivalence.inverse.Faithful
  have key : (vectP k p hp hp2).IsAnomalyFree ↔
      (vectData k).cap.map (p⁻¹ • 𝟙 (𝟙_ (vectData k).S.carrier)) = 𝟙 _ := by
    rw [isAnomalyFree_iff_unit]
    change (vectDataP k p hp).cap.map
      ((vectDataP k p hp).handle (vectData k).twist.hom (𝟙 _) (𝟙_ _)) = 𝟙 _ ↔ _
    rw [vectDataP_handle]
    change (vectData k).cap.map (p⁻¹ • (vectData k).handle (vectData k).twist.hom (𝟙 _) _) =
      𝟙 _ ↔ _
    rw [vectData_twist_hom, vectData_handle_id]
  rw [key]
  constructor
  · intro h
    have h' := (vectData k).cap.map_injective (h.trans ((vectData k).cap.map_id _).symm)
    rw [← one_smul k (𝟙 (𝟙_ (vectData k).S.carrier)), smul_smul, mul_one,
      smul_id_tensorUnit_eq_iff] at h'
    exact inv_eq_one.1 h'
  · rintro rfl
    rw [inv_one, one_smul]
    exact (vectData k).cap.map_id _

variable (k) in
/-- Inhabitation: `vect 1` (`Vect_k`) is a modular structure. -/
theorem nonempty_modularStructure : Nonempty (ModularStructure.{w, w + 1} k) := ⟨vect k⟩

variable (k) in
/-- Test (positive half, the witness's `vect_isAnomalyFree`): `vect 1` is anomaly-free. -/
theorem vect_one_isAnomalyFree : (vect k).IsAnomalyFree := vect_isAnomalyFree k

/-- Exclusion at `ℂ`, `p = 2`: some modular data extend to no modular structure. -/
theorem exists_modularData_not_extends :
    ∃ D : ModularData.{0, 1} ℂ, ∀ M : ModularStructure.{0, 1} ℂ, M.toModularData ≠ D :=
  ⟨vectDataP ℂ 2 two_ne_zero, vectDataP_not_extends 2 two_ne_zero (by norm_num)⟩

/-- At `ℂ`: `vect 1` is anomaly-free and `vect (−1)` is not (BDSV Lemma 5.19). -/
theorem isAnomalyFree_vect_one_not_neg_one :
    (vect ℂ).IsAnomalyFree ∧ ¬ (vectP ℂ (-1) (neg_ne_zero.2 one_ne_zero)
      (by rw [neg_mul_neg, one_mul])).IsAnomalyFree :=
  ⟨vect_isAnomalyFree ℂ, vectP_not_isAnomalyFree two_ne_zero⟩

/-- At `ℚ`, a field that is not algebraically closed: `vect 1` is anomaly-free and
`vect (−1)` is not. -/
theorem isAnomalyFree_vect_one_not_neg_one_rat :
    (vect ℚ).IsAnomalyFree ∧ ¬ (vectP ℚ (-1) (neg_ne_zero.2 one_ne_zero)
      (by rw [neg_mul_neg, one_mul])).IsAnomalyFree :=
  ⟨vect_isAnomalyFree ℚ, vectP_not_isAnomalyFree two_ne_zero⟩

/-- Inhabitation of the data `vect (−1)` (BDSV Lemma 5.19, `p * p = 1`): some modular structure
on `Vect_ℂ` has the data `vectDataP ℂ (−1)`. Pivotality (35) is proved here on the data, so a
pivotality without `µ†µ` fails here: the capped untwisted handle of `vect (−1)` is `−1`. -/
theorem exists_extends_vectDataP_neg_one :
    ∃ M : ModularStructure.{0, 1} ℂ,
      M.toModularData = vectDataP ℂ (-1) (neg_ne_zero.2 one_ne_zero) :=
  ⟨{ vectP ℂ (-1) (neg_ne_zero.2 one_ne_zero) (by rw [neg_mul_neg, one_mul]) with
      pivotal := by
        change (vectDataP ℂ (-1) (neg_ne_zero.2 one_ne_zero)).cap.map
          ((vectDataP ℂ (-1) (neg_ne_zero.2 one_ne_zero)).handle (𝟙 _)
            (vectDataP ℂ (-1) (neg_ne_zero.2 one_ne_zero)).pmu (𝟙_ _)) = 𝟙 _
        rw [vectDataP_handle, vectData_handle_smul_right ℂ (-1) (𝟙 _) (𝟙 _) _
          (fun X => vectDataP_pmu_app (k := ℂ) (-1) (neg_ne_zero.2 one_ne_zero) X),
          vectData_handle_id, smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 one_ne_zero), one_smul]
        exact (vectData ℂ).cap.map_id _ }, rfl⟩

end VectP

section ZeroStructure

variable (k : Type w) [Field k]

open Limits ZeroObject

/-- Degenerate case: the modular data on the zero category `S = 0`; `Z(copants)`, `Z(cap)` are
zero and `Z(cup)` is constant. -/
def zeroData : ModularData.{w, w} k where
  S := zeroS k
  monoidal := zeroCatMonoidal
  monoidalPreadditive := zeroCatMonoidalPreadditive
  monoidalLinear := zeroCatMonoidalLinear k
  braided := zeroCatBraided
  balanced := zeroCatBalanced
  copants := constZero ZeroCat.{w} (cauchyTensor k ZeroCat.{w} ZeroCat.{w}).carrier
  cap := constZero ZeroCat.{w} (unitCategory k).carrier
  unit := constPt (unitCategory k).carrier
  unitIso := NatIso.ofComponents (fun _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩) fun _ => rfl
  copantsAdditive := constZero_additive _ _
  copantsLinear := constZero_linear k _ _
  capAdditive := constZero_additive _ _
  capLinear := constZero_linear k _ _
  unitAdditive := constPt_additive _
  unitLinear := constPt_linear k _
  mulCopants := adjPtZero (tensorLift k ZeroCat.{w})
  copantsMul := adjZeroPt (tensorLift k ZeroCat.{w})
  unitCap := adjPtZero (constPt (unitCategory k).carrier)
  capUnit := adjZeroPt (constPt (unitCategory k).carrier)

/-- Degenerate case: the modular structure on the zero category; every relation is an equation
between endomorphisms of zero objects. -/
def zeroModularStructure : ModularStructure.{w, w} k where
  toModularData := zeroData k
  phiL_phiInv _ := by ext; exact (zeroTensor_subsingleton k _ _).elim _ _
  phiInv_phiL _ := by ext; exact (zeroTensor_subsingleton k _ _).elim _ _
  phiR_phiInv _ := by ext; exact (zeroTensor_subsingleton k _ _).elim _ _
  phiInv_phiR _ := by ext; exact (zeroTensor_subsingleton k _ _).elim _ _
  ribbon _ _ := (isZero_zero _).eq_of_src _ _
  pivotal := (isZero_zero _).eq_of_src _ _
  pivotal' := (isZero_zero _).eq_of_src _ _
  modular _ := rfl
  modular' _ := rfl

/-- Degenerate case decided: the zero category carries a modular structure, and it is
anomaly-free (the capped sphere is an endomorphism of the zero object). -/
theorem zeroModularStructure_isAnomalyFree : (zeroModularStructure k).IsAnomalyFree :=
  fun _ => (isZero_zero _).eq_of_src _ _

end ZeroStructure

end Bordism.ModularStructureSanity
