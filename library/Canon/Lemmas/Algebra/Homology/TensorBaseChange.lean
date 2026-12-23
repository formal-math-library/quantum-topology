import Canon.Algebra.Homology.DerivedCategory.Perfect
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The projection formula for complexes along a map of rings

For a map of commutative rings `φ : R → S`, a complex `K` of `S`-modules and a complex `L` of
`R`-modules, `K ⊗_S (S ⊗_R L)` restricted to `R` is `K ⊗_R L`.

## Main results

* `ModuleCat.tensorExtendScalarsIso`: the isomorphism for modules;
* `CochainComplex.tensorExtendScalarsIso`: the isomorphism for complexes;
* `CochainComplex.IsKFlat.restrictScalars`: along a flat map, restriction of scalars preserves
  K-flatness.
-/

universe u

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct ChangeOfRings

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

namespace ModuleCat

/-- The projection formula, as a linear equivalence. -/
def tensorExtendScalarsEquiv (M : ModuleCat.{u} S) (N : ModuleCat.{u} R) :
    ↥((restrictScalars φ).obj (M ⊗ (extendScalars φ).obj N)) ≃ₗ[R]
      ↥((restrictScalars φ).obj M ⊗ N) :=
  letI := φ.toAlgebra
  letI : Module R M := Module.compHom M φ
  haveI : IsScalarTower R S M := ⟨fun r s m ↦ by
    change (φ r * s) • m = φ r • (s • m)
    rw [mul_smul]⟩
  let e := (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S M N).restrictScalars R
  { e with map_smul' := fun r x ↦ e.map_smul r x }

/-- The projection formula for modules along a map of rings. -/
def tensorExtendScalarsIso (M : ModuleCat.{u} S) (N : ModuleCat.{u} R) :
    (restrictScalars φ).obj (M ⊗ (extendScalars φ).obj N) ≅ (restrictScalars φ).obj M ⊗ N :=
  (tensorExtendScalarsEquiv φ M N).toModuleIso

variable {φ}

lemma tensorExtendScalarsIso_hom_tmul (M : ModuleCat.{u} S) (N : ModuleCat.{u} R) (m : M) (s : S)
    (n : N) :
    (tensorExtendScalarsIso φ M N).hom (m ⊗ₜ[S] ((s ⊗ₜ[R, φ] n : (extendScalars φ).obj N))) =
      (show (restrictScalars φ).obj M from s • m) ⊗ₜ[R] n :=
  rfl

/-- The projection formula is natural in both modules. -/
lemma tensorExtendScalarsIso_hom_natural {M M' : ModuleCat.{u} S} {N N' : ModuleCat.{u} R}
    (f : M ⟶ M') (g : N ⟶ N') :
    (restrictScalars φ).map (f ⊗ₘ (extendScalars φ).map g) ≫
        (tensorExtendScalarsIso φ M' N').hom =
      (tensorExtendScalarsIso φ M N).hom ≫ ((restrictScalars φ).map f ⊗ₘ g) := by
  refine hom_ext (LinearMap.ext fun x ↦ ?_)
  change (tensorExtendScalarsIso φ M' N').hom ((f ⊗ₘ (extendScalars φ).map g) x) =
    ((restrictScalars φ).map f ⊗ₘ g) ((tensorExtendScalarsIso φ M N).hom x)
  induction x using TensorProduct.induction_on with
  | zero => repeat erw [map_zero]
  | add x y hx hy => erw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul m y =>
    induction y using TensorProduct.induction_on with
    | zero =>
      erw [TensorProduct.tmul_zero]
      repeat erw [map_zero]
    | add y z hy hz =>
      erw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hy, hz]
    | tmul s n =>
      let a : S := s
      change (tensorExtendScalarsIso φ M' N').hom
          (f m ⊗ₜ[S] ((a ⊗ₜ[R, φ] g n : (extendScalars φ).obj N'))) =
        (show (restrictScalars φ).obj M' from f (a • m)) ⊗ₜ[R] g n
      erw [tensorExtendScalarsIso_hom_tmul]
      rw [map_smul]

end ModuleCat

namespace CochainComplex

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ModuleCat (restrictScalars extendScalars)

instance additive_extendScalars : (ModuleCat.extendScalars.{u, u, u} φ).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ).left_adjoint_additive

variable (K : CochainComplex (ModuleCat.{u} S) ℤ) (L : CochainComplex (ModuleCat.{u} R) ℤ)

/-- The extension of scalars of a complex. -/
abbrev extend : CochainComplex (ModuleCat.{u} S) ℤ :=
  ((extendScalars φ).mapHomologicalComplex _).obj L

/-- The restriction of scalars of a complex. -/
abbrev restrict : CochainComplex (ModuleCat.{u} R) ℤ :=
  ((restrictScalars φ).mapHomologicalComplex _).obj K

/-- The inclusion of a summand of the restriction of scalars of `K ⊗ (S ⊗ L)`. -/
abbrev ιRestrictTensor (i j n : ℤ) (h : i + j = n) :
    (restrictScalars φ).obj (K.X i ⊗ (extend φ L).X j) ⟶
      (restrictScalars φ).obj ((HomologicalComplex.tensorObj K (extend φ L)).X n) :=
  (restrictScalars φ).map (HomologicalComplex.ιTensorObj K (extend φ L) i j n h)

variable {φ K L} in
/-- Maps out of a degree of the restricted tensor product are determined on summands. -/
lemma restrictTensor_hom_ext {n : ℤ} {A : ModuleCat.{u} R}
    {f g : (restrictScalars φ).obj ((HomologicalComplex.tensorObj K (extend φ L)).X n) ⟶ A}
    (h : ∀ i j (hij : i + j = n), ιRestrictTensor φ K L i j n hij ≫ f =
      ιRestrictTensor φ K L i j n hij ≫ g) : f = g :=
  (isColimitOfPreserves (restrictScalars φ) (colimit.isColimit _)).hom_ext
    fun ⟨⟨(i, j), hij⟩⟩ ↦ h i j hij

/-- The projection formula in one degree, from the restricted tensor product. -/
def tensorExtendHom (n : ℤ) :
    (restrictScalars φ).obj ((HomologicalComplex.tensorObj K (extend φ L)).X n) ⟶
      (HomologicalComplex.tensorObj (restrict φ K) L).X n :=
  (isColimitOfPreserves (restrictScalars φ) (colimit.isColimit _)).desc
    (Cocone.mk _ (Discrete.natTrans fun p ↦
      (ModuleCat.tensorExtendScalarsIso φ (K.X p.as.1.1) (L.X p.as.1.2)).hom ≫
        HomologicalComplex.ιTensorObj (restrict φ K) L p.as.1.1 p.as.1.2 n p.as.2))

@[reassoc]
lemma ι_tensorExtendHom (i j n : ℤ) (h : i + j = n) :
    ιRestrictTensor φ K L i j n h ≫ tensorExtendHom φ K L n =
      (ModuleCat.tensorExtendScalarsIso φ (K.X i) (L.X j)).hom ≫
        HomologicalComplex.ιTensorObj (restrict φ K) L i j n h := by
  exact (isColimitOfPreserves (restrictScalars φ)
    (colimit.isColimit (Discrete.functor _))).fac _ (Discrete.mk (⟨(i, j), h⟩ :
    (ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) ⁻¹' {n}))

/-- The projection formula in one degree, to the restricted tensor product. -/
def tensorExtendInv (n : ℤ) :
    (HomologicalComplex.tensorObj (restrict φ K) L).X n ⟶
      (restrictScalars φ).obj ((HomologicalComplex.tensorObj K (extend φ L)).X n) :=
  HomologicalComplex.mapBifunctorDesc fun i j h ↦
    (ModuleCat.tensorExtendScalarsIso φ (K.X i) (L.X j)).inv ≫ ιRestrictTensor φ K L i j n h

/-- The projection formula commutes with the differentials. -/
lemma tensorExtendHom_comm (n m : ℤ) (hnm : n + 1 = m) :
    tensorExtendHom φ K L n ≫ (HomologicalComplex.tensorObj (restrict φ K) L).d n m =
      (restrictScalars φ).map ((HomologicalComplex.tensorObj K (extend φ L)).d n m) ≫
        tensorExtendHom φ K L m := by
  refine restrictTensor_hom_ext fun i j h ↦ ?_
  rw [ι_tensorExtendHom_assoc]
  change _ = (restrictScalars φ).map (HomologicalComplex.ιTensorObj K (extend φ L) i j n h) ≫
    (restrictScalars φ).map ((HomologicalComplex.tensorObj K (extend φ L)).d n m) ≫ _
  erw [← Functor.map_comp_assoc]
  have hd : HomologicalComplex.ιTensorObj K (extend φ L) i j n h ≫
      (HomologicalComplex.tensorObj K (extend φ L)).d n m =
        HomologicalComplex.mapBifunctor.d₁ K (extend φ L) (curriedTensor (ModuleCat.{u} S))
          (ComplexShape.up ℤ) i j m +
        HomologicalComplex.mapBifunctor.d₂ K (extend φ L) (curriedTensor (ModuleCat.{u} S))
          (ComplexShape.up ℤ) i j m := by
    rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
      HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂]
  rw [hd, HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    Preadditive.comp_add]
  have hi : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
  have hj : (ComplexShape.up ℤ).Rel j (j + 1) := rfl
  rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ hi j m (by simp; omega),
    HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ i hj m (by simp; omega),
    HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ hi j m (by simp; omega),
    HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ i hj m (by simp; omega)]
  have h₁ := ModuleCat.tensorExtendScalarsIso_hom_natural (φ := φ) (K.d i (i + 1)) (𝟙 (L.X j))
  have h₂ := ModuleCat.tensorExtendScalarsIso_hom_natural (φ := φ) (𝟙 (K.X i)) (L.d j (j + 1))
  simp only [CategoryTheory.Functor.map_id, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_tensorHom] at h₁ h₂
  have e₁ : (restrictScalars φ).map (K.d i (i + 1) ▷ (extend φ L).X j ≫
      HomologicalComplex.ιTensorObj K (extend φ L) (i + 1) j m (by omega)) ≫
        tensorExtendHom φ K L m =
      (ModuleCat.tensorExtendScalarsIso φ (K.X i) (L.X j)).hom ≫
        (restrict φ K).d i (i + 1) ▷ L.X j ≫
          HomologicalComplex.ιTensorObj (restrict φ K) L (i + 1) j m (by omega) := by
    rw [Functor.map_comp, Category.assoc]
    erw [ι_tensorExtendHom, reassoc_of% h₁]
    rfl
  have e₂ : (restrictScalars φ).map (K.X i ◁ (extend φ L).d j (j + 1) ≫
      HomologicalComplex.ιTensorObj K (extend φ L) i (j + 1) m (by omega)) ≫
        tensorExtendHom φ K L m =
      (ModuleCat.tensorExtendScalarsIso φ (K.X i) (L.X j)).hom ≫
        (restrict φ K).X i ◁ L.d j (j + 1) ≫
          HomologicalComplex.ιTensorObj (restrict φ K) L i (j + 1) m (by omega) := by
    rw [Functor.map_comp, Category.assoc]
    erw [ι_tensorExtendHom, reassoc_of% h₂]
    rfl
  simp only [Units.smul_def, Functor.map_add, Functor.map_zsmul, Preadditive.add_comp,
    Preadditive.zsmul_comp, curriedTensor_map_app, curriedTensor_obj_map]
  erw [e₁, e₂, Preadditive.comp_zsmul, Preadditive.comp_zsmul]

/-- **Projection formula** for complexes: `K ⊗_S (S ⊗_R L)` restricted to `R` is `K ⊗_R L`. -/
def tensorExtendScalarsIso :
    restrict φ (HomologicalComplex.tensorObj K (extend φ L)) ≅
      HomologicalComplex.tensorObj (restrict φ K) L :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      { hom := tensorExtendHom φ K L n
        inv := tensorExtendInv φ K L n
        hom_inv_id := restrictTensor_hom_ext fun i j h ↦ by
          simp [ι_tensorExtendHom_assoc, tensorExtendInv]
          erw [Category.comp_id]
        inv_hom_id := HomologicalComplex.mapBifunctor.hom_ext fun i j h ↦ by
          simp [ι_tensorExtendHom, tensorExtendInv] })
    (tensorExtendHom_comm φ K L)

variable {φ K}

/-- Restriction of scalars along a flat map preserves K-flatness. -/
theorem IsKFlat.restrictScalars (hφ : φ.Flat) (hK : K.IsKFlat) : (restrict φ K).IsKFlat := by
  intro L _ hL
  have : PreservesFiniteLimits (extendScalars φ) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hφ
  have hL' : (extend φ L).Acyclic := fun n ↦ (hL n).map (extendScalars φ)
  intro n
  exact ShortComplex.exact_of_iso ((HomologicalComplex.shortComplexFunctor _ _ n).mapIso
      (tensorExtendScalarsIso φ K L)) ((hK (extend φ L) hL' n).map (ModuleCat.restrictScalars φ))

end CochainComplex
