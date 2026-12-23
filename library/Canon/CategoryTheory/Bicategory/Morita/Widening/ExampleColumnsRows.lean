import Canon.CategoryTheory.Bicategory.Morita.Sanity
import Canon.CategoryTheory.Bicategory.Morita.Widening.Agreement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Constructions

universe v u

open CategoryTheory MonoidalCategory Limits MonObj
open scoped TensorProduct

namespace CategoryTheory.MoritaColumnsRows

attribute [local instance] Bimod.monBicategory

open CategoryTheory.MoritaSanity Matrix

noncomputable def cMon : Mon (ModuleCat.{0} ℂ) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of ℂ ℂ)

noncomputable abbrev V2 : ModuleCat.{0} ℂ := ModuleCat.of ℂ (Fin 2 → ℂ)

noncomputable def colBimod : Bimod matMon cMon where
  X := V2
  actLeft := ModuleCat.ofHom (TensorProduct.lift (Matrix.mulVecBilin ℂ ℂ))
  one_actLeft := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro z v
    change (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (show ℂ from z)) *ᵥ
        (show Fin 2 → ℂ from v) = (show ℂ from z) • (show Fin 2 → ℂ from v)
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  left_assoc := by
    apply ModuleCat.MonoidalCategory.tensor_ext₃'
    intro a b v
    change ((show Matrix (Fin 2) (Fin 2) ℂ from a) * (show Matrix (Fin 2) (Fin 2) ℂ from b)) *ᵥ
        (show Fin 2 → ℂ from v) = (show Matrix (Fin 2) (Fin 2) ℂ from a) *ᵥ
        ((show Matrix (Fin 2) (Fin 2) ℂ from b) *ᵥ (show Fin 2 → ℂ from v))
    exact (Matrix.mulVec_mulVec _ _ _).symm
  actRight := ModuleCat.ofHom (TensorProduct.lift (LinearMap.lsmul ℂ (Fin 2 → ℂ)).flip)
  actRight_one := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro v z
    rfl
  right_assoc := by
    apply ModuleCat.MonoidalCategory.tensor_ext₃
    intro v z w
    change ((show ℂ from z) * (show ℂ from w)) • (show Fin 2 → ℂ from v) =
      (show ℂ from w) • (show ℂ from z) • (show Fin 2 → ℂ from v)
    rw [mul_comm, mul_smul]
  middle_assoc := by
    apply ModuleCat.MonoidalCategory.tensor_ext₃'
    intro a v z
    change (show ℂ from z) • ((show Matrix (Fin 2) (Fin 2) ℂ from a) *ᵥ (show Fin 2 → ℂ from v)) =
      (show Matrix (Fin 2) (Fin 2) ℂ from a) *ᵥ ((show ℂ from z) • (show Fin 2 → ℂ from v))
    exact (Matrix.mulVec_smul _ _ _).symm

noncomputable def rowBimod : Bimod cMon matMon where
  X := V2
  actLeft := ModuleCat.ofHom (TensorProduct.lift (LinearMap.lsmul ℂ (Fin 2 → ℂ)))
  one_actLeft := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro z v
    rfl
  left_assoc := by
    apply ModuleCat.MonoidalCategory.tensor_ext₃'
    intro z w v
    change ((show ℂ from z) * (show ℂ from w)) • (show Fin 2 → ℂ from v) =
      (show ℂ from z) • (show ℂ from w) • (show Fin 2 → ℂ from v)
    rw [mul_smul]
  actRight := ModuleCat.ofHom (TensorProduct.lift (Matrix.vecMulBilin ℂ ℂ))
  actRight_one := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro v z
    change (show Fin 2 → ℂ from v) ᵥ* (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (show ℂ from z)) =
      (show ℂ from z) • (show Fin 2 → ℂ from v)
    rw [Algebra.algebraMap_eq_smul_one, Matrix.vecMul_smul, Matrix.vecMul_one]
  right_assoc := by
    apply ModuleCat.MonoidalCategory.tensor_ext₃
    intro v a b
    change (show Fin 2 → ℂ from v) ᵥ*
        ((show Matrix (Fin 2) (Fin 2) ℂ from a) * (show Matrix (Fin 2) (Fin 2) ℂ from b)) =
      ((show Fin 2 → ℂ from v) ᵥ* (show Matrix (Fin 2) (Fin 2) ℂ from a)) ᵥ*
        (show Matrix (Fin 2) (Fin 2) ℂ from b)
    exact (Matrix.vecMul_vecMul _ _ _).symm
  middle_assoc := by
    apply ModuleCat.MonoidalCategory.tensor_ext₃'
    intro z v a
    change ((show ℂ from z) • (show Fin 2 → ℂ from v)) ᵥ* (show Matrix (Fin 2) (Fin 2) ℂ from a) =
      (show ℂ from z) • ((show Fin 2 → ℂ from v) ᵥ* (show Matrix (Fin 2) (Fin 2) ℂ from a))
    exact Matrix.smul_vecMul _ _ _

noncomputable def outerProd : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  TensorProduct.lift (vecMulVecBilin ℂ ℂ)

noncomputable def colLin (j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun a i := a i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem colLin_apply (j : Fin 2) (a : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    colLin j a i = a i j :=
  rfl

noncomputable def outerSec : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) :=
  ∑ j : Fin 2, (TensorProduct.mk ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).flip (Pi.single j 1) ∘ₗ colLin j

theorem outerProd_tmul (v r : Fin 2 → ℂ) : outerProd (v ⊗ₜ r) = Matrix.vecMulVec v r :=
  rfl

theorem outerProd_outerSec (a : Matrix (Fin 2) (Fin 2) ℂ) : outerProd (outerSec a) = a := by
  simp only [outerSec, Fin.sum_univ_two, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply, map_add, outerProd, TensorProduct.lift.tmul,
    vecMulVecBilin_apply_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec, Pi.single_apply]

theorem outerSec_outerProd (v r : Fin 2 → ℂ) : outerSec (outerProd (v ⊗ₜ r)) = v ⊗ₜ r := by
  have hc : ∀ j : Fin 2, colLin j (outerProd (v ⊗ₜ r)) = r j • v := by
    intro j
    funext i
    simp [outerProd_tmul, Matrix.vecMulVec, mul_comm]
  have hr : r 0 • (Pi.single 0 1 : Fin 2 → ℂ) + r 1 • (Pi.single 1 1 : Fin 2 → ℂ) = r := by
    funext k
    fin_cases k <;> simp
  simp only [outerSec, Fin.sum_univ_two, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply, hc]
  rw [TensorProduct.smul_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_add, hr]

noncomputable def counitX : (colBimod.tensorBimod rowBimod).X ⟶ matMon.X :=
  coequalizer.desc (ModuleCat.ofHom outerProd) (by
    apply ModuleCat.MonoidalCategory.tensor_ext₃'
    intro v z r
    change outerProd (((show ℂ from z) • (show Fin 2 → ℂ from v)) ⊗ₜ (show Fin 2 → ℂ from r)) =
      outerProd ((show Fin 2 → ℂ from v) ⊗ₜ ((show ℂ from z) • (show Fin 2 → ℂ from r)))
    rw [TensorProduct.smul_tmul])

theorem counitX_tπ (x : colBimod.X ⊗[ℂ] rowBimod.X) :
    counitX.hom (MoritaContext.tπ colBimod rowBimod x) = outerProd x := by
  have h := coequalizer.π_desc (ModuleCat.ofHom outerProd)
    (show (colBimod.actRight ▷ rowBimod.X) ≫ ModuleCat.ofHom outerProd =
      ((α_ colBimod.X cMon.X rowBimod.X).hom ≫ colBimod.X ◁ rowBimod.actLeft) ≫
        ModuleCat.ofHom outerProd by
      apply ModuleCat.MonoidalCategory.tensor_ext₃'
      intro v z r
      change outerProd (((show ℂ from z) • (show Fin 2 → ℂ from v)) ⊗ₜ (show Fin 2 → ℂ from r)) =
        outerProd ((show Fin 2 → ℂ from v) ⊗ₜ ((show ℂ from z) • (show Fin 2 → ℂ from r)))
      rw [TensorProduct.smul_tmul])
  exact congrArg (fun g => ModuleCat.Hom.hom g x) h

noncomputable def counitXIso : (colBimod.tensorBimod rowBimod).X ≅ matMon.X where
  hom := counitX
  inv := ModuleCat.ofHom outerSec ≫ coequalizer.π _ _
  hom_inv_id := by
    apply coequalizer.hom_ext
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro v r
    change MoritaContext.tπ colBimod rowBimod
        (outerSec (counitX.hom (MoritaContext.tπ colBimod rowBimod (v ⊗ₜ r)))) =
      MoritaContext.tπ colBimod rowBimod (v ⊗ₜ r)
    rw [counitX_tπ]
    exact congrArg (MoritaContext.tπ colBimod rowBimod) (outerSec_outerProd v r)
  inv_hom_id := by
    ext a
    change counitX.hom (MoritaContext.tπ colBimod rowBimod (outerSec a)) = a
    exact (counitX_tπ _).trans (outerProd_outerSec a)

noncomputable def counitIso : colBimod.tensorBimod rowBimod ≅ Bimod.regular matMon :=
  Bimod.isoOfIso counitXIso
    (by
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro a t
      obtain ⟨y, rfl⟩ := MoritaContext.tπ_surjective colBimod rowBimod t
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.tmul_zero]
      | tmul v r =>
        change counitX.hom ((colBimod.tensorBimod rowBimod).actLeft.hom
            (a ⊗ₜ MoritaContext.tπ colBimod rowBimod (v ⊗ₜ r))) =
          μ[matMon.X].hom (a ⊗ₜ counitX.hom (MoritaContext.tπ colBimod rowBimod (v ⊗ₜ r)))
        rw [MoritaContext.actLeft_tπ_tmul, counitX_tπ, counitX_tπ]
        change Matrix.vecMulVec ((show Matrix (Fin 2) (Fin 2) ℂ from a) *ᵥ
            (show Fin 2 → ℂ from v)) (show Fin 2 → ℂ from r) =
          (show Matrix (Fin 2) (Fin 2) ℂ from a) *
            Matrix.vecMulVec (show Fin 2 → ℂ from v) (show Fin 2 → ℂ from r)
        exact (Matrix.mul_vecMulVec _ _ _).symm
      | add x y hx hy =>
        rw [map_add, TensorProduct.tmul_add, map_add, map_add, hx, hy])
    (by
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro t b
      obtain ⟨y, rfl⟩ := MoritaContext.tπ_surjective colBimod rowBimod t
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.zero_tmul]
      | tmul v r =>
        change counitX.hom ((colBimod.tensorBimod rowBimod).actRight.hom
            (MoritaContext.tπ colBimod rowBimod (v ⊗ₜ r) ⊗ₜ b)) =
          μ[matMon.X].hom (counitX.hom (MoritaContext.tπ colBimod rowBimod (v ⊗ₜ r)) ⊗ₜ b)
        rw [MoritaContext.actRight_tπ_tmul, counitX_tπ, counitX_tπ]
        change Matrix.vecMulVec (show Fin 2 → ℂ from v) ((show Fin 2 → ℂ from r) ᵥ*
            (show Matrix (Fin 2) (Fin 2) ℂ from b)) =
          Matrix.vecMulVec (show Fin 2 → ℂ from v) (show Fin 2 → ℂ from r) *
            (show Matrix (Fin 2) (Fin 2) ℂ from b)
        exact (Matrix.vecMulVec_mul _ _ _).symm
      | add x y hx hy =>
        rw [map_add, TensorProduct.add_tmul, map_add, map_add, hx, hy])

noncomputable def pairing : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  TensorProduct.lift (dotProductBilin ℂ ℂ)

noncomputable def e00 : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) :=
  (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ (Pi.single 0 1 : Fin 2 → ℂ)

theorem pairing_e00 : pairing e00 = 1 := by
  simp [pairing, e00, dotProduct, Fin.sum_univ_two]

theorem tπ_row_col (r v : Fin 2 → ℂ) :
    MoritaContext.tπ rowBimod colBimod (((r ⬝ᵥ v) • (Pi.single 0 1 : Fin 2 → ℂ)) ⊗ₜ
      (Pi.single 0 1 : Fin 2 → ℂ)) = MoritaContext.tπ rowBimod colBimod (r ⊗ₜ v) := by
  have key := MoritaContext.tπ_tmul_actLeft rowBimod colBimod r
    (Matrix.vecMulVec v (Pi.single 0 1 : Fin 2 → ℂ)) (Pi.single 0 1 : Fin 2 → ℂ)
  have h1 : colBimod.actLeft.hom
      (Matrix.vecMulVec v (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ (Pi.single 0 1 : Fin 2 → ℂ)) = v := by
    change Matrix.vecMulVec v (Pi.single 0 1 : Fin 2 → ℂ) *ᵥ (Pi.single 0 1 : Fin 2 → ℂ) = v
    funext i
    simp [Matrix.vecMulVec, Matrix.mulVec, dotProduct, Pi.single_apply]
  have h2 : rowBimod.actRight.hom (r ⊗ₜ Matrix.vecMulVec v (Pi.single 0 1 : Fin 2 → ℂ)) =
      (r ⬝ᵥ v) • (Pi.single 0 1 : Fin 2 → ℂ) := by
    change r ᵥ* Matrix.vecMulVec v (Pi.single 0 1 : Fin 2 → ℂ) = (r ⬝ᵥ v) • Pi.single 0 1
    exact Matrix.vecMul_vecMulVec _ _ _
  rw [h1, h2] at key
  exact key.symm

noncomputable def unitX : (rowBimod.tensorBimod colBimod).X ⟶ cMon.X :=
  coequalizer.desc (ModuleCat.ofHom pairing) (by
    apply ModuleCat.MonoidalCategory.tensor_ext₃'
    intro r a v
    change ((show Fin 2 → ℂ from r) ᵥ* (show Matrix (Fin 2) (Fin 2) ℂ from a)) ⬝ᵥ
        (show Fin 2 → ℂ from v) =
      (show Fin 2 → ℂ from r) ⬝ᵥ ((show Matrix (Fin 2) (Fin 2) ℂ from a) *ᵥ
        (show Fin 2 → ℂ from v))
    exact (Matrix.dotProduct_mulVec _ _ _).symm)

theorem unitX_tπ (x : rowBimod.X ⊗[ℂ] colBimod.X) :
    unitX.hom (MoritaContext.tπ rowBimod colBimod x) = pairing x := by
  have h := coequalizer.π_desc (ModuleCat.ofHom pairing)
    (show (rowBimod.actRight ▷ colBimod.X) ≫ ModuleCat.ofHom pairing =
      ((α_ rowBimod.X matMon.X colBimod.X).hom ≫ rowBimod.X ◁ colBimod.actLeft) ≫
        ModuleCat.ofHom pairing by
      apply ModuleCat.MonoidalCategory.tensor_ext₃'
      intro r a v
      change ((show Fin 2 → ℂ from r) ᵥ* (show Matrix (Fin 2) (Fin 2) ℂ from a)) ⬝ᵥ
          (show Fin 2 → ℂ from v) =
        (show Fin 2 → ℂ from r) ⬝ᵥ ((show Matrix (Fin 2) (Fin 2) ℂ from a) *ᵥ
          (show Fin 2 → ℂ from v))
      exact (Matrix.dotProduct_mulVec _ _ _).symm)
  exact congrArg (fun g => ModuleCat.Hom.hom g x) h

noncomputable def unitXIso : (rowBimod.tensorBimod colBimod).X ≅ cMon.X where
  hom := unitX
  inv := ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ e00) ≫ coequalizer.π _ _
  hom_inv_id := by
    apply coequalizer.hom_ext
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro r v
    change MoritaContext.tπ rowBimod colBimod (LinearMap.toSpanSingleton ℂ _ e00
        (unitX.hom (MoritaContext.tπ rowBimod colBimod (r ⊗ₜ v)))) =
      MoritaContext.tπ rowBimod colBimod (r ⊗ₜ v)
    rw [unitX_tπ]
    refine Eq.trans ?_ (tπ_row_col r v)
    congr 1
  inv_hom_id := by
    ext
    change unitX.hom (MoritaContext.tπ rowBimod colBimod
      (LinearMap.toSpanSingleton ℂ _ e00 (1 : ℂ))) = (1 : ℂ)
    refine (unitX_tπ _).trans ?_
    change pairing (LinearMap.toSpanSingleton ℂ _ e00 (1 : ℂ)) = (1 : ℂ)
    simp [LinearMap.toSpanSingleton_apply, pairing_e00]

noncomputable def unitIso : Bimod.regular cMon ≅ rowBimod.tensorBimod colBimod :=
  (Bimod.isoOfIso unitXIso
    (by
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro z t
      obtain ⟨y, rfl⟩ := MoritaContext.tπ_surjective rowBimod colBimod t
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.tmul_zero]
      | tmul r v =>
        change unitX.hom ((rowBimod.tensorBimod colBimod).actLeft.hom
            (z ⊗ₜ MoritaContext.tπ rowBimod colBimod (r ⊗ₜ v))) =
          μ[cMon.X].hom (z ⊗ₜ unitX.hom (MoritaContext.tπ rowBimod colBimod (r ⊗ₜ v)))
        rw [MoritaContext.actLeft_tπ_tmul, unitX_tπ, unitX_tπ]
        change ((show ℂ from z) • (show Fin 2 → ℂ from r)) ⬝ᵥ (show Fin 2 → ℂ from v) =
          (show ℂ from z) * ((show Fin 2 → ℂ from r) ⬝ᵥ (show Fin 2 → ℂ from v))
        rw [smul_dotProduct, smul_eq_mul]
      | add x y hx hy =>
        rw [map_add, TensorProduct.tmul_add, map_add, map_add, hx, hy])
    (by
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro t w
      obtain ⟨y, rfl⟩ := MoritaContext.tπ_surjective rowBimod colBimod t
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.zero_tmul]
      | tmul r v =>
        change unitX.hom ((rowBimod.tensorBimod colBimod).actRight.hom
            (MoritaContext.tπ rowBimod colBimod (r ⊗ₜ v) ⊗ₜ w)) =
          μ[cMon.X].hom (unitX.hom (MoritaContext.tπ rowBimod colBimod (r ⊗ₜ v)) ⊗ₜ w)
        rw [MoritaContext.actRight_tπ_tmul, unitX_tπ, unitX_tπ]
        change (show Fin 2 → ℂ from r) ⬝ᵥ ((show ℂ from w) • (show Fin 2 → ℂ from v)) =
          ((show Fin 2 → ℂ from r) ⬝ᵥ (show Fin 2 → ℂ from v)) * (show ℂ from w)
        rw [dotProduct_smul, smul_eq_mul, mul_comm]
      | add x y hx hy =>
        rw [map_add, TensorProduct.add_tmul, map_add, map_add, hx, hy])).symm

noncomputable abbrev rowHom : cMon ⟶ matMon := rowBimod

noncomputable abbrev colHom : matMon ⟶ cMon := colBimod

noncomputable def unitIso₂ : 𝟙 cMon ≅ rowHom ≫ colHom :=
  unitIso

noncomputable def counitIso₂ : colHom ≫ rowHom ≅ 𝟙 matMon :=
  counitIso

theorem whiskerRight_tπ {X Y Z : Mon (ModuleCat.{0} ℂ)} {M₁ M₂ : Bimod X Y} (f : M₁ ⟶ M₂)
    (N : Bimod Y Z) (m : M₁.X) (n : N.X) :
    (Bimod.whiskerRight f N).hom.hom (MoritaContext.tπ M₁ N (m ⊗ₜ n)) =
      MoritaContext.tπ M₂ N (f.hom.hom m ⊗ₜ n) := by
  have h : coequalizer.π (M₁.actRight ▷ N.X) ((α_ M₁.X Y.X N.X).hom ≫ M₁.X ◁ N.actLeft) ≫
      (Bimod.whiskerRight f N).hom =
      (f.hom ▷ N.X) ≫
        coequalizer.π (M₂.actRight ▷ N.X) ((α_ M₂.X Y.X N.X).hom ≫ M₂.X ◁ N.actLeft) :=
    ι_colimMap _ _
  exact congrArg (fun g => ModuleCat.Hom.hom g (m ⊗ₜ n)) h

theorem whiskerLeft_tπ {X Y Z : Mon (ModuleCat.{0} ℂ)} (M : Bimod X Y) {N₁ N₂ : Bimod Y Z}
    (f : N₁ ⟶ N₂) (m : M.X) (n : N₁.X) :
    (Bimod.whiskerLeft M f).hom.hom (MoritaContext.tπ M N₁ (m ⊗ₜ n)) =
      MoritaContext.tπ M N₂ (m ⊗ₜ f.hom.hom n) := by
  have h : coequalizer.π (M.actRight ▷ N₁.X) ((α_ M.X Y.X N₁.X).hom ≫ M.X ◁ N₁.actLeft) ≫
      (Bimod.whiskerLeft M f).hom =
      (M.X ◁ f.hom) ≫
        coequalizer.π (M.actRight ▷ N₂.X) ((α_ M.X Y.X N₂.X).hom ≫ M.X ◁ N₂.actLeft) :=
    ι_colimMap _ _
  exact congrArg (fun g => ModuleCat.Hom.hom g (m ⊗ₜ n)) h

theorem associator_tπ {W X Y Z : Mon (ModuleCat.{0} ℂ)} (P : Bimod W X) (Q : Bimod X Y)
    (L : Bimod Y Z) (p : P.X) (q : Q.X) (l : L.X) :
    (Bimod.AssociatorBimod.hom P Q L).hom
        (MoritaContext.tπ (P.tensorBimod Q) L (MoritaContext.tπ P Q (p ⊗ₜ q) ⊗ₜ l)) =
      MoritaContext.tπ P (Q.tensorBimod L) (p ⊗ₜ MoritaContext.tπ Q L (q ⊗ₜ l)) := by
  have h1 : coequalizer.π ((P.tensorBimod Q).actRight ▷ L.X)
      ((α_ (P.tensorBimod Q).X Y.X L.X).hom ≫ (P.tensorBimod Q).X ◁ L.actLeft) ≫
      Bimod.AssociatorBimod.hom P Q L = Bimod.AssociatorBimod.homAux P Q L :=
    coequalizer.π_desc _ _
  have h2 : (coequalizer.π (P.actRight ▷ Q.X) ((α_ P.X X.X Q.X).hom ≫ P.X ◁ Q.actLeft) ▷ L.X) ≫
      Bimod.AssociatorBimod.homAux P Q L =
      (α_ P.X Q.X L.X).hom ≫
        P.X ◁ coequalizer.π (Q.actRight ▷ L.X) ((α_ Q.X Y.X L.X).hom ≫ Q.X ◁ L.actLeft) ≫
        coequalizer.π (P.actRight ▷ (Q.tensorBimod L).X)
          ((α_ P.X X.X (Q.tensorBimod L).X).hom ≫ P.X ◁ (Q.tensorBimod L).actLeft) :=
    π_tensor_id_preserves_coequalizer_inv_desc _ _ _ _
  have h3 := (congrArg (fun k => (coequalizer.π (P.actRight ▷ Q.X)
    ((α_ P.X X.X Q.X).hom ≫ P.X ◁ Q.actLeft) ▷ L.X) ≫ k) h1).trans h2
  exact congrArg (fun g => ModuleCat.Hom.hom g ((p ⊗ₜ q) ⊗ₜ l)) h3

theorem leftUnitor_tπ {X Y : Mon (ModuleCat.{0} ℂ)} (P : Bimod X Y) (x : X.X) (p : P.X) :
    (Bimod.LeftUnitorBimod.hom P).hom (MoritaContext.tπ (Bimod.regular X) P (x ⊗ₜ p)) =
      P.actLeft.hom (x ⊗ₜ p) := by
  have h : coequalizer.π ((Bimod.regular X).actRight ▷ P.X)
      ((α_ X.X X.X P.X).hom ≫ X.X ◁ P.actLeft) ≫ Bimod.LeftUnitorBimod.hom P = P.actLeft :=
    coequalizer.π_desc _ _
  exact congrArg (fun g => ModuleCat.Hom.hom g (x ⊗ₜ p)) h

theorem tπ_row_regular (z : ℂ) (r : Fin 2 → ℂ) :
    MoritaContext.tπ rowBimod (Bimod.regular matMon)
        ((z • (Pi.single 0 1 : Fin 2 → ℂ)) ⊗ₜ Matrix.vecMulVec (Pi.single 0 1 : Fin 2 → ℂ) r) =
      MoritaContext.tπ rowBimod (Bimod.regular matMon)
        ((z • r) ⊗ₜ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have key := MoritaContext.tπ_tmul_actLeft rowBimod (Bimod.regular matMon)
    (z • (Pi.single 0 1 : Fin 2 → ℂ)) (Matrix.vecMulVec (Pi.single 0 1 : Fin 2 → ℂ) r)
    (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have h1 : (Bimod.regular matMon).actLeft.hom
      (Matrix.vecMulVec (Pi.single 0 1 : Fin 2 → ℂ) r ⊗ₜ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      Matrix.vecMulVec (Pi.single 0 1 : Fin 2 → ℂ) r := by
    change Matrix.vecMulVec (Pi.single 0 1 : Fin 2 → ℂ) r * (1 : Matrix (Fin 2) (Fin 2) ℂ) = _
    exact Matrix.mul_one _
  have h2 : rowBimod.actRight.hom
      ((z • (Pi.single 0 1 : Fin 2 → ℂ)) ⊗ₜ Matrix.vecMulVec (Pi.single 0 1 : Fin 2 → ℂ) r) =
      z • r := by
    change (z • (Pi.single 0 1 : Fin 2 → ℂ)) ᵥ* Matrix.vecMulVec (Pi.single 0 1 : Fin 2 → ℂ) r =
      z • r
    rw [Matrix.smul_vecMul, Matrix.vecMul_vecMulVec]
    simp [dotProduct]
  rw [h1, h2] at key
  exact key

theorem columnsRows_left_triangle :
    Bicategory.leftZigzag unitIso₂.hom counitIso₂.hom =
      (Bicategory.leftUnitor rowHom).hom ≫ (Bicategory.rightUnitor rowHom).inv := by
  have e : Bicategory.leftZigzag unitIso₂.hom counitIso₂.hom =
      Bicategory.whiskerRight unitIso₂.hom rowHom ≫
        (Bicategory.associator rowHom colHom rowHom).hom ≫
        Bicategory.whiskerLeft rowHom counitIso₂.hom := by
    simp only [Bicategory.leftZigzag]
    bicategory
  rw [e]
  apply Bimod.hom_ext
  apply coequalizer.hom_ext
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro z r
  change (Bimod.whiskerLeft rowBimod counitIso₂.hom).hom.hom
      ((Bimod.AssociatorBimod.hom rowBimod colBimod rowBimod).hom
        ((Bimod.whiskerRight unitIso₂.hom rowBimod).hom.hom
          (MoritaContext.tπ (Bimod.regular cMon) rowBimod (z ⊗ₜ r)))) =
    (Bimod.RightUnitorBimod.inv rowBimod).hom
      ((Bimod.LeftUnitorBimod.hom rowBimod).hom
        (MoritaContext.tπ (Bimod.regular cMon) rowBimod (z ⊗ₜ r)))
  refine (congrArg (fun t => (Bimod.whiskerLeft rowBimod counitIso₂.hom).hom.hom
    ((Bimod.AssociatorBimod.hom rowBimod colBimod rowBimod).hom t))
    (whiskerRight_tπ unitIso₂.hom rowBimod z r)).trans ?_
  refine (congrArg (fun t => (Bimod.whiskerLeft rowBimod counitIso₂.hom).hom.hom t)
    (associator_tπ rowBimod colBimod rowBimod
      ((show ℂ from z) • (Pi.single 0 1 : Fin 2 → ℂ)) (Pi.single 0 1 : Fin 2 → ℂ) r)).trans ?_
  refine (whiskerLeft_tπ rowBimod counitIso₂.hom _ _).trans ?_
  refine (congrArg (fun t => MoritaContext.tπ rowBimod (Bimod.regular matMon)
    (((show ℂ from z) • (Pi.single 0 1 : Fin 2 → ℂ)) ⊗ₜ t))
    (counitX_tπ ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ r))).trans ?_
  refine (tπ_row_regular z r).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => (Bimod.RightUnitorBimod.inv rowBimod).hom t)
    (leftUnitor_tπ rowBimod z r)).symm
  rfl

noncomputable def columnsRowsEquivalence : Bicategory.Equivalence cMon matMon where
  hom := rowHom
  inv := colHom
  unit := unitIso₂
  counit := counitIso₂
  left_triangle := Iso.ext columnsRows_left_triangle

noncomputable def columnsRowsContext : MoritaContext matMon cMon where
  M := rowBimod
  N := colBimod
  adj := ⟨unitIso₂.hom, counitIso₂.hom, columnsRowsEquivalence.left_triangle_hom,
    columnsRowsEquivalence.right_triangle_hom⟩
  isIso_unit := Iso.isIso_hom _
  isIso_counit := Iso.isIso_hom _

theorem columnsRowsContext_finrank :
    Module.finrank ℂ matMon.X = 4 ∧ Module.finrank ℂ cMon.X = 1 ∧
      Module.finrank ℂ columnsRowsContext.M.X = 2 ∧
      Module.finrank ℂ columnsRowsContext.N.X = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Module.finrank ℂ (Matrix (Fin 2) (Fin 2) ℂ) = 4
    simp [Module.finrank_matrix]
  · change Module.finrank ℂ ℂ = 1
    exact Module.finrank_self ℂ
  · change Module.finrank ℂ (Fin 2 → ℂ) = 2
    simp
  · change Module.finrank ℂ (Fin 2 → ℂ) = 2
    simp

theorem columnsRowsContext_counit_tπ (v : columnsRowsContext.N.X) (r : columnsRowsContext.M.X) :
    columnsRowsContext.adj.counit.hom.hom
        (MoritaContext.tπ columnsRowsContext.N columnsRowsContext.M (v ⊗ₜ r)) =
      Matrix.vecMulVec (show Fin 2 → ℂ from v) (show Fin 2 → ℂ from r) :=
  counitX_tπ (v ⊗ₜ r)

theorem columnsRowsContext_unit_inv_tπ (r : columnsRowsContext.M.X)
    (v : columnsRowsContext.N.X) :
    (inv columnsRowsContext.adj.unit).hom.hom
        (MoritaContext.tπ columnsRowsContext.M columnsRowsContext.N (r ⊗ₜ v)) =
      (show Fin 2 → ℂ from r) ⬝ᵥ (show Fin 2 → ℂ from v) := by
  have h : inv columnsRowsContext.adj.unit = unitIso₂.inv := IsIso.Iso.inv_hom unitIso₂
  rw [h]
  exact unitX_tπ (r ⊗ₜ v)

end CategoryTheory.MoritaColumnsRows
