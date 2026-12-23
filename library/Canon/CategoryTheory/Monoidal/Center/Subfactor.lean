import Canon.CategoryTheory.Monoidal.Center.Unitary
import Canon.Analysis.VonNeumannAlgebra.Subfactor
import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule
import Canon.CategoryTheory.Monoidal.Rigid.Conjugate

noncomputable section

universe w v u

namespace CategoryTheory

open Opposite MonoidalCategory PivotalCategory
open scoped TensorProduct

variable {C : Type u} [Category.{v} C] [Preadditive C] (k : Type w) [Field k] [Linear k C]

instance Linear.instOpposite : Linear k Cᵒᵖ where
  homModule X Y := Equiv.module k (opEquiv X Y)
  smul_comp _ _ _ r f g := Quiver.Hom.unop_inj (Linear.comp_smul _ _ _ g.unop r f.unop)
  comp_smul _ _ _ f r g := Quiver.Hom.unop_inj (Linear.smul_comp _ _ _ r g.unop f.unop)

instance MonoidalPreadditive.instOpposite [MonoidalCategory C] [MonoidalPreadditive C] :
    MonoidalPreadditive Cᵒᵖ where
  whiskerLeft_zero := Quiver.Hom.unop_inj (by
    simp only [unop_tensorObj, unop_whiskerLeft, Limits.unop_zero,
      MonoidalPreadditive.whiskerLeft_zero])
  zero_whiskerRight := Quiver.Hom.unop_inj (by
    simp only [unop_tensorObj, unop_whiskerRight, Limits.unop_zero,
      MonoidalPreadditive.zero_whiskerRight])
  whiskerLeft_add _ _ := Quiver.Hom.unop_inj (by
    simp only [unop_tensorObj, unop_whiskerLeft, unop_add, MonoidalPreadditive.whiskerLeft_add])
  add_whiskerRight _ _ := Quiver.Hom.unop_inj (by
    simp only [unop_tensorObj, unop_whiskerRight, unop_add, MonoidalPreadditive.add_whiskerRight])

instance MonoidalLinear.instOpposite [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] : MonoidalLinear k Cᵒᵖ where
  whiskerLeft_smul X _ _ r f :=
    Quiver.Hom.unop_inj (MonoidalLinear.whiskerLeft_smul X.unop r f.unop)
  smul_whiskerRight r _ _ f X :=
    Quiver.Hom.unop_inj (MonoidalLinear.smul_whiskerRight r f.unop X.unop)

variable (C) in
abbrev DeligneTensorOp : Type _ := DeligneTensor k C Cᵒᵖ

namespace PivotalCategory

variable [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsSphericalFusion C k]

variable (C) in
structure RepresenterChoice (Γ : Type) [Fintype Γ] where
  X : Γ → C
  zero : Γ
  X_zero : X zero = 𝟙_ C
  isScalarSimple (i : Γ) : IsScalarSimple k (X i)
  eq_of_iso {i j : Γ} : Nonempty (X i ≅ X j) → i = j
  exists_iso {Y : C} : IsScalarSimple k Y → ∃ i, Nonempty (Y ≅ X i)
  bar : Γ → Γ
  dual (i : Γ) : Nonempty (X (bar i) ≅ ᘁ(X i))
  sqrtDim : Γ → k
  sqrtDim_sq (i : Γ) : sqrtDim i ^ 2 = unitScalar C k (leftDim (X i))
  dim_ne_zero : ∑ i, unitScalar C k (leftDim (X i)) ^ 2 ≠ 0
  lam : k
  lam_sq : lam ^ 2 = ∑ i, unitScalar C k (leftDim (X i)) ^ 2
  quarter : k
  quarter_sq : quarter ^ 2 = lam

namespace RepresenterChoice

variable {k} {Γ : Type} [Fintype Γ] (R : RepresenterChoice C k Γ)

def xHat (i : Γ) : LinearTensor k C Cᵒᵖ := ⟨R.X i, op (R.X i)⟩

structure FusionBasis where
  n : Γ → Γ → Γ → ℕ
  t {i j l : Γ} : Fin (n i j l) → (R.X l ⟶ R.X i ⊗ R.X j)
  t' {i j l : Γ} : Fin (n i j l) → (R.X i ⊗ R.X j ⟶ R.X l)
  comp_eq (i j l : Γ) (α β : Fin (n i j l)) : t α ≫ t' β = if α = β then 𝟙 _ else 0
  sum_eq (i j : Γ) : ∑ l, ∑ α : Fin (n i j l), t' α ≫ t α = 𝟙 (R.X i ⊗ R.X j)

def FusionBasis.fusionMorphism {R : RepresenterChoice C k Γ} (T : R.FusionBasis) (i j l : Γ) :
    (⟨R.X l, op (R.X l)⟩ : LinearTensor k C Cᵒᵖ) ⟶ ⟨R.X i, op (R.X i)⟩ ⊗ ⟨R.X j, op (R.X j)⟩ :=
  (∑ α : Fin (T.n i j l), T.t α ⊗ₜ[k] (T.t' α).op :
    (R.X l ⟶ R.X i ⊗ R.X j) ⊗[k] (op (R.X l) ⟶ op (R.X i ⊗ R.X j)))

def reducedFieldObj (N : Γ → ℕ) : DeligneTensorOp C k where
  ι := Σ i, Fin (N i)
  X p := ⟨R.X p.1, 𝟙_ _⟩

end RepresenterChoice

section Star

variable [Linear ℂ C] [MonoidalLinear ℂ C] [IsSphericalFusion C ℂ] {Γ : Type} [Fintype Γ]

def RepresenterChoice.FusionBasis.IsOrthonormal [DaggerCategory C] [IsPositiveStar C]
    {R : RepresenterChoice C ℂ Γ} (T : R.FusionBasis) : Prop :=
  ∀ (i j l : Γ) (α : Fin (T.n i j l)), T.t' α = (T.t α)†

end Star

end PivotalCategory

end CategoryTheory

namespace VonNeumannAlgebra.NormalEndomorphism

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

def IsContainedIn (ρ σ : NormalEndomorphism M) : Prop :=
  ∃ v ∈ intertwiners ρ σ, star v * v = 1

def generated (γ : NormalEndomorphism M) : CategoryTheory.ObjectProperty (NormalEndomorphism M) :=
  fun ρ => ∃ n : ℕ, IsContainedIn ρ (γ ^ n)

abbrev GeneratedCategory (γ : NormalEndomorphism M) : Type _ := (generated γ).FullSubcategory

instance (γ : NormalEndomorphism M) : (generated γ).IsMonoidal where
  prop_unit := show generated γ 1 from
    ⟨0, 1, mem_intertwiners.2 fun x => by rw [pow_zero, one_mul, mul_one],
      by rw [star_one, one_mul]⟩
  prop_tensor ρ σ := by
    rintro ⟨m, v, hv, hv1⟩ ⟨n, w, hw, hw1⟩
    show generated γ (ρ * σ)
    rw [mem_intertwiners] at hv hw
    refine ⟨m + n, (γ ^ m).toStarAlgHom w * v, mem_intertwiners.2 fun x => ?_, ?_⟩
    · rw [mul_apply, pow_add, mul_apply, mul_assoc, hv, ← mul_assoc, ← map_mul, hw, map_mul,
        mul_assoc]
    · rw [star_mul, ← map_star, mul_assoc, ← mul_assoc _ ((γ ^ m).toStarAlgHom w), ← map_mul,
        hw1, map_one, one_mul, hv1]

end VonNeumannAlgebra.NormalEndomorphism

namespace VonNeumannAlgebra.NormalStarAlgHom

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

def IsContainedIn (ρ σ : NormalStarAlgHom M N) : Prop :=
  ∃ v ∈ intertwiners ρ σ, star v * v = 1

def alternating (ι : NormalStarAlgHom N M) (ιbar : NormalStarAlgHom M N) :
    ℕ → NormalStarAlgHom N M
  | 0 => ι
  | n + 1 => (alternating ι ιbar n).comp (ιbar.comp ι)

def generatedBy (ι : NormalStarAlgHom N M) (ιbar : NormalStarAlgHom M N) :
    CategoryTheory.ObjectProperty (NormalStarAlgHom N M) :=
  fun ρ => ∃ n : ℕ, IsContainedIn ρ (alternating ι ιbar n)

abbrev GeneratedCategory (ι : NormalStarAlgHom N M) (ιbar : NormalStarAlgHom M N) : Type _ :=
  (generatedBy ι ιbar).FullSubcategory

end VonNeumannAlgebra.NormalStarAlgHom
