/-
Isomorphisms between powers of a group.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.Power
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.GroupIsomorphisms

/-!
# Isomorphisms between powers of a group

## Main definitions

* `FurtherTheorems.MooreTachikawa.powerCongr`: powers with relabelled factors.
* `FurtherTheorems.MooreTachikawa.powerSum`: the product of two powers as a power.
* `FurtherTheorems.MooreTachikawa.powerEmpty`, `FurtherTheorems.MooreTachikawa.powerUnique`: powers
  without factors and with one factor.
-/

noncomputable section

open TensorProduct HopfAlgebra
open HamiltonianWitness (trivialGroup)

namespace FurtherTheorems.MooreTachikawa

variable {G H K : ComplexAlgebraicGroup} {ι κ τ : Type} [Finite ι] [Finite κ] [Finite τ]

/-- The homomorphism to a product with given components, on functions. -/
def prodHom (φ : G.functions →ₐc[ℂ] K.functions) (ψ : H.functions →ₐc[ℂ] K.functions) :
    (prodGroup G H).functions →ₐc[ℂ] K.functions :=
  (Bialgebra.mulBialgHom ℂ K.functions).comp (Bialgebra.TensorProduct.map φ ψ)

@[simp]
theorem prodHom_fst (φ : G.functions →ₐc[ℂ] K.functions) (ψ : H.functions →ₐc[ℂ] K.functions)
    (f : G.functions) : prodHom φ ψ (fst G H f) = φ f := by
  refine (congrArg (prodHom φ ψ) (fst_apply f)).trans
    ((congrArg (Bialgebra.mulBialgHom ℂ K.functions)
      (Bialgebra.TensorProduct.map_tmul φ ψ f 1)).trans ?_)
  rw [map_one]
  exact mul_one (φ f)

@[simp]
theorem prodHom_snd (φ : G.functions →ₐc[ℂ] K.functions) (ψ : H.functions →ₐc[ℂ] K.functions)
    (f : H.functions) : prodHom φ ψ (snd G H f) = ψ f := by
  refine (congrArg (prodHom φ ψ) (snd_apply f)).trans
    ((congrArg (Bialgebra.mulBialgHom ℂ K.functions)
      (Bialgebra.TensorProduct.map_tmul φ ψ 1 f)).trans ?_)
  rw [map_one]
  exact one_mul (ψ f)

/-- A homomorphism to a power is determined by its components. -/
theorem power_ext {φ ψ : (power G ι).functions →ₐc[ℂ] K.functions}
    (h : ∀ i f, φ (coordinate G i f) = ψ (coordinate G i f)) : φ = ψ :=
  BialgHom.ext fun x ↦ DFunLike.congr_fun (power_algHom_ext
    (φ := (φ : (power G ι).functions →ₐ[ℂ] K.functions))
    (ψ := (ψ : (power G ι).functions →ₐ[ℂ] K.functions)) h) x

variable (G)

/-- Powers with relabelled factors. -/
def powerCongr (σ : ι ≃ κ) : (power G ι).functions ≃ₐc[ℂ] (power G κ).functions :=
  .ofBialgHom (powerHom fun i ↦ coordinate G (σ i)) (powerHom fun i ↦ coordinate G (σ.symm i))
    (power_ext fun i f ↦ by simp) (power_ext fun i f ↦ by simp)

/-- The product of two powers as a power, the factors being placed along `e`. -/
def powerSum (e : ι ⊕ κ ≃ τ) :
    (prodGroup (power G ι) (power G κ)).functions ≃ₐc[ℂ] (power G τ).functions :=
  .ofBialgHom
    (prodHom (powerHom fun i ↦ coordinate G (e (.inl i)))
      (powerHom fun i ↦ coordinate G (e (.inr i))))
    (powerHom fun t ↦ Sum.elim (fun i ↦ (fst (power G ι) (power G κ)).comp (coordinate G i))
      (fun i ↦ (snd (power G ι) (power G κ)).comp (coordinate G i)) (e.symm t))
    (power_ext fun t f ↦ by
      obtain ⟨i | i, rfl⟩ := e.surjective t <;> simp)
    (prodGroup_ext (power_ext fun i f ↦ by simp) (power_ext fun i f ↦ by simp))

/-- The power without factors. -/
def powerEmpty (ι : Type) [IsEmpty ι] :
    trivialGroup.functions ≃ₐc[ℂ] (power G ι).functions :=
  .ofBialgHom (Bialgebra.unitBialgHom ℂ _) (powerHom isEmptyElim) (power_ext isEmptyElim)
    trivialGroup_ext

/-- The power with one factor. -/
def powerUnique (i : ι) (h : ∀ j, j = i) : G.functions ≃ₐc[ℂ] (power G ι).functions :=
  .ofBialgHom (coordinate G i) (powerHom fun _ ↦ BialgHom.id ℂ G.functions)
    (power_ext fun j f ↦ by simp [h j]) (BialgHom.ext fun f ↦ by simp)

variable {G}

@[simp]
theorem powerCongr_coordinate (σ : ι ≃ κ) (i : ι) (f : G.functions) :
    powerCongr G σ (coordinate G i f) = coordinate G (σ i) f :=
  powerHom_coordinate _ i f

@[simp]
theorem powerSum_fst (e : ι ⊕ κ ≃ τ) (i : ι) (f : G.functions) :
    powerSum G e (fst _ _ (coordinate G i f)) = coordinate G (e (.inl i)) f :=
  (prodHom_fst _ _ _).trans (powerHom_coordinate _ i f)

@[simp]
theorem powerSum_snd (e : ι ⊕ κ ≃ τ) (i : κ) (f : G.functions) :
    powerSum G e (snd _ _ (coordinate G i f)) = coordinate G (e (.inr i)) f :=
  (prodHom_snd _ _ _).trans (powerHom_coordinate _ i f)

variable {ι' κ' ρ μ ν : Type} [Finite ι'] [Finite κ'] [Finite ρ] [Finite μ] [Finite ν]

theorem powerCongr_refl :
    (powerCongr G (Equiv.refl ι)).toBialgHom = BialgHom.id ℂ (power G ι).functions :=
  power_ext fun i f ↦ by simp

theorem powerCongr_comp (σ : ι ≃ κ) (σ' : κ ≃ τ) :
    (powerCongr G σ').toBialgHom.comp (powerCongr G σ).toBialgHom =
      (powerCongr G (σ.trans σ')).toBialgHom :=
  power_ext fun i f ↦ by simp

theorem powerCongr_comp_powerSum (e : ι ⊕ κ ≃ τ) (σ : τ ≃ ρ) :
    (powerCongr G σ).toBialgHom.comp (powerSum G e).toBialgHom =
      (powerSum G (e.trans σ)).toBialgHom := by
  refine prodGroup_ext (power_ext fun i f ↦ ?_) (power_ext fun i f ↦ ?_) <;> simp

theorem powerSum_comp_prodMap (σ : ι ≃ ι') (σ' : κ ≃ κ') (e : ι' ⊕ κ' ≃ τ) :
    (powerSum G e).toBialgHom.comp
      (prodMap (powerCongr G σ).toBialgHom (powerCongr G σ').toBialgHom) =
        (powerSum G ((σ.sumCongr σ').trans e)).toBialgHom := by
  refine prodGroup_ext (power_ext fun i f ↦ ?_) (power_ext fun i f ↦ ?_) <;> simp

theorem powerSum_assoc (e₁ : ι ⊕ κ ≃ τ) (e₂ : τ ⊕ ρ ≃ μ) (e₃ : κ ⊕ ρ ≃ ν) (e₄ : ι ⊕ ν ≃ μ)
    (h : (Equiv.sumAssoc ι κ ρ).trans (((Equiv.refl ι).sumCongr e₃).trans e₄) =
      (e₁.sumCongr (Equiv.refl ρ)).trans e₂) :
    (powerSum G e₂).toBialgHom.comp
      (prodMap (powerSum G e₁).toBialgHom (BialgHom.id ℂ (power G ρ).functions)) =
        ((powerSum G e₄).toBialgHom.comp
          (prodMap (BialgHom.id ℂ (power G ι).functions) (powerSum G e₃).toBialgHom)).comp
            (prodAssoc (power G ι) (power G κ) (power G ρ)).toBialgHom := by
  have h₁ (i) : e₂ (.inl (e₁ (.inl i))) = e₄ (.inl i) := (Equiv.congr_fun h (.inl (.inl i))).symm
  have h₂ (i) : e₂ (.inl (e₁ (.inr i))) = e₄ (.inr (e₃ (.inl i))) :=
    (Equiv.congr_fun h (.inl (.inr i))).symm
  have h₃ (i) : e₂ (.inr i) = e₄ (.inr (e₃ (.inr i))) := (Equiv.congr_fun h (.inr i)).symm
  refine prodGroup_ext (prodGroup_ext (power_ext fun i f ↦ ?_) (power_ext fun i f ↦ ?_))
    (power_ext fun i f ↦ ?_) <;> simp [h₁, h₂, h₃]

theorem powerSum_comp_prodComm (e : κ ⊕ ι ≃ τ) :
    (powerSum G e).toBialgHom.comp (prodComm (power G ι) (power G κ)).toBialgHom =
      (powerSum G ((Equiv.sumComm ι κ).trans e)).toBialgHom := by
  refine prodGroup_ext (power_ext fun i f ↦ ?_) (power_ext fun i f ↦ ?_) <;> simp

theorem powerSum_comp_powerEmpty [IsEmpty κ] (e : ι ⊕ κ ≃ τ) :
    (powerSum G e).toBialgHom.comp
      (prodMap (BialgHom.id ℂ (power G ι).functions) (powerEmpty G κ).toBialgHom) =
        (powerCongr G ((Equiv.sumEmpty ι κ).symm.trans e)).toBialgHom.comp
          (prodTrivial (power G ι)).toBialgHom := by
  refine prodGroup_ext (power_ext fun i f ↦ ?_) trivialGroup_ext
  simp

end FurtherTheorems.MooreTachikawa
