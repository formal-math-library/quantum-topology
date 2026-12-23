/-
Powers of complex algebraic groups.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.ProductGroup
import Canon.Lemmas.Hamiltonian.TrivialGroup
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.ReductiveProduct

/-!
# Powers of complex algebraic groups

The power `G ^ ι` of a group with a finite set `ι` of factors has the tensor power of the functions
on `G` as its functions.

## Main definitions

* `FurtherTheorems.MooreTachikawa.power G ι`: the power.
* `FurtherTheorems.MooreTachikawa.coordinate`, `FurtherTheorems.MooreTachikawa.inclusion`: the projections
  to the factors and the inclusions of the factors, on functions.
* `FurtherTheorems.MooreTachikawa.powerLift`, `FurtherTheorems.MooreTachikawa.powerHom`: maps out of the
  functions on a power.

## Main results

* `FurtherTheorems.MooreTachikawa.power_algHom_ext`: the coordinates determine an algebra map.
* `FurtherTheorems.MooreTachikawa.isReductive_power`: powers of reductive groups are reductive.
-/

noncomputable section

open TensorProduct HopfAlgebra

namespace FurtherTheorems.MooreTachikawa

section Fin

variable (G : ComplexAlgebraicGroup)

/-- The product of `n` copies of a group. -/
def finPower : ℕ → ComplexAlgebraicGroup
  | 0 => HamiltonianWitness.trivialGroup
  | n + 1 => prodGroup G (finPower n)

/-- The projection to the factor `i`, on functions. -/
def finCoordinate : ∀ {n : ℕ}, Fin n → (G.functions →ₐc[ℂ] (finPower G n).functions)
  | n + 1, i => Fin.cases (fst G (finPower G n)) (fun j ↦ (snd G (finPower G n)).comp
      (finCoordinate j)) i

/-- The inclusion of the factor `i`, on functions. -/
def finInclusion : ∀ {n : ℕ}, Fin n → ((finPower G n).functions →ₐc[ℂ] G.functions)
  | n + 1, i => Fin.cases (inl G (finPower G n)) (fun j ↦ (finInclusion j).comp
      (inr G (finPower G n))) i

variable {G}

theorem finPower_algHom_ext {A : Type*} [Semiring A] [Algebra ℂ A] : ∀ {n : ℕ}
    {φ ψ : (finPower G n).functions →ₐ[ℂ] A},
    (∀ i f, φ (finCoordinate G i f) = ψ (finCoordinate G i f)) → φ = ψ
  | 0, φ, ψ, _ => Subsingleton.elim (α := ℂ →ₐ[ℂ] A) φ ψ
  | n + 1, φ, ψ, h => by
    let s : (finPower G n).functions →ₐ[ℂ] (prodGroup G (finPower G n)).functions :=
      snd G (finPower G n)
    let φ' : (prodGroup G (finPower G n)).functions →ₐ[ℂ] A := φ
    let ψ' : (prodGroup G (finPower G n)).functions →ₐ[ℂ] A := ψ
    exact prodGroup_algHom_ext (φ := φ') (ψ := ψ') (h 0) (AlgHom.congr_fun
      (finPower_algHom_ext (φ := φ'.comp s) (ψ := ψ'.comp s) fun i ↦ h i.succ))

/-- The algebra map with given values on the coordinates. -/
def finPowerLift {A : Type*} [CommRing A] [Algebra ℂ A] : ∀ {n : ℕ},
    (Fin n → (G.functions →ₐ[ℂ] A)) → ((finPower G n).functions →ₐ[ℂ] A)
  | 0, _ => Algebra.ofId ℂ A
  | _ + 1, φ => prodGroupLift (φ 0) (finPowerLift fun i ↦ φ i.succ)

theorem finPowerLift_coordinate {A : Type*} [CommRing A] [Algebra ℂ A] : ∀ {n : ℕ}
    (φ : Fin n → (G.functions →ₐ[ℂ] A)) (i : Fin n) (f : G.functions),
    finPowerLift φ (finCoordinate G i f) = φ i f
  | n + 1, φ, i, f => by
    induction i using Fin.cases with
    | zero => exact prodGroupLift_fst _ _ f
    | succ i => exact (prodGroupLift_snd _ _ _).trans (finPowerLift_coordinate _ i f)

theorem finInclusion_coordinate : ∀ {n : ℕ} (i j : Fin n) (f : G.functions),
    finInclusion G i (finCoordinate G j f) =
      if i = j then f else algebraMap ℂ G.functions (Coalgebra.counit f)
  | n + 1, i, j, f => by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (inl_fst f).trans (if_pos rfl).symm
      | succ j =>
        refine (inl_snd _).trans (Eq.trans ?_ (if_neg (Fin.succ_ne_zero j).symm).symm)
        exact congrArg _ (CoalgHomClass.counit_comp_apply (finCoordinate G j) f)
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        refine (congrArg (finInclusion G i) (inr_fst f)).trans
          (Eq.trans ?_ (if_neg (Fin.succ_ne_zero i)).symm)
        exact AlgHomClass.commutes (finInclusion G i) _
      | succ j =>
        refine (congrArg (finInclusion G i) (inr_snd _)).trans
          ((finInclusion_coordinate i j f).trans ?_)
        simp only [Fin.succ_inj]

theorem isReductive_finPower (hG : IsReductive ℂ G.functions) :
    ∀ n, IsReductive ℂ (finPower G n).functions
  | 0 => SatakeCategory.isReductive_of_isActSemisimple (k := ℂ) (H := ℂ)
      (isActSemisimple_of_isNormalizedIntegral (μ := LinearMap.id (R := ℂ) (M := ℂ))
        ⟨rfl, fun h ↦ by simp⟩)
  | n + 1 => isReductive_tensorProduct hG (isReductive_finPower hG n)

end Fin

/-- The power of a group: the product of a finite family of copies. -/
def power (G : ComplexAlgebraicGroup) (ι : Type) : ComplexAlgebraicGroup :=
  finPower G (Nat.card ι)

/-- Powers of reductive groups are reductive. -/
theorem isReductive_power {G : ComplexAlgebraicGroup} {ι : Type} (hG : IsReductive ℂ G.functions) :
    IsReductive ℂ (power G ι).functions :=
  isReductive_finPower hG _

variable (G : ComplexAlgebraicGroup) {ι : Type} [Finite ι]

/-- The projection of a power to the factor `i`, on functions. -/
def coordinate (i : ι) : G.functions →ₐc[ℂ] (power G ι).functions :=
  finCoordinate G (Finite.equivFin ι i)

/-- The inclusion of the factor `i` of a power, on functions. -/
def inclusion (i : ι) : (power G ι).functions →ₐc[ℂ] G.functions :=
  finInclusion G (Finite.equivFin ι i)

variable {G}

/-- An algebra map out of the functions on a power is determined on the coordinates. -/
theorem power_algHom_ext {A : Type*} [Semiring A] [Algebra ℂ A]
    {φ ψ : (power G ι).functions →ₐ[ℂ] A}
    (h : ∀ i f, φ (coordinate G i f) = ψ (coordinate G i f)) : φ = ψ :=
  finPower_algHom_ext fun i f ↦ by
    have := h ((Finite.equivFin ι).symm i) f
    rwa [coordinate, Equiv.apply_symm_apply] at this

/-- The algebra map out of the functions on a power with given values on the coordinates. -/
def powerLift {A : Type*} [CommRing A] [Algebra ℂ A] (φ : ι → (G.functions →ₐ[ℂ] A)) :
    (power G ι).functions →ₐ[ℂ] A :=
  finPowerLift fun i ↦ φ ((Finite.equivFin ι).symm i)

@[simp]
theorem powerLift_coordinate {A : Type*} [CommRing A] [Algebra ℂ A]
    (φ : ι → (G.functions →ₐ[ℂ] A)) (i : ι) (f : G.functions) :
    powerLift φ (coordinate G i f) = φ i f := by
  refine (finPowerLift_coordinate _ _ f).trans ?_
  rw [Equiv.symm_apply_apply]

@[simp]
theorem inclusion_coordinate (i : ι) (f : G.functions) :
    inclusion G i (coordinate G i f) = f :=
  (finInclusion_coordinate _ _ f).trans (if_pos rfl)

theorem inclusion_coordinate_of_ne {i j : ι} (h : i ≠ j) (f : G.functions) :
    inclusion G i (coordinate G j f) = algebraMap ℂ G.functions (Coalgebra.counit f) :=
  (finInclusion_coordinate _ _ f).trans (if_neg ((Finite.equivFin ι).injective.ne h))

variable {K : ComplexAlgebraicGroup}

/-- The homomorphism to a power with given components, on functions. -/
def powerHom (φ : ι → (G.functions →ₐc[ℂ] K.functions)) :
    (power G ι).functions →ₐc[ℂ] K.functions :=
  .ofAlgHom (powerLift fun i ↦ (φ i : G.functions →ₐ[ℂ] K.functions))
    (power_algHom_ext fun i f ↦ by simp)
    (power_algHom_ext fun i f ↦ by
      let Φ : (power G ι).functions →ₐ[ℂ] K.functions :=
        powerLift fun i ↦ (φ i : G.functions →ₐ[ℂ] K.functions)
      have h : ∀ u : G.functions ⊗[ℂ] G.functions, Algebra.TensorProduct.map Φ Φ
          (TensorProduct.map (coordinate G i : G.functions →ₗ[ℂ] (power G ι).functions)
            (coordinate G i : G.functions →ₗ[ℂ] (power G ι).functions) u) =
          TensorProduct.map (φ i : G.functions →ₗ[ℂ] K.functions)
            (φ i : G.functions →ₗ[ℂ] K.functions) u := fun u ↦ by
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul f f' => simp [Φ]
      change Algebra.TensorProduct.map Φ Φ (Coalgebra.comul (coordinate G i f)) =
        Coalgebra.comul (Φ (coordinate G i f))
      rw [← CoalgHomClass.map_comp_comul_apply (coordinate G i) f]
      refine (h _).trans ((CoalgHomClass.map_comp_comul_apply (φ i) f).trans ?_)
      exact congrArg Coalgebra.comul (powerLift_coordinate
        (fun i ↦ (φ i : G.functions →ₐ[ℂ] K.functions)) i f).symm)

@[simp]
theorem powerHom_coordinate (φ : ι → (G.functions →ₐc[ℂ] K.functions)) (i : ι)
    (f : G.functions) : powerHom φ (coordinate G i f) = φ i f :=
  powerLift_coordinate _ i f

end FurtherTheorems.MooreTachikawa

end
