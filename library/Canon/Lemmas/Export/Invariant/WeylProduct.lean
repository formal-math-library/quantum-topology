import Canon.Lemmas.Tilting.Ribbon.WeylLattice
import Canon.Lemmas.QuantumGroup.RestrictedWord
import Canon.RootSystem.Form

/-!
# A finite product of Weyl modules and the exponents of the weight-lattice root

The product of finitely many Weyl modules of dominant weights has, over every commutative ring, a
basis in which the integral form acts by the images of matrices over `ℤ[X, X⁻¹]`. The weight
denominator times the values of the form of a datum of finite type are integers, with or without a
symmetrizer equal to one.

## Main results

* `Export.index_dvd_formDenominator_mul_scaledWeightForm`: the exponents are integers.
* `Export.toMatrixAlgEquiv_piBasis`: the matrices of a product of Weyl modules.
* `Export.isTypeOne_piAction`: the product is of type one.
-/

noncomputable section

open Module QuantumGroup QuantumGroup.RestrictedUq

namespace Export

section Exponent

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- Some positive natural number clears the denominators of the weight form. -/
theorem nonempty_formDenominatorSet (hC : C.IsFiniteType) :
    {n : ℕ | 0 < n ∧ ∀ x y : I → ℤ, ∃ m : ℤ, n * C.weightForm x y = m}.Nonempty := by
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨1, one_pos, fun x y => ⟨0, by simp [CartanDatum.weightForm]⟩⟩
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := C.d)
  refine ⟨C.index.toNat * C.d i₀, Nat.mul_pos (Int.pos_iff_toNat_pos.1 hC.det_cartan_pos)
    (C.d_pos i₀), fun x y => ⟨C.scaledWeightForm x y, ?_⟩⟩
  have hD : (C.index : ℚ) * (C.d i₀ : ℚ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hC.det_cartan_pos.ne') (by exact_mod_cast (C.d_pos i₀).ne')
  have hcast : ((C.index.toNat : ℕ) : ℚ) = (C.index : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hC.det_cartan_pos.le
  rw [CartanDatum.weightForm, ← hi₀, Nat.cast_mul, hcast, mul_div_cancel₀ _ hD]

/-- The weight denominator times the scaled form is divisible by the Cartan determinant. -/
theorem index_dvd_formDenominator_mul_scaledWeightForm (hC : C.IsFiniteType) (x y : I → ℤ) :
    C.index ∣ (C.formDenominator : ℤ) * C.scaledWeightForm x y := by
  rcases isEmpty_or_nonempty I with hI | hI
  · have h : C.scaledWeightForm x y = 0 := by simp [CartanDatum.scaledWeightForm, dotProduct]
    rw [h, mul_zero]
    exact dvd_zero _
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := C.d)
  have hD : (C.index : ℚ) * (C.d i₀ : ℚ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hC.det_cartan_pos.ne') (by exact_mod_cast (C.d_pos i₀).ne')
  have hform : ∀ x y, C.weightForm x y =
      (C.scaledWeightForm x y : ℚ) / (C.index * (C.d i₀ : ℚ)) := fun x y => by
    rw [CartanDatum.weightForm, ← hi₀]
  obtain ⟨m, hm⟩ := (Nat.sInf_mem (nonempty_formDenominatorSet hC)).2 x y
  refine ⟨m * C.d i₀, ?_⟩
  rw [show sInf _ = C.formDenominator from rfl, hform, ← mul_div_assoc, div_eq_iff hD] at hm
  have h : (C.formDenominator : ℚ) * C.scaledWeightForm x y =
      ((C.index * (m * C.d i₀) : ℤ) : ℚ) := by
    rw [hm]
    push_cast
    ring
  exact_mod_cast h

end Exponent

section Product

variable {I : Type*} {C : CartanDatum I} {J : Type*}

/-- The action on a product of modules, coordinate by coordinate. -/
def piAction {B : Type*} [CommRing B] {A : Type*} [Semiring A] [Algebra B A] {M : J → Type*}
    [∀ j, AddCommGroup (M j)] [∀ j, Module B (M j)] (ρ : ∀ j, A →ₐ[B] Module.End B (M j)) :
    A →ₐ[B] Module.End B (∀ j, M j) where
  toFun a := LinearMap.piMap fun j => ρ j a
  map_one' := LinearMap.ext fun v => funext fun j => by simp
  map_mul' a b := LinearMap.ext fun v => funext fun j => by simp
  map_zero' := LinearMap.ext fun v => funext fun j => by simp
  map_add' a b := LinearMap.ext fun v => funext fun j => by simp
  commutes' r := LinearMap.ext fun v => funext fun j => by simp [Algebra.algebraMap_eq_smul_one]

/-- The action on a product, on a tuple. -/
theorem piAction_apply {B : Type*} [CommRing B] {A : Type*} [Semiring A] [Algebra B A]
    {M : J → Type*} [∀ j, AddCommGroup (M j)] [∀ j, Module B (M j)]
    (ρ : ∀ j, A →ₐ[B] Module.End B (M j)) (a : A) (v : ∀ j, M j) (j : J) :
    piAction ρ a v j = ρ j a (v j) :=
  rfl

variable [Fintype J] [DecidableEq J] (B : Type*) [CommRing B] (ζ : Bˣ) (g : J → I → ℤ)
  {ι : J → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
  (b : ∀ j, Basis (ι j) (laurentSubalgebra ℤ ℚ) (Tilting.WeylModule.IntegralForm C (g j)))

/-- A product of modules of type one is of type one. -/
theorem isTypeOne_piAction {M : J → Type*} [∀ j, AddCommGroup (M j)] [∀ j, Module B (M j)]
    {ρ : ∀ j, RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B (M j)}
    (h : ∀ j, IsTypeOne (ρ j)) : IsTypeOne (piAction ρ) := by
  refine eq_top_iff.2 fun v _ => ?_
  rw [show v = ∑ j, LinearMap.single B M j (v j) from (Finset.univ_sum_single v).symm]
  refine Submodule.sum_mem _ fun j _ => ?_
  refine (h j).induction (p := fun u => LinearMap.single B M j u ∈
    ⨆ x, weightSpace (piAction ρ) x) ?_ (fun a a' ha ha' => ?_) (fun x u hu => ?_) (v j)
  · rw [map_zero]
    exact Submodule.zero_mem _
  · rw [map_add]
    exact Submodule.add_mem _ ha ha'
  refine Submodule.mem_iSup_of_mem x ?_
  intro i
  refine ⟨?_, fun t => ?_⟩ <;> funext j'
  all_goals
    rw [piAction_apply, Pi.smul_apply, LinearMap.coe_single]
    rcases eq_or_ne j' j with rfl | hj
    · rw [Pi.single_eq_same]
      first | exact (hu i).1 | exact (hu i).2 _
    · rw [Pi.single_eq_of_ne hj, map_zero, smul_zero]

/-- The basis of a product of Weyl modules given by bases of the lattices. -/
def piBasis : Basis (Σ j, ι j) B (∀ j, Tilting.WeylModule C B ζ (g j)) :=
  Pi.basis fun j => Tilting.WeylModule.latticeBasis C B ζ (g j) (b j)

/-- The matrices of a product of Weyl modules are block diagonal, with blocks the images of the
matrices of the lattices. -/
theorem toMatrixAlgEquiv_piBasis (u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    LinearMap.toMatrixAlgEquiv (piBasis B ζ g b)
        (piAction (fun j => Tilting.WeylModule.action C B ζ (g j))
          (ofLusztigForm (RootDatum.rootLattice C) B ζ u)) =
      (Matrix.blockDiagonal' fun j => LinearMap.toMatrixAlgEquiv (b j)
        (Algebra.lsmul (laurentSubalgebra ℤ ℚ) (laurentSubalgebra ℤ ℚ)
          (Tilting.WeylModule.IntegralForm C (g j)) u)).map (specializationHom B ζ) := by
  rw [Matrix.blockDiagonal'_map _ _ (map_zero _)]
  ext ⟨j, k⟩ ⟨j', k'⟩
  rw [LinearMap.toMatrixAlgEquiv_apply]
  simp only [piBasis, Pi.basis_repr, piAction_apply]
  rcases eq_or_ne j j' with rfl | hj
  · rw [Matrix.blockDiagonal'_apply_eq, Pi.basis_apply, Pi.single_eq_same,
      ← Tilting.WeylModule.toMatrixAlgEquiv_latticeBasis, LinearMap.toMatrixAlgEquiv_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj, Pi.basis_apply, Pi.single_eq_of_ne hj, map_zero,
      map_zero, Finsupp.zero_apply]

end Product

end Export
