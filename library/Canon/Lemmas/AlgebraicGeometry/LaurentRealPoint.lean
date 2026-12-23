import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Data.Real.Basic

/-!
# Real points of the split torus of Laurent polynomials

The ring `ℚ[x₁^±¹, …, xₙ^±¹]` of Laurent polynomials is the monoid algebra of the lattice `ℤⁿ`.
A vector `u` of `n` invertible real numbers gives the evaluation `x^m ↦ ∏ⱼ uⱼ ^ mⱼ`, a real point
of the spectrum and the point of the spectrum below it. In rank one, the open subset
`{1 + x ≠ 0}` of the spectrum is dense and misses exactly the point `x = -1`.
-/

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.LaurentRealPoint

/-- The coefficients of the Laurent polynomial `1` are not negative. -/
theorem coeff_one_nonneg (n : ℕ) (m : Fin n →₀ ℤ) :
    0 ≤ (1 : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)).coeff m := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- The coefficients of a monomial `x^a` are not negative. -/
theorem coeff_single_one_nonneg {n : ℕ} (a m : Fin n →₀ ℤ) :
    0 ≤ (AddMonoidAlgebra.single a (1 : ℚ) : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)).coeff m := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- The monomials `x^a` and `x^(-a)` are inverse to each other. -/
theorem single_mul_single_neg {n : ℕ} (a : Fin n →₀ ℤ) :
    (AddMonoidAlgebra.single a (1 : ℚ) : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) *
      AddMonoidAlgebra.single (-a) 1 = 1 := by
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]

/-- The character `m ↦ ∏ⱼ uⱼ ^ mⱼ` of the lattice `ℤⁿ`. -/
def unitChar {n : ℕ} (u : Fin n → ℝˣ) : Multiplicative (Fin n →₀ ℤ) →* ℝ :=
  (Units.coeHom ℝ).comp (MonoidHom.mk' (fun m => ∏ j, u j ^ (m.toAdd j)) (by
    intro a b
    simp only [toAdd_mul, Finsupp.coe_add, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]))

/-- Evaluation `ℚ[x₁^±¹, …, xₙ^±¹] → ℝ` of Laurent polynomials at `u ∈ (ℝˣ)ⁿ`. -/
def evalAt {n : ℕ} (u : Fin n → ℝˣ) : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* ℝ :=
  (AddMonoidAlgebra.lift ℚ ℝ (Fin n →₀ ℤ) (unitChar u)).toRingHom

/-- Evaluation at `u` sends the coordinate `xⱼ` to `uⱼ`. -/
theorem evalAt_x {n : ℕ} (u : Fin n → ℝˣ) (j : Fin n) :
    evalAt u (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) = u j := by
  classical
  change (AddMonoidAlgebra.lift ℚ ℝ (Fin n →₀ ℤ) (unitChar u))
    (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) = u j
  rw [AddMonoidAlgebra.lift_single, one_smul]
  change ((∏ i, u i ^ (Finsupp.single j (1 : ℤ) i) : ℝˣ) : ℝ) = u j
  rw [Finset.prod_eq_single j (fun i _ hij => by rw [Finsupp.single_eq_of_ne hij, zpow_zero])
    (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same, zpow_one]

/-- The real point of the torus `Spec ℚ[x₁^±¹, …, xₙ^±¹]` with coordinates `u ∈ (ℝˣ)ⁿ`. -/
def pointAt {n : ℕ} (u : Fin n → ℝˣ) :
    Spec (.of ℝ) ⟶ Spec (.of (AddMonoidAlgebra ℚ (Fin n →₀ ℤ))) :=
  Spec.map (CommRingCat.ofHom (evalAt u))

/-- The point of the torus below the real point with coordinates `u`: the kernel of the
evaluation at `u`. -/
def closedPoint {n : ℕ} (u : Fin n → ℝˣ) : Spec (.of (AddMonoidAlgebra ℚ (Fin n →₀ ℤ))) :=
  (⟨RingHom.ker (evalAt u), RingHom.ker_isPrime _⟩ :
    PrimeSpectrum (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)))

/-- The Laurent polynomial `1 + x` in one variable. -/
def onePlusX : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) :=
  1 + AddMonoidAlgebra.single (Finsupp.single 0 (1 : ℤ)) (1 : ℚ)

/-- The coefficients of `1 + x` are not negative. -/
theorem coeff_onePlusX_nonneg (m : Fin 1 →₀ ℤ) : 0 ≤ onePlusX.coeff m := by
  rw [onePlusX, AddMonoidAlgebra.coeff_add]
  exact add_nonneg (coeff_one_nonneg 1 m) (coeff_single_one_nonneg _ m)

/-- The value of `1 + x` at `x = u`. -/
theorem evalAt_onePlusX (u : Fin 1 → ℝˣ) : evalAt u onePlusX = 1 + u 0 := by
  rw [onePlusX, map_add, map_one, evalAt_x]

/-- The Laurent polynomial `1 + x` is not zero. -/
theorem onePlusX_ne_zero : onePlusX ≠ 0 := fun h => by
  have := evalAt_onePlusX 1
  rw [h, map_zero] at this
  norm_num at this

/-- The open subset `{1 + x ≠ 0}` of the torus of rank one. -/
def openU : (Spec (.of (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)))).Opens :=
  (Spec (.of (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)))).basicOpen ((Scheme.ΓSpecIso _).inv.hom onePlusX)

/-- The point `x = u` lies in `{1 + x ≠ 0}` exactly when `u ≠ -1`. -/
theorem closedPoint_mem_openU_iff (u : Fin 1 → ℝˣ) : closedPoint u ∈ openU ↔ (u 0 : ℝ) ≠ -1 := by
  rw [openU, basicOpen_eq_of_affine]
  change ¬ evalAt u onePlusX = 0 ↔ _
  rw [evalAt_onePlusX, add_comm, add_eq_zero_iff_eq_neg]

instance : Nonempty openU := ⟨⟨closedPoint 1, (closedPoint_mem_openU_iff 1).mpr (by norm_num)⟩⟩

/-- The open subset `{1 + x ≠ 0}` is dense in the torus of rank one. -/
theorem dense_openU : Dense (openU : Set (Spec (.of (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ))))) :=
  openU.2.dense ⟨closedPoint 1, (closedPoint_mem_openU_iff 1).mpr (by norm_num)⟩

end AlgebraicGeometry.LaurentRealPoint
