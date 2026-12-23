/-
The algebra map from the quantum coordinate ring of `SL₂` to the linear forms on a bialgebra.
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.IntegralProduct
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Values
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.MatrixAlgebra

/-!
# The quantum coordinate ring of `SL₂` as an algebra of linear forms

Let `H` be a bialgebra over a field `k`. The linear forms on `H` are an algebra, with the product
dual to the coproduct. The entries of a representation `ρ` of `H` on `k²` satisfy the relations of
`O_p(SL₂)` as soon as the tensor square of `ρ` fixes the vector `e₀ ⊗ e₁ - p⁻¹ e₁ ⊗ e₀` and the
linear form with the same coordinates: the first invariance gives the relations between entries in
two rows, the second those between entries in two columns.

For the quantum group `U_q(sl₂)` with Kashiwara's coproduct `E ↦ E ⊗ K⁻¹ + 1 ⊗ E`,
`F ↦ F ⊗ 1 + K ⊗ F`, `K ↦ K ⊗ K` and its two-dimensional module this holds with `p = q⁻¹`.

## Main results

* `toLinearForms`: the algebra map from `O_p(SL₂)` to the linear forms on `H`.
* `exists_algHom_isPairing`: for Kashiwara's coproduct this is a pairing in the sense of
  `IsPairing`.
-/

open scoped TensorProduct

open QuantumGroup WithConv Matrix

namespace ComparisonTheorems.KashiwaraBasis

noncomputable section

variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H]
  (ρ : H →ₐ[k] Matrix (Fin 2) (Fin 2) k)

/-- The entry in the row `i` and the column `j` of a representation `ρ` of a bialgebra on `k²`, as
an element of the algebra of linear forms on the bialgebra. -/
def matrixEntry (i j : Fin 2) : WithConv (H →ₗ[k] k) :=
  toConv (Matrix.entryLinearMap k k i j ∘ₗ ρ.toLinearMap)

/-- The value of a matrix entry. -/
theorem matrixEntry_apply (i j : Fin 2) (x : H) : matrixEntry ρ i j x = ρ x i j := rfl

/-- The tensor square of a representation of a bialgebra on `k²`, by matrices. -/
def tensorSquare : H →ₐ[k] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  ((Matrix.kroneckerAlgEquiv (Fin 2) (Fin 2) k : _ →ₐ[k] _).comp
    (Algebra.TensorProduct.map ρ ρ)).comp (Bialgebra.comulAlgHom k H)

/-- The product of two matrix entries is an entry of the tensor square. -/
theorem matrixEntry_mul_apply (i j l m : Fin 2) (x : H) :
    (matrixEntry ρ i j * matrixEntry ρ l m) x = tensorSquare ρ x (i, l) (j, m) := by
  have h : ∀ t : H ⊗[k] H, LinearMap.mul' k k
      (TensorProduct.map (matrixEntry ρ i j).ofConv (matrixEntry ρ l m).ofConv t) =
        Matrix.kroneckerAlgEquiv (Fin 2) (Fin 2) k (Algebra.TensorProduct.map ρ ρ t)
          (i, l) (j, m) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y z => rfl
    | add y z hy hz => simp only [map_add, hy, hz, Matrix.add_apply]
  exact h _

/-- The vector `e₀ ⊗ e₁ - p⁻¹ e₁ ⊗ e₀` of the tensor square of `k²`. -/
def cup (p : kˣ) : Fin 2 × Fin 2 → k := fun x => !![0, 1; -((p⁻¹ : kˣ) : k), 0] x.1 x.2

/-- If the vector `e₀ ⊗ e₁ - p⁻¹ e₁ ⊗ e₀` is invariant under a set of generators of the bialgebra,
it is invariant. -/
theorem mulVec_cup_of_adjoin {p : kˣ} {s : Set H} (hs : Algebra.adjoin k s = ⊤)
    (h : ∀ x ∈ s, tensorSquare ρ x *ᵥ cup p = Coalgebra.counit (R := k) x • cup p) (x : H) :
    tensorSquare ρ x *ᵥ cup p = Coalgebra.counit (R := k) x • cup p := by
  have hx : x ∈ Algebra.adjoin k s := hs ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r =>
    rw [AlgHom.commutes, Bialgebra.counit_algebraMap, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  | add x y _ _ hx hy => rw [map_add, Matrix.add_mulVec, hx, hy, map_add, add_smul]
  | mul x y _ _ hx hy =>
    rw [map_mul, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul, hx, smul_smul,
      Bialgebra.counit_mul, mul_comm]

/-- If the linear form with the coordinates of `e₀ ⊗ e₁ - p⁻¹ e₁ ⊗ e₀` is invariant under a set of
generators of the bialgebra, it is invariant. -/
theorem vecMul_cup_of_adjoin {p : kˣ} {s : Set H} (hs : Algebra.adjoin k s = ⊤)
    (h : ∀ x ∈ s, cup p ᵥ* tensorSquare ρ x = Coalgebra.counit (R := k) x • cup p) (x : H) :
    cup p ᵥ* tensorSquare ρ x = Coalgebra.counit (R := k) x • cup p := by
  have hx : x ∈ Algebra.adjoin k s := hs ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r =>
    rw [AlgHom.commutes, Bialgebra.counit_algebraMap, Algebra.algebraMap_eq_smul_one,
      Matrix.vecMul_smul, Matrix.vecMul_one]
  | add x y _ _ hx hy => rw [map_add, Matrix.vecMul_add, hx, hy, map_add, add_smul]
  | mul x y _ _ hx hy =>
    rw [map_mul, ← Matrix.vecMul_vecMul, hx, Matrix.smul_vecMul, hy, smul_smul,
      Bialgebra.counit_mul]

/-- The coordinates of the vector `e₀ ⊗ e₁ - p⁻¹ e₁ ⊗ e₀`. -/
theorem cup_apply (p : kˣ) : cup p (0, 0) = 0 ∧ cup p (0, 1) = 1 ∧
    cup p (1, 0) = -((p⁻¹ : kˣ) : k) ∧ cup p (1, 1) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

variable {ρ} {p : kˣ}
  (h₁ : ∀ x, tensorSquare ρ x *ᵥ cup p = Coalgebra.counit (R := k) x • cup p)
  (h₂ : ∀ x, cup p ᵥ* tensorSquare ρ x = Coalgebra.counit (R := k) x • cup p)

include h₁ in
/-- The relations between the matrix entries in the rows `i` and `l`, if the vector
`e₀ ⊗ e₁ - p⁻¹ e₁ ⊗ e₀` is invariant. -/
theorem matrixEntry_row (i l : Fin 2) :
    matrixEntry ρ i 0 * matrixEntry ρ l 1 - p⁻¹ • (matrixEntry ρ i 1 * matrixEntry ρ l 0) =
      cup p (i, l) • 1 := by
  refine WithConv.ext (LinearMap.ext fun x => ?_)
  have h := congrFun (h₁ x) (i, l)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, cup_apply p,
    ← matrixEntry_mul_apply, Pi.smul_apply, smul_eq_mul] at h
  change (matrixEntry ρ i 0 * matrixEntry ρ l 1) x -
    ((p⁻¹ : kˣ) : k) * (matrixEntry ρ i 1 * matrixEntry ρ l 0) x =
      cup p (i, l) * Coalgebra.counit (R := k) x
  linear_combination h

include h₂ in
/-- The relations between the matrix entries in the columns `j` and `m`, if the linear form with the
coordinates of `e₀ ⊗ e₁ - p⁻¹ e₁ ⊗ e₀` is invariant. -/
theorem matrixEntry_col (j m : Fin 2) :
    matrixEntry ρ 0 j * matrixEntry ρ 1 m - p⁻¹ • (matrixEntry ρ 1 j * matrixEntry ρ 0 m) =
      cup p (j, m) • 1 := by
  refine WithConv.ext (LinearMap.ext fun x => ?_)
  have h := congrFun (h₂ x) (j, m)
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, cup_apply p,
    ← matrixEntry_mul_apply, Pi.smul_apply, smul_eq_mul] at h
  change (matrixEntry ρ 0 j * matrixEntry ρ 1 m) x -
    ((p⁻¹ : kˣ) : k) * (matrixEntry ρ 1 j * matrixEntry ρ 0 m) x =
      cup p (j, m) * Coalgebra.counit (R := k) x
  linear_combination h

/-- The algebra map from `O_p(SL₂)` to the linear forms on a bialgebra, the product being dual to
the coproduct, that sends the generators to the matrix entries of a representation on `k²` whose
tensor square fixes the vector `e₀ ⊗ e₁ - p⁻¹ e₁ ⊗ e₀` and the linear form with the same
coordinates. -/
def toLinearForms : OqSL2 k p →ₐ[k] WithConv (H →ₗ[k] k) :=
  OqSL2.lift p (matrixEntry ρ 0 0) (matrixEntry ρ 0 1) (matrixEntry ρ 1 0) (matrixEntry ρ 1 1)
    (by
      have h := matrixEntry_col h₂ 0 0
      rw [(cup_apply p).1, zero_smul, sub_eq_zero] at h
      rw [h, smul_inv_smul])
    (by
      have h := matrixEntry_col h₂ 1 1
      rw [(cup_apply p).2.2.2, zero_smul, sub_eq_zero] at h
      rw [h, smul_inv_smul])
    (by
      have h := matrixEntry_row h₁ 0 0
      rw [(cup_apply p).1, zero_smul, sub_eq_zero] at h
      rw [h, smul_inv_smul])
    (by
      have h := matrixEntry_row h₁ 1 1
      rw [(cup_apply p).2.2.2, zero_smul, sub_eq_zero] at h
      rw [h, smul_inv_smul])
    (by
      have h := matrixEntry_row h₁ 0 1
      have h' := matrixEntry_col h₂ 0 1
      rw [← h', sub_right_inj] at h
      exact smul_left_cancel _ h)
    (by
      have h := matrixEntry_row h₁ 0 1
      rwa [(cup_apply p).2.1, one_smul] at h)
    (by
      have h := congrArg (fun x => -(p • x)) (matrixEntry_row h₁ 1 0)
      rwa [(cup_apply p).2.2.1, neg_smul, smul_neg, neg_neg, ← Units.smul_def, smul_inv_smul,
        smul_sub, smul_inv_smul, neg_sub] at h)

/-- The value of the algebra map to the linear forms at the generators. -/
theorem toLinearForms_gen :
    toLinearForms h₁ h₂ OqSL2.a = matrixEntry ρ 0 0 ∧
      toLinearForms h₁ h₂ OqSL2.b = matrixEntry ρ 0 1 ∧
      toLinearForms h₁ h₂ OqSL2.c = matrixEntry ρ 1 0 ∧
      toLinearForms h₁ h₂ OqSL2.d = matrixEntry ρ 1 1 :=
  ⟨OqSL2.lift_a .., OqSL2.lift_b .., OqSL2.lift_c .., OqSL2.lift_d ..⟩

end

section Kashiwara

open QuantumSlTwo

open scoped Kronecker

variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H] {q : kˣ}
  {D : QuantumSlTwo q →ₐ[k] QuantumSlTwo q ⊗[k] QuantumSlTwo q} (ι : QuantumSlTwo q ≃ₐ[k] H)
  {ρ : QuantumSlTwo q →ₐ[k] Matrix (Fin 2) (Fin 2) k}

/-- The tensor square of a representation, when the coproduct is carried over from `U_q(sl₂)`. -/
theorem tensorSquare_comp_apply
    (hD : ∀ u, Coalgebra.comul (R := k) (ι u) =
      Algebra.TensorProduct.map ι.toAlgHom ι.toAlgHom (D u))
    (u : QuantumSlTwo q) : tensorSquare (ρ.comp ι.symm.toAlgHom) (ι u) =
      Matrix.kroneckerAlgEquiv (Fin 2) (Fin 2) k (Algebra.TensorProduct.map ρ ρ (D u)) := by
  have h : ∀ t : QuantumSlTwo q ⊗[k] QuantumSlTwo q,
      Algebra.TensorProduct.map (ρ.comp ι.symm.toAlgHom) (ρ.comp ι.symm.toAlgHom)
        (Algebra.TensorProduct.map ι.toAlgHom ι.toAlgHom t) = Algebra.TensorProduct.map ρ ρ t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y z => simp
    | add y z hy hz => simp only [map_add, hy, hz]
  rw [← h, ← hD]
  rfl

variable (hD : ∀ u, Coalgebra.comul (R := k) (ι u) =
    Algebra.TensorProduct.map ι.toAlgHom ι.toAlgHom (D u))
  (hε : ∀ u, Coalgebra.counit (R := k) (ι u) = counitAlgHom q u)
  (hDE : D (E q) = E q ⊗ₜ Kinv q + 1 ⊗ₜ E q) (hDF : D (F q) = F q ⊗ₜ 1 + K q ⊗ₜ F q)
  (hDK : D (K q) = K q ⊗ₜ K q) (hρE : ρ (E q) = !![0, 1; 0, 0]) (hρF : ρ (F q) = !![0, 0; 1, 0])
  (hρK : ρ (K q) = !![(q : k), 0; 0, (q : k)⁻¹])

/-- The matrix of `K⁻¹`. -/
theorem rho_Kinv (hρK : ρ (K q) = !![(q : k), 0; 0, (q : k)⁻¹]) :
    ρ (Kinv q) = !![(q : k)⁻¹, 0; 0, (q : k)] := by
  have h1 : ρ (Kinv q) * ρ (K q) = 1 := by rw [← map_mul, Kinv_mul_K, map_one]
  have h2 : ρ (K q) * !![(q : k)⁻¹, 0; 0, (q : k)] = 1 := by
    rw [hρK, Matrix.one_fin_two]
    simp
  exact left_inv_eq_right_inv h1 h2

/-- The images of the generators under an isomorphism generate the target. -/
theorem adjoin_image_generators :
    Algebra.adjoin k (ι '' {E q, F q, K q, Kinv q}) = ⊤ := by
  have h := (AlgHom.map_adjoin ι.toAlgHom {E q, F q, K q, Kinv q}).symm
  rw [adjoin_eq_top, Algebra.map_top] at h
  exact h.trans ((AlgHom.range_eq_top _).mpr ι.surjective)

include hD hε hDE hDF hDK hρE hρF hρK in
/-- The vector `e₀ ⊗ e₁ - q e₁ ⊗ e₀` of the tensor square of the two-dimensional module is
invariant. -/
theorem mulVec_cup (x : H) : tensorSquare (ρ.comp ι.symm.toAlgHom) x *ᵥ cup q⁻¹ =
    Coalgebra.counit (R := k) x • cup q⁻¹ := by
  refine mulVec_cup_of_adjoin _ (adjoin_image_generators ι) ?_ x
  have hq := q.ne_zero
  rintro _ ⟨y, (rfl | rfl | rfl | rfl), rfl⟩ <;> rw [tensorSquare_comp_apply ι hD, hε] <;>
    [rw [hDE]; rw [hDF]; rw [hDK]; rw [comul_Kinv_of_comul_K hDK]] <;>
    ext ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;>
    simp [hρE, hρF, hρK, rho_Kinv hρK, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, cup,
      Matrix.kroneckerMap_apply, hq]

include hD hε hDE hDF hDK hρE hρF hρK in
/-- The linear form with the coordinates of `e₀ ⊗ e₁ - q e₁ ⊗ e₀` on the tensor square of the
two-dimensional module is invariant. -/
theorem vecMul_cup (x : H) : cup q⁻¹ ᵥ* tensorSquare (ρ.comp ι.symm.toAlgHom) x =
    Coalgebra.counit (R := k) x • cup q⁻¹ := by
  refine vecMul_cup_of_adjoin _ (adjoin_image_generators ι) ?_ x
  have hq := q.ne_zero
  rintro _ ⟨y, (rfl | rfl | rfl | rfl), rfl⟩ <;> rw [tensorSquare_comp_apply ι hD, hε] <;>
    [rw [hDE]; rw [hDF]; rw [hDK]; rw [comul_Kinv_of_comul_K hDK]] <;>
    ext ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;>
    simp [hρE, hρF, hρK, rho_Kinv hρK, Matrix.vecMul, dotProduct, Fintype.sum_prod_type, cup,
      Matrix.kroneckerMap_apply, hq]

include hD hε hDE hDF hDK hρE hρF hρK in
/-- **The quantum coordinate ring as linear forms.**  Let `H` be a bialgebra with the algebra of
`U_q(sl₂)` and Kashiwara's coproduct. There is an algebra map from `O_{q⁻¹}(SL₂)` to the linear
forms on `H`, with the product dual to the coproduct, that sends the generators to the matrix
coefficients of the two-dimensional module. -/
theorem exists_algHom_isPairing : ∃ Θ : OqSL2 k q⁻¹ →ₐ[k] WithConv (H →ₗ[k] k),
    IsPairing D ρ (ι.toLinearMap.dualMap ∘ₗ (WithConv.linearEquiv k (H →ₗ[k] k)).toLinearMap ∘ₗ
      Θ.toLinearMap) := by
  have h₁ := mulVec_cup ι hD hε hDE hDF hDK hρE hρF hρK
  have h₂ := vecMul_cup ι hD hε hDE hDF hDK hρE hρF hρK
  have hgen := toLinearForms_gen h₁ h₂
  have hentry (i j : Fin 2) (u : QuantumSlTwo q) :
      matrixEntry (ρ.comp ι.symm.toAlgHom) i j (ι u) = ρ u i j := by
    rw [matrixEntry_apply]
    simp
  refine ⟨toLinearForms h₁ h₂, hDE, hDF, hDK, hρE, hρF, hρK, fun u => ?_, fun x y u => ?_,
    fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩
  · change toLinearForms h₁ h₂ 1 (ι u) = _
    rw [map_one, LinearMap.convOne_apply, hε]
    rfl
  · change toLinearForms h₁ h₂ (x * y) (ι u) = _
    rw [map_mul, LinearMap.convMul_apply, hD]
    induction D u using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul y z => rfl
    | add y z hy hz => simp only [map_add, hy, hz]
  · change toLinearForms h₁ h₂ OqSL2.a (ι u) = _
    rw [hgen.1, hentry]
  · change toLinearForms h₁ h₂ OqSL2.b (ι u) = _
    rw [hgen.2.1, hentry]
  · change toLinearForms h₁ h₂ OqSL2.c (ι u) = _
    rw [hgen.2.2.1, hentry]
  · change toLinearForms h₁ h₂ OqSL2.d (ι u) = _
    rw [hgen.2.2.2, hentry]

end Kashiwara

end ComparisonTheorems.KashiwaraBasis
