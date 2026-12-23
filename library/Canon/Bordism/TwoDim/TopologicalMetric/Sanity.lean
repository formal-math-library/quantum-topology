/-
Tests for the topological metric of a two-dimensional theory and its inverse.
-/
import Canon.Bordism.TwoDim.TopologicalMetric
import Canon.Lemmas.Bordism.CirclePairing
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Tests for the topological metric and its inverse

* In every two-dimensional theory the topological metric is the two-point function on the
  sphere, `g (x, y) = ε (x y)` with the product and the counit which the theory induces on
  `H = Z(S¹)`; it is symmetric, invariant (`g (x y, z) = g (x, y z)`), restricts to the counit
  (`g (1, x) = ε (x)`) and is non-degenerate.
* In every two-dimensional theory the inverse topological metric in a basis `φ` holds the
  coordinates of `Δ (η 1)`, the coproduct of the unit: `Δ (η 1) = ∑ g^{ij} φ i ⊗ φ j`.  It is
  the value of this element on the dual basis, it is symmetric, and it is inverse to the matrix
  `g_ij = g (φ i, φ j)` of the metric on both sides: `g^{ik} g_{kj} = δ^i_j`.  Lowering the
  index of a vector with `g_ij` and raising it again with `g^{ij}` gives the vector back.
* Examples: for units `θ i` indexed by a finite set there is a theory with a basis in which
  `g_ij = θ i δ_ij` and `g^{ij} = θ i⁻¹ δ_ij`; over `ℂ` the weights `1, -1` give the indefinite
  metric `diag (1, -1)`, and the weight `2` gives `g = (2)`, `g⁻¹ = (1/2)`.
* Non-examples: the product of the counits (two discs instead of the sphere with two
  punctures), the pairing `ε (μ (Δ (x y)))` of the surface of genus one, and the tensor square
  of the unit are not the metric and its inverse; the matrix of the metric is not its own
  inverse in general.
-/

namespace BordismB.TopologicalMetricSanity

open scoped TensorProduct

open CategoryTheory MonoidalCategory TQFT

universe u

/-! ### The metric in every theory -/

/-- The topological metric is the two-point function on the sphere: `g (x, y) = ε (x y)`, the
counit of the product on the circle. -/
theorem metric_apply {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    (x y : Z.obj circle) : Z.metric x y = Z.circleCounit (Z.circleMul (x ⊗ₜ y)) :=
  LinearMap.congr_fun Z.hom_map_mk_pants_comp_mk_cap (x ⊗ₜ y)

/-- The topological metric is symmetric. -/
theorem metric_comm {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    (x y : Z.obj circle) : Z.metric x y = Z.metric y x := by
  rw [metric_apply, metric_apply, Z.circleCounit_circleMul_comm]

/-- The topological metric is invariant under the product on the circle:
`g (x y, z) = g (x, y z)`. -/
theorem metric_circleMul {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    (x y z : Z.obj circle) :
    Z.metric (Z.circleMul (x ⊗ₜ y)) z = Z.metric x (Z.circleMul (y ⊗ₜ z)) := by
  rw [metric_apply, metric_apply]
  exact congrArg Z.circleCounit (LinearMap.congr_fun Z.circleMul_assoc ((x ⊗ₜ y) ⊗ₜ z))

/-- Against the unit the topological metric is the counit, the one-point function on the
sphere: `g (1, x) = ε (x)`. -/
theorem metric_circleUnit {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    (x : Z.obj circle) : Z.metric (Z.circleUnit 1) x = Z.circleCounit x := by
  rw [metric_apply]
  have h := LinearMap.congr_fun Z.circleMul_comp_rTensor_circleUnit ((1 : k) ⊗ₜ x)
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, one_smul] at h
  rw [h]

/-- The topological metric is non-degenerate: a vector `x` with `g (x, y) = 0` for all `y` is
zero. -/
theorem eq_zero_of_metric_eq_zero {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    (x : Z.obj circle) (h : ∀ y, Z.metric x y = 0) : x = 0 := by
  have h1 : ∀ c : Z.obj circle ⊗[k] Z.obj circle,
      (Z.circleCounit ∘ₗ Z.circleMul).rTensor (Z.obj circle)
        ((TensorProduct.assoc k (Z.obj circle) (Z.obj circle) (Z.obj circle)).symm
          (x ⊗ₜ c)) = 0 := by
    intro c
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
        ← metric_apply, h b, TensorProduct.zero_tmul]
    | add c d hc hd => rw [TensorProduct.tmul_add, map_add, map_add, hc, hd, add_zero]
  have h2 := Z.lid_rTensor_tmul_circleComul_circleUnit x
  rw [h1, map_zero] at h2
  exact h2.symm

/-! ### The inverse metric in every theory -/

/-- The inverse topological metric holds the coordinates of the coproduct of the unit:
`g^{ij}` is the coordinate of `Δ (η 1)` at `φ i ⊗ φ j`. -/
theorem inverseMetric_apply {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    {ι : Type*} (φ : Module.Basis ι k (Z.obj circle)) (i j : ι) :
    Z.inverseMetric φ i j =
      (φ.tensorProduct φ).repr (Z.circleComul (Z.circleUnit 1)) (i, j) :=
  congrArg (fun c => (φ.tensorProduct φ).repr c (i, j))
    (LinearMap.congr_fun Z.hom_map_mk_disc_comp_mk_copants 1)

/-- The element of `H ⊗ H` which the theory assigns to the sphere with two outgoing circles is
recovered from the inverse topological metric: `Δ (η 1) = ∑ g^{ij} φ i ⊗ φ j`. -/
theorem sum_inverseMetric_smul_tmul {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    {ι : Type*} [Fintype ι] (φ : Module.Basis ι k (Z.obj circle)) :
    ∑ i, ∑ j, Z.inverseMetric φ i j • (φ i ⊗ₜ[k] φ j) = Z.circleComul (Z.circleUnit 1) := by
  have h := (φ.tensorProduct φ).sum_repr (Z.circleComul (Z.circleUnit 1))
  rw [Fintype.sum_prod_type] at h
  simpa only [inverseMetric_apply, Module.Basis.tensorProduct_apply] using h

/-- The inverse topological metric is the value at the dual basis vectors `(ψ^i, ψ^j)` of the
form on the dual of `H` which the element `Δ (η 1)` defines. -/
theorem inverseMetric_eq_coord {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    {ι : Type*} (φ : Module.Basis ι k (Z.obj circle)) (i j : ι) :
    Z.inverseMetric φ i j =
      TensorProduct.lid k k (TensorProduct.map (φ.coord i) (φ.coord j)
        (Z.circleComul (Z.circleUnit 1))) := by
  rw [inverseMetric_apply]
  generalize Z.circleComul (Z.circleUnit 1) = c
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Module.Basis.tensorProduct_repr_tmul_apply, TensorProduct.map_tmul,
      TensorProduct.lid_tmul, Module.Basis.coord_apply, Module.Basis.coord_apply, smul_eq_mul,
      smul_eq_mul, mul_comm]
  | add c d hc hd => rw [map_add, Finsupp.add_apply, hc, hd, map_add, map_add]

/-- The inverse topological metric is symmetric. -/
theorem inverseMetric_comm {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    {ι : Type*} (φ : Module.Basis ι k (Z.obj circle)) (i j : ι) :
    Z.inverseMetric φ i j = Z.inverseMetric φ j i := by
  rw [inverseMetric_eq_coord, inverseMetric_eq_coord]
  have h := LinearMap.congr_fun Z.comm_comp_circleComul (Z.circleUnit 1)
  rw [LinearMap.comp_apply] at h
  conv_lhs => rw [← h]
  generalize Z.circleComul (Z.circleUnit 1) = c
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add c d hc hd => simp only [map_add, hc, hd]

/-- The matrix `g_ij = g (φ i, φ j)` of the topological metric times the inverse topological
metric is the identity matrix: `g_{il} g^{lj} = δ_i^j`. -/
theorem toMatrix_metric_mul_inverseMetric {k : Type u} [CommRing k]
    (Z : TQFT 1 (ModuleCat.{u} k)) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Module.Basis ι k (Z.obj circle)) :
    LinearMap.BilinForm.toMatrix φ Z.metric * Z.inverseMetric φ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := Z.sum_circleCounit_circleMul_mul_repr φ (φ i) j
  rw [Module.Basis.repr_self, Finsupp.single_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LinearMap.BilinForm.toMatrix_apply, metric_apply, inverseMetric_apply]

/-- The inverse topological metric times the matrix of the topological metric is the identity
matrix: `g^{il} g_{lj} = δ^i_j`. -/
theorem inverseMetric_mul_toMatrix_metric {k : Type u} [CommRing k]
    (Z : TQFT 1 (ModuleCat.{u} k)) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Module.Basis ι k (Z.obj circle)) :
    Z.inverseMetric φ * LinearMap.BilinForm.toMatrix φ Z.metric = 1 :=
  mul_eq_one_comm.1 (toMatrix_metric_mul_inverseMetric Z φ)

/-- Lowering the index of a vector `v` with the topological metric, `v_l = g (v, φ l)`, and
raising it again with the inverse topological metric gives back the coordinates of `v`:
`v_l g^{lj} = v^j`. -/
theorem sum_metric_mul_inverseMetric {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Module.Basis ι k (Z.obj circle))
    (v : Z.obj circle) (j : ι) :
    ∑ l, Z.metric v (φ l) * Z.inverseMetric φ l j = φ.repr v j := by
  rw [← Z.sum_circleCounit_circleMul_mul_repr φ v j]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [metric_apply, inverseMetric_apply]

/-! ### Examples -/

/-- Over every commutative ring `k`, for every family `θ` of units indexed by a finite set `ι`,
there is a two-dimensional theory with a basis `φ` of its value on the circle in which the
topological metric is diagonal with entries `θ i` and the inverse topological metric is diagonal
with entries `θ i⁻¹`: the theory of the algebra of functions on `ι` with the counit
`a ↦ ∑ i, θ i * a i`, in the basis of the indicator functions. -/
theorem exists_tqft_weighted (k : Type u) [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι]
    (θ : ι → kˣ) :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k)) (φ : Module.Basis ι k (Z.obj circle)),
      LinearMap.BilinForm.toMatrix φ Z.metric = Matrix.diagonal (fun i => (θ i : k)) ∧
      Z.inverseMetric φ = Matrix.diagonal fun i => (↑(θ i)⁻¹ : k) := by
  obtain ⟨Z, φ, hmul, hunit, hcounit, hcomul⟩ := exists_basis_weighted k θ
  refine ⟨Z, φ, ?_, ?_⟩
  · ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, metric_apply, hmul, Matrix.diagonal_apply]
    split_ifs with h
    · exact hcounit i
    · exact map_zero _
  · ext i j
    rw [inverseMetric_apply, hunit, map_sum, map_sum, Finsupp.finsetSum_apply,
      Matrix.diagonal_apply]
    simp only [hcomul, map_smul, Finsupp.smul_apply, Module.Basis.tensorProduct_repr_tmul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl
        simp [hl]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l = i
      · subst hl
        simp [h]
      · simp [hl]

/-- Over the complex numbers there is a two-dimensional theory with a basis `φ 0, φ 1` of its
value on the circle in which the topological metric and its inverse are both `diag (1, -1)`:
the metric is not positive definite, `g (φ 1, φ 1) = -1`. -/
theorem exists_tqft_complex_indefinite :
    ∃ (Z : TQFT 1 (ModuleCat.{0} ℂ)) (φ : Module.Basis (Fin 2) ℂ (Z.obj circle)),
      LinearMap.BilinForm.toMatrix φ Z.metric = !![1, 0; 0, -1] ∧
      Z.inverseMetric φ = !![1, 0; 0, -1] ∧ Z.metric (φ 1) (φ 1) = -1 := by
  obtain ⟨Z, φ, h1, h2⟩ := exists_tqft_weighted ℂ (ι := Fin 2) ![1, -1]
  have e1 : Matrix.diagonal (fun i => ((![1, -1] : Fin 2 → ℂˣ) i : ℂ)) = !![1, 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have e2 : Matrix.diagonal (fun i => (↑((![1, -1] : Fin 2 → ℂˣ) i)⁻¹ : ℂ)) =
      !![1, 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [e1] at h1
  rw [e2] at h2
  refine ⟨Z, φ, h1, h2, ?_⟩
  have h := congrFun (congrFun h1 1) 1
  rw [LinearMap.BilinForm.toMatrix_apply] at h
  rw [h]
  simp

/-- Over the complex numbers there is a two-dimensional theory with a one-dimensional value on
the circle in which the topological metric is `(2)` and the inverse topological metric is
`(1 / 2)`: the two differ. -/
theorem exists_tqft_complex_two :
    ∃ (Z : TQFT 1 (ModuleCat.{0} ℂ)) (φ : Module.Basis (Fin 1) ℂ (Z.obj circle)),
      Z.metric (φ 0) (φ 0) = 2 ∧ Z.inverseMetric φ 0 0 = 1 / 2 := by
  obtain ⟨Z, φ, h1, h2⟩ := exists_tqft_weighted ℂ (ι := Fin 1) fun _ => Units.mk0 2 two_ne_zero
  refine ⟨Z, φ, ?_, ?_⟩
  · have h := congrFun (congrFun h1 0) 0
    rw [LinearMap.BilinForm.toMatrix_apply] at h
    rw [h]
    simp
  · rw [h2]
    simp

/-! ### Non-examples -/

/-- The form of two discs, one closing each incoming circle, is not the topological metric:
over the complex numbers there are a theory and vectors `x`, `y` at which the metric differs
from the value of the theory on the two discs, the product `ε (x) ε (y)` of the counits. -/
theorem exists_metric_ne_two_discs :
    ∃ (Z : TQFT 1 (ModuleCat.{0} ℂ)) (x y : Z.obj circle),
      Z.metric x y ≠ (Functor.LaxMonoidal.μ Z.toFunctor circle circle ≫
        Z.map ((Hom.mk cap ⊗ₘ Hom.mk cap) ≫ (λ_ (𝟙_ (ClosedOrientedManifold 1))).hom) ≫
          Functor.OplaxMonoidal.η Z.toFunctor).hom (x ⊗ₜ y) := by
  obtain ⟨Z, φ, hmul, -, hcounit, -⟩ := exists_basis_weighted ℂ (ι := Fin 2) 1
  refine ⟨Z, φ 0, φ 1, ?_⟩
  rw [metric_apply, hmul, if_neg (by decide), map_zero, Z.hom_map_mk_cap_tensorHom_mk_cap,
    hcounit, hcounit]
  simp

/-- The form of the surface of genus one with two incoming circles is not the topological
metric: over the complex numbers there are a theory and vectors `x`, `y` at which the metric
differs from the value of the theory on the pair of pants followed by a handle and closed by a
disc. -/
theorem exists_metric_ne_genus_one :
    ∃ (Z : TQFT 1 (ModuleCat.{0} ℂ)) (x y : Z.obj circle),
      Z.metric x y ≠ (Functor.LaxMonoidal.μ Z.toFunctor circle circle ≫
        Z.map (Hom.mk pants ≫ Hom.mk copants ≫ Hom.mk pants ≫ Hom.mk cap) ≫
          Functor.OplaxMonoidal.η Z.toFunctor).hom (x ⊗ₜ y) := by
  obtain ⟨Z, φ, hmul, -, hcounit, hcomul⟩ :=
    exists_basis_weighted ℂ (ι := Fin 1) fun _ => Units.mk0 2 two_ne_zero
  refine ⟨Z, φ 0, φ 0, ?_⟩
  rw [metric_apply, Z.hom_map_mk_pants_comp_handle_comp_mk_cap]
  simp only [LinearMap.comp_apply, hmul, if_true, hcomul, map_smul, hcounit, Units.val_mk0,
    Units.val_inv_eq_inv_val, smul_eq_mul]
  norm_num

/-- The tensor square of the unit, the element of two discs, does not give the inverse
topological metric: over the complex numbers there are a theory and a basis in which an entry of
the inverse metric differs from the coordinate of the value of the theory on two discs, one
bounding each outgoing circle. -/
theorem exists_inverseMetric_ne_two_discs :
    ∃ (Z : TQFT 1 (ModuleCat.{0} ℂ)) (φ : Module.Basis (Fin 2) ℂ (Z.obj circle)) (i j : Fin 2),
      Z.inverseMetric φ i j ≠ (φ.tensorProduct φ).repr
        ((Functor.LaxMonoidal.ε Z.toFunctor ≫
          Z.map ((λ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (Hom.mk disc ⊗ₘ Hom.mk disc)) ≫
            Functor.OplaxMonoidal.δ Z.toFunctor circle circle).hom 1) (i, j) := by
  obtain ⟨Z, φ, hmul, hunit, hcounit, hcomul⟩ := exists_basis_weighted ℂ (ι := Fin 2) 1
  refine ⟨Z, φ, 0, 1, ?_⟩
  rw [inverseMetric_apply, Z.hom_map_mk_disc_tensorHom_mk_disc, hunit,
    Module.Basis.tensorProduct_repr_tmul_apply]
  simp [Fin.sum_univ_two, hcomul, Module.Basis.tensorProduct_repr_tmul_apply]

/-- The matrix of the topological metric is not the inverse topological metric: over the complex
numbers there are a theory and a basis in which the two matrices differ. -/
theorem exists_inverseMetric_ne_toMatrix_metric :
    ∃ (Z : TQFT 1 (ModuleCat.{0} ℂ)) (φ : Module.Basis (Fin 1) ℂ (Z.obj circle)),
      Z.inverseMetric φ ≠ LinearMap.BilinForm.toMatrix φ Z.metric := by
  obtain ⟨Z, φ, h1, h2⟩ := exists_tqft_weighted ℂ (ι := Fin 1) fun _ => Units.mk0 2 two_ne_zero
  refine ⟨Z, φ, fun h => ?_⟩
  have h' := congrFun (congrFun (h2.symm.trans (h.trans h1)) 0) 0
  norm_num at h'

end BordismB.TopologicalMetricSanity
