import Canon.Algebra.Homology.MatrixFactorization.KoszulFactorization
import Canon.MatrixFactorization.Koszul
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free

namespace Duplex

universe v u

open CategoryTheory TensorProduct

section Koszul

variable {R : Type u} [CommRing R]

/-- For `m = 0` the Koszul factorization is `R → 0 → R`: the module in degree `0` has rank one and
the module in degree `1` is zero. -/
theorem koszulFactorization_zero_finrank [Nontrivial R] (a b : Fin 0 → R) :
    Module.finrank R (koszulFactorization 0 a b).X₀ = 1 ∧
      Module.finrank R (koszulFactorization 0 a b).X₁ = 0 :=
  ⟨Module.finrank_self R, Module.finrank_zero_of_subsingleton (M := PUnit)⟩

/-- For `m = 1` the Koszul factorization is `{a₁, b₁}`: `R --a₁--> R --b₁--> R`. -/
theorem koszulFactorization_one_apply (a b : Fin 1 → R) (x : R) :
    (koszulFactorization 1 a b).d₀ x = a 0 * x ∧ (koszulFactorization 1 a b).d₁ x = b 0 * x :=
  ⟨rfl, rfl⟩

/-- For `m = 2` the map `M⁰ → M¹` of `{a₁, b₁} ⊗ {a₂, b₂}` has the matrix
`[[a₂, b₁], [a₁, -b₂]]` on the generators `1 ⊗ 1` of the two summands. -/
theorem koszulFactorization_two_d₀ (a b : Fin 2 → R) :
    (koszulFactorization 2 a b).d₀ ((1 : R) ⊗ₜ[R] (1 : R), 0) =
        (a 1 • ((1 : R) ⊗ₜ[R] (1 : R)), a 0 • ((1 : R) ⊗ₜ[R] (1 : R))) ∧
      (koszulFactorization 2 a b).d₀ (0, (1 : R) ⊗ₜ[R] (1 : R)) =
        (b 0 • ((1 : R) ⊗ₜ[R] (1 : R)), -(b 1 • ((1 : R) ⊗ₜ[R] (1 : R)))) := by
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · show (1 : R) ⊗ₜ[R] (a 1 • (1 : R)) + (map ((b 0) • LinearMap.id) LinearMap.id) 0 = _
    rw [map_zero, add_zero, tmul_smul]
  · show (a 0 • (1 : R)) ⊗ₜ[R] (1 : R) + (-map LinearMap.id ((b 1) • LinearMap.id)) 0 = _
    rw [map_zero, add_zero, smul_tmul']
    rfl
  · show (map LinearMap.id ((a 1) • LinearMap.id)) 0 + (b 0 • (1 : R)) ⊗ₜ[R] (1 : R) = _
    rw [map_zero, zero_add, smul_tmul']
  · show (map ((a 0) • LinearMap.id) LinearMap.id) 0 + -((1 : R) ⊗ₜ[R] (b 1 • (1 : R))) = _
    rw [map_zero, zero_add, tmul_smul]

/-- For `m = 2` the map `M¹ → M⁰` of `{a₁, b₁} ⊗ {a₂, b₂}` has the matrix
`[[b₂, b₁], [a₁, -a₂]]` on the generators `1 ⊗ 1` of the two summands. -/
theorem koszulFactorization_two_d₁ (a b : Fin 2 → R) :
    (koszulFactorization 2 a b).d₁ ((1 : R) ⊗ₜ[R] (1 : R), 0) =
        (b 1 • ((1 : R) ⊗ₜ[R] (1 : R)), a 0 • ((1 : R) ⊗ₜ[R] (1 : R))) ∧
      (koszulFactorization 2 a b).d₁ (0, (1 : R) ⊗ₜ[R] (1 : R)) =
        (b 0 • ((1 : R) ⊗ₜ[R] (1 : R)), -(a 1 • ((1 : R) ⊗ₜ[R] (1 : R)))) := by
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · show (1 : R) ⊗ₜ[R] (b 1 • (1 : R)) + (map ((b 0) • LinearMap.id) LinearMap.id) 0 = _
    rw [map_zero, add_zero, tmul_smul]
  · show (a 0 • (1 : R)) ⊗ₜ[R] (1 : R) + (-map LinearMap.id ((a 1) • LinearMap.id)) 0 = _
    rw [map_zero, add_zero, smul_tmul']
    rfl
  · show (map LinearMap.id ((b 1) • LinearMap.id)) 0 + (b 0 • (1 : R)) ⊗ₜ[R] (1 : R) = _
    rw [map_zero, zero_add, smul_tmul']
  · show (map ((a 0) • LinearMap.id) LinearMap.id) 0 + -((1 : R) ⊗ₜ[R] (a 1 • (1 : R))) = _
    rw [map_zero, zero_add, tmul_smul]

/-- The two composites of the differentials of `{a, b}` are multiplication by `∑ᵢ aᵢ bᵢ`. -/
theorem koszulFactorization_d_comp_d (m : ℕ) (a b : Fin m → R) :
    (koszulFactorization m a b).d₁ ∘ₗ (koszulFactorization m a b).d₀ =
        (∑ i, a i * b i) • LinearMap.id ∧
      (koszulFactorization m a b).d₀ ∘ₗ (koszulFactorization m a b).d₁ =
        (∑ i, a i * b i) • LinearMap.id :=
  ⟨(koszulFactorization m a b).d₁_comp_d₀, (koszulFactorization m a b).d₀_comp_d₁⟩

/-- `{a, b}` is a factorization of finite rank: for `m ≥ 1` both modules are free of rank
`2^(m - 1)`. -/
theorem koszulFactorization_free_finrank [Nontrivial R] (m : ℕ) (a b : Fin (m + 1) → R) :
    (Module.Free R (koszulFactorization (m + 1) a b).X₀ ∧
        Module.Finite R (koszulFactorization (m + 1) a b).X₀ ∧
        Module.finrank R (koszulFactorization (m + 1) a b).X₀ = 2 ^ m) ∧
      Module.Free R (koszulFactorization (m + 1) a b).X₁ ∧
        Module.Finite R (koszulFactorization (m + 1) a b).X₁ ∧
        Module.finrank R (koszulFactorization (m + 1) a b).X₁ = 2 ^ m := by
  induction m with
  | zero =>
    exact ⟨⟨Module.Free.self R, Module.Finite.self R, Module.finrank_self R⟩,
      Module.Free.self R, Module.Finite.self R, Module.finrank_self R⟩
  | succ m ih =>
    obtain ⟨⟨f₀, g₀, r₀⟩, f₁, g₁, r₁⟩ := ih (fun i => a i.castSucc) fun i => b i.castSucc
    set K := koszulFactorization (m + 1) (fun i => a i.castSucc) fun i => b i.castSucc
    have e : Module.finrank R R = 1 := Module.finrank_self R
    have s : 2 ^ m * 1 + 2 ^ m * 1 = 2 ^ (m + 1) := by ring
    refine ⟨⟨(inferInstance : Module.Free R ((K.X₀ ⊗[R] R) × (K.X₁ ⊗[R] R))),
        (inferInstance : Module.Finite R ((K.X₀ ⊗[R] R) × (K.X₁ ⊗[R] R))), ?_⟩,
      (inferInstance : Module.Free R ((K.X₀ ⊗[R] R) × (K.X₁ ⊗[R] R))),
      (inferInstance : Module.Finite R ((K.X₀ ⊗[R] R) × (K.X₁ ⊗[R] R))), ?_⟩
    · show Module.finrank R ((K.X₀ ⊗[R] R) × (K.X₁ ⊗[R] R)) = 2 ^ (m + 1)
      rw [Module.finrank_prod, Module.finrank_tensorProduct, Module.finrank_tensorProduct, r₀, r₁,
        e, s]
    · show Module.finrank R ((K.X₀ ⊗[R] R) × (K.X₁ ⊗[R] R)) = 2 ^ (m + 1)
      rw [Module.finrank_prod, Module.finrank_tensorProduct, Module.finrank_tensorProduct, r₀, r₁,
        e, s]

/-- The factorization of an arc: over `ℤ[x₀, x₁]`, the Koszul factorization `{π, x₀ - x₁}` with
`π = ∑ⱼ x₀ʲ x₁ⁿ⁻ʲ` is a factorization of `x₀ⁿ⁺¹ - x₁ⁿ⁺¹`. -/
theorem koszulFactorization_arc_d_comp_d (n : ℕ) :
    (koszulFactorization 1
        ![∑ j ∈ Finset.range (n + 1), (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ j *
          MvPolynomial.X 1 ^ (n + 1 - 1 - j)] ![MvPolynomial.X 0 - MvPolynomial.X 1]).d₁ ∘ₗ
      (koszulFactorization 1
        ![∑ j ∈ Finset.range (n + 1), (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ j *
          MvPolynomial.X 1 ^ (n + 1 - 1 - j)] ![MvPolynomial.X 0 - MvPolynomial.X 1]).d₀ =
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ (n + 1) - MvPolynomial.X 1 ^ (n + 1)) •
        LinearMap.id := by
  refine (koszulFactorization 1 _ _).d₁_comp_d₀.trans ?_
  exact congrArg (fun c => c • LinearMap.id)
    ((Fin.sum_univ_one _).trans (geom_sum₂_mul _ _ (n + 1)))

/-- The order of the two sequences matters: over `ℤ` the map `M⁰ → M¹` of `{2, 3}` is
multiplication by `2`, not by `3`. -/
theorem koszulFactorization_one_d₀_ne :
    (koszulFactorization 1 ![(2 : ℤ)] ![3]).d₀ (1 : ℤ) ≠ (3 : ℤ) := by
  show (2 : ℤ) * 1 ≠ 3
  decide

/-- Multiplication by `a₁` and multiplication by `b₁` are homotopic to zero on `{a₁, b₁}`. -/
theorem homotopic_smul_id_koszulFactorization_one (a b : Fin 1 → R) :
    homotopic (a 0 • 𝟙 (koszulFactorization 1 a b)) 0 ∧
      homotopic (b 0 • 𝟙 (koszulFactorization 1 a b)) 0 :=
  ⟨⟨{ h₀ := 0
      h₁ := LinearMap.id
      eq₀ := LinearMap.ext fun (x : R) => by
        show a 0 • x - 0 = a 0 • x + b 0 • (0 : R)
        rw [sub_zero, smul_zero, add_zero]
      eq₁ := LinearMap.ext fun (x : R) => by
        show a 0 • x - 0 = (0 : R) + a 0 • x
        rw [sub_zero, zero_add] }⟩,
    ⟨{ h₀ := LinearMap.id
       h₁ := 0
       eq₀ := LinearMap.ext fun (x : R) => by
         show b 0 • x - 0 = (0 : R) + b 0 • x
         rw [sub_zero, zero_add]
       eq₁ := LinearMap.ext fun (x : R) => by
         show b 0 • x - 0 = b 0 • x + a 0 • (0 : R)
         rw [sub_zero, smul_zero, add_zero] }⟩⟩

/-- For `m ≥ 1` the Koszul factorization is the tensor product of the `{aᵢ, bᵢ}`. -/
theorem koszulFactorization_succ_eq_iteratedTensor (m : ℕ) (a b : Fin (m + 1) → R) :
    koszulFactorization (m + 1) a b =
      iteratedTensor m (fun i => a i * b i) (fun i => rankOne (a i) (b i) rfl) _ rfl := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show tensorProduct (koszulFactorization (m + 1) _ _) _ _ =
      tensorProduct (iteratedTensor m _ _ _ rfl) _ _
    rw [ih]

/-- The graded Koszul factorization `{a, b}` of rank one over `ℚ[x]` has the differentials of
`{a, b}`: multiplication by `a` from degree `0` to degree `1` and by `b` back. -/
theorem koszul_d_single_eq_koszulFactorization {ι : Type} (n : ℕ) (a b : MvPolynomial ι ℚ) (k : ℤ)
    (ha : MatrixFactorization.HasDegree a k)
    (hb : MatrixFactorization.HasDegree b (2 * (n + 1) - k)) :
    (MatrixFactorization.koszul n a b k ha hb).d (Pi.single 0 1) =
        Pi.single 1 ((koszulFactorization 1 ![a] ![b]).d₀ (1 : MvPolynomial ι ℚ)) ∧
      (MatrixFactorization.koszul n a b k ha hb).d (Pi.single 1 1) =
        Pi.single 0 ((koszulFactorization 1 ![a] ![b]).d₁ (1 : MvPolynomial ι ℚ)) := by
  constructor
  · show Matrix.toLin' !![0, b; a, 0] (Pi.single 0 1) = Pi.single 1 (a • (1 : MvPolynomial ι ℚ))
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
    funext i
    fin_cases i <;> simp
  · show Matrix.toLin' !![0, b; a, 0] (Pi.single 1 1) = Pi.single 0 (b • (1 : MvPolynomial ι ℚ))
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
    funext i
    fin_cases i <;> simp

/-- Over `ℤ` and for `m = 0`: the module in degree `0` has rank one, the module in degree `1` is
zero. -/
theorem koszulFactorization_zero_finrank_int :
    Module.finrank ℤ (koszulFactorization 0 (![] : Fin 0 → ℤ) ![]).X₀ = 1 ∧
      Module.finrank ℤ (koszulFactorization 0 (![] : Fin 0 → ℤ) ![]).X₁ = 0 :=
  ⟨Module.finrank_self ℤ, Module.finrank_zero_of_subsingleton (M := PUnit)⟩

/-- Over `ℤ`, for `a = (2, 3)` and `b = (5, 7)`: under `ℤ ⊗ ℤ = ℤ` the map `M⁰ → M¹` of `{a, b}` has
the matrix `[[3, 5], [2, -7]]`. -/
theorem koszulFactorization_two_int :
    (TensorProduct.lid ℤ ℤ
        ((koszulFactorization 2 ![(2 : ℤ), 3] ![5, 7]).d₀ ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ), 0)).1 = 3 ∧
      TensorProduct.lid ℤ ℤ
        ((koszulFactorization 2 ![(2 : ℤ), 3] ![5, 7]).d₀ ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ), 0)).2 = 2) ∧
    TensorProduct.lid ℤ ℤ
        ((koszulFactorization 2 ![(2 : ℤ), 3] ![5, 7]).d₀ (0, (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))).1 = 5 ∧
      TensorProduct.lid ℤ ℤ
        ((koszulFactorization 2 ![(2 : ℤ), 3] ![5, 7]).d₀ (0, (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))).2 = -7 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · show TensorProduct.lid ℤ ℤ (map LinearMap.id ((3 : ℤ) • LinearMap.id) ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) +
      map ((5 : ℤ) • LinearMap.id) LinearMap.id 0) = 3
    simp
  · show TensorProduct.lid ℤ ℤ (map ((2 : ℤ) • LinearMap.id) LinearMap.id ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) +
      (-map (LinearMap.id (M := ℤ)) ((7 : ℤ) • LinearMap.id)) 0) = 2
    simp
  · show TensorProduct.lid ℤ ℤ (map LinearMap.id ((3 : ℤ) • LinearMap.id) 0 +
      map ((5 : ℤ) • LinearMap.id) LinearMap.id ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) = 5
    simp
  · show TensorProduct.lid ℤ ℤ (map ((2 : ℤ) • LinearMap.id) LinearMap.id 0 +
      (-map (LinearMap.id (M := ℤ)) ((7 : ℤ) • LinearMap.id)) ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) = -7
    simp

end Koszul

section IteratedTensor

variable {R : Type u} [CommRing R]

/-- The tensor product of a single duplex is that duplex. -/
theorem iteratedTensor_zero (w : Fin 1 → R) (M : ∀ i, Duplex.{v} R (w i)) (w' : R)
    (hw : ∑ i, w i = w') :
    (iteratedTensor 0 w M w' hw).X₀ = (M 0).X₀ ∧ (iteratedTensor 0 w M w' hw).X₁ = (M 0).X₁ ∧
      (iteratedTensor 0 w M w' hw).d₀ = (M 0).d₀ ∧ (iteratedTensor 0 w M w' hw).d₁ = (M 0).d₁ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The differential of `M ⊗ N` on the degree `0` part `M⁰ ⊗ N⁰ ⊕ M¹ ⊗ N¹`:
`d (x ⊗ y) = d x ⊗ y + x ⊗ d y` for `x ∈ M⁰`, and `d (x ⊗ y) = d x ⊗ y - x ⊗ d y` for `x ∈ M¹`. -/
theorem tensorProduct_d₀_apply {w₁ w₂ w : R} (M : Duplex.{v} R w₁) (N : Duplex.{v} R w₂)
    (hw : w₁ + w₂ = w) (x₀ : M.X₀) (y₀ : N.X₀) (x₁ : M.X₁) (y₁ : N.X₁) :
    (tensorProduct M N hw).d₀ (x₀ ⊗ₜ[R] y₀, 0) = (x₀ ⊗ₜ[R] N.d₀ y₀, M.d₀ x₀ ⊗ₜ[R] y₀) ∧
      (tensorProduct M N hw).d₀ (0, x₁ ⊗ₜ[R] y₁) = (M.d₁ x₁ ⊗ₜ[R] y₁, -(x₁ ⊗ₜ[R] N.d₁ y₁)) := by
  constructor
  · show (map LinearMap.id N.d₀ (x₀ ⊗ₜ[R] y₀) + map M.d₁ LinearMap.id 0,
      map M.d₀ LinearMap.id (x₀ ⊗ₜ[R] y₀) + (-map (LinearMap.id (M := M.X₁)) N.d₁) 0) = _
    simp
  · show (map LinearMap.id N.d₀ 0 + map M.d₁ LinearMap.id (x₁ ⊗ₜ[R] y₁),
      map M.d₀ LinearMap.id 0 + (-map (LinearMap.id (M := M.X₁)) N.d₁) (x₁ ⊗ₜ[R] y₁)) = _
    simp

/-- The differential of `M ⊗ N` on the degree `1` part `M⁰ ⊗ N¹ ⊕ M¹ ⊗ N⁰`, with the same
signs. -/
theorem tensorProduct_d₁_apply {w₁ w₂ w : R} (M : Duplex.{v} R w₁) (N : Duplex.{v} R w₂)
    (hw : w₁ + w₂ = w) (x₀ : M.X₀) (y₀ : N.X₀) (x₁ : M.X₁) (y₁ : N.X₁) :
    (tensorProduct M N hw).d₁ (x₀ ⊗ₜ[R] y₁, 0) = (x₀ ⊗ₜ[R] N.d₁ y₁, M.d₀ x₀ ⊗ₜ[R] y₁) ∧
      (tensorProduct M N hw).d₁ (0, x₁ ⊗ₜ[R] y₀) = (M.d₁ x₁ ⊗ₜ[R] y₀, -(x₁ ⊗ₜ[R] N.d₀ y₀)) := by
  constructor
  · show (map LinearMap.id N.d₁ (x₀ ⊗ₜ[R] y₁) + map M.d₁ LinearMap.id 0,
      map M.d₀ LinearMap.id (x₀ ⊗ₜ[R] y₁) + (-map (LinearMap.id (M := M.X₁)) N.d₀) 0) = _
    simp
  · show (map LinearMap.id N.d₁ 0 + map M.d₁ LinearMap.id (x₁ ⊗ₜ[R] y₀),
      map M.d₀ LinearMap.id 0 + (-map (LinearMap.id (M := M.X₁)) N.d₀) (x₁ ⊗ₜ[R] y₀)) = _
    simp

/-- Two factors: the differential of `M₀ ⊗ M₁` on `M₀⁰ ⊗ M₁⁰ ⊕ M₀¹ ⊗ M₁¹` is
`d (x ⊗ y) = d x ⊗ y + (-1)^{|x|} x ⊗ d y`. -/
theorem iteratedTensor_one_d₀ (w : Fin 2 → R) (M : ∀ i, Duplex.{v} R (w i)) (w' : R)
    (hw : ∑ i, w i = w') (x₀ : (M 0).X₀) (y₀ : (M 1).X₀) (x₁ : (M 0).X₁) (y₁ : (M 1).X₁) :
    (iteratedTensor 1 w M w' hw).d₀ (x₀ ⊗ₜ[R] y₀, 0) =
        (x₀ ⊗ₜ[R] (M 1).d₀ y₀, (M 0).d₀ x₀ ⊗ₜ[R] y₀) ∧
      (iteratedTensor 1 w M w' hw).d₀ (0, x₁ ⊗ₜ[R] y₁) =
        ((M 0).d₁ x₁ ⊗ₜ[R] y₁, -(x₁ ⊗ₜ[R] (M 1).d₁ y₁)) :=
  tensorProduct_d₀_apply (iteratedTensor 0 (fun i => w i.castSucc) (fun i => M i.castSucc) _ rfl)
    (M 1) _ x₀ y₀ x₁ y₁

/-- Two factors: the differential of `M₀ ⊗ M₁` on `M₀⁰ ⊗ M₁¹ ⊕ M₀¹ ⊗ M₁⁰`. -/
theorem iteratedTensor_one_d₁ (w : Fin 2 → R) (M : ∀ i, Duplex.{v} R (w i)) (w' : R)
    (hw : ∑ i, w i = w') (x₀ : (M 0).X₀) (y₀ : (M 1).X₀) (x₁ : (M 0).X₁) (y₁ : (M 1).X₁) :
    (iteratedTensor 1 w M w' hw).d₁ (x₀ ⊗ₜ[R] y₁, 0) =
        (x₀ ⊗ₜ[R] (M 1).d₁ y₁, (M 0).d₀ x₀ ⊗ₜ[R] y₁) ∧
      (iteratedTensor 1 w M w' hw).d₁ (0, x₁ ⊗ₜ[R] y₀) =
        ((M 0).d₁ x₁ ⊗ₜ[R] y₀, -(x₁ ⊗ₜ[R] (M 1).d₀ y₀)) :=
  tensorProduct_d₁_apply (iteratedTensor 0 (fun i => w i.castSucc) (fun i => M i.castSucc) _ rfl)
    (M 1) _ x₀ y₀ x₁ y₁

/-- Three factors: for `x ∈ M₀¹`, `y ∈ M₁⁰`, `z ∈ M₂⁰` the differential is
`d (x ⊗ y ⊗ z) = d x ⊗ y ⊗ z - x ⊗ d y ⊗ z - x ⊗ y ⊗ d z`; the sign of the last term is
`(-1)^{|x| + |y|}`. -/
theorem iteratedTensor_two_d₁ (w : Fin 3 → R) (M : ∀ i, Duplex.{v} R (w i)) (w' : R)
    (hw : ∑ i, w i = w') (x : (M 0).X₁) (y : (M 1).X₀) (z : (M 2).X₀) :
    (iteratedTensor 2 w M w' hw).d₁
        (0, ((0, x ⊗ₜ[R] y) : (M 0).X₀ ⊗[R] (M 1).X₁ × (M 0).X₁ ⊗[R] (M 1).X₀) ⊗ₜ[R] z) =
      ((((M 0).d₁ x ⊗ₜ[R] y, -(x ⊗ₜ[R] (M 1).d₀ y)) :
          (M 0).X₀ ⊗[R] (M 1).X₀ × (M 0).X₁ ⊗[R] (M 1).X₁) ⊗ₜ[R] z,
        -(((0, x ⊗ₜ[R] y) : (M 0).X₀ ⊗[R] (M 1).X₁ × (M 0).X₁ ⊗[R] (M 1).X₀) ⊗ₜ[R]
          (M 2).d₀ z)) := by
  have h := (iteratedTensor_one_d₁ (fun i => w i.castSucc) (fun i => M i.castSucc) _ rfl
    (0 : (M 0).X₀) y x (0 : (M 1).X₁)).2
  refine ((tensorProduct_d₁_apply
    (iteratedTensor 1 (fun i => w i.castSucc) (fun i => M i.castSucc) _ rfl) (M 2) _
    (0 : (M 0).X₀ ⊗[R] (M 1).X₀ × (M 0).X₁ ⊗[R] (M 1).X₁) z
    ((0, x ⊗ₜ[R] y) : (M 0).X₀ ⊗[R] (M 1).X₁ × (M 0).X₁ ⊗[R] (M 1).X₀) (0 : (M 2).X₁)).2).trans ?_
  exact Prod.ext (congrArg (· ⊗ₜ[R] z) h) rfl

/-- When the potentials add up to `0` the tensor product is a 2-periodic complex: `d ∘ d = 0`. -/
theorem iteratedTensor_d_comp_d (m : ℕ) (w : Fin (m + 1) → R) (M : ∀ i, Duplex.{v} R (w i))
    (hw : ∑ i, w i = 0) :
    (iteratedTensor m w M 0 hw).d₁ ∘ₗ (iteratedTensor m w M 0 hw).d₀ = 0 ∧
      (iteratedTensor m w M 0 hw).d₀ ∘ₗ (iteratedTensor m w M 0 hw).d₁ = 0 :=
  ⟨(iteratedTensor m w M 0 hw).d₁_comp_d₀.trans (zero_smul R _),
    (iteratedTensor m w M 0 hw).d₀_comp_d₁.trans (zero_smul R _)⟩

/-- A tensor product of factorizations is a factorization: if all the modules `Mᵢ⁰`, `Mᵢ¹` are
free, so are the two modules of the tensor product. -/
theorem iteratedTensor_free (m : ℕ) (w : Fin (m + 1) → R) (M : ∀ i, Duplex.{v} R (w i)) (w' : R)
    (hw : ∑ i, w i = w') (hM : ∀ i, Module.Free R (M i).X₀ ∧ Module.Free R (M i).X₁) :
    Module.Free R (iteratedTensor m w M w' hw).X₀ ∧
      Module.Free R (iteratedTensor m w M w' hw).X₁ := by
  induction m generalizing w' with
  | zero => exact hM 0
  | succ m ih =>
    obtain ⟨f₀, f₁⟩ := ih (fun i => w i.castSucc) (fun i => M i.castSucc) _ rfl
      fun i => hM i.castSucc
    obtain ⟨g₀, g₁⟩ := hM (Fin.last _)
    exact ⟨(inferInstance : Module.Free R
        (((iteratedTensor m (fun i => w i.castSucc) (fun i => M i.castSucc) _ rfl).X₀ ⊗[R]
            (M (Fin.last _)).X₀) ×
          ((iteratedTensor m (fun i => w i.castSucc) (fun i => M i.castSucc) _ rfl).X₁ ⊗[R]
            (M (Fin.last _)).X₁))),
      (inferInstance : Module.Free R
        (((iteratedTensor m (fun i => w i.castSucc) (fun i => M i.castSucc) _ rfl).X₀ ⊗[R]
            (M (Fin.last _)).X₁) ×
          ((iteratedTensor m (fun i => w i.castSucc) (fun i => M i.castSucc) _ rfl).X₁ ⊗[R]
            (M (Fin.last _)).X₀)))⟩

/-- For two factors the tensor product is the binary tensor product `Duplex.tensorProduct`. -/
theorem iteratedTensor_one_eq_tensorProduct (w : Fin 2 → R) (M : ∀ i, Duplex.{v} R (w i)) (w' : R)
    (hw : ∑ i, w i = w') :
    iteratedTensor 1 w M w' hw =
      (M 0).tensorProduct (M 1) ((Fin.sum_univ_two w).symm.trans hw) :=
  rfl

/-- Over `ℤ`: the tensor product of the single factorization `{2, 3}` has the differential of
`{2, 3}`. -/
theorem iteratedTensor_zero_int :
    (iteratedTensor 0 (fun _ => (6 : ℤ)) (fun _ => rankOne 2 3 rfl) 6 (Fin.sum_univ_one _)).d₀
        (1 : ℤ) = (2 : ℤ) ∧
      (iteratedTensor 0 (fun _ => (6 : ℤ)) (fun _ => rankOne 2 3 rfl) 6 (Fin.sum_univ_one _)).d₁
        (1 : ℤ) = (3 : ℤ) :=
  ⟨rfl, rfl⟩

/-- Over `ℤ`: the map `M⁰ → M¹` of `{2, 3} ⊗ {5, 7}` sends `1 ⊗ 1 ∈ M₀¹ ⊗ M₁¹` to
`(3 ⊗ 1, -(1 ⊗ 7))`: under `ℤ ⊗ ℤ = ℤ`, to `(3, -7)`. -/
theorem iteratedTensor_one_int :
    TensorProduct.lid ℤ ℤ
        ((iteratedTensor 1 (fun i => ![(2 : ℤ), 5] i * ![3, 7] i)
          (fun i => rankOne (![(2 : ℤ), 5] i) (![3, 7] i) rfl) _ rfl).d₀
            (0, (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))).1 = 3 ∧
      TensorProduct.lid ℤ ℤ
        ((iteratedTensor 1 (fun i => ![(2 : ℤ), 5] i * ![3, 7] i)
          (fun i => rankOne (![(2 : ℤ), 5] i) (![3, 7] i) rfl) _ rfl).d₀
            (0, (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))).2 = -7 := by
  refine ⟨?_, ?_⟩
  · show TensorProduct.lid ℤ ℤ (map LinearMap.id ((5 : ℤ) • LinearMap.id) 0 +
      map ((3 : ℤ) • LinearMap.id) LinearMap.id ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) = 3
    simp
  · show TensorProduct.lid ℤ ℤ (map ((2 : ℤ) • LinearMap.id) LinearMap.id 0 +
      (-map (LinearMap.id (M := ℤ)) ((7 : ℤ) • LinearMap.id)) ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) = -7
    simp

/-- The 2-periodic complex `{1, 0} ⊗ {0, 0}` over `ℤ`. -/
abbrev contractibleTensor : TwoPeriodicComplex.{0} ℤ :=
  iteratedTensor 1 (fun _ => (0 : ℤ)) (fun i => rankOne (![1, 0] i) 0 (mul_zero _)) 0
    (by simp)

/-- The 2-periodic complex `{1, 0} ⊗ {0, 0}` over `ℤ` is exact: in both degrees the kernel of the
differential is its image, so the cohomology `H({1, 0} ⊗ {0, 0})` vanishes. -/
theorem ker_eq_range_contractibleTensor :
    LinearMap.ker contractibleTensor.d₀ = LinearMap.range contractibleTensor.d₁ ∧
      LinearMap.ker contractibleTensor.d₁ = LinearMap.range contractibleTensor.d₀ := by
  have h₀ (p : (ℤ ⊗[ℤ] ℤ) × (ℤ ⊗[ℤ] ℤ)) : contractibleTensor.d₀ p = (0, p.1) := by
    show (map LinearMap.id ((0 : ℤ) • LinearMap.id) p.1 +
        map ((0 : ℤ) • LinearMap.id) LinearMap.id p.2,
      map ((1 : ℤ) • LinearMap.id) LinearMap.id p.1 +
        (-map (LinearMap.id (M := ℤ)) ((0 : ℤ) • LinearMap.id)) p.2) = _
    simp
    rfl
  have h₁ (p : (ℤ ⊗[ℤ] ℤ) × (ℤ ⊗[ℤ] ℤ)) : contractibleTensor.d₁ p = (0, p.1) := by
    show (map LinearMap.id ((0 : ℤ) • LinearMap.id) p.1 +
        map ((0 : ℤ) • LinearMap.id) LinearMap.id p.2,
      map ((1 : ℤ) • LinearMap.id) LinearMap.id p.1 +
        (-map (LinearMap.id (M := ℤ)) ((0 : ℤ) • LinearMap.id)) p.2) = _
    simp
    rfl
  have z₀ (q : (ℤ ⊗[ℤ] ℤ) × (ℤ ⊗[ℤ] ℤ)) : contractibleTensor.d₀ (contractibleTensor.d₁ q) = 0 :=
    (LinearMap.congr_fun contractibleTensor.d₀_comp_d₁ q).trans (zero_smul ℤ _)
  have z₁ (q : (ℤ ⊗[ℤ] ℤ) × (ℤ ⊗[ℤ] ℤ)) : contractibleTensor.d₁ (contractibleTensor.d₀ q) = 0 :=
    (LinearMap.congr_fun contractibleTensor.d₁_comp_d₀ q).trans (zero_smul ℤ _)
  refine ⟨Submodule.ext fun p => ⟨fun h => ⟨(p.2, 0), ?_⟩, ?_⟩,
    Submodule.ext fun p => ⟨fun h => ⟨(p.2, 0), ?_⟩, ?_⟩⟩
  · have e : ((0 : ℤ ⊗[ℤ] ℤ), p.1) = 0 := (h₀ p).symm.trans (LinearMap.mem_ker.1 h)
    exact (h₁ (p.2, 0)).trans (Prod.ext (Prod.ext_iff.1 e).2.symm rfl)
  · rintro ⟨q, rfl⟩
    exact LinearMap.mem_ker.2 (z₀ q)
  · have e : ((0 : ℤ ⊗[ℤ] ℤ), p.1) = 0 := (h₁ p).symm.trans (LinearMap.mem_ker.1 h)
    exact (h₀ (p.2, 0)).trans (Prod.ext (Prod.ext_iff.1 e).2.symm rfl)
  · rintro ⟨q, rfl⟩
    exact LinearMap.mem_ker.2 (z₁ q)

end IteratedTensor

end Duplex
