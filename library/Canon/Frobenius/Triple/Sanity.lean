/-
Tests for central and bicentral elements, snake relations, inverse copairings and Frobenius
triples.
-/
import Canon.Frobenius.Triple
import Canon.Frobenius.Basic
import Canon.Lemmas.Frobenius.Copairing
import Canon.Lemmas.Frobenius.CentralTensor
import Canon.Lemmas.Frobenius.TraceLike
import Canon.Lemmas.ComplementaryLemmas.FrobeniusTriple.OneNormalisation
import Canon.Frobenius.Witnesses.Examples
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Algebra.Polynomial.Basic

/-!
# Tests for Frobenius triples

Examples: the ground ring itself, matrix algebras with the trace and `∑ Eᵢⱼ ⊗ Eⱼᵢ`, the dot
product and the symplectic form with the tensors that satisfy the snake relations with them.
Non-examples: `1 ⊗ 1` on `k × k` (both normalisations, not central), the zero functional, twice
the identity on `ℤ`, a twisted trace on `2 × 2` matrices (Frobenius, not symmetric),
`∑ Eᵢ₀ ⊗ E₀ᵢ` (central, not bicentral), the symplectic form on the algebra `ℤ × ℤ` (snake
relations, no inverse copairing), `∑ Eᵢⱼ ⊗ Eᵢⱼ` for the trace form, the transpose of the
twisted trace form (not inverse to the copairing of the twisted trace form).
Properties: Propositions 3.64 and 3.66 of Schommer-Pries's thesis, the equivalence of the two snake
relations and of the two normalisations, bicentral elements as maps of bimodules, the uniqueness of
the copairing and of the functional, and the comparison with the class `FrobeniusAlgebra`.
-/

namespace Frobenius

namespace TripleSanity

open scoped TensorProduct

open CentralTensor MatrixWitness

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-! ### Central elements -/

/-- Centrality in the form of the source: `∑ (w xᵢ) ⊗ yᵢ = ∑ xᵢ ⊗ (yᵢ w)` for all `w`. -/
theorem isCentralElement_sum_tmul_iff {ι : Type*} (s : Finset ι) (x y : ι → A) :
    IsCentralElement (∑ i ∈ s, x i ⊗ₜ[k] y i) ↔
      ∀ w : A, ∑ i ∈ s, (w * x i) ⊗ₜ[k] y i = ∑ i ∈ s, x i ⊗ₜ[k] (y i * w) := by
  simp [IsCentralElement, Finset.mul_sum, Finset.sum_mul]

/-- The zero tensor is central. -/
theorem isCentralElement_zero : IsCentralElement (0 : A ⊗[k] A) := by
  intro w; simp

/-- Sums of central elements are central. -/
theorem isCentralElement_add {e f : A ⊗[k] A} (he : IsCentralElement e)
    (hf : IsCentralElement f) : IsCentralElement (e + f) := by
  intro w; rw [mul_add, add_mul, he w, hf w]

/-- Scalar multiples of central elements are central. -/
theorem isCentralElement_smul {e : A ⊗[k] A} (c : k) (he : IsCentralElement e) :
    IsCentralElement (c • e) := by
  intro w; rw [mul_smul_comm, smul_mul_assoc, he w]

/-- A central element is carried to a central element by right multiplication with `c ⊗ 1`:
`∑ (xᵢ c) ⊗ yᵢ` is central when `∑ xᵢ ⊗ yᵢ` is. -/
theorem isCentralElement_mul_tmul_one {e : A ⊗[k] A} (he : IsCentralElement e) (c : A) :
    IsCentralElement (e * (c ⊗ₜ[k] (1 : A))) := by
  intro w
  rw [← mul_assoc, he w, mul_assoc, mul_assoc]
  simp

/-- For a central element `∑ xᵢ ⊗ yᵢ`, every `∑ xᵢ * a * yᵢ` lies in the centre of `A`. -/
theorem isCentralElement_sandwich_comm {e : A ⊗[k] A} (he : IsCentralElement e) (a w : A) :
    w * sandwich k a e = sandwich k a e * w :=
  sandwich_comm he a w

/-- For a central element `∑ xᵢ ⊗ yᵢ`, the product `∑ xᵢ * yᵢ` lies in the centre of `A`. -/
theorem isCentralElement_mul'_mem_center {e : A ⊗[k] A} (he : IsCentralElement e) :
    LinearMap.mul' k A e ∈ Subalgebra.center k A := by
  rw [Subalgebra.mem_center_iff]
  intro w
  rw [← sandwich_one]
  exact sandwich_comm he 1 w

/-- An element `e` of `A ⊗ A` is central exactly when its image in the enveloping algebra
`A ⊗ Aᵐᵒᵖ` is killed by every `w ⊗ 1 - 1 ⊗ wᵒᵖ`, the generators of the kernel of the
multiplication map. -/
theorem isCentralElement_iff_enveloping (e : A ⊗[k] A) :
    IsCentralElement e ↔ ∀ w : A,
      (w ⊗ₜ[k] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[k] MulOpposite.op w) * toEnveloping k A e = 0 :=
  central_iff_enveloping e

/-- In a commutative algebra, centrality of `e` says `(w ⊗ 1 - 1 ⊗ w) * e = 0` for all `w`. -/
theorem isCentralElement_iff_of_comm {B : Type*} [CommRing B] [Algebra k B] (e : B ⊗[k] B) :
    IsCentralElement e ↔ ∀ w : B, (w ⊗ₜ[k] (1 : B) - (1 : B) ⊗ₜ[k] w) * e = 0 := by
  refine forall_congr' fun w => ?_
  rw [sub_mul, sub_eq_zero, mul_comm e]

/-- The element `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` of `M₂(ℤ) ⊗ M₂(ℤ)` is central. -/
theorem isCentralElement_copairing_int :
    IsCentralElement (copairing ℤ (Fin 2)) :=
  copairing_isCentralElement

/-- The element `∑ᵢ Eᵢ₀ ⊗ E₀ᵢ` of `M₂(ℤ) ⊗ M₂(ℤ)` is central. -/
theorem isCentralElement_sepElement_int :
    IsCentralElement (sepElement ℤ (Fin 2) 0) :=
  sepElement_isCentralElement 0

/-- The element `1 ⊗ 1` of `(ℤ × ℤ) ⊗ (ℤ × ℤ)` is not central. -/
theorem not_isCentralElement_one_tmul_one_int :
    ¬ IsCentralElement ((1 : ℤ × ℤ) ⊗ₜ[ℤ] (1 : ℤ × ℤ)) :=
  ProdWitness.not_isCentralElement_one_tmul_one ℤ

/-- In the ground ring every tensor is central. -/
theorem isCentralElement_self (e : k ⊗[k] k) : IsCentralElement e := by
  intro w
  induction e using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, mul_comm y w, ← smul_eq_mul w x, ← smul_eq_mul w y, TensorProduct.smul_tmul]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]

/-! ### Bicentral elements -/

/-- Bicentrality in the form of the source: `∑ (w xᵢ z) ⊗ yᵢ = ∑ xᵢ ⊗ (z yᵢ w)`. -/
theorem isBicentralElement_sum_tmul_iff {ι : Type*} (s : Finset ι) (x y : ι → A) :
    IsBicentralElement (∑ i ∈ s, x i ⊗ₜ[k] y i) ↔
      ∀ w z : A, ∑ i ∈ s, (w * x i * z) ⊗ₜ[k] y i = ∑ i ∈ s, x i ⊗ₜ[k] (z * y i * w) := by
  simp [IsBicentralElement, Finset.mul_sum, Finset.sum_mul]

/-- A bicentral element is central. -/
theorem isCentralElement_of_isBicentralElement {e : A ⊗[k] A} (h : IsBicentralElement e) :
    IsCentralElement e := by
  intro w
  have := h w 1
  rwa [← Algebra.TensorProduct.one_def, mul_one, one_mul] at this

/-- An element is bicentral exactly when it is central and also satisfies the mirrored
condition `∑ (xᵢ z) ⊗ yᵢ = ∑ xᵢ ⊗ (z yᵢ)`. -/
theorem isBicentralElement_iff (e : A ⊗[k] A) :
    IsBicentralElement e ↔ IsCentralElement e ∧
      ∀ z : A, e * (z ⊗ₜ[k] (1 : A)) = ((1 : A) ⊗ₜ[k] z) * e := by
  constructor
  · intro h
    refine ⟨isCentralElement_of_isBicentralElement h, fun z => ?_⟩
    have := h 1 z
    rwa [← Algebra.TensorProduct.one_def, one_mul, mul_one] at this
  · rintro ⟨hc, hm⟩ w z
    have hcomm : ((1 : A) ⊗ₜ[k] w) * (z ⊗ₜ[k] (1 : A)) = (z ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] w) := by
      simp
    rw [hc w, mul_assoc, hcomm, ← mul_assoc, hm z]

/-- A bicentral element intertwines each element of `A ⊗ A` with its flip:
`(a ⊗ b) * e = e * (b ⊗ a)`. -/
theorem isBicentralElement_iff_mul_eq_mul_comm (e : A ⊗[k] A) :
    IsBicentralElement e ↔
      ∀ u : A ⊗[k] A, u * e = e * Algebra.TensorProduct.comm k A A u := by
  constructor
  · intro h u
    obtain ⟨hc, hm⟩ := (isBicentralElement_iff e).1 h
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have h1 : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] b) := by simp
      have h2 : b ⊗ₜ[k] a = ((1 : A) ⊗ₜ[k] a) * (b ⊗ₜ[k] (1 : A)) := by simp
      rw [Algebra.TensorProduct.comm_tmul, h1, h2, mul_assoc, ← hm b, ← mul_assoc, hc a, mul_assoc]
    | add x y hx hy => rw [add_mul, map_add, mul_add, hx, hy]
  · intro h w z
    have h1 := h ((1 : A) ⊗ₜ[k] z)
    have h2 := h (w ⊗ₜ[k] (1 : A))
    rw [Algebra.TensorProduct.comm_tmul] at h1 h2
    have hcomm : ((1 : A) ⊗ₜ[k] w) * (z ⊗ₜ[k] (1 : A)) = (z ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] w) := by
      simp
    rw [h2, mul_assoc, hcomm, ← mul_assoc, ← h1]

/-- Bicentral elements correspond to the maps of bimodules from `A ⊗ A` to `A ⊗ A` with its two
right actions exchanged, that is to the linear maps `φ` with `φ (s * t * u) = s * φ t * u'`,
where `u'` is the flip of `u`: such a map is determined by the image of `1 ⊗ 1`, this image is
bicentral, and every bicentral element is the image of `1 ⊗ 1` under such a map. -/
theorem isBicentralElement_iff_existsUnique_bimoduleMap (e : A ⊗[k] A) :
    IsBicentralElement e ↔ ∃! φ : A ⊗[k] A →ₗ[k] A ⊗[k] A, φ 1 = e ∧
      ∀ s t u : A ⊗[k] A, φ (s * t * u) = s * φ t * Algebra.TensorProduct.comm k A A u := by
  constructor
  · intro h
    refine ⟨LinearMap.mulRight k e, ⟨by simp, fun s t u => ?_⟩, ?_⟩
    · simp only [LinearMap.mulRight_apply]
      rw [mul_assoc s t u, mul_assoc s (t * u) e, mul_assoc t u e,
        (isBicentralElement_iff_mul_eq_mul_comm e).1 h u, mul_assoc s (t * e), mul_assoc t e]
    · rintro ψ ⟨rfl, hψ⟩
      refine LinearMap.ext fun s => ?_
      simpa using hψ s 1 1
  · rintro ⟨φ, ⟨rfl, hφ⟩, -⟩ w z
    have h1 := hφ (w ⊗ₜ[k] (1 : A)) 1 ((1 : A) ⊗ₜ[k] z)
    have h2 := hφ ((1 : A) ⊗ₜ[k] z) 1 (w ⊗ₜ[k] (1 : A))
    rw [Algebra.TensorProduct.comm_tmul] at h1 h2
    rw [← h1, ← h2]
    simp

/-- In a commutative algebra every central element is bicentral. -/
theorem isBicentralElement_of_comm {B : Type*} [CommRing B] [Algebra k B] {e : B ⊗[k] B}
    (h : IsCentralElement e) : IsBicentralElement e := by
  intro w z
  rw [mul_comm _ (z ⊗ₜ[k] (1 : B)), ← mul_assoc, mul_comm (z ⊗ₜ[k] (1 : B)),
    mul_assoc, h z, ← mul_assoc, h w, mul_assoc, mul_assoc, mul_comm ((1 : B) ⊗ₜ[k] w), ← mul_assoc,
    mul_comm e, mul_assoc]

/-- The element `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` of `M₂(ℤ) ⊗ M₂(ℤ)` is bicentral. -/
theorem isBicentralElement_copairing_int :
    IsBicentralElement (copairing ℤ (Fin 2)) :=
  copairing_isBicentralElement

/-- For a central element `∑ xᵢ ⊗ yᵢ` of a matrix algebra `Mₙ(k)`, the product `∑ yᵢ xᵢ` in the
opposite order is `n` times `∑ yᵢ Eₐₐ xᵢ`. -/
theorem isCentralElement_matrix_mul'_comm {n : Type*} [Fintype n] [DecidableEq n]
    {e : Matrix n n k ⊗[k] Matrix n n k} (he : IsCentralElement e) (a : n) :
    LinearMap.mul' k (Matrix n n k) (TensorProduct.comm k _ _ e) =
      Fintype.card n • oppSandwich k (Matrix.single a a 1) e :=
  mul'_comm_eq_card_nsmul_of_central he a

/-- For a bicentral element `∑ xᵢ ⊗ yᵢ` of a matrix algebra `Mₙ(k)`, the product `∑ xᵢ yᵢ` is
`n` times `∑ xᵢ Eₐₐ yᵢ`. -/
theorem isBicentralElement_matrix_mul' {n : Type*} [Fintype n] [DecidableEq n]
    {e : Matrix n n k ⊗[k] Matrix n n k} (he : IsBicentralElement e) (a : n) :
    LinearMap.mul' k (Matrix n n k) e = Fintype.card n • sandwich k (Matrix.single a a 1) e :=
  mul'_eq_card_nsmul_of_mirrored ((isBicentralElement_iff e).1 he).2 a

/-- No bicentral element `∑ xᵢ ⊗ yᵢ` of `M₂(ℤ) ⊗ M₂(ℤ)` has `∑ xᵢ yᵢ = 1`, although the central
element `∑ᵢ Eᵢ₀ ⊗ E₀ᵢ` does. -/
theorem not_exists_isBicentralElement_mul'_eq_one_int :
    ¬ ∃ e : Matrix (Fin 2) (Fin 2) ℤ ⊗[ℤ] Matrix (Fin 2) (Fin 2) ℤ,
      IsBicentralElement e ∧ LinearMap.mul' ℤ (Matrix (Fin 2) (Fin 2) ℤ) e = 1 := by
  rintro ⟨e, hb, he⟩
  exact mul'_ne_one_of_mirrored_int ((isBicentralElement_iff e).1 hb).2 he

/-- The central element `∑ᵢ Eᵢ₀ ⊗ E₀ᵢ` of `M₂(ℤ) ⊗ M₂(ℤ)` is not bicentral. -/
theorem not_isBicentralElement_sepElement_int :
    ¬ IsBicentralElement (sepElement ℤ (Fin 2) 0) := by
  intro h
  have h1 := h 1 (Matrix.single 0 1 1)
  have h2 := congrArg (entryPair ℤ (0 : Fin 2) 1 0 0) h1
  simp [sepElement, Fin.sum_univ_two, mul_add, add_mul] at h2

/-! ### The snake relations -/

/-- The snake relations for `e = ∑ xᵢ ⊗ yᵢ` in the form of the source: the second leg of `e` is
contracted with the first argument of the form, `∑ b(yᵢ, a) • xᵢ = a`, and the first leg with
the second argument, `∑ b(a, xᵢ) • yᵢ = a`. -/
theorem snakeRelations_sum_tmul_iff {M : Type*} [AddCommGroup M] [Module k M] {ι : Type*}
    (b : M →ₗ[k] M →ₗ[k] k) (s : Finset ι) (x y : ι → M) :
    SnakeRelations b (∑ i ∈ s, x i ⊗ₜ[k] y i) ↔
      (∀ a : M, ∑ i ∈ s, b (y i) a • x i = a) ∧ ∀ a : M, ∑ i ∈ s, b a (x i) • y i = a := by
  simp [SnakeRelations]

/-- The dot product on `n → k` satisfies the snake relations with `∑ᵢ eᵢ ⊗ eᵢ`. -/
theorem snakeRelations_dotProduct (n : Type*) [Fintype n] [DecidableEq n] :
    SnakeRelations (dotProductBilin k k : (n → k) →ₗ[k] (n → k) →ₗ[k] k)
      (∑ i : n, (Pi.single i (1 : k) : n → k) ⊗ₜ[k] (Pi.single i (1 : k) : n → k)) := by
  constructor
  · intro a
    simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, LinearMap.flip_apply,
      dotProductBilin_apply_apply, single_dotProduct, one_mul]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  · intro a
    simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      dotProductBilin_apply_apply, dotProduct_single, mul_one]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]

/-- The symplectic form on `k × k` satisfies the snake relations with `e₂ ⊗ e₁ - e₁ ⊗ e₂`: the
first snake relation contracts the second leg of `e` with the first argument of the form. -/
theorem snakeRelations_sympForm :
    SnakeRelations (sympForm k)
      (((0, 1) : k × k) ⊗ₜ[k] ((1, 0) : k × k) - ((1, 0) : k × k) ⊗ₜ[k] ((0, 1) : k × k)) := by
  constructor
  · intro a
    ext <;> simp
  · intro a
    ext <;> simp

/-- With the opposite sign, `e₁ ⊗ e₂ - e₂ ⊗ e₁` does not satisfy the snake relations with the
symplectic form on `ℤ × ℤ`: the contraction is `-id`. -/
theorem not_snakeRelations_sympForm_neg :
    ¬ SnakeRelations (sympForm ℤ)
      (((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] ((0, 1) : ℤ × ℤ) - ((0, 1) : ℤ × ℤ) ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ)) := by
  intro h
  have := congrArg Prod.fst (h.1 (1, 0))
  simp at this

/-- The zero form on a nontrivial module satisfies the snake relations with no tensor. -/
theorem not_snakeRelations_zero {M : Type*} [AddCommGroup M] [Module k M] [Nontrivial M]
    (e : M ⊗[k] M) : ¬ SnakeRelations (0 : M →ₗ[k] M →ₗ[k] k) e := by
  intro h
  obtain ⟨a, ha⟩ := exists_ne (0 : M)
  apply ha
  rw [← h.1 a]
  have h0 : (LinearMap.flip (0 : M →ₗ[k] M →ₗ[k] k)) a = 0 := by ext; simp
  rw [h0]
  simp

/-- The zero tensor satisfies the snake relations with no form on a nontrivial module. -/
theorem not_snakeRelations_zero_tensor {M : Type*} [AddCommGroup M] [Module k M]
    [Nontrivial M] (b : M →ₗ[k] M →ₗ[k] k) : ¬ SnakeRelations b (0 : M ⊗[k] M) := by
  intro h
  obtain ⟨a, ha⟩ := exists_ne (0 : M)
  apply ha
  rw [← h.1 a]
  simp

/-- The form `b(x, y) = 2xy` on `ℤ` satisfies the snake relations with no tensor, although
`b(x, y) = 0` for all `y` forces `x = 0`. -/
theorem not_exists_snakeRelations_two_mul :
    ¬ ∃ e : ℤ ⊗[ℤ] ℤ, SnakeRelations ((2 : ℤ) • LinearMap.mul ℤ ℤ) e := by
  rintro ⟨e, he⟩
  obtain ⟨x, hx⟩ := he.bijective.2 LinearMap.id
  have := LinearMap.congr_fun hx 1
  simp only [LinearMap.smul_apply, LinearMap.mul_apply', mul_one, smul_eq_mul,
    LinearMap.id_coe, id_eq] at this
  omega

/-- At most one tensor satisfies the snake relations with a given bilinear form. -/
theorem snakeRelations_unique {M : Type*} [AddCommGroup M] [Module k M]
    {b : M →ₗ[k] M →ₗ[k] k} {e e' : M ⊗[k] M}
    (he : SnakeRelations b e) (he' : SnakeRelations b e') : e = e' :=
  he.unique he'

/-- A module with a bilinear form and a tensor that satisfy the snake relations is finitely
generated projective, and the form identifies it with its dual. -/
theorem snakeRelations_finite_projective_bijective {M : Type*} [AddCommGroup M] [Module k M]
    {b : M →ₗ[k] M →ₗ[k] k} {e : M ⊗[k] M} (he : SnakeRelations b e) :
    Module.Finite k M ∧ Module.Projective k M ∧ Function.Bijective b :=
  ⟨he.finite, he.projective, he.bijective⟩

/-- Conversely, on a finitely generated projective module every form that identifies the module
with its dual satisfies the snake relations with some tensor. -/
theorem exists_snakeRelations_of_bijective {M : Type*} [AddCommGroup M] [Module k M]
    [Module.Finite k M] [Module.Projective k M] {b : M →ₗ[k] M →ₗ[k] k}
    (hb : Function.Bijective b) : ∃ e : M ⊗[k] M, SnakeRelations b e :=
  exists_snakeRelations hb

/-- If `b` and `e` satisfy the snake relations, so do the flipped form and the flip of `e`. -/
theorem snakeRelations_flip_comm {M : Type*} [AddCommGroup M] [Module k M]
    {b : M →ₗ[k] M →ₗ[k] k} {e : M ⊗[k] M} (he : SnakeRelations b e) :
    SnakeRelations b.flip (TensorProduct.comm k M M e) := by
  have key1 : ∀ (f : M →ₗ[k] k) (t : M ⊗[k] M),
      TensorProduct.rid k M (f.lTensor M (TensorProduct.comm k M M t)) =
        TensorProduct.lid k M (f.rTensor M t) := by
    intro f t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp [hx, hy]
  have key2 : ∀ (f : M →ₗ[k] k) (t : M ⊗[k] M),
      TensorProduct.lid k M (f.rTensor M (TensorProduct.comm k M M t)) =
        TensorProduct.rid k M (f.lTensor M t) := by
    intro f t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp [hx, hy]
  constructor
  · intro a
    rw [key1]
    exact he.2 a
  · intro a
    rw [key2]
    exact he.1 a

/-- Each of the two snake relations implies the other. -/
theorem snakeRelations_iff_left_iff_right {M : Type*} [AddCommGroup M] [Module k M]
    {b : M →ₗ[k] M →ₗ[k] k} {e : M ⊗[k] M} :
    (SnakeRelations b e ↔ ∀ a : M, TensorProduct.lid k M ((b a).rTensor M e) = a) ∧
      (SnakeRelations b e ↔ ∀ a : M, TensorProduct.rid k M ((b.flip a).lTensor M e) = a) :=
  ⟨⟨fun h => h.2, fun h => ComplementaryLemmas.FrobeniusTriple.snakeRelations_of_left (LinearMap.ext h)⟩,
    fun h => h.1, fun h => ComplementaryLemmas.FrobeniusTriple.snakeRelations_of_right (LinearMap.ext h)⟩

/-! ### Frobenius triples -/

/-- The ground ring with the identity functional and `1 ⊗ 1` is a Frobenius algebra. -/
theorem isFrobeniusTriple_self :
    IsFrobeniusTriple (LinearMap.id : k →ₗ[k] k) ((1 : k) ⊗ₜ[k] (1 : k)) where
  central := by
    intro w
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    simp only [one_mul, mul_one]
    have hw : w = w • (1 : k) := by simp
    conv_lhs => rw [hw, TensorProduct.smul_tmul]
    simp
  counit_rTensor := by simp
  counit_lTensor := by simp

/-- The matrix algebra `Mₙ(k)` with the trace and `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` is a Frobenius algebra. -/
theorem isFrobeniusTriple_matrix (n : Type*) [Fintype n] [DecidableEq n] :
    IsFrobeniusTriple (Matrix.traceLinearMap n k k) (copairing k n) :=
  isFrobeniusTriple_trace_copairing

/-- `M₂(ℤ)` with the trace and `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` is a Frobenius algebra. -/
theorem isFrobeniusTriple_matrix_int :
    IsFrobeniusTriple (Matrix.traceLinearMap (Fin 2) ℤ ℤ) (copairing ℤ (Fin 2)) :=
  isFrobeniusTriple_trace_copairing

/-- `M₂(ℤ)` with the functional `x ↦ tr (!![1, 1; 0, 1] * x)` is a Frobenius algebra. -/
theorem isFrobeniusTriple_shear_int :
    IsFrobeniusTriple
      (twistedTrace ((shear ℤ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ))
      (twistedCopairing (((shear ℤ)⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ)) :=
  isFrobeniusTriple_shear

/-- The product `∑ᵢⱼ Eᵢⱼ * Eⱼᵢ` of the two legs of the copairing of `Mₙ(k)` is `n` times the
identity matrix. -/
theorem mul'_copairing_matrix (n : Type*) [Fintype n] [DecidableEq n] :
    LinearMap.mul' k (Matrix n n k) (copairing k n) =
      (Fintype.card n : k) • (1 : Matrix n n k) := by
  unfold copairing
  simp only [map_sum, LinearMap.mul'_apply, Matrix.single_mul_single_same, mul_one]
  rw [Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ]
  rw [sum_single_diag, Nat.cast_smul_eq_nsmul]

/-- `(ℤ × ℤ, fst, 1 ⊗ 1)` satisfies both normalisations but is not a Frobenius algebra. -/
theorem not_isFrobeniusTriple_fst_int :
    ¬ IsFrobeniusTriple (LinearMap.fst ℤ ℤ ℤ) ((1 : ℤ × ℤ) ⊗ₜ[ℤ] (1 : ℤ × ℤ)) :=
  ProdWitness.not_isFrobeniusTriple_fst_one_tmul_one ℤ

/-- The zero functional on a nontrivial algebra belongs to no Frobenius triple. -/
theorem not_isFrobeniusTriple_zero [Nontrivial A] (e : A ⊗[k] A) :
    ¬ IsFrobeniusTriple (0 : A →ₗ[k] k) e := by
  intro h
  have := h.counit_rTensor
  simp at this

/-- The zero tensor belongs to no Frobenius triple on a nontrivial algebra. -/
theorem not_isFrobeniusTriple_zero_tensor [Nontrivial A] (ε : A →ₗ[k] k) :
    ¬ IsFrobeniusTriple ε (0 : A ⊗[k] A) := by
  intro h
  have := h.counit_rTensor
  simp at this

/-- The functional `x ↦ 2x` on `ℤ` belongs to no Frobenius triple. -/
theorem not_exists_isFrobeniusTriple_two :
    ¬ ∃ e : ℤ ⊗[ℤ] ℤ, IsFrobeniusTriple ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) e := by
  rintro ⟨e, he⟩
  obtain ⟨x, hx⟩ := he.snakeRelations.bijective.2 LinearMap.id
  have := LinearMap.congr_fun hx 1
  simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', mul_one, LinearMap.smul_apply,
    LinearMap.id_coe, id_eq, smul_eq_mul] at this
  omega

/-- The polynomial ring `ℚ[X]` carries no Frobenius algebra structure over `ℚ`. -/
theorem not_exists_isFrobeniusTriple_polynomial :
    ¬ ∃ (ε : Polynomial ℚ →ₗ[ℚ] ℚ) (e : Polynomial ℚ ⊗[ℚ] Polynomial ℚ), IsFrobeniusTriple ε e := by
  rintro ⟨ε, e, h⟩
  have := h.snakeRelations.finite
  exact Polynomial.not_finite this

/-- A Frobenius triple is the same thing as a tensor `e` that satisfies the snake relations with
the form `b(x, y) = ε (x * y)`. -/
theorem isFrobeniusTriple_iff_snake {ε : A →ₗ[k] k} {e : A ⊗[k] A} :
    IsFrobeniusTriple ε e ↔ SnakeRelations ((LinearMap.mul k A).compr₂ ε) e :=
  isFrobeniusTriple_iff_snakeRelations

/-- A Frobenius triple is the same thing as an inverse copairing of the form
`b(x, y) = ε (x * y)`. -/
theorem isFrobeniusTriple_iff_copairing {ε : A →ₗ[k] k} {e : A ⊗[k] A} :
    IsFrobeniusTriple ε e ↔ IsInverseCopairing ((LinearMap.mul k A).compr₂ ε) e :=
  isInverseCopairing_iff_isFrobeniusTriple.symm

/-- For a central element each of the two normalisations implies the other. -/
theorem isFrobeniusTriple_iff_left_iff_right {ε : A →ₗ[k] k} {e : A ⊗[k] A}
    (he : IsCentralElement e) :
    (IsFrobeniusTriple ε e ↔ TensorProduct.lid k A (ε.rTensor A e) = 1) ∧
      (IsFrobeniusTriple ε e ↔ TensorProduct.rid k A (ε.lTensor A e) = 1) :=
  ⟨⟨fun h => h.2, ComplementaryLemmas.FrobeniusTriple.isFrobeniusTriple_of_left he⟩,
    fun h => h.3, ComplementaryLemmas.FrobeniusTriple.isFrobeniusTriple_of_right he⟩

/-- The algebra of a Frobenius triple is a finitely generated projective module. -/
theorem isFrobeniusTriple_finite_projective {ε : A →ₗ[k] k} {e : A ⊗[k] A}
    (h : IsFrobeniusTriple ε e) : Module.Finite k A ∧ Module.Projective k A :=
  ⟨h.snakeRelations.finite, h.snakeRelations.projective⟩

/-- The form `b(x, y) = ε (x * y)` of a Frobenius triple identifies `A` with its dual. -/
theorem isFrobeniusTriple_bijective {ε : A →ₗ[k] k} {e : A ⊗[k] A}
    (h : IsFrobeniusTriple ε e) : Function.Bijective ((LinearMap.mul k A).compr₂ ε) :=
  h.snakeRelations.bijective

/-- The form `b(x, y) = ε (x * y)` of a Frobenius triple is non-degenerate on both sides. -/
theorem isFrobeniusTriple_nondegenerate {ε : A →ₗ[k] k} {e : A ⊗[k] A}
    (h : IsFrobeniusTriple ε e) :
    (∀ y : A, (∀ x : A, ε (x * y) = 0) → y = 0) ∧ (∀ x : A, (∀ y : A, ε (x * y) = 0) → x = 0) := by
  have hc := h.snakeRelations
  constructor
  · intro y hy
    rw [← hc.1 y]
    have h0 : ((LinearMap.mul k A).compr₂ ε).flip y = 0 := by
      ext x; simpa using hy x
    rw [h0]
    simp
  · intro x hx
    rw [← hc.2 x]
    have h0 : ((LinearMap.mul k A).compr₂ ε) x = 0 := by
      ext y; simpa using hx y
    rw [h0]
    simp

/-- The kernel of the functional of a Frobenius triple contains no nonzero left ideal. -/
theorem isFrobeniusTriple_ideal_eq_bot {ε : A →ₗ[k] k} {e : A ⊗[k] A}
    (h : IsFrobeniusTriple ε e) (I : Ideal A) (hI : ∀ x ∈ I, ε x = 0) : I = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  exact (isFrobeniusTriple_nondegenerate h).1 y fun x => hI _ (I.mul_mem_left x hy)

/-- The copairing of a Frobenius triple is determined by the functional. -/
theorem isFrobeniusTriple_copairing_unique {ε : A →ₗ[k] k} {e e' : A ⊗[k] A}
    (h : IsFrobeniusTriple ε e) (h' : IsFrobeniusTriple ε e') : e = e' :=
  h.unique h'

/-- The functional of a Frobenius triple is determined by the copairing. -/
theorem isFrobeniusTriple_functional_unique {ε ε' : A →ₗ[k] k} {e : A ⊗[k] A}
    (h : IsFrobeniusTriple ε e) (h' : IsFrobeniusTriple ε' e) : ε = ε' := by
  ext z
  have h1 := apply_lid_rTensor ((LinearMap.mul k A).compr₂ ε) ε' e z
  rw [h'.counit_rTensor, ((snakeRelations_iff _ _).1 h.snakeRelations).1] at h1
  simpa using h1

/-- A Frobenius triple gives a coalgebra structure on `A` with counit `ε` and comultiplication
`z ↦ e * (1 ⊗ z)`, which satisfies the Frobenius laws of the class `FrobeniusAlgebra`. -/
theorem exists_frobeniusAlgebra_of_isFrobeniusTriple {ε : A →ₗ[k] k} {e : A ⊗[k] A}
    (h : IsFrobeniusTriple ε e) :
    ∃ c : Coalgebra k A, @FrobeniusAlgebra k A _ _ _ c ∧
      (c.counit : A →ₗ[k] k) = ε ∧ (c.comul : A →ₗ[k] A ⊗[k] A) 1 = e := by
  refine ⟨coalgebraOf ε e h.central h.counit_rTensor h.counit_lTensor, ?_, rfl, ?_⟩
  · exact @FrobeniusAlgebra.mk k A _ _ _
      (coalgebraOf ε e h.central h.counit_rTensor h.counit_lTensor)
      (comulOf_comp_mul'_eq_rTensor e h.central) (comulOf_comp_mul'_eq_lTensor e)
  · change comulOf e 1 = e
    rw [comulOf_apply, ← Algebra.TensorProduct.one_def, mul_one]

/-- In a Frobenius algebra in the sense of the class `FrobeniusAlgebra`, the counit and the
coproduct of `1` form a Frobenius triple. -/
theorem isFrobeniusTriple_of_frobeniusAlgebra [Coalgebra k A] [FrobeniusAlgebra k A] :
    IsFrobeniusTriple (Coalgebra.counit : A →ₗ[k] k)
      ((Coalgebra.comul : A →ₗ[k] A ⊗[k] A) 1) := by
  have h1 : ∀ a b : A, (Coalgebra.comul : A →ₗ[k] A ⊗[k] A) (a * b) =
      (a ⊗ₜ[k] (1 : A)) * (Coalgebra.comul : A →ₗ[k] A ⊗[k] A) b := by
    intro a b
    have := LinearMap.congr_fun (FrobeniusAlgebra.comul_comp_mul_eq_rTensor (R := k) (A := A))
      (a ⊗ₜ[k] b)
    simpa [mul'_rTensor_assoc_symm_tmul] using this
  have h2 : ∀ a b : A, (Coalgebra.comul : A →ₗ[k] A ⊗[k] A) (a * b) =
      (Coalgebra.comul : A →ₗ[k] A ⊗[k] A) a * ((1 : A) ⊗ₜ[k] b) := by
    intro a b
    have := LinearMap.congr_fun (FrobeniusAlgebra.comul_comp_mul_eq_lTensor (R := k) (A := A))
      (a ⊗ₜ[k] b)
    simpa [mul'_lTensor_assoc_tmul] using this
  refine ⟨fun w => ?_, ?_, ?_⟩
  · rw [← h1, ← h2, mul_one, one_mul]
  · simp
  · simp

/-- Frobenius triples `(A, ε, e)` are exactly the Frobenius algebra structures of the class
`FrobeniusAlgebra` with counit `ε` and `Δ(1) = e`. -/
theorem isFrobeniusTriple_iff_exists_frobeniusAlgebra {ε : A →ₗ[k] k} {e : A ⊗[k] A} :
    IsFrobeniusTriple ε e ↔ ∃ c : Coalgebra k A, @FrobeniusAlgebra k A _ _ _ c ∧
      (c.counit : A →ₗ[k] k) = ε ∧ (c.comul : A →ₗ[k] A ⊗[k] A) 1 = e := by
  constructor
  · exact exists_frobeniusAlgebra_of_isFrobeniusTriple
  · rintro ⟨c, hc, rfl, rfl⟩
    exact @isFrobeniusTriple_of_frobeniusAlgebra k A _ _ _ c hc

/-! ### Inverse copairings -/

/-- In the ground ring, `1 ⊗ 1` is the copairing inverse to the multiplication form. -/
theorem isInverseCopairing_self :
    IsInverseCopairing (LinearMap.mul k k) ((1 : k) ⊗ₜ[k] (1 : k)) :=
  isInverseCopairing_of_assoc_of_snakeRelations (fun x y z => by simp [mul_assoc])
    ⟨fun a => by simp, fun a => by simp⟩

/-- The trace form `b(x, y) = tr (x * y)` on `Mₙ(k)` has the inverse copairing
`∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ`. -/
theorem isInverseCopairing_trace (n : Type*) [Fintype n] [DecidableEq n] :
    IsInverseCopairing
      ((LinearMap.mul k (Matrix n n k)).compr₂ (Matrix.traceLinearMap n k k)) (copairing k n) :=
  (isFrobeniusTriple_matrix n).isInverseCopairing

/-- The trace form `b(x, y) = tr (x * y)` on `M₂(ℤ)` has the inverse copairing
`∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ`. -/
theorem isInverseCopairing_trace_int :
    IsInverseCopairing
      ((LinearMap.mul ℤ (Matrix (Fin 2) (Fin 2) ℤ)).compr₂ (Matrix.traceLinearMap (Fin 2) ℤ ℤ))
      (copairing ℤ (Fin 2)) :=
  isFrobeniusTriple_matrix_int.isInverseCopairing

/-- The form `b(x, y) = tr (!![1, 1; 0, 1] * x * y)` on `M₂(ℤ)`, which is not symmetric, has an
inverse copairing. -/
theorem isInverseCopairing_shear_int :
    IsInverseCopairing
      ((LinearMap.mul ℤ (Matrix (Fin 2) (Fin 2) ℤ)).compr₂
        (twistedTrace ((shear ℤ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ)))
      (twistedCopairing (((shear ℤ)⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ)) :=
  isFrobeniusTriple_shear_int.isInverseCopairing

/-- The snake relations of an inverse copairing `e = ∑ xᵢ ⊗ yᵢ`, written out:
`∑ b(yᵢ, a) • xᵢ = a` and `∑ b(a, xᵢ) • yᵢ = a` for every `a`. -/
theorem isInverseCopairing_sum_tmul {ι : Type*} {b : A →ₗ[k] A →ₗ[k] k} {s : Finset ι}
    {x y : ι → A} (h : IsInverseCopairing b (∑ i ∈ s, x i ⊗ₜ[k] y i)) (a : A) :
    ∑ i ∈ s, b (y i) a • x i = a ∧ ∑ i ∈ s, b a (x i) • y i = a :=
  ⟨((snakeRelations_sum_tmul_iff b s x y).1 h.snake).1 a,
    ((snakeRelations_sum_tmul_iff b s x y).1 h.snake).2 a⟩

/-- Every matrix is recovered from its traces against the matrix units:
`∑ᵢⱼ tr (Eⱼᵢ * a) • Eᵢⱼ = a`. -/
theorem sum_trace_single_mul_smul_single (n : Type*) [Fintype n] [DecidableEq n]
    (a : Matrix n n k) :
    ∑ i : n, ∑ j : n, Matrix.trace (Matrix.single j i (1 : k) * a) • Matrix.single i j (1 : k) =
      a := by
  have h := (isInverseCopairing_trace (k := k) n).snake.1 a
  simpa [copairing] using h

/-- The element `e` is the copairing inverse to the form `b` exactly when `b(x, y) = ε (x * y)`
for the functional `ε(x) = b(x, 1)` and `(A, ε, e)` is a Frobenius triple. -/
theorem isInverseCopairing_iff_isFrobeniusTriple_flip_one {b : A →ₗ[k] A →ₗ[k] k}
    {e : A ⊗[k] A} :
    IsInverseCopairing b e ↔
      (∀ x y : A, b x y = b (x * y) 1) ∧ IsFrobeniusTriple (b.flip 1) e := by
  rw [isInverseCopairing_iff]
  refine and_congr_left fun _ => ⟨fun h x y => ?_, fun h => ?_⟩
  · have := LinearMap.congr_fun (LinearMap.congr_fun h x) y
    simpa using this
  · ext x y
    simpa using h x y

/-- Non-degeneracy of a bilinear form, as it enters `IsInverseCopairing`, is the conjunction of the
two conditions of the source: `b(x, y) = 0` for all `x` forces `y = 0`, and `b(x, y) = 0` for
all `y` forces `x = 0`. -/
theorem nondegenerate_iff_forall (b : A →ₗ[k] A →ₗ[k] k) :
    b.Nondegenerate ↔
      (∀ y : A, (∀ x : A, b x y = 0) → y = 0) ∧ (∀ x : A, (∀ y : A, b x y = 0) → x = 0) :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- The form of an inverse copairing has trivial kernel on both sides. -/
theorem isInverseCopairing_nondegenerate {b : A →ₗ[k] A →ₗ[k] k} {e : A ⊗[k] A}
    (h : IsInverseCopairing b e) :
    (∀ y : A, (∀ x : A, b x y = 0) → y = 0) ∧ (∀ x : A, (∀ y : A, b x y = 0) → x = 0) :=
  (nondegenerate_iff_forall b).1 h.nondegenerate

/-- Given the snake relations, non-degeneracy and centrality follow from
`b(x * y, z) = b(x, y * z)`. -/
theorem isInverseCopairing_iff_assoc_and_snakeRelations {b : A →ₗ[k] A →ₗ[k] k}
    {e : A ⊗[k] A} :
    IsInverseCopairing b e ↔
      (∀ x y z : A, b (x * y) z = b x (y * z)) ∧ SnakeRelations b e :=
  ⟨fun h => ⟨h.assoc, h.snake⟩, fun h => isInverseCopairing_of_assoc_of_snakeRelations h.1 h.2⟩

/-- Given the snake relations, non-degeneracy and `b(x * y, z) = b(x, y * z)` follow from the
centrality of `e`. -/
theorem isInverseCopairing_iff_central_and_snakeRelations {b : A →ₗ[k] A →ₗ[k] k}
    {e : A ⊗[k] A} :
    IsInverseCopairing b e ↔ IsCentralElement e ∧ SnakeRelations b e :=
  ⟨fun h => ⟨h.central, h.snake⟩,
    fun h => isInverseCopairing_of_isCentralElement_of_snakeRelations h.1 h.2⟩

/-- An algebra with a form that has an inverse copairing is a finitely generated projective
module, and the form identifies it with its dual. -/
theorem isInverseCopairing_finite_projective_bijective {b : A →ₗ[k] A →ₗ[k] k} {e : A ⊗[k] A}
    (h : IsInverseCopairing b e) :
    Module.Finite k A ∧ Module.Projective k A ∧ Function.Bijective b :=
  ⟨h.snake.finite, h.snake.projective, h.snake.bijective⟩

/-- Conversely, on an algebra that is a finitely generated projective module, every form with
`b(x * y, z) = b(x, y * z)` that identifies the algebra with its dual has an inverse
copairing. -/
theorem exists_isInverseCopairing_of_bijective [Module.Finite k A] [Module.Projective k A]
    {b : A →ₗ[k] A →ₗ[k] k} (hb : ∀ x y z : A, b (x * y) z = b x (y * z))
    (hbij : Function.Bijective b) : ∃ e : A ⊗[k] A, IsInverseCopairing b e := by
  obtain ⟨e, he⟩ := exists_snakeRelations hbij
  exact ⟨e, isInverseCopairing_of_assoc_of_snakeRelations hb he⟩

/-- A form has at most one inverse copairing. -/
theorem isInverseCopairing_unique {b : A →ₗ[k] A →ₗ[k] k} {e e' : A ⊗[k] A}
    (h : IsInverseCopairing b e) (h' : IsInverseCopairing b e') : e = e' :=
  h.unique h'

/-- An element of `A ⊗ A` is the inverse copairing of at most one form. -/
theorem isInverseCopairing_form_unique {b b' : A →ₗ[k] A →ₗ[k] k} {e : A ⊗[k] A}
    (h : IsInverseCopairing b e) (h' : IsInverseCopairing b' e) : b = b' := by
  rw [h.eq_mul_compr₂, h'.eq_mul_compr₂,
    isFrobeniusTriple_functional_unique h.isFrobeniusTriple h'.isFrobeniusTriple]

/-- The symplectic form on the product algebra `ℤ × ℤ` is non-degenerate and satisfies the snake
relations with `e₂ ⊗ e₁ - e₁ ⊗ e₂`, but it has no inverse copairing: `b(e₁ * e₁, e₂) = 1`, while
`b(e₁, e₁ * e₂) = 0`. -/
theorem not_isInverseCopairing_sympForm (e : (ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ)) :
    ¬ IsInverseCopairing (sympForm ℤ) e := by
  intro h
  have := h.assoc (1, 0) (1, 0) (0, 1)
  simp [sympForm_apply] at this

/-- The form `b(x, y) = 2xy` on `ℤ` is non-degenerate and satisfies `b(x * y, z) = b(x, y * z)`,
and every element of `ℤ ⊗ ℤ` is central, but the form has no inverse copairing. -/
theorem not_exists_isInverseCopairing_two_mul :
    ((2 : ℤ) • LinearMap.mul ℤ ℤ).Nondegenerate ∧
      (∀ x y z : ℤ, ((2 : ℤ) • LinearMap.mul ℤ ℤ) (x * y) z =
        ((2 : ℤ) • LinearMap.mul ℤ ℤ) x (y * z)) ∧
      (∀ e : ℤ ⊗[ℤ] ℤ, IsCentralElement e) ∧
      ¬ ∃ e : ℤ ⊗[ℤ] ℤ, IsInverseCopairing ((2 : ℤ) • LinearMap.mul ℤ ℤ) e := by
  refine ⟨⟨fun x hx => ?_, fun y hy => ?_⟩, fun x y z => ?_, isCentralElement_self,
    fun ⟨e, he⟩ => not_exists_snakeRelations_two_mul ⟨e, he.snake⟩⟩
  · have := hx 1
    simpa using this
  · have := hy 1
    simpa using this
  · simp [mul_assoc]

/-- The zero form on a nontrivial algebra has no inverse copairing. -/
theorem not_isInverseCopairing_zero [Nontrivial A] (e : A ⊗[k] A) :
    ¬ IsInverseCopairing (0 : A →ₗ[k] A →ₗ[k] k) e :=
  fun h => not_snakeRelations_zero e h.snake

/-- The zero tensor is the inverse copairing of no form on a nontrivial algebra. -/
theorem not_isInverseCopairing_zero_tensor [Nontrivial A] (b : A →ₗ[k] A →ₗ[k] k) :
    ¬ IsInverseCopairing b (0 : A ⊗[k] A) :=
  fun h => not_snakeRelations_zero_tensor b h.snake

/-- The element `∑ᵢⱼ Eᵢⱼ ⊗ Eᵢⱼ` of `M₂(ℤ) ⊗ M₂(ℤ)`, in which the second leg is not transposed, is
not the inverse copairing of the trace form: contracting it with `E₀₁` gives `E₁₀`. -/
theorem not_isInverseCopairing_trace_untransposed_int :
    ¬ IsInverseCopairing
      ((LinearMap.mul ℤ (Matrix (Fin 2) (Fin 2) ℤ)).compr₂ (Matrix.traceLinearMap (Fin 2) ℤ ℤ))
      (∑ i : Fin 2, ∑ j : Fin 2,
        Matrix.single i j (1 : ℤ) ⊗ₜ[ℤ] Matrix.single i j (1 : ℤ)) := by
  intro h
  have h1 := h.snake.1 (Matrix.single 0 1 1)
  have h2 := congrFun (congrFun h1 0) 1
  simp [Fin.sum_univ_two] at h2

/-- The slots of the form matter: the inverse copairing `∑ᵢⱼ (Eᵢⱼ * c) ⊗ Eⱼᵢ`,
`c = !![1, -1; 0, 1]`, of the form `b(x, y) = tr (!![1, 1; 0, 1] * x * y)` on `M₂(ℤ)` is not
the inverse copairing of the transposed form `(x, y) ↦ b(y, x)`: contracted with `E₀₀` against
it, the element gives `!![1, -1; 0, 0]`. -/
theorem not_isInverseCopairing_flip_shear_int :
    ¬ IsInverseCopairing
      ((LinearMap.mul ℤ (Matrix (Fin 2) (Fin 2) ℤ)).compr₂
        (twistedTrace ((shear ℤ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ))).flip
      (twistedCopairing
        (((shear ℤ)⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ)) := by
  intro h
  have h1 := h.snake.1 (Matrix.single 0 0 1)
  rw [twistedCopairing_eq_sum] at h1
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, LinearMap.flip_apply,
    LinearMap.compr₂_apply, LinearMap.mul_apply', twistedTrace_shear_apply] at h1
  have h2 := congrFun (congrFun h1 0) 1
  simp [Fin.sum_univ_two, shear, Matrix.mul_apply, Matrix.single_apply] at h2

/-- A form and its transpose have the same inverse copairing only if the form is symmetric. -/
theorem isInverseCopairing_flip_eq {b : A →ₗ[k] A →ₗ[k] k} {e : A ⊗[k] A}
    (h : IsInverseCopairing b e) (h' : IsInverseCopairing b.flip e) (x y : A) : b x y = b y x :=
  LinearMap.congr_fun (LinearMap.congr_fun (isInverseCopairing_form_unique h h') x) y

/-! ### Symmetric Frobenius triples -/

/-- The matrix algebra with the trace and `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` is a symmetric Frobenius algebra. -/
theorem isSymmetricFrobeniusTriple_matrix (n : Type*) [Fintype n] [DecidableEq n] :
    IsSymmetricFrobeniusTriple (Matrix.traceLinearMap n k k) (copairing k n) :=
  isSymmetricFrobeniusTriple_trace_copairing

/-- `M₂(ℤ)` with the trace and `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` is a symmetric Frobenius algebra. -/
theorem isSymmetricFrobeniusTriple_matrix_int :
    IsSymmetricFrobeniusTriple (Matrix.traceLinearMap (Fin 2) ℤ ℤ) (copairing ℤ (Fin 2)) :=
  isSymmetricFrobeniusTriple_trace_copairing

/-- The ground ring is a symmetric Frobenius algebra. -/
theorem isSymmetricFrobeniusTriple_self :
    IsSymmetricFrobeniusTriple (LinearMap.id : k →ₗ[k] k) ((1 : k) ⊗ₜ[k] (1 : k)) :=
  ⟨isFrobeniusTriple_self, fun x y => mul_comm x y⟩

/-- `(ℤ × ℤ, fst, 1 ⊗ 1)` is not a symmetric Frobenius algebra, although `fst` is trace-like:
it is not a Frobenius algebra. -/
theorem not_isSymmetricFrobeniusTriple_fst_int :
    ¬ IsSymmetricFrobeniusTriple (LinearMap.fst ℤ ℤ ℤ) ((1 : ℤ × ℤ) ⊗ₜ[ℤ] (1 : ℤ × ℤ)) :=
  fun h => not_isFrobeniusTriple_fst_int h.frobenius

/-- `M₂(ℤ)` with the functional `x ↦ tr (!![1, 1; 0, 1] * x)` is a Frobenius algebra that is not
symmetric. -/
theorem not_isSymmetricFrobeniusTriple_shear_int :
    ¬ IsSymmetricFrobeniusTriple
      (twistedTrace ((shear ℤ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ))
      (twistedCopairing (((shear ℤ)⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ)) :=
  not_isSymmetricFrobeniusTriple_shear

/-- In a Frobenius triple the functional is trace-like exactly when the copairing is
bicentral. -/
theorem isFrobeniusTriple_symmetric_iff_isBicentralElement {ε : A →ₗ[k] k} {e : A ⊗[k] A}
    (h : IsFrobeniusTriple ε e) :
    (∀ x y : A, ε (x * y) = ε (y * x)) ↔ IsBicentralElement e :=
  h.symmetric_iff_isBicentralElement

/-- A symmetric Frobenius triple is a Frobenius triple with a bicentral copairing. -/
theorem isSymmetricFrobeniusTriple_iff_isBicentralElement {ε : A →ₗ[k] k} {e : A ⊗[k] A} :
    IsSymmetricFrobeniusTriple ε e ↔ IsFrobeniusTriple ε e ∧ IsBicentralElement e :=
  ⟨fun h => ⟨h.frobenius, h.frobenius.symmetric_iff_isBicentralElement.1 h.symmetric⟩,
    fun h => ⟨h.1, h.1.symmetric_iff_isBicentralElement.2 h.2⟩⟩

/-- A functional `ε` is trace-like exactly when its form `b(x, y) = ε (x * y)` satisfies
`b(w * a * z, x) = b(a, z * x * w)`, which says that `a ↦ b(a, ·)` is a map of bimodules from
`A` to its dual. -/
theorem isSymmetricFrobeniusTriple_iff_bimodule_form {ε : A →ₗ[k] k} {e : A ⊗[k] A} :
    IsSymmetricFrobeniusTriple ε e ↔ IsFrobeniusTriple ε e ∧
      ∀ w a z x : A, (LinearMap.mul k A).compr₂ ε (w * a * z) x =
        (LinearMap.mul k A).compr₂ ε a (z * x * w) := by
  constructor
  · intro h
    refine ⟨h.frobenius, fun w a z x => ?_⟩
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply']
    rw [mul_assoc w a z, mul_assoc w (a * z) x, h.symmetric w]
    simp only [mul_assoc]
  · rintro ⟨h, hb⟩
    refine ⟨h, fun x y => ?_⟩
    have := hb x 1 1 y
    simpa using this

/-- In a Frobenius triple, the copairing is bicentral exactly when the form
`b(x, y) = ε (x * y)` satisfies `b(w * a * z, x) = b(a, z * x * w)`. -/
theorem isFrobeniusTriple_isBicentralElement_iff_bimodule_form {ε : A →ₗ[k] k} {e : A ⊗[k] A}
    (h : IsFrobeniusTriple ε e) :
    IsBicentralElement e ↔ ∀ w a z x : A, (LinearMap.mul k A).compr₂ ε (w * a * z) x =
      (LinearMap.mul k A).compr₂ ε a (z * x * w) := by
  rw [← h.symmetric_iff_isBicentralElement]
  constructor
  · intro hs
    exact (isSymmetricFrobeniusTriple_iff_bimodule_form.1 ⟨h, hs⟩).2
  · intro hb
    exact (isSymmetricFrobeniusTriple_iff_bimodule_form.2 ⟨h, hb⟩).symmetric

/-- The copairing of the twisted trace on `M₂(ℤ)` is central but not bicentral. -/
theorem not_isBicentralElement_twistedCopairing_int :
    ¬ IsBicentralElement
      (twistedCopairing (((shear ℤ)⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ)) :=
  fun h => not_isSymmetricFrobeniusTriple_shear_int
    (isSymmetricFrobeniusTriple_iff_isBicentralElement.2 ⟨isFrobeniusTriple_shear_int, h⟩)

/-- Symmetric Frobenius triples are exactly the structures of the class
`FrobeniusAlgebra.IsSymmetric` with counit `ε` and `Δ(1) = e`. -/
theorem isSymmetricFrobeniusTriple_iff_exists_isSymmetric {ε : A →ₗ[k] k} {e : A ⊗[k] A} :
    IsSymmetricFrobeniusTriple ε e ↔ ∃ c : Coalgebra k A,
      @FrobeniusAlgebra.IsSymmetric k A _ _ _ c ∧
      (c.counit : A →ₗ[k] k) = ε ∧ (c.comul : A →ₗ[k] A ⊗[k] A) 1 = e := by
  constructor
  · intro h
    obtain ⟨c, hc, h1, h2⟩ := exists_frobeniusAlgebra_of_isFrobeniusTriple h.frobenius
    refine ⟨c, ?_, h1, h2⟩
    exact @FrobeniusAlgebra.IsSymmetric.mk k A _ _ _ c hc (by rw [h1]; exact h.symmetric)
  · rintro ⟨c, hc, rfl, rfl⟩
    exact ⟨@isFrobeniusTriple_of_frobeniusAlgebra k A _ _ _ c hc.toFrobeniusAlgebra,
      hc.counit_mul_comm⟩

/-- The copairing of a symmetric Frobenius triple is invariant under the flip of `A ⊗ A`. -/
theorem isSymmetricFrobeniusTriple_comm_copairing {ε : A →ₗ[k] k} {e : A ⊗[k] A}
    (h : IsSymmetricFrobeniusTriple ε e) : TensorProduct.comm k A A e = e := by
  have hflip : ((LinearMap.mul k A).compr₂ ε).flip = (LinearMap.mul k A).compr₂ ε := by
    ext x y
    simpa using h.symmetric y x
  have h1 := snakeRelations_flip_comm h.frobenius.snakeRelations
  rw [hflip] at h1
  exact h1.unique h.frobenius.snakeRelations

end TripleSanity

end Frobenius
