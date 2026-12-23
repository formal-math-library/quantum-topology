/-
Tests for the categories of finitely supported families of complex Hilbert spaces and of complex
vector spaces of finite dimension.
-/
import Canon.CategoryTheory.GradedVecCategories
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Tests for `CategoryTheory.gradedVecCategories`

* Index by index: composition, identities and the vector space structure of both categories.
* The adjoint of `Vec†_M`: it is the only family with `⟨f† y, x⟩ = ⟨y, f x⟩`, it is
  conjugate-linear and positive, and on families of matrices it is the conjugate transpose.
* Unitary isomorphisms: the morphisms whose adjoint is a two-sided inverse; they preserve norms
  and dimensions; on families of matrices they are the families of unitary matrices.
* Examples: the qubit `ℂ²` with its bit flip and its phase gate, an isomorphism of the qubit
  that is not unitary, an isometry that is not an isomorphism, and a family over the natural
  numbers with the dimensions `3`, `2`, `1`, `0`, `0`, …
* What is excluded: families that are non-zero at infinitely many indices, and spaces of infinite
  dimension.
* Forgetting the inner products is a full, faithful and essentially surjective functor from
  `Vec†_M` to `Vec_M`.
-/

noncomputable section

namespace CategoryTheory.GradedVecCategoriesSanity

open CategoryTheory gradedVecCategories TensorCat.DaggerCategory
open scoped ComplexConjugate InnerProductSpace

universe w v

section Components

variable (M : Type w)

/-- The first component is a category on the families of Hilbert spaces. -/
theorem carrier_fst : ((gradedVecCategories.{w, v} M).1.1 : Type _) = HilbFamily.{w, v} M :=
  rfl

/-- The second component is a category on the families of vector spaces. -/
theorem carrier_snd : ((gradedVecCategories.{w, v} M).2 : Type _) = VecFamily.{w, v} M :=
  rfl

end Components

section Hilb

variable {M : Type w} {X Y Z : HilbFamily.{w, v} M}

/-- Morphisms of `Vec†_M` are composed index by index. -/
theorem HilbFamily.comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (a : M) : (f ≫ g) a = g a ∘ₗ f a :=
  rfl

/-- The identity of an object of `Vec†_M` is the family of the identity maps. -/
theorem HilbFamily.id_apply (a : M) : (𝟙 X : X ⟶ X) a = LinearMap.id :=
  rfl

/-- The vector space structure on the morphisms of `Vec†_M` is index by index. -/
theorem HilbFamily.smul_add_apply (c : ℂ) (f g : X ⟶ Y) (a : M) :
    (c • f + g) a = c • f a + g a :=
  rfl

/-- The adjoint pairs with the morphism: `⟨f† y, x⟩ = ⟨y, f x⟩` at every index. -/
theorem HilbFamily.inner_dagger_apply (f : X ⟶ Y) (a : M) (x : X.space a) (y : Y.space a) :
    ⟪(dagger f) a y, x⟫_ℂ = ⟪y, f a x⟫_ℂ :=
  LinearMap.adjoint_inner_left (f a) x y

/-- The adjoint is the only family with `⟨g y, x⟩ = ⟨y, f x⟩` at every index. -/
theorem HilbFamily.eq_dagger_iff (f : X ⟶ Y) (g : Y ⟶ X) :
    g = dagger f ↔ ∀ (a : M) (x : X.space a) (y : Y.space a), ⟪g a y, x⟫_ℂ = ⟪y, f a x⟫_ℂ := by
  constructor
  · rintro rfl a x y
    exact HilbFamily.inner_dagger_apply f a x y
  · intro h
    funext a
    exact (LinearMap.eq_adjoint_iff (g a) (f a)).2 fun y x => h a x y

/-- The adjoint of an identity is that identity. -/
theorem HilbFamily.dagger_id : dagger (𝟙 X) = 𝟙 X :=
  funext fun _ => LinearMap.adjoint_id

/-- The adjoint is conjugate-linear. -/
theorem HilbFamily.dagger_smul (c : ℂ) (f : X ⟶ Y) : dagger (c • f) = conj c • dagger f :=
  (dagger (C := HilbFamily.{w, v} M) (X := X) (Y := Y)).map_smulₛₗ c f

/-- The adjoint is positive: `f† ∘ f = 0` only for `f = 0`. -/
theorem HilbFamily.comp_dagger_eq_zero_iff (f : X ⟶ Y) : f ≫ dagger f = 0 ↔ f = 0 := by
  constructor
  · intro h
    funext a
    refine LinearMap.ext fun x => ?_
    have h1 : LinearMap.adjoint (f a) (f a x) = 0 := congrArg (fun g : X ⟶ X => g a x) h
    have h2 : ⟪f a x, f a x⟫_ℂ = 0 := by
      rw [← LinearMap.adjoint_inner_left, h1, inner_zero_left]
    exact inner_self_eq_zero.1 h2
  · rintro rfl
    exact Limits.zero_comp

/-- A morphism is a unitary isomorphism exactly when its adjoint is a two-sided inverse. -/
theorem isUnitaryIso_iff (f : X ⟶ Y) :
    (gradedVecCategories.{w, v} M).1.2.2 f ↔ f ≫ dagger f = 𝟙 X ∧ dagger f ≫ f = 𝟙 Y := by
  constructor
  · rintro ⟨hf, h⟩
    have h' : inv f = dagger f := h
    exact ⟨by rw [← h', IsIso.hom_inv_id], by rw [← h', IsIso.inv_hom_id]⟩
  · rintro ⟨h1, h2⟩
    have hf : IsIso f := ⟨dagger f, h1, h2⟩
    exact ⟨hf, IsIso.inv_eq_of_hom_inv_id h1⟩

/-- A unitary isomorphism preserves the norm at every index. -/
theorem norm_apply_of_isUnitaryIso {f : X ⟶ Y} (hf : (gradedVecCategories.{w, v} M).1.2.2 f)
    (a : M) (x : X.space a) : ‖f a x‖ = ‖x‖ := by
  have h1 : LinearMap.adjoint (f a) (f a x) = x :=
    congrArg (fun g : X ⟶ X => g a x) ((isUnitaryIso_iff f).1 hf).1
  have h2 : ⟪f a x, f a x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_left, h1]
  have h3 : ‖f a x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
    exact_mod_cast h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3

/-- A unitary isomorphism from `X` to `Y` makes the spaces of `X` and `Y` at every index of the
same dimension. -/
theorem finrank_eq_of_isUnitaryIso {f : X ⟶ Y} (hf : (gradedVecCategories.{w, v} M).1.2.2 f)
    (a : M) : Module.finrank ℂ (X.space a) = Module.finrank ℂ (Y.space a) :=
  LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap (f a) (LinearMap.adjoint (f a))
    (congrFun ((isUnitaryIso_iff f).1 hf).2 a) (congrFun ((isUnitaryIso_iff f).1 hf).1 a))

/-- The identities are unitary isomorphisms. -/
theorem isUnitaryIso_id : (gradedVecCategories.{w, v} M).1.2.2 (𝟙 X) :=
  (isUnitaryIso_iff _).2 ⟨by rw [HilbFamily.dagger_id, Category.id_comp],
    by rw [HilbFamily.dagger_id, Category.id_comp]⟩

/-- The dimension of the space of morphisms between two objects of `Vec†_M`, for finite `M`. -/
theorem HilbFamily.finrank_hom [Fintype M] (X Y : HilbFamily.{w, v} M) :
    Module.finrank ℂ (X ⟶ Y) =
      ∑ a, Module.finrank ℂ (X.space a) * Module.finrank ℂ (Y.space a) := by
  change Module.finrank ℂ (∀ a, X.space a →ₗ[ℂ] Y.space a) = _
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun a _ => Module.finrank_linearMap ℂ ℂ (X.space a) (Y.space a)

end Hilb

section Matrices

variable {M : Type w}

/-- The standard Hilbert space `ℂⁿ` is not zero exactly when `n ≠ 0`. -/
theorem nontrivial_euclideanSpace_iff (n : ℕ) : Nontrivial (EuclideanSpace ℂ (Fin n)) ↔ n ≠ 0 := by
  rw [← Module.finrank_pos_iff (R := ℂ), finrank_euclideanSpace_fin, Nat.pos_iff_ne_zero]

/-- The family of the standard Hilbert spaces `ℂ^{d a}`, for a function `d` that vanishes
at all but finitely many indices. -/
def hilbOfDim (d : M → ℕ) (hd : {a | d a ≠ 0}.Finite) : HilbFamily.{w, 0} M :=
  ⟨fun a => EuclideanSpace ℂ (Fin (d a)), fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, hd.subset fun a ha => (nontrivial_euclideanSpace_iff (d a)).1 ha⟩

/-- The dimensions of the family `hilbOfDim d`. -/
theorem finrank_hilbOfDim_space (d : M → ℕ) (hd : {a | d a ≠ 0}.Finite) (a : M) :
    Module.finrank ℂ ((hilbOfDim d hd).space a) = d a :=
  finrank_euclideanSpace_fin

/-- The morphism of `Vec†_M` given by a family of matrices. -/
def hilbOfMatrix {d e : M → ℕ} {hd : {a | d a ≠ 0}.Finite} {he : {a | e a ≠ 0}.Finite}
    (A : ∀ a, Matrix (Fin (e a)) (Fin (d a)) ℂ) : hilbOfDim d hd ⟶ hilbOfDim e he :=
  fun a => Matrix.toLpLin 2 2 (A a)

/-- The adjoint of the morphism of a family of matrices is the morphism of the conjugate
transposes. -/
theorem dagger_hilbOfMatrix {d e : M → ℕ} {hd : {a | d a ≠ 0}.Finite} {he : {a | e a ≠ 0}.Finite}
    (A : ∀ a, Matrix (Fin (e a)) (Fin (d a)) ℂ) :
    dagger (hilbOfMatrix (hd := hd) (he := he) A) =
      hilbOfMatrix fun a => (A a).conjTranspose :=
  funext fun a => (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A a)).symm

/-- Morphisms of families of matrices are composed by the matrix product. -/
theorem hilbOfMatrix_comp {d e k : M → ℕ} {hd : {a | d a ≠ 0}.Finite} {he : {a | e a ≠ 0}.Finite}
    {hk : {a | k a ≠ 0}.Finite} (A : ∀ a, Matrix (Fin (e a)) (Fin (d a)) ℂ)
    (B : ∀ a, Matrix (Fin (k a)) (Fin (e a)) ℂ) :
    hilbOfMatrix (hd := hd) (he := he) A ≫ hilbOfMatrix (he := hk) B =
      hilbOfMatrix fun a => B a * A a :=
  funext fun a => (Matrix.toLpLin_mul 2 2 2 (B a) (A a)).symm

/-- Two families of matrices with the same morphism are equal. -/
theorem hilbOfMatrix_injective {d e : M → ℕ} {hd : {a | d a ≠ 0}.Finite}
    {he : {a | e a ≠ 0}.Finite} :
    Function.Injective (hilbOfMatrix (hd := hd) (he := he)) := fun _ _ h =>
  funext fun a => (Matrix.toLpLin 2 2).injective (congrFun h a)

/-- The morphism of the family of identity matrices is the identity. -/
theorem hilbOfMatrix_one {d : M → ℕ} {hd : {a | d a ≠ 0}.Finite} :
    hilbOfMatrix (hd := hd) (he := hd) (fun _ => 1) = 𝟙 (hilbOfDim d hd) :=
  funext fun _ => Matrix.toLpLin_one 2

/-- The morphism of a family of matrices `A` is a unitary isomorphism exactly when every matrix
of the family is unitary: `Aᴴ A = 1` and `A Aᴴ = 1`. -/
theorem isUnitaryIso_hilbOfMatrix_iff {d e : M → ℕ} {hd : {a | d a ≠ 0}.Finite}
    {he : {a | e a ≠ 0}.Finite} (A : ∀ a, Matrix (Fin (e a)) (Fin (d a)) ℂ) :
    (gradedVecCategories.{w, 0} M).1.2.2 (hilbOfMatrix (hd := hd) (he := he) A) ↔
      (∀ a, (A a).conjTranspose * A a = 1) ∧ ∀ a, A a * (A a).conjTranspose = 1 := by
  rw [isUnitaryIso_iff, dagger_hilbOfMatrix, hilbOfMatrix_comp, hilbOfMatrix_comp,
    ← hilbOfMatrix_one, ← hilbOfMatrix_one, hilbOfMatrix_injective.eq_iff,
    hilbOfMatrix_injective.eq_iff, funext_iff, funext_iff]

end Matrices

section Qubit

/-- The qubit `ℂ²` with its standard inner product, an object of `Vec†` of a one-point set. -/
abbrev qubit : HilbFamily.{0, 0} PUnit :=
  hilbOfDim (fun _ => 2) (Set.toFinite _)

/-- The qubit has dimension two. -/
theorem finrank_qubit_space : Module.finrank ℂ (qubit.space PUnit.unit) = 2 :=
  finrank_hilbOfDim_space _ _ _

/-- The endomorphisms of the qubit form a complex vector space of dimension four. -/
theorem finrank_hom_qubit : Module.finrank ℂ (qubit ⟶ qubit) = 4 := by
  rw [HilbFamily.finrank_hom, Finset.univ_unique, Finset.sum_singleton, finrank_hilbOfDim_space]

/-- The endomorphism of the qubit with a given matrix. -/
def qubitMap (A : Matrix (Fin 2) (Fin 2) ℂ) : qubit ⟶ qubit :=
  hilbOfMatrix fun _ => A

/-- The adjoint of the endomorphism of the qubit with matrix `A` has the conjugate transpose of
`A` as its matrix. -/
theorem dagger_qubitMap (A : Matrix (Fin 2) (Fin 2) ℂ) :
    dagger (qubitMap A) = qubitMap A.conjTranspose :=
  dagger_hilbOfMatrix _

/-- Two matrices with the same endomorphism of the qubit are equal. -/
theorem qubitMap_injective : Function.Injective qubitMap := fun _ _ h =>
  congrFun (hilbOfMatrix_injective h) PUnit.unit

/-- Endomorphisms of the qubit compose as their matrices multiply. -/
theorem qubitMap_comp (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitMap A ≫ qubitMap B = qubitMap (B * A) :=
  hilbOfMatrix_comp _ _

/-- The identity matrix gives the identity of the qubit. -/
theorem qubitMap_one : qubitMap 1 = 𝟙 qubit :=
  hilbOfMatrix_one

/-- The adjoint of the raising operator of the qubit is the lowering operator. -/
theorem dagger_qubitMap_raise : dagger (qubitMap !![0, 1; 0, 0]) = qubitMap !![0, 0; 1, 0] := by
  rw [dagger_qubitMap]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- The raising operator of the qubit is not its own adjoint. -/
theorem dagger_qubitMap_raise_ne : dagger (qubitMap !![0, 1; 0, 0]) ≠ qubitMap !![0, 1; 0, 0] := by
  rw [dagger_qubitMap_raise]
  intro h
  have h2 := congrFun (congrFun (qubitMap_injective h) 0) 1
  simp at h2

/-- The adjoint conjugates scalars: the adjoint of `i` times the identity of the qubit is `-i`
times the identity. -/
theorem dagger_I_smul_id : dagger (Complex.I • 𝟙 qubit) = (-Complex.I) • 𝟙 qubit := by
  rw [HilbFamily.dagger_smul, Complex.conj_I, HilbFamily.dagger_id]

/-- An endomorphism of the qubit is a unitary isomorphism exactly when its matrix is unitary. -/
theorem isUnitaryIso_qubitMap_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (gradedVecCategories.{0, 0} PUnit).1.2.2 (qubitMap A) ↔
      A.conjTranspose * A = 1 ∧ A * A.conjTranspose = 1 :=
  (isUnitaryIso_hilbOfMatrix_iff _).trans
    ⟨fun h => ⟨h.1 PUnit.unit, h.2 PUnit.unit⟩, fun h => ⟨fun _ => h.1, fun _ => h.2⟩⟩

/-- The bit flip of the qubit is a unitary isomorphism. -/
theorem isUnitaryIso_qubitMap_flip :
    (gradedVecCategories.{0, 0} PUnit).1.2.2 (qubitMap !![0, 1; 1, 0]) := by
  rw [isUnitaryIso_qubitMap_iff]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

/-- The phase gate `diag(1, i)` of the qubit is a unitary isomorphism. -/
theorem isUnitaryIso_qubitMap_phase :
    (gradedVecCategories.{0, 0} PUnit).1.2.2 (qubitMap !![1, 0; 0, Complex.I]) := by
  rw [isUnitaryIso_qubitMap_iff]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

/-- The endomorphism `diag(2, 1)` of the qubit is an isomorphism. -/
theorem isIso_qubitMap_two : IsIso (qubitMap !![2, 0; 0, 1]) := by
  refine ⟨qubitMap !![2⁻¹, 0; 0, 1], ?_, ?_⟩ <;>
  · rw [qubitMap_comp, ← qubitMap_one]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The isomorphism `diag(2, 1)` of the qubit is not a unitary isomorphism. -/
theorem not_isUnitaryIso_qubitMap_two :
    ¬ (gradedVecCategories.{0, 0} PUnit).1.2.2 (qubitMap !![2, 0; 0, 1]) := by
  rw [isUnitaryIso_qubitMap_iff]
  rintro ⟨h, -⟩
  have h2 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at h2
  rw [map_ofNat] at h2
  norm_num at h2

/-- The line `ℂ`, an object of `Vec†` of a one-point set. -/
abbrev line : HilbFamily.{0, 0} PUnit :=
  hilbOfDim (fun _ => 1) (Set.toFinite _)

/-- The inclusion of the line in the qubit as the first coordinate. -/
def lineToQubit : line ⟶ qubit :=
  hilbOfMatrix fun _ => !![1; 0]

/-- The inclusion of the line in the qubit is an isometry: its adjoint is a left inverse. -/
theorem lineToQubit_comp_dagger : lineToQubit ≫ dagger lineToQubit = 𝟙 line := by
  rw [lineToQubit, dagger_hilbOfMatrix, hilbOfMatrix_comp, ← hilbOfMatrix_one]
  refine congrArg hilbOfMatrix (funext fun _ => ?_)
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

/-- The inclusion of the line in the qubit is not a unitary isomorphism, although its adjoint is
a left inverse. -/
theorem not_isUnitaryIso_lineToQubit :
    ¬ (gradedVecCategories.{0, 0} PUnit).1.2.2 lineToQubit := by
  rw [lineToQubit, isUnitaryIso_hilbOfMatrix_iff]
  rintro ⟨-, h⟩
  have h2 := congrFun (congrFun (h PUnit.unit) 1) 1
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply] at h2

end Qubit

section Support

/-- The object of `Vec†` of the natural numbers with the spaces `ℂ³`, `ℂ²`, `ℂ` at `0`,
`1`, `2` and the zero space at every other index. -/
abbrev stair : HilbFamily.{0, 0} ℕ :=
  hilbOfDim (fun n => 3 - n) ((Set.finite_Iio 3).subset fun n hn => by
    have h : 3 - n ≠ 0 := hn
    exact Set.mem_Iio.2 (by omega))

/-- The space of `stair` at `n` has dimension `3 - n`. -/
theorem finrank_stair_space (n : ℕ) : Module.finrank ℂ (stair.space n) = 3 - n :=
  finrank_hilbOfDim_space _ _ _

/-- The space of `stair` at `n` is non-zero exactly for `n < 3`. -/
theorem nontrivial_stair_space_iff (n : ℕ) : Nontrivial (stair.space n) ↔ n < 3 := by
  rw [← Module.finrank_pos_iff (R := ℂ), finrank_stair_space]
  omega

/-- No object of `Vec†` of the natural numbers has a non-zero space at every index. -/
theorem not_exists_hilbFamily_forall_nontrivial :
    ¬ ∃ X : HilbFamily.{0, 0} ℕ, ∀ a, Nontrivial (X.space a) := by
  rintro ⟨X, hX⟩
  have h : {a | Nontrivial (X.space a)} = Set.univ := Set.eq_univ_of_forall hX
  exact Set.infinite_univ (h ▸ X.2.2.2.2)

/-- The family of zero spaces is an object of `Vec†` of the natural numbers. -/
theorem exists_hilbFamily_forall_subsingleton :
    ∃ X : HilbFamily.{0, 0} ℕ, ∀ a, Subsingleton (X.space a) :=
  ⟨hilbOfDim (fun _ => 0) (by simp), fun _ =>
    not_nontrivial_iff_subsingleton.1 fun h => (nontrivial_euclideanSpace_iff 0).1 h rfl⟩

/-- A space of infinite dimension, such as the finitely supported sequences, is not the space of
an object of `Vec†` of a one-point set. -/
theorem not_exists_hilbFamily_space_linearEquiv_finsupp :
    ¬ ∃ X : HilbFamily.{0, 0} PUnit, Nonempty (X.space PUnit.unit ≃ₗ[ℂ] (ℕ →₀ ℂ)) := by
  rintro ⟨X, ⟨e⟩⟩
  have h : FiniteDimensional ℂ (ℕ →₀ ℂ) := e.finiteDimensional
  exact Module.not_finite_of_infinite_basis (Finsupp.basisSingleOne (R := ℂ) (ι := ℕ)) h

end Support

section Vec

variable {M : Type w} {X Y Z : VecFamily.{w, v} M}

/-- Morphisms of `Vec_M` are composed index by index. -/
theorem VecFamily.comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (a : M) : (f ≫ g) a = g a ∘ₗ f a :=
  rfl

/-- The identity of an object of `Vec_M` is the family of the identity maps. -/
theorem VecFamily.id_apply (a : M) : (𝟙 X : X ⟶ X) a = LinearMap.id :=
  rfl

/-- The vector space structure on the morphisms of `Vec_M` is index by index. -/
theorem VecFamily.smul_add_apply (c : ℂ) (f g : X ⟶ Y) (a : M) :
    (c • f + g) a = c • f a + g a :=
  rfl

/-- Every space of an object of `Vec_M` has finite dimension. -/
theorem VecFamily.finiteDimensional_space (X : VecFamily.{w, v} M) (a : M) :
    FiniteDimensional ℂ (X.space a) :=
  X.2.2.2.1 a

/-- The spaces of an object of `Vec_M` are zero at all but finitely many indices. -/
theorem VecFamily.finite_setOf_nontrivial_space (X : VecFamily.{w, v} M) :
    {a | Nontrivial (X.space a)}.Finite :=
  X.2.2.2.2

/-- The dimension of the space of morphisms between two objects of `Vec_M`, for finite `M`. -/
theorem VecFamily.finrank_hom [Fintype M] (X Y : VecFamily.{w, v} M) :
    Module.finrank ℂ (X ⟶ Y) =
      ∑ a, Module.finrank ℂ (X.space a) * Module.finrank ℂ (Y.space a) := by
  have hX := VecFamily.finiteDimensional_space X
  have hY := VecFamily.finiteDimensional_space Y
  change Module.finrank ℂ (∀ a, X.space a →ₗ[ℂ] Y.space a) = _
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun a _ => Module.finrank_linearMap ℂ ℂ (X.space a) (Y.space a)

/-- The family of the standard vector spaces `ℂ^{d a}`, for a function `d` that vanishes
at all but finitely many indices. -/
def vecOfDim (d : M → ℕ) (hd : {a | d a ≠ 0}.Finite) : VecFamily.{w, 0} M :=
  ⟨fun a => Fin (d a) → ℂ, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, hd.subset fun a ha => by
      have h : 0 < Module.finrank ℂ (Fin (d a) → ℂ) := Module.finrank_pos_iff.2 ha
      rw [Module.finrank_fin_fun] at h
      exact Nat.pos_iff_ne_zero.1 h⟩

/-- The dimensions of the family `vecOfDim d`. -/
theorem finrank_vecOfDim_space (d : M → ℕ) (hd : {a | d a ≠ 0}.Finite) (a : M) :
    Module.finrank ℂ ((vecOfDim d hd).space a) = d a :=
  Module.finrank_fin_fun ℂ

/-- No object of `Vec` of the natural numbers has a non-zero space at every index. -/
theorem not_exists_vecFamily_forall_nontrivial :
    ¬ ∃ X : VecFamily.{0, 0} ℕ, ∀ a, Nontrivial (X.space a) := by
  rintro ⟨X, hX⟩
  have h : {a | Nontrivial (X.space a)} = Set.univ := Set.eq_univ_of_forall hX
  exact Set.infinite_univ (h ▸ X.2.2.2.2)

/-- The family of zero spaces is an object of `Vec` of the natural numbers. -/
theorem exists_vecFamily_forall_subsingleton :
    ∃ X : VecFamily.{0, 0} ℕ, ∀ a, Subsingleton (X.space a) :=
  ⟨vecOfDim (fun _ => 0) (by simp), fun _ => show Subsingleton (Fin 0 → ℂ) from inferInstance⟩

/-- A space of infinite dimension, such as the finitely supported sequences, is not the space of
an object of `Vec` of a one-point set. -/
theorem not_exists_vecFamily_space_linearEquiv_finsupp :
    ¬ ∃ X : VecFamily.{0, 0} PUnit, Nonempty (X.space PUnit.unit ≃ₗ[ℂ] (ℕ →₀ ℂ)) := by
  rintro ⟨X, ⟨e⟩⟩
  have hX := VecFamily.finiteDimensional_space X PUnit.unit
  have h : FiniteDimensional ℂ (ℕ →₀ ℂ) := e.finiteDimensional
  exact Module.not_finite_of_infinite_basis (Finsupp.basisSingleOne (R := ℂ) (ι := ℕ)) h

end Vec

section Forget

variable (M : Type w)

/-- The functor from `Vec†_M` to `Vec_M` that forgets the inner products. -/
def forget : HilbFamily.{w, v} M ⥤ VecFamily.{w, v} M where
  obj X := ⟨X.1, fun a => inferInstanceAs (AddCommGroup (X.space a)),
    fun a => inferInstanceAs (Module ℂ (X.space a)), X.2.2.2⟩
  map f := f

variable {M}

/-- Forgetting the inner products does not change the spaces. -/
theorem forget_obj_space (X : HilbFamily.{w, v} M) (a : M) :
    ((forget M).obj X).space a = X.space a :=
  rfl

/-- Forgetting the inner products is a bijection on morphisms: `Vec†_M` and `Vec_M` have the
same families of linear maps. -/
theorem forget_map_bijective (X Y : HilbFamily.{w, v} M) :
    Function.Bijective ((forget M).map : (X ⟶ Y) → ((forget M).obj X ⟶ (forget M).obj Y)) :=
  ⟨fun _ _ h => h, fun g => ⟨g, rfl⟩⟩

/-- Forgetting the inner products is linear on morphisms. -/
theorem forget_map_smul_add {X Y : HilbFamily.{w, v} M} (c : ℂ) (f g : X ⟶ Y) :
    (forget M).map (c • f + g) = c • (forget M).map f + (forget M).map g :=
  rfl

/-- Every object of `Vec_M` is isomorphic to one that comes from `Vec†_M`: every family of
vector spaces of finite dimension carries inner products. -/
theorem exists_forget_obj_iso (V : VecFamily.{w, 0} M) :
    ∃ X : HilbFamily.{w, 0} M, Nonempty ((forget M).obj X ≅ V) := by
  have hV := fun a => VecFamily.finiteDimensional_space V a
  have e : ∀ a, EuclideanSpace ℂ (Fin (Module.finrank ℂ (V.space a))) ≃ₗ[ℂ] V.space a :=
    fun a => LinearEquiv.ofFinrankEq _ _ finrank_euclideanSpace_fin
  refine ⟨⟨fun a => EuclideanSpace ℂ (Fin (Module.finrank ℂ (V.space a))), fun _ => inferInstance,
    fun _ => inferInstance, fun _ => inferInstance,
    V.2.2.2.2.subset fun a ha => (e a).toEquiv.nontrivial_congr.1 ha⟩, ⟨?_⟩⟩
  exact
    { hom := fun a => (e a).toLinearMap
      inv := fun a => (e a).symm.toLinearMap
      hom_inv_id := funext fun a => LinearMap.ext fun x => (e a).symm_apply_apply x
      inv_hom_id := funext fun a => LinearMap.ext fun x => (e a).apply_symm_apply x }

end Forget

end CategoryTheory.GradedVecCategoriesSanity

end
