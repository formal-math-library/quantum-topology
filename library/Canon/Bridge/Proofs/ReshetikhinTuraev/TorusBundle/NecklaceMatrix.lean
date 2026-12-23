import Canon.Bridge.Proofs.ReshetikhinTuraev.TorusBundle.KirbyLoop
import Canon.Bridge.Proofs.ReshetikhinTuraev.TorusBundle.NecklaceLetters
import Canon.Lemmas.TorusBundle.Necklace
import Canon.Other.Proofs.Lemmas.Algebra.CyclicProduct
import Canon.Other.Proofs.Lemmas.Category.Modular.GaussOrder

/-!
# The cycle of clasps as a trace of the modular group

Dualising every second colour exchanges the two clasps all round a necklace, so both necklaces
give one cyclic product of the twists and the two S-matrices.  For a homomorphism from `SL(2, ℤ)`
with the normalised S-matrix and twists at the generators this product is, powers of the two
normalising factors apart, its value at the monodromy of the necklace.

## Main results

* `Canon.claspValue_dualClass_left`, `Canon.claspValue_dualClass_right`
* `Canon.sum_prod_necklace_eq_trace`
-/

noncomputable section

open CategoryTheory MonoidalCategory Matrix
open scoped MatrixGroups

namespace Canon

open BraidLine GrothendieckRing

universe w v u

section Powers

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- An integer power of an invertible diagonal matrix is taken entry by entry. -/
theorem coe_zpow_eq_diagonal {K : Type*} [Field K] {U : GL ι K} {x : ι → K} (hx : ∀ i, x i ≠ 0)
    (hU : (U : Matrix ι ι K) = Matrix.diagonal x) (z : ℤ) :
    ((U ^ z : GL ι K) : Matrix ι ι K) = Matrix.diagonal fun i => x i ^ z := by
  let v : (ι → K)ˣ :=
    ⟨x, fun i => (x i)⁻¹, funext fun i => mul_inv_cancel₀ (hx i),
      funext fun i => inv_mul_cancel₀ (hx i)⟩
  have hv : U = Units.map (Matrix.diagonalRingHom ι K : (ι → K) →* Matrix ι ι K) v :=
    Units.ext hU
  rw [hv, ← map_zpow]
  show Matrix.diagonal ((v ^ z : (ι → K)ˣ) : ι → K) = _
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  have h := congrArg Units.val (map_zpow (Units.map (Pi.evalMonoidHom (fun _ : ι => K) i)) v z)
  rw [Units.val_zpow_eq_zpow_val] at h
  exact h

/-- A list over twice as many places is the list of its pairs. -/
theorem ofFn_two_mul {α : Type*} {m : ℕ} (g : Fin (2 * m) → α) :
    List.ofFn g =
      (List.ofFn fun j : Fin m => [g ⟨2 * j, by omega⟩, g ⟨2 * j + 1, by omega⟩]).flatten := by
  rw [List.ofFn_congr (Nat.mul_comm 2 m) g, List.ofFn_mul]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun j => ?_))
  simp [List.ofFn_succ, Nat.mul_comm]

/-- Scalars come out of a product of matrices. -/
theorem prod_map_smul {α : Type*} (c : α → R) (A : α → Matrix ι ι R) : ∀ l : List α,
    (l.map fun x => c x • A x).prod = (l.map c).prod • (l.map A).prod
  | [] => by simp
  | x :: l => by
    simp only [List.map_cons, List.prod_cons]
    rw [prod_map_smul c A l, smul_mul_assoc, mul_smul_comm, smul_smul]

end Powers

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [IsFiniteSemisimpleSpherical k C]
  [Fintype (SimpleClass C)]

omit [Fintype (SimpleClass C)] in
/-- Dualising the first strand of a clasp exchanges the two clasps. -/
theorem claspValue_dualClass_left (b : Bool) (x y : SimpleClass C) :
    claspValue k SimpleClass.rep b (dualClass k x) y = claspValue k SimpleClass.rep (!b) x y := by
  have h : ∀ x, sMatrixDual k C x y = sMatrix k C (dualClass k x) y := fun x => by
    rw [sMatrixDual_eq_submatrix]; rfl
  cases b
  · rw [Bool.not_false, claspValue_false, claspValue_true, h, dualClass_dualClass]
  · rw [Bool.not_true, claspValue_false, claspValue_true, h]

/-- Dualising the second strand of a clasp exchanges the two clasps. -/
theorem claspValue_dualClass_right (b : Bool) (x y : SimpleClass C) :
    claspValue k SimpleClass.rep b x (dualClass k y) = claspValue k SimpleClass.rep (!b) x y := by
  have hS := IsModularCategory.isUnit_sMatrix (k := k) (C := C)
  rw [← claspValue_dualClass_left b x y]
  cases b
  · simp only [claspValue_false, sMatrixDual_eq_submatrix, Matrix.submatrix_apply, id_eq]
    rw [sMatrix_dualClass_left hS (dualClass k x) y]
  · simp only [claspValue_true]
    rw [sMatrix_dualClass_left hS x y]

variable (k) in
/-- The clasps as a matrix. -/
def claspMatrix (b : Bool) : Matrix (SimpleClass C) (SimpleClass C) k :=
  Matrix.of (claspValue k SimpleClass.rep b)

/-- The two clasps multiply to the dimension. -/
theorem claspMatrix_false_mul_true [DecidableEq (SimpleClass C)] :
    claspMatrix k false * claspMatrix k true =
      sphericalDim k C • (1 : Matrix (SimpleClass C) (SimpleClass C) k) := by
  classical
  have hS := IsModularCategory.isUnit_sMatrix (k := k) (C := C)
  ext x y
  have h : ∀ z, claspMatrix k false x z = sMatrix k C (dualClass k x) z := fun z => by
    show claspValue k SimpleClass.rep false x z = _
    rw [claspValue_false, sMatrixDual_eq_submatrix]
    rfl
  have ht : ∀ z, claspMatrix k true z y = sMatrix k C z y := fun z => claspValue_true z y
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun z _ => congrArg₂ (· * ·) (h z) (ht z),
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  convert sum_sMatrix_mul_sMatrix hS (dualClass k x) y using 2
  · ext; simp
  · rw [dualClass_dualClass]

variable [DecidableEq (SimpleClass C)]

omit [DecidableEq (SimpleClass C)] in
/-- **The necklaces of both signs give the same cyclic product.** -/
theorem sum_prod_necklace_sign (m : ℕ)
    (a : Fin (2 * m + 1 + 1) → ℤ) (b : Bool) :
    ∑ c : Fin (2 * m + 1 + 1) → SimpleClass C, ∏ i, twistScalar k (c i).rep ^ a i *
        claspValue k SimpleClass.rep (necklaceClaspSign b i) (c i) (c (i + 1)) =
      ∑ c : Fin (2 * m + 1 + 1) → SimpleClass C, ∏ i, twistScalar k (c i).rep ^ a i *
        claspValue k SimpleClass.rep (necklaceClaspSign false i) (c i) (c (i + 1)) := by
  cases b
  · rfl
  have hinv : Function.Involutive
      fun (c : Fin (2 * m + 1 + 1) → SimpleClass C) (i : Fin (2 * m + 1 + 1)) =>
        cond (i : ℕ).bodd (dualClass k (c i)) (c i) := fun c => funext fun i => by
    cases h : (i : ℕ).bodd <;> simp [h, dualClass_dualClass]
  refine Fintype.sum_equiv hinv.toPerm _ _ fun c => Finset.prod_congr rfl fun i _ => ?_
  simp only [Function.Involutive.coe_toPerm]
  have hodd : ((i + 1 : Fin (2 * m + 1 + 1)) : ℕ).bodd = !(i : ℕ).bodd := by
    rw [Fin.val_add, Fin.val_one]
    rcases (Nat.lt_or_ge ((i : ℕ) + 1) (2 * m + 1 + 1)) with h | h
    · rw [Nat.mod_eq_of_lt h, Nat.bodd_succ]
    · have : (i : ℕ) = 2 * m + 1 := by omega
      rw [this, Nat.mod_self]
      simp
  rw [hodd]
  unfold necklaceClaspSign
  rcases Bool.eq_false_or_eq_true (i : ℕ).bodd with h | h <;>
    simp [h, claspValue_dualClass_left, claspValue_dualClass_right, twistScalar_dualClass]

/-- **The cycle of clasps is the trace of the monodromy.** -/
theorem sum_prod_necklace_eq_trace {D γ : k} (hD0 : D ≠ 0)
    (hγ0 : γ ≠ 0) (hD : D ^ 2 = sphericalDim k C) {ρ : SL(2, ℤ) →* GL (SimpleClass C) k}
    (hρS : (ρ ModularGroup.S : Matrix (SimpleClass C) (SimpleClass C) k) =
      D⁻¹ • sMatrixDual k C)
    (hρT : (ρ ModularGroup.T : Matrix (SimpleClass C) (SimpleClass C) k) =
      Matrix.diagonal fun s => twistScalar k s.rep / γ)
    (m : ℕ) (a : Fin (2 * (m + 1)) → ℤ) (b : Bool) :
    ∑ c : Fin (2 * m + 1 + 1) → SimpleClass C, ∏ i, twistScalar k (c i).rep ^ a i *
        claspValue k SimpleClass.rep (necklaceClaspSign b i) (c i) (c (i + 1)) =
      γ ^ (∑ i, a i) * D ^ (2 * (m + 1)) *
        (ρ (necklaceWord a) : Matrix (SimpleClass C) (SimpleClass C) k).trace := by
  classical
  rw [sum_prod_necklace_sign m a b]
  set θ : SimpleClass C → k := fun s => twistScalar k s.rep
  set F : Fin (2 * (m + 1)) → Matrix (SimpleClass C) (SimpleClass C) k := fun i =>
    Matrix.diagonal (fun s => θ s ^ a i) * claspMatrix k (necklaceClaspSign false i)
  have hF : ∑ c : Fin (2 * m + 1 + 1) → SimpleClass C, ∏ i, twistScalar k (c i).rep ^ a i *
      claspValue k SimpleClass.rep (necklaceClaspSign false i) (c i) (c (i + 1)) =
        (List.ofFn F).prod.trace := by
    refine Eq.trans ?_ (trace_prod_ofFn_eq_sum (n := 2 * m + 1) F).symm
    simp only [F, Matrix.diagonal_mul, θ]
    rfl
  rw [hF]
  have hT : ∀ z : ℤ, (ρ (ModularGroup.T ^ z) : Matrix (SimpleClass C) (SimpleClass C) k) =
      Matrix.diagonal fun s => (θ s / γ) ^ z := fun z => by
    rw [map_zpow]
    exact coe_zpow_eq_diagonal (fun s => div_ne_zero (twistScalar_ne_zero _) hγ0) hρT z
  have hfalse : claspMatrix k false = sMatrixDual k C := by
    ext x y; exact claspValue_false x y
  have hSinv : (ρ ModularGroup.S⁻¹ : Matrix (SimpleClass C) (SimpleClass C) k) =
      D⁻¹ • claspMatrix k true := by
    rw [map_inv, Matrix.coe_units_inv]
    refine Matrix.inv_eq_right_inv ?_
    rw [hρS, ← hfalse, smul_mul_assoc, mul_smul_comm, claspMatrix_false_mul_true, ← hD,
      smul_smul, smul_smul]
    convert one_smul k (1 : Matrix (SimpleClass C) (SimpleClass C) k) using 2
    field_simp
  have hdiag : ∀ z : ℤ, (Matrix.diagonal fun s => θ s ^ z) =
      γ ^ z • (Matrix.diagonal fun s => (θ s / γ) ^ z) := fun z => by
    rw [← Matrix.diagonal_smul]
    refine congrArg Matrix.diagonal (funext fun s => ?_)
    rw [Pi.smul_apply, smul_eq_mul, div_zpow, mul_div_cancel₀ _ (zpow_ne_zero _ hγ0)]
  let even : Fin (m + 1) → Fin (2 * (m + 1)) := fun j => ⟨2 * j, by omega⟩
  let odd : Fin (m + 1) → Fin (2 * (m + 1)) := fun j => ⟨2 * j + 1, by omega⟩
  set W : Fin (m + 1) → Matrix (SimpleClass C) (SimpleClass C) k := fun j =>
    (ρ (ModularGroup.T ^ a (even j) *
      (ModularGroup.S * ModularGroup.T ^ a (odd j) * ModularGroup.S⁻¹)) :
        Matrix (SimpleClass C) (SimpleClass C) k)
  have hpair : ∀ j, F (even j) * F (odd j) =
      (γ ^ (a (even j) + a (odd j)) * D ^ 2) • W j := fun j => by
    simp only [F, W, even, odd, map_mul, Units.val_mul, hT, hSinv, hρS]
    rw [show necklaceClaspSign false (2 * (j : ℕ)) = false from necklaceClaspSign_two_mul _ _,
      show necklaceClaspSign false (2 * (j : ℕ) + 1) = true from
        necklaceClaspSign_two_mul_add_one _ _, hfalse, hdiag, hdiag]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    congr 1
    rw [zpow_add₀ hγ0]
    field_simp
  have hsum : (List.ofFn fun j => γ ^ (a (even j) + a (odd j)) * D ^ 2).prod =
      γ ^ (∑ i, a i) * D ^ (2 * (m + 1)) := by
    rw [← List.sum_ofFn, ofFn_two_mul a, List.prod_ofFn, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul]
    congr 1
    have : ∀ s : Finset (Fin (m + 1)), ∀ h : Fin (m + 1) → ℤ,
        ∏ j ∈ s, γ ^ h j = γ ^ ∑ j ∈ s, h j := by
      intro s h
      induction s using Finset.induction with
      | empty => simp
      | insert x s hx ih => rw [Finset.prod_insert hx, ih, Finset.sum_insert hx, zpow_add₀ hγ0]
    rw [this]
    congr 1
    rw [List.sum_flatten, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun j _ => by simp [even, odd]
  have hword : (ρ (necklaceWord a) : Matrix (SimpleClass C) (SimpleClass C) k) =
      (List.ofFn W).prod := by
    rw [necklaceWord, map_list_prod,
      ← Units.coeHom_apply, map_list_prod, List.map_map, List.map_ofFn]
    rfl
  rw [ofFn_two_mul F, List.prod_flatten, List.map_ofFn,
    show (List.prod ∘ fun j => [F (even j), F (odd j)]) =
      fun j => (γ ^ (a (even j) + a (odd j)) * D ^ 2) • W j from
      funext fun j => by simp [hpair j],
    List.ofFn_eq_map, prod_map_smul, ← List.ofFn_eq_map, ← List.ofFn_eq_map, hsum, hword,
    Matrix.trace_smul, smul_eq_mul]

end Canon

end
