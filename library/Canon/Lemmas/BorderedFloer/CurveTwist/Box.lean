/-
The twist of type D structures by the bimodule of a Dehn twist of the torus.
-/
import Canon.Lemmas.BorderedFloer.CurveExistence.Reduction
import Canon.Lemmas.BorderedFloer.CurveTwist.Parts

/-!
# The Dehn twist on type D structures

The type DA bimodule of a Dehn twist of the torus has three generators `p`, `q`, `r`, in the
idempotents `(ι₀, ι₀)`, `(ι₁, ι₁)`, `(ι₁, ι₀)`, and the operations
`r → ρ₂ p`, `r (ρ₃) → q`, `p (ρ₁) → ρ₁ q`, `p (ρ₁₂) → ρ₁₂₃ r`, `p (ρ₁₂₃) → ρ₁₂₃ q`,
`p (ρ₃, ρ₂) → ρ₃ r`, `p (ρ₃, ρ₂₃) → ρ₃ q`, `q (ρ₂) → ρ₂₃ r`, `q (ρ₂₃) → ρ₂₃ q`.  Its box product
with a type D structure has one generator for each generator and one more in `ι₁` for each
generator in `ι₀`.  The product is a functor up to homotopy, so it respects homotopy equivalence.

## Main definitions

* `BorderedFloer.CurveTwist.twist`: the box product.
* `BorderedFloer.CurveTwist.twistMap`: the box product with a morphism.

## Main results

* `BorderedFloer.CurveTwist.isHomotopyEquivalent_twist`: invariance.
-/

namespace BorderedFloer.CurveTwist

open Matrix TorusAlgebra CurveClassification

variable {G G' G'' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G'] [Fintype G'']
  [DecidableEq G'']

/-- The generators of the twist: those of the structure and a second copy of those in `ι₀`. -/
abbrev TwistGen (i : G → ZMod 2) : Type _ := G ⊕ {x // i x = 0}

/-- The idempotents of the twist: as before on the first copy, `ι₁` on the second. -/
def twistIdem (i : G → ZMod 2) : TwistGen i → ZMod 2 :=
  Sum.elim i fun _ => 1

/-- The matrix of the twist. -/
def twistδ (N : TypeD G) : Matrix (TwistGen N.idem) (TwistGen N.idem) TorusAlgebra :=
  let I := incl N.idem
  let D := block N.δ
  ofParts (fromBlocks (D 0 0) 0 0 0) (fromBlocks (D 1 1) 0 (I * D 2 3) (I * D 0 0 * Iᵀ))
    (fromBlocks (D 0 1) 0 0 0) (fromBlocks 0 0 I 0)
    (fromBlocks (D 2 3 * D 1 3) (D 2 3 * D 1 2 * Iᵀ) 0 0) 0
    (fromBlocks (D 1 3) (D 1 2 * Iᵀ) 0 0) (fromBlocks (D 0 3) (D 0 2 * Iᵀ) 0 0)

/-- The twist of a morphism. -/
def twistMap (N : TypeD G) (N' : TypeD G') (f : Matrix G G' TorusAlgebra) :
    Matrix (TwistGen N.idem) (TwistGen N'.idem) TorusAlgebra :=
  let I := incl N.idem
  let J := incl N'.idem
  let D := block N.δ
  let D' := block N'.δ
  let F := block f
  ofParts (fromBlocks (F 0 0) 0 0 0) (fromBlocks (F 1 1) 0 (I * F 2 3) (I * F 0 0 * Jᵀ))
    (fromBlocks (F 0 1) 0 0 0) 0
    (fromBlocks (D 2 3 * F 1 3 + F 2 3 * D' 1 3) ((D 2 3 * F 1 2 + F 2 3 * D' 1 2) * Jᵀ) 0 0) 0
    (fromBlocks (F 1 3) (F 1 2 * Jᵀ) 0 0) (fromBlocks (F 0 3) (F 0 2 * Jᵀ) 0 0)

/-- Two times a matrix over the field is zero. -/
theorem add_self_zmod {m n : Type*} (M : Matrix m n (ZMod 2)) : M + M = 0 :=
  Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _

/-- A sum of two matrices over the field vanishes exactly when they are equal. -/
theorem add_eq_zero_zmod {m n : Type*} {M M' : Matrix m n (ZMod 2)} (h : M + M' = 0) : M = M' := by
  rw [← add_zero M, ← add_self_zmod M', ← add_assoc, h, zero_add]

/-- Twice a matrix over the field is zero. -/
theorem two_zsmul_zmod {m n : Type*} (M : Matrix m n (ZMod 2)) : (2 : ℤ) • M = 0 := by
  rw [two_smul, add_self_zmod]

/-- A coefficient in a column side of `ι₀` passes through the inclusion. -/
theorem block_mul_incl {N : TypeD G} {N' : TypeD G'} {f : Matrix G G' TorusAlgebra}
    (hf : N.IsCompatible N' f) {k l : Fin 4} (hl : sideIdem l = 0) :
    block f k l * ((incl N'.idem)ᵀ * incl N'.idem) = block f k l := by
  rw [← Matrix.mul_assoc]
  exact mul_transpose_mul_incl fun x y h => (idem_of_block_ne_zero hf h).2.trans hl

/-- A coefficient in a row side of `ι₀` passes through the inclusion. -/
theorem incl_mul_block {N : TypeD G} {N' : TypeD G'} {f : Matrix G G' TorusAlgebra}
    (hf : N.IsCompatible N' f) {k l : Fin 4} (hk : sideIdem k = 0) :
    (incl N.idem)ᵀ * (incl N.idem * block f k l) = block f k l :=
  transpose_incl_mul_incl_mul fun _ _ h => (idem_of_block_ne_zero hf h).1.trans hk

/-- The same inside a longer product. -/
theorem incl_mul_block_mul {n : Type*} {N : TypeD G} {N' : TypeD G'} {f : Matrix G G' TorusAlgebra}
    (hf : N.IsCompatible N' f) {k l : Fin 4} (hk : sideIdem k = 0) (Z : Matrix G' n (ZMod 2)) :
    (incl N.idem)ᵀ * (incl N.idem * (block f k l * Z)) = block f k l * Z := by
  rw [← Matrix.mul_assoc (incl N.idem), ← Matrix.mul_assoc, incl_mul_block hf hk]

/-- The nonzero entries of the matrix join an index with value `a` to one with value `b`. -/
def IsSupported {m n : Type*} (i : m → ZMod 2) (j : n → ZMod 2) (a b : ZMod 2)
    (M : Matrix m n (ZMod 2)) : Prop :=
  ∀ x y, M x y ≠ 0 → i x = a ∧ j y = b

section Support

variable {l m n : Type*} {h : l → ZMod 2} {i : m → ZMod 2} {j : n → ZMod 2} {a b c d : ZMod 2}

/-- The zero matrix is supported anywhere. -/
theorem IsSupported.zero : IsSupported i j a b (0 : Matrix m n (ZMod 2)) := fun x y h => by
  simp at h

/-- Sums keep the support. -/
theorem IsSupported.add {M M' : Matrix m n (ZMod 2)} (hM : IsSupported i j a b M)
    (hM' : IsSupported i j a b M') : IsSupported i j a b (M + M') := fun x y hne => by
  by_contra hn
  exact hne (by simp [not_not.1 fun h => hn (hM x y h), not_not.1 fun h => hn (hM' x y h)])

/-- A product is supported by the rows of the first and the columns of the second factor. -/
theorem IsSupported.mul [Fintype m] {M : Matrix l m (ZMod 2)} {M' : Matrix m n (ZMod 2)}
    (hM : IsSupported h i a c M) (hM' : IsSupported i j d b M') :
    IsSupported h j a b (M * M') := fun x y hne => by
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨(hM x z (left_ne_zero_of_mul hz)).1, (hM' z y (right_ne_zero_of_mul hz)).2⟩

omit [Fintype G] [DecidableEq G] in
/-- The inclusion runs from the second copy to the generators in `ι₀`. -/
theorem IsSupported.incl [DecidableEq G] {i : G → ZMod 2} :
    IsSupported (fun _ => 1) i 1 0 (incl i) := fun r y h => by
  refine ⟨rfl, ?_⟩
  rw [← not_not.1 fun hn : r.1 ≠ y => h (by simp [CurveTwist.incl, hn])]
  exact r.2

omit [Fintype G] [DecidableEq G] in
/-- The restriction runs from the generators in `ι₀` to the second copy. -/
theorem IsSupported.transpose_incl [DecidableEq G] {i : G → ZMod 2} :
    IsSupported i (fun _ => 1) 0 1 (CurveTwist.incl i)ᵀ := fun x y h =>
  (IsSupported.incl y x h).symm

omit [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G'] in
/-- A block matrix on twisted generators is supported where its blocks are. -/
theorem IsSupported.fromBlocks {i : G → ZMod 2} {j : G' → ZMod 2} {A : Matrix G G' (ZMod 2)}
    {B : Matrix G {y // j y = 0} (ZMod 2)} {C : Matrix {x // i x = 0} G' (ZMod 2)}
    {D : Matrix {x // i x = 0} {y // j y = 0} (ZMod 2)} (hA : IsSupported i j a b A)
    (hB : IsSupported i (fun _ => 1) a b B) (hC : IsSupported (fun _ => 1) j a b C)
    (hD : IsSupported (fun _ => 1) (fun _ => 1) a b D) :
    IsSupported (twistIdem i) (twistIdem j) a b (fromBlocks A B C D) := by
  rintro (x | x) (y | y) h
  exacts [hA x y h, hB x y h, hC x y h, hD x y h]

end Support

omit [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G'] in
/-- Coefficient matrices supported on the idempotents of their sides. -/
theorem isSupported_of_ofParts {i : G → ZMod 2} {j : G' → ZMod 2}
    {E₀ E₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃ : Matrix G G' (ZMod 2)} (h₀ : IsSupported i j 0 0 E₀)
    (h₁ : IsSupported i j 1 1 E₁) (k₁ : IsSupported i j 0 1 A₁) (k₂ : IsSupported i j 1 0 A₂)
    (k₃ : IsSupported i j 0 1 A₃) (k₁₂ : IsSupported i j 0 0 A₁₂) (k₂₃ : IsSupported i j 1 1 A₂₃)
    (k₁₂₃ : IsSupported i j 0 1 A₁₂₃) (k l : Fin 4) :
    IsSupported i j (sideIdem k) (sideIdem l)
      (block (ofParts E₀ E₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃) k l) := by
  rcases lt_or_ge l k with hlt | hle
  · rw [block_eq_zero_of_lt _ hlt]
    exact IsSupported.zero
  fin_cases k <;> fin_cases l <;> first
    | exact absurd hle (by decide)
    | (simpa [sideIdem] using by assumption)

/-- The coefficient matrices of a compatible matrix are supported on the idempotents of their
sides. -/
theorem isSupported_block {N : TypeD G} {N' : TypeD G'} {f : Matrix G G' TorusAlgebra}
    (hf : N.IsCompatible N' f) {k l : Fin 4} :
    IsSupported N.idem N'.idem (sideIdem k) (sideIdem l) (block f k l) := fun _ _ h =>
  idem_of_block_ne_zero hf h

omit [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G'] in
/-- The idempotents act as the identity on matrices supported on their sides. -/
theorem ι_mul_mul_ι_of_isSupported {i : G → ZMod 2} {j : G' → ZMod 2}
    {f : Matrix G G' TorusAlgebra}
    (h : ∀ k l, IsSupported i j (sideIdem k) (sideIdem l) (block f k l)) (x : G) (y : G') :
    ι (i x) * f x y * ι (j y) = f x y :=
  Subtype.ext <| Matrix.ext fun k l => by
    rw [coe_ι_mul_mul_ι_apply]
    split_ifs with hh
    · rfl
    · exact (not_not.1 fun hn => hh ⟨(h k l x y hn).1.symm, (h k l x y hn).2.symm⟩).symm

/-- The twist of a morphism is compatible with the idempotents. -/
theorem twistMap_idem {N : TypeD G} {N' : TypeD G'} {f : Matrix G G' TorusAlgebra}
    (hf : N.IsCompatible N' f) :
    ∀ k l, IsSupported (twistIdem N.idem) (twistIdem N'.idem) (sideIdem k) (sideIdem l)
      (block (twistMap N N' f) k l) := by
  have F : ∀ k l, IsSupported N.idem N'.idem (sideIdem k) (sideIdem l) (block f k l) :=
    fun k l => isSupported_block hf
  have D : ∀ k l, IsSupported N.idem N.idem (sideIdem k) (sideIdem l) (block N.δ k l) :=
    fun k l => isSupported_block isCompatible_δ
  have D' : ∀ k l, IsSupported N'.idem N'.idem (sideIdem k) (sideIdem l) (block N'.δ k l) :=
    fun k l => isSupported_block isCompatible_δ
  have I := IsSupported.incl (i := N.idem)
  have J := IsSupported.transpose_incl (i := N'.idem)
  exact isSupported_of_ofParts
    (.fromBlocks (F 0 0) .zero .zero .zero)
    (.fromBlocks (F 1 1) .zero (I.mul (F 2 3)) ((I.mul (F 0 0)).mul J))
    (.fromBlocks (F 0 1) .zero .zero .zero) .zero
    (.fromBlocks (((D 2 3).mul (F 1 3)).add ((F 2 3).mul (D' 1 3)))
      ((((D 2 3).mul (F 1 2)).add ((F 2 3).mul (D' 1 2))).mul J) .zero .zero)
    .zero (.fromBlocks (F 1 3) ((F 1 2).mul J) .zero .zero)
    (.fromBlocks (F 0 3) ((F 0 2).mul J) .zero .zero)

/-- The matrix of the twist is compatible with its idempotents. -/
theorem twistδ_idem (N : TypeD G) :
    ∀ k l, IsSupported (twistIdem N.idem) (twistIdem N.idem) (sideIdem k) (sideIdem l)
      (block (twistδ N) k l) := by
  have D : ∀ k l, IsSupported N.idem N.idem (sideIdem k) (sideIdem l) (block N.δ k l) :=
    fun k l => isSupported_block isCompatible_δ
  have I := IsSupported.incl (i := N.idem)
  have J := IsSupported.transpose_incl (i := N.idem)
  exact isSupported_of_ofParts
    (.fromBlocks (D 0 0) .zero .zero .zero)
    (.fromBlocks (D 1 1) .zero (I.mul (D 2 3)) ((I.mul (D 0 0)).mul J))
    (.fromBlocks (D 0 1) .zero .zero .zero) (.fromBlocks .zero .zero I .zero)
    (.fromBlocks ((D 2 3).mul (D 1 3)) (((D 2 3).mul (D 1 2)).mul J) .zero .zero)
    .zero (.fromBlocks (D 1 3) ((D 1 2).mul J) .zero .zero)
    (.fromBlocks (D 0 3) ((D 0 2).mul J) .zero .zero)

/-- The relations that the square of the matrix of a structure vanishes, on coefficient
matrices. -/
theorem block_δ_relations (N : TypeD G) :
    let D := block N.δ
    D 0 0 * D 0 0 = 0 ∧ D 1 1 * D 1 1 = 0 ∧ D 0 0 * D 0 1 = D 0 1 * D 1 1 ∧
      D 1 1 * D 1 2 = D 1 2 * D 0 0 ∧ D 0 0 * D 2 3 = D 2 3 * D 1 1 ∧
      D 0 0 * D 0 2 + D 0 1 * D 1 2 = D 0 2 * D 0 0 ∧
      D 1 1 * D 1 3 + D 1 2 * D 2 3 = D 1 3 * D 1 1 ∧
      D 0 0 * D 0 3 + D 0 1 * D 1 3 + D 0 2 * D 2 3 = D 0 3 * D 1 1 := by
  have h : ∀ k l, block (N.δ * N.δ) k l = 0 := fun k l => by rw [N.δ_mul_δ, block_zero]
  refine ⟨(block_mul_00 _ _).symm.trans (h 0 0), (block_mul_11 _ _).symm.trans (h 1 1),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact add_eq_zero_zmod ((block_mul_01 _ _).symm.trans (h 0 1))
  · exact add_eq_zero_zmod ((block_mul_12 _ _).symm.trans (h 1 2))
  · exact add_eq_zero_zmod ((block_mul_23 _ _).symm.trans (h 2 3))
  · exact add_eq_zero_zmod ((block_mul_02 _ _).symm.trans (h 0 2))
  · exact add_eq_zero_zmod ((block_mul_13 _ _).symm.trans (h 1 3))
  · exact add_eq_zero_zmod ((block_mul_03 _ _).symm.trans (h 0 3))

variable {N : TypeD G} {N' : TypeD G'} {N'' : TypeD G''}

/-- The boundary of a twisted morphism is the twist of the boundary. -/
theorem twistMap_boundary {f : Matrix G G' TorusAlgebra} (hf : N.IsCompatible N' f) :
    twistδ N * twistMap N N' f + twistMap N N' f * twistδ N' =
      twistMap N N' (N.δ * f + f * N'.δ) := by
  have i₁ := fun {k l} => incl_mul_block (k := k) (l := l) hf
  have i₃ := fun {k l} => incl_mul_block (k := k) (l := l) (isCompatible_δ (N := N'))
  have s0 : sideIdem 0 = 0 := rfl
  have s2 : sideIdem 2 = 0 := rfl
  have m₁ := fun {k l} => block_mul_incl (k := k) (l := l) hf
  obtain ⟨-, -, -, -, hA, -, -, -⟩ := block_δ_relations N
  obtain ⟨-, -, -, hC, -, -, hB, -⟩ := block_δ_relations N'
  have hA₁ := fun Z : Matrix G G' (ZMod 2) => congrArg (· * Z) hA
  have hA₂ := fun Z : Matrix G {y // N'.idem y = 0} (ZMod 2) => congrArg (· * Z) hA
  have hC' := fun Z : Matrix G' {y // N'.idem y = 0} (ZMod 2) => congrArg (· * Z) hC.symm
  simp only [Matrix.mul_assoc] at hA₁ hA₂ hC'
  refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [block_add, block_mul_00, block_mul_11, block_mul_01, block_mul_12, block_mul_23,
      block_mul_02, block_mul_13, block_mul_03, twistδ, twistMap, block_ofParts_00,
      block_ofParts_11, block_ofParts_01, block_ofParts_12, block_ofParts_23, block_ofParts_02,
      block_ofParts_13, block_ofParts_03, fromBlocks_multiply, fromBlocks_add, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_assoc,
      i₁ s2, i₃ s2, incl_mul_block_mul hf s0, incl_mul_block_mul isCompatible_δ s0, m₁ s0, hA₁,
      hA₂, hB.symm, hC',
      add_self_zmod, fromBlocks_inj, fromBlocks_zero, true_and, and_true, and_self] <;>
    (repeat' apply And.intro) <;> abel_nf <;>
    simp only [two_zsmul_zmod, add_zero, zero_add]

/-- The twist of the identity is the identity. -/
theorem twistMap_idMatrix (N : TypeD G) :
    twistMap N N N.idMatrix = Matrix.diagonal fun u => ι (twistIdem N.idem u) := by
  have hz : ∀ k l, k ≠ l → block N.idMatrix k l = 0 := fun k l hkl => Matrix.ext fun x y => by
    by_cases h : x = y
    · subst h; simp [block, TypeD.idMatrix, coe_ι_apply, hkl]
    · simp [block, TypeD.idMatrix, Matrix.diagonal_apply_ne _ h]
  have hd : ∀ k, block N.idMatrix k k =
      Matrix.diagonal fun x => if sideIdem k = N.idem x then (1 : ZMod 2) else 0 := fun k =>
    Matrix.ext fun x y => by
      by_cases h : x = y
      · subst h; simp [block, TypeD.idMatrix, coe_ι_apply]
      · simp [block, TypeD.idMatrix, Matrix.diagonal_apply_ne _ h]
  have hD : ∀ k l, block (Matrix.diagonal fun u => ι (twistIdem N.idem u)) k l =
      Matrix.diagonal fun u => if k = l ∧ sideIdem k = twistIdem N.idem u then 1 else 0 := fun k l =>
    Matrix.ext fun x y => by
      by_cases h : x = y
      · subst h; simp [block, coe_ι_apply]
      · simp [block, Matrix.diagonal_apply_ne _ h]
  refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp (disch := decide) only [twistMap, block_ofParts_00, block_ofParts_11, block_ofParts_01,
      block_ofParts_12, block_ofParts_23, block_ofParts_02, block_ofParts_13, block_ofParts_03, hD,
      hz, Matrix.mul_zero, Matrix.zero_mul, add_zero, hd] <;>
    ext (x | x) (y | y) <;>
    simp [fromBlocks, twistIdem, Matrix.diagonal_apply, incl, Matrix.mul_apply, sideIdem,
      Subtype.ext_iff] <;>
    (try split_ifs) <;> (try simp_all) <;> exact fun h _ => h y.2.symm

/-- The matrix of the twist squares to zero. -/
theorem twistδ_mul_twistδ (N : TypeD G) : twistδ N * twistδ N = 0 := by
  have hf := isCompatible_δ (N := N)
  have i := fun {k l} => incl_mul_block (k := k) (l := l) hf
  have m := fun {k l} => block_mul_incl (k := k) (l := l) hf
  have s0 : sideIdem 0 = 0 := rfl
  have s2 : sideIdem 2 = 0 := rfl
  obtain ⟨h00, h11, h01, h12, h23, h02, h13, h03⟩ := block_δ_relations N
  have t00 := fun Z : Matrix G {y // N.idem y = 0} (ZMod 2) => congrArg (· * Z) h00
  have t23 := fun Z : Matrix G {y // N.idem y = 0} (ZMod 2) => congrArg (· * Z) h23
  have t23' := fun Z : Matrix G G (ZMod 2) => congrArg (· * Z) h23
  have t12 := fun Z : Matrix G {y // N.idem y = 0} (ZMod 2) => congrArg (· * Z) h12.symm
  have t02 := fun Z : Matrix G {y // N.idem y = 0} (ZMod 2) => congrArg (· * Z) h02.symm
  simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.zero_mul] at t00 t23 t23' t12 t02
  refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [block_zero, block_mul_00, block_mul_11, block_mul_01, block_mul_12, block_mul_23,
      block_mul_02, block_mul_13, block_mul_03, twistδ, block_ofParts_00, block_ofParts_11,
      block_ofParts_01, block_ofParts_12, block_ofParts_23, block_ofParts_02, block_ofParts_13,
      block_ofParts_03, fromBlocks_multiply, fromBlocks_add, Matrix.mul_add, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.mul_assoc, i s2,
      incl_mul_block_mul hf s0, m s0, h00, h11, h01, h23, h13.symm, h03.symm, t00, t23, t23', t12,
      t02, add_self_zmod, fromBlocks_zero] <;>
    (rw [← fromBlocks_zero, fromBlocks_inj]; refine ⟨?_, ?_, ?_, ?_⟩) <;> (try abel_nf) <;>
    simp only [two_zsmul_zmod, add_zero]

/-- The box product with the twist bimodule. -/
def twist (N : TypeD G) : TypeD (TwistGen N.idem) where
  idem := twistIdem N.idem
  δ := twistδ N
  idem_mul_δ_mul_idem := ι_mul_mul_ι_of_isSupported (twistδ_idem N)
  δ_mul_δ := twistδ_mul_twistδ N

/-- The homotopy between the twist of a composite and the composite of the twists. -/
def twistHomotopy (N : TypeD G) (N'' : TypeD G'') (f : Matrix G G' TorusAlgebra)
    (g : Matrix G' G'' TorusAlgebra) :
    Matrix (TwistGen N.idem) (TwistGen N''.idem) TorusAlgebra :=
  ofParts 0 0 0 0
    (fromBlocks (block f 2 3 * block g 1 3) (block f 2 3 * block g 1 2 * (incl N''.idem)ᵀ) 0 0) 0 0 0

/-- The homotopy is compatible with the idempotents. -/
theorem twistHomotopy_idem {f : Matrix G G' TorusAlgebra} {g : Matrix G' G'' TorusAlgebra}
    (hf : N.IsCompatible N' f) (hg : N'.IsCompatible N'' g) :
    (twist N).IsCompatible (twist N'') (twistHomotopy N N'' f g) :=
  ι_mul_mul_ι_of_isSupported (i := twistIdem N.idem) (j := twistIdem N''.idem)
    (isSupported_of_ofParts .zero .zero .zero .zero
      (.fromBlocks ((isSupported_block hf).mul (isSupported_block hg))
        (((isSupported_block hf).mul (isSupported_block hg)).mul .transpose_incl) .zero .zero)
      .zero .zero .zero)

/-- A twisted morphism is compatible with the idempotents. -/
theorem isCompatible_twistMap {f : Matrix G G' TorusAlgebra} (hf : N.IsCompatible N' f) :
    (twist N).IsCompatible (twist N') (twistMap N N' f) :=
  ι_mul_mul_ι_of_isSupported (i := twistIdem N.idem) (j := twistIdem N'.idem) (twistMap_idem hf)

/-- The twist respects composition of chain maps up to homotopy. -/
theorem twistMap_mul {f : Matrix G G' TorusAlgebra} {g : Matrix G' G'' TorusAlgebra}
    (hg : N'.IsCompatible N'' g) (hdf : N.δ * f = f * N'.δ)
    (hdg : N'.δ * g = g * N''.δ) :
    twistMap N N' f * twistMap N' N'' g = twistMap N N'' (f * g) +
      (twistδ N * twistHomotopy N N'' f g + twistHomotopy N N'' f g * twistδ N'') := by
  have s0 : sideIdem 0 = 0 := rfl
  have s2 : sideIdem 2 = 0 := rfl
  have i₃ := fun {k l} => incl_mul_block (k := k) (l := l) hg
  have i₄ := fun {k l} => incl_mul_block (k := k) (l := l) (isCompatible_δ (N := N''))
  -- the two relations of chain maps that enter
  have e₁ := congrArg (fun h => block h 2 3) hdf
  have e₂ := congrArg (fun h => block h 1 3) hdg
  have e₃ := congrArg (fun h => block h 1 2) hdg
  simp only [block_mul_23, block_mul_13, block_mul_12] at e₁ e₂ e₃
  have key₁ : block N.δ 0 0 * block f 2 3 =
      block f 0 0 * block N'.δ 2 3 + block f 2 3 * block N'.δ 1 1 + block N.δ 2 3 * block f 1 1 := by
    rw [← e₁, add_assoc, add_self_zmod, add_zero]
  have key₂ : block N'.δ 1 3 * block g 1 1 =
      block g 1 1 * block N''.δ 1 3 + block g 1 2 * block N''.δ 2 3 + block g 1 3 * block N''.δ 1 1 +
        (block N'.δ 1 1 * block g 1 3 + block N'.δ 1 2 * block g 2 3) := by
    rw [← e₂]
    abel_nf
    simp only [two_zsmul_zmod, zero_add]
  have key₃ : block N'.δ 1 2 * block g 0 0 =
      block g 1 1 * block N''.δ 1 2 + block g 1 2 * block N''.δ 0 0 +
        block N'.δ 1 1 * block g 1 2 := by
    rw [← e₃]
    abel_nf
    simp only [two_zsmul_zmod, zero_add]
  have t₁ := fun Z : Matrix G' {y // N''.idem y = 0} (ZMod 2) => congrArg (· * Z) key₁
  have t₁' := fun Z : Matrix G' G'' (ZMod 2) => congrArg (· * Z) key₁
  have t₃ := fun Z : Matrix G'' {y // N''.idem y = 0} (ZMod 2) => congrArg (· * Z) key₃
  simp only [Matrix.mul_assoc, Matrix.add_mul] at t₁ t₁' t₃
  refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [block_add, block_mul_00, block_mul_11, block_mul_01, block_mul_12, block_mul_23,
      block_mul_02, block_mul_13, block_mul_03, twistδ, twistMap, twistHomotopy, block_ofParts_00,
      block_ofParts_11, block_ofParts_01, block_ofParts_12, block_ofParts_23, block_ofParts_02,
      block_ofParts_13, block_ofParts_03, fromBlocks_multiply, fromBlocks_add, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_assoc,
      i₃ s2, i₄ s2, incl_mul_block_mul hg s0,
      incl_mul_block_mul isCompatible_δ s0, t₁, t₁', key₂, t₃, fromBlocks_inj,
      true_and, and_true, and_self] <;>
    (repeat' apply And.intro) <;> (try abel_nf) <;>
    simp only [two_zsmul_zmod, add_zero, zero_add]

/-- Twisting a pair of inverse chain maps up to homotopy gives one again. -/
theorem twistMap_mul_eq {f : Matrix G G' TorusAlgebra} {g : Matrix G' G TorusAlgebra}
    {h : Matrix G G TorusAlgebra} (hg : N'.IsCompatible N g)
    (hh : N.IsCompatible N h) (hdf : N.δ * f = f * N'.δ) (hdg : N'.δ * g = g * N.δ)
    (hfg : f * g = N.idMatrix + N.δ * h + h * N.δ) :
    twistMap N N' f * twistMap N' N g = (twist N).idMatrix +
      (twist N).δ * (twistMap N N h + twistHomotopy N N f g) +
        (twistMap N N h + twistHomotopy N N f g) * (twist N).δ := by
  have hadd : twistMap N N (N.idMatrix + (N.δ * h + h * N.δ)) =
      twistMap N N N.idMatrix + twistMap N N (N.δ * h + h * N.δ) := by
    refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [block_add, twistMap, block_ofParts_00, block_ofParts_11, block_ofParts_01,
        block_ofParts_12, block_ofParts_23, block_ofParts_02, block_ofParts_13, block_ofParts_03,
        fromBlocks_add, Matrix.mul_add, Matrix.add_mul, add_zero, fromBlocks_inj, and_self] <;>
      (repeat' apply And.intro) <;> first | trivial | abel
  rw [twistMap_mul hg hdf hdg, hfg, add_assoc N.idMatrix, hadd, twistMap_idMatrix,
    ← twistMap_boundary hh]
  show Matrix.diagonal (fun u => ι (twistIdem N.idem u)) + _ + _ = _
  simp only [TypeD.idMatrix, twist, Matrix.mul_add, Matrix.add_mul]
  abel

/-- **The twist respects homotopy equivalence.** -/
theorem isHomotopyEquivalent_twist (h : N.IsHomotopyEquivalent N') :
    (twist N).IsHomotopyEquivalent (twist N') := by
  obtain ⟨f, g, l, k, hf, hg, hl, hk, h₁, h₂, h₃, h₄⟩ := h
  have df := CurveExistence.eq_of_add_eq_zero h₁
  have dg := CurveExistence.eq_of_add_eq_zero h₂
  refine ⟨twistMap N N' f, twistMap N' N g, twistMap N N l + twistHomotopy N N f g,
    twistMap N' N' k + twistHomotopy N' N' g f, isCompatible_twistMap hf, isCompatible_twistMap hg,
    isCompatible_add (isCompatible_twistMap hl) (twistHomotopy_idem hf hg),
    isCompatible_add (isCompatible_twistMap hk) (twistHomotopy_idem hg hf), ?_, ?_,
    twistMap_mul_eq hg hl df dg h₃, twistMap_mul_eq hf hk dg df h₄⟩
  all_goals
    show twistδ _ * _ + _ * twistδ _ = 0
    rw [twistMap_boundary (by assumption), ‹_ + _ = (0 : Matrix _ _ TorusAlgebra)›]
    refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [twistMap, fromBlocks_zero]

end BorderedFloer.CurveTwist
