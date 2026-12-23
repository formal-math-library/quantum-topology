import Canon.ChainFactorization.AInfinityDGModule
import Canon.Lemmas.ChainFactorization.ComplexMultiplication

/-!
# Tests for A∞ modules over differential graded algebras

* The operation with one input from the algebra satisfies the Leibniz rule.
* The operation with two inputs is a homotopy between the two ways of acting with two elements.
* Every differential graded algebra is an A∞ module over itself, with no higher operations.
* On a complex concentrated in degree zero all operations with two or more inputs vanish.
* Over the ground ring, a degree-one endomorphism of square zero is the operation with two inputs
  of a module in which scalars act as themselves; this fixes the signs with three inputs.
* Where the differentials vanish the operation with two inputs is a Hochschild cocycle, and over the
  ground ring the one with three inputs is its square.
* Over the ground ring the operations on units satisfy an equation for every number of inputs.
* An action that is associative up to a homotopy need not come from an A∞ module.
-/

noncomputable section

open CategoryTheory MonoidalCategory DirectSum

universe u

namespace ChainFactorization.AInfinityDGModuleSanity

variable {R : Type u} [CommRing R]

/-- A homogeneous element in the graded module. -/
abbrev hom' (X : ChainComplex (ModuleCat.{u} R) ℕ) (p : ℕ) (x : X.X p) : totalModule X :=
  DirectSum.lof R ℕ (fun n => X.X n) p x

/-- The differential on homogeneous elements. -/
theorem totalD_lof (X : ChainComplex (ModuleCat.{u} R) ℕ) (p : ℕ) (x : X.X p) :
    totalD X (hom' X p x) = hom' X (p - 1) ((X.d p (p - 1)).hom x) := by
  simp [totalD, hom']

/-- The product on homogeneous elements. -/
theorem totalMul_lof (A : Mon (ChainComplex (ModuleCat.{u} R) ℕ)) (p q : ℕ) (x : A.X.X p)
    (y : A.X.X q) :
    totalMul A (hom' A.X p x) (hom' A.X q y) =
      hom' A.X (p + q) (degreeMul (MonObj.mul (X := A.X)) rfl x y) := by
  simp [totalMul, hom', degreeMul]

/-- A product read in an equal degree. -/
theorem lof_degreeMul {X : ChainComplex (ModuleCat.{u} R) ℕ} (μ : X ⊗ X ⟶ X) {p q m : ℕ}
    (h : p + q = m) (x : X.X p) (y : X.X q) :
    hom' X (p + q) (degreeMul μ rfl x y) = hom' X m (degreeMul μ h x y) := by
  subst h; rfl

/-- The differential squares to zero. -/
theorem totalD_totalD (X : ChainComplex (ModuleCat.{u} R) ℕ) (y : totalModule X) :
    totalD X (totalD X y) = 0 := by
  suffices e : totalD X ∘ₗ totalD X = 0 from congr($e y)
  refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun x => ?_
  show totalD X (totalD X (hom' X p x)) = 0
  rw [totalD_lof, totalD_lof]
  show hom' X _ ((X.d p (p - 1) ≫ X.d (p - 1) (p - 1 - 1)).hom x) = 0
  rw [X.d_comp_d]
  simp

/-- The Leibniz rule of the product. -/
theorem totalD_totalMul (A : Mon (ChainComplex (ModuleCat.{u} R) ℕ)) (p : ℕ) (x : A.X.X p)
    (y : totalModule A.X) :
    totalD A.X (totalMul A (hom' A.X p x) y) =
      totalMul A (totalD A.X (hom' A.X p x)) y +
        (-1 : R) ^ p • totalMul A (hom' A.X p x) (totalD A.X y) := by
  suffices e : totalD A.X ∘ₗ totalMul A (hom' A.X p x) =
      totalMul A (totalD A.X (hom' A.X p x)) +
        (-1 : R) ^ p • totalMul A (hom' A.X p x) ∘ₗ totalD A.X from congr($e y)
  refine DirectSum.linearMap_ext R fun q => LinearMap.ext fun z => ?_
  show totalD A.X (totalMul A (hom' A.X p x) (hom' A.X q z)) =
    totalMul A (totalD A.X (hom' A.X p x)) (hom' A.X q z) +
      (-1 : R) ^ p • totalMul A (hom' A.X p x) (totalD A.X (hom' A.X q z))
  rw [totalMul_lof, totalD_lof, totalD_lof, totalD_lof, totalMul_lof, totalMul_lof]
  have hz : ∀ r (w : A.X.X r), r = 0 → (A.X.d r (r - 1)).hom w = 0 := by
    rintro r w rfl
    rw [A.X.shape 0 (0 - 1) (by simp)]
    rfl
  rcases Nat.eq_zero_or_pos (p + q) with h0 | h0
  · rw [hz p x (by omega), hz q z (by omega)]
    rw [hz _ _ h0]
    simp [hom', degreeMul]
  · rw [degreeMul_leibniz (m := p + q - 1) _ rfl (by omega)]
    simp only [hom', map_add, map_smul]
    congr 1
    · by_cases hp : p = 0
      · rw [dif_neg (by omega), hz p x hp]
        simp [degreeMul]
      · rw [dif_pos (by omega : p - 1 + q = p + q - 1)]
        exact (lof_degreeMul _ _ _ _).symm
    · congr 1
      by_cases hq : q = 0
      · rw [dif_neg (by omega), hz q z hq]
        simp [degreeMul]
      · rw [dif_pos (by omega : p + (q - 1) = p + q - 1)]
        exact (lof_degreeMul _ _ _ _).symm

/-- The operation with one input from the algebra is a chain map. -/
theorem action_leibniz : ∀ {R : Type} [CommRing R] {A : Mon (ChainComplex (ModuleCat.{0} R) ℕ)}
    {B : ChainComplex (ModuleCat.{0} R) ℕ} (M : AInfinityModule A B) (p : ℕ) (x : A.X.X p)
    (y : totalModule B),
    totalD B (M.op 1 ![hom' A.X p x] y) =
      M.op 1 ![totalD A.X (hom' A.X p x)] y +
        (-1 : R) ^ p • M.op 1 ![hom' A.X p x] (totalD B y) := by
  intro R _ A B M p x y
  have h := M.relation 0 ![p] ![hom' A.X p x]
    (fun i => by fin_cases i; exact LinearMap.mem_range_self _ x) y
  have e0 : ∀ v : Fin 0 → totalModule A.X, M.op 0 v = totalD B := fun v => by
    rw [Subsingleton.elim v Fin.elim0, M.op_zero]
  have h1 : ∀ a : totalModule A.X, (fun _ : Fin 1 => a) = ![a] := fun a => funext fun i => by
    fin_cases i; rfl
  have h2 : ∀ a z : totalModule A.X, Function.update ![a] 0 z = ![z] := fun a z =>
    funext fun i => by fin_cases i; simp
  simp [Fin.sum_univ_succ, e0] at h
  simp only [h1, h2] at h
  simp [pow_add] at h
  rw [← sub_eq_zero, ← h]
  module

/-- The operations of the regular module. -/
def regularOp (A : Mon (ChainComplex (ModuleCat.{u} R) ℕ)) : ∀ j : ℕ,
    MultilinearMap R (fun _ : Fin j => totalModule A.X)
      (totalModule A.X →ₗ[R] totalModule A.X)
  | 0 => MultilinearMap.constOfIsEmpty R _ (totalD A.X)
  | 1 => MultilinearMap.ofSubsingleton R (totalModule A.X)
      (totalModule A.X →ₗ[R] totalModule A.X) (0 : Fin 1) (totalMul A)
  | _ + 2 => 0

/-- The action of one element in the regular module. -/
theorem regularOp_one (A : Mon (ChainComplex (ModuleCat.{u} R) ℕ))
    (v : Fin 1 → totalModule A.X) : regularOp A 1 v = totalMul A (v 0) := rfl

/-- The product is associative on the graded module. -/
theorem totalMul_assoc (A : Mon (ChainComplex (ModuleCat.{u} R) ℕ)) (p q : ℕ) (x : A.X.X p)
    (y : A.X.X q) (z : totalModule A.X) :
    totalMul A (totalMul A (hom' A.X p x) (hom' A.X q y)) z =
      totalMul A (hom' A.X p x) (totalMul A (hom' A.X q y) z) := by
  suffices e : totalMul A (totalMul A (hom' A.X p x) (hom' A.X q y)) =
      totalMul A (hom' A.X p x) ∘ₗ totalMul A (hom' A.X q y) from congr($e z)
  refine DirectSum.linearMap_ext R fun r => LinearMap.ext fun w => ?_
  show totalMul A (totalMul A (hom' A.X p x) (hom' A.X q y)) (hom' A.X r w) =
    totalMul A (hom' A.X p x) (totalMul A (hom' A.X q y) (hom' A.X r w))
  rw [totalMul_lof, totalMul_lof, totalMul_lof, totalMul_lof,
    lof_degreeMul _ (add_assoc p q r).symm,
    degreeMul_assoc _ (MonObj.mul_assoc A.X) rfl (add_assoc p q r).symm]

/-- The left side of the relation, for the regular module. -/
def regularRelation (A : Mon (ChainComplex (ModuleCat.{u} R) ℕ)) (j : ℕ) (p : Fin (j + 1) → ℕ)
    (a : Fin (j + 1) → totalModule A.X) (y : totalModule A.X) : totalModule A.X :=
  (∑ r : Fin (j + 2),
      (-1 : R) ^ ((r : ℕ) + (j + 2 - r) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin (j + 1) => (i : ℕ) < r), p i) •
        regularOp A r (fun i => a (i.castLE (Nat.le_of_lt_succ r.isLt)))
          (regularOp A (j + 1 - r)
            (fun i => a ⟨r + i, by have h1 := i.isLt; have h2 := r.isLt; omega⟩) y)) +
    (-1 : R) ^ (j + 1) • (∑ i : Fin (j + 1),
      (-1 : R) ^ (∑ l ∈ Finset.univ.filter (· < i), p l) •
        regularOp A (j + 1) (Function.update a i (totalD A.X (a i))) y) +
    (∑ i : Fin j, (-1 : R) ^ (i : ℕ) •
      regularOp A j (Fin.contractNth i.castSucc (totalMul A · ·) a) y)

/-- The relation with one element is the Leibniz rule. -/
theorem regular_relation_zero (A : Mon (ChainComplex (ModuleCat.{u} R) ℕ)) (p : Fin 1 → ℕ)
    (x : ∀ i, A.X.X (p i)) (y : totalModule A.X) :
    regularRelation A 0 p (fun i => hom' A.X (p i) (x i)) y = 0 := by
  simp [regularRelation, Fin.sum_univ_succ, regularOp, Finset.sum_filter, Fin.castLE]
  rw [totalD_totalMul]
  simp only [pow_add]
  module

/-- The relation with two elements is associativity. -/
theorem regular_relation_one (A : Mon (ChainComplex (ModuleCat.{u} R) ℕ)) (p : Fin 2 → ℕ)
    (x : ∀ i, A.X.X (p i)) (y : totalModule A.X) :
    regularRelation A 1 p (fun i => hom' A.X (p i) (x i)) y = 0 := by
  simp [regularRelation, Fin.sum_univ_succ, regularOp, Finset.sum_filter, Fin.castLE,
    Fin.contractNth]
  rw [totalMul_assoc]
  simp [pow_add, pow_mul]

/-- Higher relations have no terms. -/
theorem regular_relation_high (A : Mon (ChainComplex (ModuleCat.{u} R) ℕ)) (j : ℕ)
    (p : Fin (j + 3) → ℕ) (x : ∀ i, A.X.X (p i)) (y : totalModule A.X) :
    regularRelation A (j + 2) p (fun i => hom' A.X (p i) (x i)) y = 0 := by
  have hz : ∀ k : ℕ, 2 ≤ k → regularOp A k = 0 := fun k hk => by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rfl
  unfold regularRelation
  rw [hz (j + 2 + 1) (by omega), hz (j + 2) (by omega)]
  simp only [_root_.zero_apply, LinearMap.zero_apply, smul_zero, Finset.sum_const_zero,
    add_zero]
  refine Finset.sum_eq_zero fun r _ => ?_
  rcases le_or_gt (2 : ℕ) r with h | h
  · rw [hz _ h]
    simp
  · rw [hz (j + 2 + 1 - r) (by omega)]
    simp

/-- Vectors of length one. -/
theorem fun_eq_vecOne {α : Type u} (v : Fin 1 → α) : v = ![v 0] := funext fun i => by
  fin_cases i; rfl

/-- Vectors of length two. -/
theorem fun_eq_vecTwo {α : Type u} (v : Fin 2 → α) : v = ![v 0, v 1] := funext fun i => by
  fin_cases i <;> rfl

/-- The operation with two inputs is a homotopy from one composite action to the other. -/
theorem op_two_homotopy : ∀ {R : Type} [CommRing R] {A : Mon (ChainComplex (ModuleCat.{0} R) ℕ)}
    {B : ChainComplex (ModuleCat.{0} R) ℕ} (M : AInfinityModule A B) (p q : ℕ) (x : A.X.X p)
    (x' : A.X.X q) (y : totalModule B),
    totalD B (M.op 2 ![hom' A.X p x, hom' A.X q x'] y) +
        M.op 2 ![totalD A.X (hom' A.X p x), hom' A.X q x'] y +
        (-1 : R) ^ p • M.op 2 ![hom' A.X p x, totalD A.X (hom' A.X q x')] y +
        (-1 : R) ^ (p + q) • M.op 2 ![hom' A.X p x, hom' A.X q x'] (totalD B y) =
      M.op 1 ![hom' A.X p x] (M.op 1 ![hom' A.X q x'] y) -
        M.op 1 ![totalMul A (hom' A.X p x) (hom' A.X q x')] y := by
  intro R _ A B M p q x x' y
  have h := M.relation 1 ![p, q] ![hom' A.X p x, hom' A.X q x']
    (fun i => by fin_cases i <;> exact LinearMap.mem_range_self _ _) y
  have e0 : ∀ v : Fin 0 → totalModule A.X, M.op 0 v = totalD B := fun v => by
    rw [Subsingleton.elim v Fin.elim0, M.op_zero]
  simp [Fin.sum_univ_succ, Finset.sum_filter, e0, Fin.castLE] at h
  have h1 : ∀ a : totalModule A.X, (fun _ : Fin 1 => a) = ![a] := fun a => fun_eq_vecOne _
  have h2 : ∀ a b z : totalModule A.X, Function.update ![a, b] 0 z = ![z, b] ∧
      Function.update ![a, b] 1 z = ![a, z] := fun a b z =>
    ⟨funext fun i => by fin_cases i <;> simp, funext fun i => by fin_cases i <;> simp⟩
  have h3 : ∀ a b : totalModule A.X,
      Fin.contractNth 0 (fun u v => totalMul A u v) ![a, b] = ![totalMul A a b] := fun a b =>
    fun_eq_vecOne _
  simp only [h1, (h2 _ _ _).1, (h2 _ _ _).2, h3] at h
  simp [pow_add, pow_mul] at h
  rw [← sub_eq_zero, ← h]
  simp only [pow_add]
  module

/-- Where the differentials vanish the operation with two inputs is a Hochschild cocycle. -/
theorem op_two_cocycle : ∀ {R : Type} [CommRing R] {A : Mon (ChainComplex (ModuleCat.{0} R) ℕ)}
    {B : ChainComplex (ModuleCat.{0} R) ℕ} (M : AInfinityModule A B),
    (∀ i j, A.X.d i j = 0) → (∀ i j, B.d i j = 0) →
    ∀ (p q r : ℕ) (x : A.X.X p) (x' : A.X.X q) (x'' : A.X.X r) (y : totalModule B),
    (-1 : R) ^ p • M.op 1 ![hom' A.X p x] (M.op 2 ![hom' A.X q x', hom' A.X r x''] y) -
        M.op 2 ![totalMul A (hom' A.X p x) (hom' A.X q x'), hom' A.X r x''] y +
        M.op 2 ![hom' A.X p x, totalMul A (hom' A.X q x') (hom' A.X r x'')] y -
        M.op 2 ![hom' A.X p x, hom' A.X q x'] (M.op 1 ![hom' A.X r x''] y) = 0 := by
  intro R _ A B M hA hB p q r x x' x'' y
  have hdA : totalD A.X = 0 := DirectSum.linearMap_ext R fun p => LinearMap.ext fun x => by
    simp [totalD, hA]
  have hdB : totalD B = 0 := DirectSum.linearMap_ext R fun p => LinearMap.ext fun x => by
    simp [totalD, hB]
  have e0 : ∀ v : Fin 0 → totalModule A.X, M.op 0 v = 0 := fun v => by
    rw [Subsingleton.elim v Fin.elim0, M.op_zero, hdB]
  have h := M.relation 2 ![p, q, r] ![hom' A.X p x, hom' A.X q x', hom' A.X r x'']
    (fun i => by fin_cases i <;> exact LinearMap.mem_range_self _ _) y
  have hu : ∀ (a : Fin 3 → totalModule A.X) (i : Fin 3), M.op 3 (Function.update a i 0) = 0 :=
    fun a i => MultilinearMap.map_update_zero _ _ _
  simp [Fin.sum_univ_succ, Finset.sum_filter, e0, Fin.castLE, hdA, hu] at h
  have h1 : ∀ a : totalModule A.X, (fun _ : Fin 1 => a) = ![a] := fun a => fun_eq_vecOne _
  have h2 : ∀ a b c : totalModule A.X,
      (fun i : Fin 2 => ![a, b, c] ⟨1 + i, by omega⟩) = ![b, c] ∧
        (fun i : Fin 2 => ![a, b, c] ⟨i, by omega⟩) = ![a, b] := fun a b c =>
    ⟨fun_eq_vecTwo _, fun_eq_vecTwo _⟩
  have h3 : ∀ a b c : totalModule A.X,
      Fin.contractNth 0 (fun u v => totalMul A u v) ![a, b, c] = ![totalMul A a b, c] ∧
        Fin.contractNth 1 (fun u v => totalMul A u v) ![a, b, c] = ![a, totalMul A b c] :=
    fun a b c => ⟨fun_eq_vecTwo _, fun_eq_vecTwo _⟩
  simp only [h1, (h2 _ _ _).1, (h2 _ _ _).2, (h3 _ _ _).1, (h3 _ _ _).2] at h
  simp [pow_add, pow_mul] at h
  rw [← neg_eq_zero, ← h]
  module

/-- Every differential graded algebra is an A∞ module over itself. -/
theorem exists_regular : ∀ {R : Type} [CommRing R] (A : Mon (ChainComplex (ModuleCat.{0} R) ℕ)),
    ∃ M : AInfinityModule A A.X, ∀ a y, M.op 1 ![a] y = totalMul A a y := by
  intro R _ A
  refine ⟨⟨regularOp A, ?_, ?_, ?_⟩, fun a y => rfl⟩
  · intro j p x b y
    match j with
    | 0 =>
      refine ⟨(A.X.d b (∑ i, p i + b + 0 - 1)).hom y, ?_⟩
      show _ = totalD A.X (hom' A.X b y)
      rw [totalD_lof, show ∑ i, p i + b + 0 - 1 = b - 1 by simp]
    | 1 =>
      have hd : p 0 + b = ∑ i, p i + b + 1 - 1 := by simp
      exact ⟨degreeMul (MonObj.mul (X := A.X)) hd (x 0) y,
        ((totalMul_lof A _ _ (x 0) y).trans (lof_degreeMul _ hd _ _)).symm⟩
    | j + 2 => exact ⟨0, by simp [regularOp]⟩
  · rfl
  · intro j p a ha y
    obtain ⟨x, rfl⟩ : ∃ x : ∀ i, A.X.X (p i), (fun i => hom' A.X (p i) (x i)) = a :=
      ⟨fun i => (ha i).choose, funext fun i => (ha i).choose_spec⟩
    match j with
    | 0 => exact regular_relation_zero A p x y
    | 1 => exact regular_relation_one A p x y
    | j + 2 => exact regular_relation_high A j p x y

/-- On a complex concentrated in degree zero the operation with two inputs vanishes, as it raises
the degree. -/
theorem op_two_eq_zero_of_concentrated : ∀ {R : Type} [CommRing R]
    {A : Mon (ChainComplex (ModuleCat.{0} R) ℕ)} {B : ChainComplex (ModuleCat.{0} R) ℕ}
    (M : AInfinityModule A B), (∀ n, n ≠ 0 → Subsingleton (B.X n)) →
    ∀ (p q : ℕ) (x : A.X.X p) (x' : A.X.X q) (y : B.X 0),
    M.op 2 ![hom' A.X p x, hom' A.X q x'] (hom' B 0 y) = 0 := by
  intro R _ A B M hB p q x x' y
  obtain ⟨z, hz⟩ := M.degree 2 ![p, q] (fun i => Fin.cases (motive := fun i : Fin 2 =>
    A.X.X (![p, q] i)) x (fun i => Fin.cases (motive := fun i : Fin 1 => A.X.X (![p, q] i.succ)) x'
      (fun i => i.elim0) i) i) 0 y
  have hv : (fun i => hom' A.X (![p, q] i) (Fin.cases (motive := fun i : Fin 2 =>
      A.X.X (![p, q] i)) x (fun i => Fin.cases (motive := fun i : Fin 1 =>
        A.X.X (![p, q] i.succ)) x' (fun i => i.elim0) i) i)) =
      ![hom' A.X p x, hom' A.X q x'] := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at hz
  have := hB (∑ i, ![p, q] i + 0 + 2 - 1) (by omega)
  rw [← hz, Subsingleton.elim z 0, map_zero]

/-- On a complex concentrated in degree zero all operations with two or more inputs vanish. -/
theorem op_eq_zero_of_concentrated : ∀ {R : Type} [CommRing R]
    {A : Mon (ChainComplex (ModuleCat.{0} R) ℕ)} {B : ChainComplex (ModuleCat.{0} R) ℕ}
    (M : AInfinityModule A B), (∀ n, n ≠ 0 → Subsingleton (B.X n)) → ∀ (j : ℕ), 2 ≤ j →
    ∀ (p : Fin j → ℕ) (x : ∀ i, A.X.X (p i)) (y : B.X 0),
    M.op j (fun i => hom' A.X (p i) (x i)) (hom' B 0 y) = 0 := by
  intro R _ A B M hB j hj p x y
  obtain ⟨z, hz⟩ := M.degree j p x 0 y
  have := hB (∑ i, p i + 0 + j - 1) (by omega)
  exact hz.symm.trans (by rw [Subsingleton.elim z 0, map_zero])

section ShiftModule

variable (R : Type) [CommRing R]

/-- A product is homogeneous in its first argument. -/
theorem degreeMul_smul_left {X : ChainComplex (ModuleCat.{0} R) ℕ} (μ : X ⊗ X ⟶ X) {p q n : ℕ}
    (h : p + q = n) (r : R) (x : X.X p) (y : X.X q) :
    degreeMul μ h (r • x) y = r • degreeMul μ h x y := by
  simp only [degreeMul, ← TensorProduct.smul_tmul']
  rw [map_smul, map_smul]

/-- The ground ring as a differential graded algebra. -/
abbrev groundAlgebra : Mon (ChainComplex (ModuleCat.{0} R) ℕ) := Mon.trivial _

/-- The unit of the ground algebra. -/
def unitElt : (groundAlgebra R).X.X 0 :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (ModuleCat.of R R)).inv.hom 1

/-- The unit acts as a left unit. -/
theorem unit_mul {n : ℕ} (h : 0 + n = n) (y : (groundAlgebra R).X.X n) :
    degreeMul (MonObj.mul (X := (groundAlgebra R).X)) h (unitElt R) y = y := by
  have e : (λ_ (groundAlgebra R).X).inv.f n ≫ (λ_ (groundAlgebra R).X).hom.f n = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, Iso.inv_hom_id]; rfl
  have h0 : (λ_ (groundAlgebra R).X).inv.f n =
      (HomologicalComplex.leftUnitor' (groundAlgebra R).X).inv n := rfl
  rw [h0, HomologicalComplex.leftUnitor'_inv] at e
  exact congr(ModuleCat.Hom.hom $e y)

/-- The ground algebra lives in degree zero. -/
theorem ground_eq_zero {p : ℕ} (hp : p ≠ 0) (x : (groundAlgebra R).X.X p) : x = 0 := by
  have h := (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 (ModuleCat.of R R) p hp)
  exact congr(ModuleCat.Hom.hom $(h.eq_of_src (𝟙 _) 0) x)

/-- The scalar of an element of degree zero. -/
def groundCoeff : (groundAlgebra R).X.X 0 →ₗ[R] R :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (ModuleCat.of R R)).hom.hom

/-- The coefficient of the unit. -/
def unitCoeff : totalModule (groundAlgebra R).X →ₗ[R] R :=
  groundCoeff R ∘ₗ DirectSum.component R ℕ (fun n => (groundAlgebra R).X.X n) 0

/-- The coefficient in degree zero. -/
theorem unitCoeff_hom (x : (groundAlgebra R).X.X 0) :
    unitCoeff R (hom' _ 0 x) = groundCoeff R x :=
  by
  simp [unitCoeff, hom', DirectSum.component.lof_self]

/-- Homogeneous elements of other degrees vanish. -/
theorem hom_eq_zero {p : ℕ} (hp : p ≠ 0) (x : (groundAlgebra R).X.X p) :
    hom' (groundAlgebra R).X p x = 0 := by rw [ground_eq_zero R hp x, hom', map_zero]

/-- Every element of degree zero is a multiple of the unit. -/
theorem eq_smul_unit (x : (groundAlgebra R).X.X 0) : x = groundCoeff R x • unitElt R := by
  let i := HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (ModuleCat.of R R)
  have h : i.inv.hom (i.hom.hom x) = x := congr(ModuleCat.Hom.hom $(i.hom_inv_id) x)
  refine h.symm.trans ?_
  refine Eq.trans ?_ (map_smul i.inv.hom (i.hom.hom x) (1 : R))
  exact congrArg i.inv.hom (mul_one (i.hom.hom x : R)).symm

/-- The unit has coefficient one. -/
theorem groundCoeff_unit : groundCoeff R (unitElt R) = 1 :=
  congr(ModuleCat.Hom.hom $((HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
    (ModuleCat.of R R)).inv_hom_id) (1 : R))

/-- The coefficient is multiplicative. -/
theorem unitCoeff_mul (a b : totalModule (groundAlgebra R).X) :
    unitCoeff R (totalMul _ a b) = unitCoeff R a * unitCoeff R b := by
  suffices e : (totalMul (groundAlgebra R)).compr₂ (unitCoeff R) =
      (LinearMap.lsmul R R).compl₁₂ (unitCoeff R) (unitCoeff R) from congr($e a b)
  refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun x => ?_
  refine DirectSum.linearMap_ext R fun q => LinearMap.ext fun y => ?_
  show unitCoeff R (totalMul _ (hom' _ p x) (hom' _ q y)) =
    unitCoeff R (hom' _ p x) * unitCoeff R (hom' _ q y)
  by_cases hp : p = 0
  · subst hp
    have hl : degreeMul (MonObj.mul (X := (groundAlgebra R).X)) (zero_add q)
        (groundCoeff R x • unitElt R) y = groundCoeff R x • y := by
      conv_rhs => rw [← unit_mul R (zero_add q) y]
      exact degreeMul_smul_left R _ _ _ _ _
    rw [← eq_smul_unit] at hl
    rw [totalMul_lof, lof_degreeMul _ (zero_add q), hl, hom', map_smul, map_smul, unitCoeff_hom]
    rfl
  · simp [hom_eq_zero R hp x]

variable {R} in
/-- The operations of the test module: the coefficients times zero, identity, `s`. -/
def shiftOp {B : ChainComplex (ModuleCat.{0} R) ℕ} (s : totalModule B →ₗ[R] totalModule B)
    (j : ℕ) : MultilinearMap R (fun _ : Fin j => totalModule (groundAlgebra R).X)
      (totalModule B →ₗ[R] totalModule B) :=
  ((MultilinearMap.mkPiAlgebra R (Fin j) R).compLinearMap fun _ => unitCoeff R).smulRight
    (match j with
      | 1 => LinearMap.id
      | 2 => s
      | _ => 0)

variable {R} in
/-- Two operations with four or more inputs in all compose to zero. -/
theorem shiftOp_comp {B : ChainComplex (ModuleCat.{0} R) ℕ}
    (s : totalModule B →ₗ[R] totalModule B) (hss : s ∘ₗ s = 0) {r k : ℕ} (h : 4 ≤ r + k)
    (u : Fin r → totalModule (groundAlgebra R).X) (v : Fin k → totalModule (groundAlgebra R).X)
    (y : totalModule B) : shiftOp s r u (shiftOp s k v y) = 0 := by
  match r, k with
  | 0, _ => simp [shiftOp]
  | _ + 3, _ => simp [shiftOp]
  | 1, k + 3 => simp [shiftOp]
  | 1, 0 => omega
  | 1, 1 => omega
  | 1, 2 => omega
  | 2, 0 => omega
  | 2, 1 => omega
  | 2, 2 =>
    simp [shiftOp, show s (s y) = 0 from congr($hss y)]
  | 2, k + 3 => simp [shiftOp]

/-- A module whose operation with two inputs is not zero: a scalar acts as itself and two
scalars `a, b` give `a b s`. -/
theorem exists_shiftModule : ∀ {R : Type} [CommRing R] (B : ChainComplex (ModuleCat.{0} R) ℕ)
    (s : totalModule B →ₗ[R] totalModule B), (∀ i j, B.d i j = 0) → s ∘ₗ s = 0 →
    (∀ b y, s (DirectSum.lof R ℕ (fun n => B.X n) b y) ∈
      LinearMap.range (DirectSum.lof R ℕ (fun n => B.X n) (b + 1))) →
    ∃ M : AInfinityModule (Mon.trivial (ChainComplex (ModuleCat.{0} R) ℕ)) B,
      ∀ e, e = DirectSum.lof R ℕ
          (fun n => (Mon.trivial (ChainComplex (ModuleCat.{0} R) ℕ)).X.X n) 0
          ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
            (ModuleCat.of R R)).inv.hom 1) →
        (∀ y, M.op 1 ![e] y = y) ∧ ∀ y, M.op 2 ![e, e] y = s y := by
  intro R _ B s hd hss hdeg
  have hdB : totalD B = 0 := DirectSum.linearMap_ext R fun p => LinearMap.ext fun x => by
    simp [totalD, hd]
  have hdA : totalD (groundAlgebra R).X = 0 := DirectSum.linearMap_ext R fun p =>
    LinearMap.ext fun x => by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp [totalD]
      · have := ground_eq_zero R (by omega : p ≠ 0) x
        simp [this]
  refine ⟨⟨shiftOp s, ?_, ?_, ?_⟩, ?_⟩
  · intro j p x b y
    by_cases hp : ∀ i, p i = 0
    · rw [show ∑ i, p i = 0 from Finset.sum_eq_zero fun i _ => hp i]
      match j with
      | 0 => exact ⟨0, by simp [shiftOp]⟩
      | 1 =>
        simp only [shiftOp, MultilinearMap.smulRight_apply, LinearMap.smul_apply,
          LinearMap.id_apply]
        rw [show 0 + b + 1 - 1 = b by omega]
        exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ y)
      | 2 =>
        simp only [shiftOp, MultilinearMap.smulRight_apply, LinearMap.smul_apply]
        rw [show 0 + b + 2 - 1 = b + 1 by omega]
        exact Submodule.smul_mem _ _ (hdeg b y)
      | j + 3 => exact ⟨0, by simp [shiftOp]⟩
    · push Not at hp
      obtain ⟨i, hi⟩ := hp
      refine ⟨0, ?_⟩
      have : (MultilinearMap.mkPiAlgebra R (Fin j) R).compLinearMap (fun _ => unitCoeff R)
          (fun i => hom' (groundAlgebra R).X (p i) (x i)) = 0 := by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hom_eq_zero R hi])
      simp only [shiftOp, MultilinearMap.smulRight_apply]
      rw [this]
      simp
  · simp [shiftOp, hdB]
  · intro j p a ha y
    have hε : ∀ i, p i = 0 ∨ unitCoeff R (a i) = 0 := fun i => by
      by_cases hi : p i = 0
      · exact .inl hi
      · obtain ⟨x, hx⟩ := ha i
        exact .inr (by rw [← hx]; simp [hom_eq_zero R hi x])
    match j with
    | 0 => simp [Fin.sum_univ_succ, shiftOp, hdA]
    | 1 =>
      simp [Fin.sum_univ_succ, Finset.sum_filter, Fin.prod_univ_succ, shiftOp, hdA,
        Fin.contractNth, unitCoeff_mul, pow_add, pow_mul, smul_smul, Fin.castLE]
      module
    | 2 =>
      rcases hε 0 with h | h
      · simp [Fin.sum_univ_succ, Finset.sum_filter, Fin.prod_univ_succ, shiftOp, hdA, h,
          Fin.contractNth, unitCoeff_mul, pow_add, pow_mul, smul_smul, Fin.castLE]
        module
      · simp [Fin.sum_univ_succ, Finset.sum_filter, Fin.prod_univ_succ, shiftOp, hdA, h,
          Fin.contractNth, unitCoeff_mul, Fin.castLE]
    | j + 3 =>
      have hz : shiftOp (B := B) s (j + 3) = 0 := by ext; simp [shiftOp]
      have hz' : shiftOp (B := B) s (j + 3 + 1) = 0 := by ext; simp [shiftOp]
      rw [hz, hz']
      simp only [_root_.zero_apply, LinearMap.zero_apply, smul_zero, Finset.sum_const_zero,
        add_zero]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [shiftOp_comp s hss (by omega) _ _ y, smul_zero]
  · rintro e rfl
    constructor <;> intro y <;>
      simp [shiftOp, Fin.prod_univ_succ] <;> erw [unitCoeff_hom, groundCoeff_unit] <;> simp

/-- The unit of the ground algebra, in the graded module. -/
abbrev unitVec : totalModule (groundAlgebra R).X := hom' _ 0 (unitElt R)

/-- The relation with four inputs: over the ground ring, on a complex without differential on which
the unit acts as the identity, the operation with three units is the square of the one with two. -/
theorem op_three_unit : ∀ {R : Type} [CommRing R] {B : ChainComplex (ModuleCat.{0} R) ℕ}
    (M : AInfinityModule (groundAlgebra R) B), (∀ i j, B.d i j = 0) →
    (∀ y, M.op 1 ![unitVec R] y = y) → ∀ y,
      M.op 3 ![unitVec R, unitVec R, unitVec R] y =
        M.op 2 ![unitVec R, unitVec R] (M.op 2 ![unitVec R, unitVec R] y) := by
  intro R _ B M hd h1 y
  have h := M.relation 3 (fun _ => 0) (fun _ => unitVec R) (fun _ => LinearMap.mem_range_self _ _) y
  have hdB : totalD B = 0 := DirectSum.linearMap_ext R fun p => LinearMap.ext fun x => by
    simp [totalD, hd]
  have e0 : ∀ v : Fin 0 → totalModule (groundAlgebra R).X, M.op 0 v = 0 := fun v => by
    rw [Subsingleton.elim v Fin.elim0, M.op_zero, hdB]
  have hde : totalD (groundAlgebra R).X (unitVec R) = 0 := by
    simp [totalD]
  have hee : totalMul (groundAlgebra R) (unitVec R) (unitVec R) = unitVec R := by
    rw [totalMul_lof, lof_degreeMul _ (zero_add 0), unit_mul]
  have hc (i : Fin 3) : Fin.contractNth i.castSucc (fun u v => totalMul (groundAlgebra R) u v)
      (fun _ : Fin 4 => unitVec R) = fun _ => unitVec R := by
    funext k
    simp only [Fin.contractNth]
    split_ifs <;> first | rfl | exact hee
  have v1 : (fun _ : Fin 1 => unitVec R) = ![unitVec R] := fun_eq_vecOne _
  have v2 : (fun _ : Fin 2 => unitVec R) = ![unitVec R, unitVec R] := fun_eq_vecTwo _
  have v3 : (fun _ : Fin 3 => unitVec R) = ![unitVec R, unitVec R, unitVec R] :=
    funext fun i => by fin_cases i <;> rfl
  simp only [hde, MultilinearMap.map_update_zero, hc] at h
  simp [Fin.sum_univ_succ, e0, v1, v2, v3, h1] at h
  refine (eq_of_sub_eq_zero (Eq.trans ?_ h)).symm
  module

/-- The relations with any number of inputs, read on units: over the ground ring, on a complex
without differential, the operations `m_j` with `j` units satisfy, for every `j`, the equation
`∑ (-1)^r m_r m_{j + 1 - r} + ∑ (-1)^i m_j = 0` with `r ≤ j + 1` and `i < j`. -/
theorem sum_op_unit : ∀ {R : Type} [CommRing R] {B : ChainComplex (ModuleCat.{0} R) ℕ}
    (M : AInfinityModule (groundAlgebra R) B), (∀ i j, B.d i j = 0) → ∀ (j : ℕ) (y : totalModule B),
      ∑ r : Fin (j + 2), (-1 : R) ^ (r : ℕ) •
          M.op r (fun _ => unitVec R) (M.op (j + 1 - r) (fun _ => unitVec R) y) +
        ∑ i : Fin j, (-1 : R) ^ (i : ℕ) • M.op j (fun _ => unitVec R) y = 0 := by
  intro R _ B M hd j y
  have h := M.relation j (fun _ => 0) (fun _ => unitVec R) (fun _ => LinearMap.mem_range_self _ _) y
  have hde : totalD (groundAlgebra R).X (unitVec R) = 0 := by
    simp [totalD]
  have hee : totalMul (groundAlgebra R) (unitVec R) (unitVec R) = unitVec R := by
    rw [totalMul_lof, lof_degreeMul _ (zero_add 0), unit_mul]
  have hc (i : Fin j) : Fin.contractNth i.castSucc (fun u v => totalMul (groundAlgebra R) u v)
      (fun _ : Fin (j + 1) => unitVec R) = fun _ => unitVec R := by
    funext k
    simp only [Fin.contractNth]
    split_ifs <;> first | rfl | exact hee
  simpa [hde, hc] using h

end ShiftModule

/-- The ground ring has no differential. -/
theorem groundAlgebra_d (R : Type) [CommRing R] (i j : ℕ) : (groundAlgebra R).X.d i j = 0 := by
  ext x
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [(groundAlgebra R).X.shape 0 j (by simp)]
  · rw [ground_eq_zero R hi.ne' x, map_zero, map_zero]

/-- The unit of the ground ring is idempotent. -/
theorem unit_mul_unit (R : Type) [CommRing R] :
    totalMul (groundAlgebra R) (hom' _ 0 (unitElt R)) (hom' _ 0 (unitElt R)) =
      hom' _ 0 (unitElt R) :=
  (totalMul_lof _ 0 0 _ _).trans (congrArg (hom' _ 0) (unit_mul R (zero_add 0) (unitElt R)))

/-- An action of the ground ring that is associative up to a homotopy need not extend to an A∞
module: if the unit is the projection onto degree zero, the homotopy vanishes there. -/
theorem op_two_eq_zero_of_projection : ∀ {R : Type} [CommRing R]
    {B : ChainComplex (ModuleCat.{0} R) ℕ}
    (M : AInfinityModule (Mon.trivial (ChainComplex (ModuleCat.{0} R) ℕ)) B),
    (∀ i j, B.d i j = 0) →
    ∀ e, e = DirectSum.lof R ℕ
        (fun n => (Mon.trivial (ChainComplex (ModuleCat.{0} R) ℕ)).X.X n) 0
        ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (ModuleCat.of R R)).inv.hom 1) →
    (∀ y : B.X 0, M.op 1 ![e] (DirectSum.lof R ℕ (fun n => B.X n) 0 y) =
      DirectSum.lof R ℕ (fun n => B.X n) 0 y) →
    (∀ y : B.X 1, M.op 1 ![e] (DirectSum.lof R ℕ (fun n => B.X n) 1 y) = 0) →
    ∀ y : B.X 0, M.op 2 ![e, e] (DirectSum.lof R ℕ (fun n => B.X n) 0 y) = 0 := by
  rintro R _ B M hB e rfl h0 h1 y
  have h := op_two_cocycle M (groundAlgebra_d R) hB 0 0 0 (unitElt R) (unitElt R) (unitElt R)
    (hom' B 0 y)
  obtain ⟨z, hz⟩ := M.degree 2 ![0, 0] (fun i => Fin.cases (motive := fun i : Fin 2 =>
    (groundAlgebra R).X.X (![0, 0] i)) (unitElt R) (fun i => Fin.cases (motive := fun i : Fin 1 =>
      (groundAlgebra R).X.X (![0, 0] i.succ)) (unitElt R) (fun i => i.elim0) i) i) 0 y
  have hv : (fun i => hom' (groundAlgebra R).X (![0, 0] i) (Fin.cases (motive := fun i : Fin 2 =>
      (groundAlgebra R).X.X (![0, 0] i)) (unitElt R) (fun i => Fin.cases
        (motive := fun i : Fin 1 => (groundAlgebra R).X.X (![0, 0] i.succ)) (unitElt R)
          (fun i => i.elim0) i) i)) = ![hom' _ 0 (unitElt R), hom' _ 0 (unitElt R)] := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at hz
  have h0' : M.op 1 ![hom' _ 0 (unitElt R)] (hom' B 0 y) = hom' B 0 y := h0 y
  have h1' : M.op 1 ![hom' _ 0 (unitElt R)]
      (M.op 2 ![hom' _ 0 (unitElt R), hom' _ 0 (unitElt R)] (hom' B 0 y)) = 0 := by
    rw [← hz]
    exact h1 z
  rw [unit_mul_unit, h0', h1'] at h
  simp only [smul_zero, zero_sub, neg_add_cancel, neg_eq_zero] at h
  exact h

/-- Where the unit of the ground ring acts as the identity, the operation with three inputs is the
square of the one with two. -/
theorem op_three_eq_sq : ∀ {R : Type} [CommRing R] {B : ChainComplex (ModuleCat.{0} R) ℕ}
    (M : AInfinityModule (Mon.trivial (ChainComplex (ModuleCat.{0} R) ℕ)) B),
    (∀ i j, B.d i j = 0) →
    ∀ e, e = DirectSum.lof R ℕ
        (fun n => (Mon.trivial (ChainComplex (ModuleCat.{0} R) ℕ)).X.X n) 0
        ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (ModuleCat.of R R)).inv.hom 1) →
    (∀ y, M.op 1 ![e] y = y) →
    ∀ y, M.op 3 ![e, e, e] y = M.op 2 ![e, e] (M.op 2 ![e, e] y) := by
  intro R _ B M hB e he h1 y
  have hdB : totalD B = 0 := DirectSum.linearMap_ext R fun p => LinearMap.ext fun x => by
    simp [totalD, hB]
  have hdA : totalD (groundAlgebra R).X = 0 := DirectSum.linearMap_ext R fun p =>
    LinearMap.ext fun x => by simp [totalD, groundAlgebra_d]
  have e0 : ∀ v : Fin 0 → totalModule (groundAlgebra R).X, M.op 0 v = 0 := fun v => by
    rw [Subsingleton.elim v Fin.elim0, M.op_zero, hdB]
  have hee : totalMul (groundAlgebra R) e e = e := by rw [he]; exact unit_mul_unit R
  have h := M.relation 3 0 (fun _ => e) (fun i => ⟨unitElt R, he.symm⟩) y
  have hu : ∀ (a : Fin 4 → totalModule (groundAlgebra R).X) (i : Fin 4),
      M.op 4 (Function.update a i 0) = 0 := fun a i => MultilinearMap.map_update_zero _ _ _
  have hc : ∀ i : Fin 4, Fin.contractNth i (fun u v => totalMul (groundAlgebra R) u v)
      (fun _ : Fin 4 => e) = fun _ => e := fun i => funext fun l => by
    simp [Fin.contractNth, hee]
  have v1 : (fun _ : Fin 1 => e) = ![e] := fun_eq_vecOne _
  have v2 : (fun _ : Fin 2 => e) = ![e, e] := fun_eq_vecTwo _
  have v3 : (fun _ : Fin 3 => e) = ![e, e, e] := funext fun i => by fin_cases i <;> rfl
  simp [Fin.sum_univ_succ, e0, hdA, hu, hc, v1, v2, v3, h1] at h
  rw [← sub_eq_zero, ← neg_eq_zero, ← h]
  module

end ChainFactorization.AInfinityDGModuleSanity

end
